"""GitHub REST operations for the slash-command service."""

import json
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import build_opener, HTTPRedirectHandler, Request


class NoRedirect(HTTPRedirectHandler):
    # A moved repository must be configured again before sending credentials.
    def redirect_request(self, *args):
        return None


class GitHub:
    def __init__(self, repo, token, publish=False):
        self.repo = repo.lower()
        self.root = f"/repos/{self.repo}"
        self.opener = build_opener(NoRedirect)
        self.headers = {"Accept": "application/vnd.github+json", "User-Agent": "gmir-pr-bot"}
        if token:
            self.headers["Authorization"] = f"Bearer {token}"
        self.bot_id = None
        if publish:
            if not token or self.repo == "llvm/llvm-project":
                raise ValueError("publishing requires a token and a test fork")
            info = self.request(self.root)
            if not info["fork"] or info["full_name"].lower() != self.repo:
                raise ValueError("publishing is limited to the configured test fork")
            self.bot_id = self.request("/user")["id"]

    def request(self, path, payload=None):
        data = None
        if payload is not None:
            if self.bot_id is None:
                raise ValueError("writes disabled")
            data = json.dumps(payload).encode()
        req = Request("https://api.github.com" + path, data, self.headers)
        if data is not None:
            req.add_header("Content-Type", "application/json")
        with self.opener.open(req, timeout=30) as response:
            return json.load(response)

    def pages(self, path, **params):
        page = 1
        while True:
            query = urlencode(dict(params, per_page=100, page=page))
            items = self.request(f"{self.root}/{path}?{query}")
            yield from items
            if len(items) < 100:
                break
            page += 1

    def comments(self, since):
        return self.pages("issues/comments", since=since, sort="updated", direction="asc")

    def revision(self, number):
        try:
            pr = self.request(f"{self.root}/pulls/{number}")
        except HTTPError as exc:
            if exc.code == 404:  # Ordinary issue, not a pull request.
                return None
            raise
        if pr["state"] == "open":
            return pr["base"]["sha"], pr["head"]["sha"]
        return None

    def acknowledge(self, comment):
        self.request(f"{self.root}/issues/comments/{comment}/reactions", {"content": "+1"})

    def already_sent(self, number, marker):
        return any(
            c["user"] and c["user"]["id"] == self.bot_id and (c["body"] or "").endswith(marker)
            for c in self.pages(f"issues/{number}/comments")
        )

    def reply(self, number, body):
        self.request(f"{self.root}/issues/{number}/comments", {"body": body})
