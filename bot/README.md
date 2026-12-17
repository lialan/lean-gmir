# PR command service

The service polls GitHub once, records requests in SQLite and runs one trusted
placeholder worker at a time. It requires Linux and Python 3.10+ with SQLite.
It does not run Lean, build LLVM, check out PR code or call an AI service.

## Preview

From the checkout root, replace 12345 with an allowed GitHub numeric user ID.
Repeat `--allow` for additional users.

```sh
mkdir -p "$HOME/.local/state/lean-gmir-bot"
python3 -E -S -m bot.service --repo llvm/llvm-project --allow 12345 \
  --db "$HOME/.local/state/lean-gmir-bot/preview.sqlite"
```

The first invocation establishes a start time. Run again with the same database
to process new comments. Preview prints reports to stdout without reacting or
posting. Set `BOT_GITHUB_TOKEN` in the environment for authenticated polling.
Use an account with read access for preview. Keep the token out of the checkout.

Only new, unedited conversation comments from allowed users on open PRs count.
The whole trimmed comment must match one of these forms.

```text
/lean-gmir
/lean-gmir canonicalize_icmp_bool
```

The optional selector is an ASCII identifier. Inline reviews, ordinary issues,
bot accounts and comments at or before the initial start second are ignored.

## Scheduled preview

The user units assume the checkout is at `~/workspace/lean-gmir`. Adjust
`WorkingDirectory` in the installed service if needed. Create a private
`~/.config/lean-gmir-bot.env` (mode 0600) with these settings and substitute
the allowed ID. Add `BOT_GITHUB_TOKEN` for regular polling to avoid exhausting
the anonymous API budget.

```ini
BOT_REPO=llvm/llvm-project
BOT_ALLOW_ID=12345
```

```sh
mkdir -p ~/.config/systemd/user
cp bot/lean-gmir-bot.{service,timer} ~/.config/systemd/user/
systemctl --user daemon-reload
systemctl --user enable --now lean-gmir-bot.timer
journalctl --user -u lean-gmir-bot.service
```

The timer waits about a minute after each run. It needs a running user manager.
Stop polling with `systemctl --user disable --now lean-gmir-bot.timer`.

## Test fork

Use a separate database per repository, account and mode. For an authorized
test fork, set `BOT_GITHUB_TOKEN` to a dedicated bot user's token scoped to
the fork with PR read access and permission to comment and react. The requester
must be a different account. The command below **enables real writes** on the
specified fork. Run it once to initialize, post a command on a test PR, then
run it again. Publishing to `llvm/llvm-project` is disabled.

```sh
python3 -E -S -m bot.service --repo OWNER/llvm-project --allow 12345 \
  --db "$HOME/.local/state/lean-gmir-bot/fork.sqlite" --publish
```

Each accepted comment gets a best-effort thumbs-up. A job is keyed by repository,
PR, base SHA, head SHA and selector as observed on intake. Repeated commands
share one report. When the PR closes or either SHA changes before the final
check, the job becomes stale. Send a new command for the new revision.

A failed publish leaves the report queued. The next poll searches for the bot's
own hidden job marker before retrying. This reduces duplicates after a lost
response. GitHub reads and writes are separate operations, so these checks
cannot make publishing atomic. Use one local database and one service instance.
The database retains job history. Do not reuse placeholder jobs for a future
verifier deployment.

## Worker boundary

`worker.py` receives one JSON object on stdin with `repo`, `pr`, `base`, `head`
and nullable `rule`. It emits `{"status":"UNSUPPORTED"}`. The service treats
other output, process failures and the 30-second timeout as `ERROR`. It
renders both messages locally and accepts no proof verdicts or free-form
Markdown from the worker.

The subprocess has an empty environment and runs under the same operating
system account. This is not a sandbox. Before connecting a verifier, isolate
untrusted inputs, set resource limits and a realistic timeout, version the job
key, and require independent replay before reporting a decisive result.

Run the offline suite from the checkout root.

```sh
python3 -S -m unittest tests.test_pr_service
```

## Capacity planning

Start preview on a small Linux VM with 1 vCPU and 1 GiB of RAM. A read-only
poll of llvm/llvm-project used about 22 MiB peak RSS in a local sample.

Budget separately for verification. On a 32-vCPU host, two batches of
four concurrent `verify_mir` calls at lean-gmir `2aaa7b5` took 95 and 99 seconds.
Peak memory across the process tree was 89–91 GiB summed RSS and 88–89 GiB
PSS. Each call proved and replayed one direction of a scalar i1 comparison
from LLVM `a865d225344b`. The batches covered (eq, ne, sgt, ult) and
(sge, slt, ugt, ule). Build and extraction time were excluded.

Allow roughly 32 GiB per active rule as a starting estimate and measure again
for the intended workload. The existing `check_tablegen` can run four rules
inside one PR job. Limit inner concurrency on smaller hosts. Use an immutable
verifier build through proof and replay because dependency hashes bind the
certificate to the verifier sources.
