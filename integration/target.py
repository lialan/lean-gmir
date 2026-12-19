"""Read target facts from the LLVM IR that a YAML MIR file embeds."""
import re


def subtargets(text):
    """Read per-function CPU and feature attributes from the embedded IR."""
    groups = dict(re.findall(r"^ +attributes #(\d+) = \{ (.*) \}$", text, re.M))
    result = {}
    for name, group in re.findall(r"^ +define [^@\n]+@([\w.]+)\([^\n]*\)(?: #(\d+))? \{$", text, re.M):
        if group and group not in groups:
            continue
        attrs = groups.get(group, "")
        result[name] = dict(re.findall(r'"(target-cpu|target-features)"="([^"]*)"', attrs))
    return result


def byte_order(layout):
    return {"e": True, "E": False}.get(layout.partition("-")[0])


def target_fields(text):
    def field(name):
        match = re.search(r'^ *target ' + name + r' = "([^"]+)"', text, re.M)
        return match[1] if match else ""
    return dict(triple=field("triple"), layout=field("datalayout"))
