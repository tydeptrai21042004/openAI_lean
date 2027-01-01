#!/usr/bin/env python3
# Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
# Author: Đặng Bá Ty
"""Static checks which need no Lean installation.

* every imported project module exists, and the import graph has no cycle;
* every module of the library is imported by `TrilinearHilbert.lean`;
* no Lean file of the library lies outside `TrilinearHilbert/` (a wrong upload makes such copies);
* every module has the author line and a header comment;
* no `sorry`, `admit`, `axiom` or `native_decide` outside comments.

These checks do not replace a build.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\n|[^\n]', re.S)


def strip_comments(text):
    """The text without comments and strings; line numbers are kept."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
            continue
        if depth:
            if two == "-/":
                depth, i = depth - 1, i + 2
            else:
                out.append("\n" if text[i] == "\n" else "")
                i += 1
            continue
        m = TOKEN.match(text, i)
        s = m.group(0)
        if s.startswith("--"):
            pass
        elif len(s) > 1 and s[0] == '"':
            out.append('""' + "\n" * s.count("\n"))
        else:
            out.append(s)
        i = m.end()
    return "".join(out)


def modules():
    files = [p for p in (ROOT / "TrilinearHilbert").rglob("*.lean")]
    for p in files + [ROOT / "TrilinearHilbert.lean", ROOT / "Audit.lean"]:
        yield p, ".".join(p.relative_to(ROOT).with_suffix("").parts)


def cycles(graph):
    state = {}
    for start in graph:
        if start in state:
            continue
        state[start] = 1
        stack = [(start, iter(graph[start]))]
        while stack:
            node, deps = stack[-1]
            for b in deps:
                if state.get(b) == 1:
                    yield f"import cycle through {node} and {b}"
                elif b in graph and b not in state:
                    state[b] = 1
                    stack.append((b, iter(graph[b])))
                    break
            else:
                state[node] = 2
                stack.pop()


def main():
    graph, errors = {}, []
    for path, name in modules():
        text = path.read_text(encoding="utf-8")
        if "Authors:" not in text or "/-!" not in text:
            errors.append(f"{path.relative_to(ROOT)}: no header")
        code = strip_comments(text)
        graph[name] = re.findall(r"^import\s+(\S+)", code, re.M)
        if name.startswith("TrilinearHilbert"):
            errors += [f"{path.relative_to(ROOT)}:{n}: {line.strip()}" for n, line in enumerate(code.split("\n"), 1) if BAD.search(line)]
    for a, deps in graph.items():
        for b in deps:
            if b.startswith("TrilinearHilbert") and b not in graph:
                errors.append(f"{a}: missing module {b}")
    root = set(graph["TrilinearHilbert"])
    errors += [f"not imported by TrilinearHilbert.lean: {a}" for a in graph if a.startswith("TrilinearHilbert.") and a not in root]
    errors += cycles(graph)
    allowed = {"TrilinearHilbert.lean", "Audit.lean"}
    for p in sorted(ROOT.rglob("*.lean")):
        q = p.relative_to(ROOT)
        if q.parts[0] not in {"TrilinearHilbert", ".lake"} and str(q) not in allowed:
            errors.append(f"{q}: outside TrilinearHilbert/, a duplicate? Delete it")
    for e in errors:
        print("ERROR", e)
    library = sum(a.startswith("TrilinearHilbert.") for a in graph)
    print(f"{library} library modules, {len(errors)} errors")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
