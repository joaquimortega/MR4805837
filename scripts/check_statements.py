#!/usr/bin/env python3
"""Compare the statements of the library of the paper with those of a reference commit.

  check_statements.py [REF] [DIR] [--lib NAME]…     (REF: default scaffold-reviewed; DIR: default the present folder)

For a theorem the statement is compared; for a definition also its value (unless it was `sorry`), and for a
structure its fields. A declaration that moved to another file, unchanged, counts as unchanged. New
declarations are allowed. The exit code is 1 if a public declaration changed or is missing. Private
helpers that changed, were renamed or are missing are listed apart, and do not count: read the list.
Only the text is compared: a `variable`, `include` or `omit` can change the type of a theorem without a change in
its text. The binders and the commands of this kind that changed are listed as well, and the challenge file has
to be generated again after the last merge.
"""
import pathlib, re, subprocess, sys

import project
from leansrc import blank, declarations

args = sys.argv[1:]
libs = []
while "--lib" in args:
    i = args.index("--lib")
    libs.append(args[i + 1]); del args[i:i + 2]
if any(a.startswith("-") for a in args) or len(args) > 2:
    sys.exit(__doc__)
ref = args[0] if args else "scaffold-reviewed"
target = pathlib.Path(args[1] if len(args) > 1 else ".")
libs = libs or [project.root()]
CONTEXT = re.compile(r"^(?:variable|include|omit)\b[^\n]*(?:\n[ \t]+[^\n]*)*", re.M)


def git(*a):
    r = subprocess.run(["git", *a], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else sys.exit(r.stderr)


def context(text):
    return [" ".join(c.split()) for c in CONTEXT.findall(blank(text))]


old = {p: git("show", f"{ref}:{p}") for lib in libs for p in git("ls-tree", "-r", "--name-only", ref, "--", lib, f"{lib}.lean").split("\n")
       if p.endswith(".lean")}
if not old:
    sys.exit(f"no Lean files of {libs} at {ref}")
new = {str(p.relative_to(target)): p.read_text(encoding="utf-8") for lib in libs for p in sorted((target / lib).rglob("*.lean"))}
tree = {}
for path, text in new.items():
    for d in declarations(text):
        tree.setdefault(d["name"], []).append((path, d))


def same(a, b):
    if a["statement"].replace("private ", "") != b["statement"].replace("private ", ""):
        return "statement"
    # The value of a definition is part of what it says; the proof of a theorem is not.
    if a["kind"] in ("def", "abbrev") and "sorry" not in a["body"] and a["body"] != b["body"]:
        return "value"
    return None


public, private = [], []
for path, text in old.items():
    for d in declarations(text):
        found = tree.get(d["name"], [])
        if any(same(d, e) is None for _, e in found):
            continue
        # Several declarations can have the same name (private ones, in different files): the one of the same file first.
        near = sorted(found, key=lambda x: x[0] != path)
        if not near:
            what = f"MISSING {path}: {d['kind']} {d['name']}"
        else:
            e = near[0][1]
            key = "body" if same(d, e) == "value" else "statement"
            what = f"CHANGED ({same(d, e)}) {near[0][0]}: {d['name']}\n  old: {d[key]}\n  new: {e[key]}"
        (private if d["private"] else public).append(what)
    if path in new and context(text) != context(new[path]):
        a, b = context(text), context(new[path])
        diff = [f"  - {c}" for c in a if c not in b] + [f"  + {c}" for c in b if c not in a]
        if diff:
            print(f"variables of {path} (look at the types of its theorems):", *diff, sep="\n")
if private:
    print(f"private helpers, not counted ({len(private)}):", *("  " + p.replace("\n", "\n  ") for p in private), sep="\n")
print(*public, sep="\n" if public else "")
print("OK: no public statement changed" if not public else f"{len(public)} problem(s)")
sys.exit(1 if public else 0)
