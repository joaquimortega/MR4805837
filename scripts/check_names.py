#!/usr/bin/env python3
"""List the names in backticks in documents and docstrings that are not declarations (for instance old
names after a renaming).

  check_names.py [FILE…]      (default: README.md, NOTEBOOK.md, blueprint/*.md and the Lean files)

A name counts if it has an underscore or a dot. It is looked for in all the libraries of the lakefile, in every
subfolder, and then in AnalysisToolkit, Tau Ceti and Mathlib, by its last component. The exit code is 1 if
a name is not found.
"""
import pathlib, re, subprocess, sys

import project
from leansrc import declarations

libs = [l["name"] for l in project.lakefile().get("lean_lib", [])]
lean = [p for lib in libs for p in [pathlib.Path(lib + ".lean"), *sorted(pathlib.Path(lib).rglob("*.lean"))] if p.exists()]
text = {p: p.read_text(encoding="utf-8") for p in lean}
known = set()
for p, t in text.items():
    for d in declarations(t):
        parts = d["name"].split(".")
        known |= {".".join(parts[i:]) for i in range(len(parts))}
        if d["kind"] in ("structure", "class", "inductive"):   # fields and constructors
            known |= {f"{'.'.join(parts[i:])}.{f}" for i in range(len(parts))
                      for f in re.findall(r"(\w[\w']*)(?: \w[\w']*)* :", d["statement"]) + re.findall(r"\| (\w[\w']*)", d["statement"])}
    known.add(".".join(p.with_suffix("").parts))   # the modules
files = [pathlib.Path(f) for f in sys.argv[1:]] or \
    [p for p in [pathlib.Path("README.md"), pathlib.Path("NOTEBOOK.md"), *sorted(pathlib.Path("blueprint").glob("*.md"))] if p.exists()] + \
    [p for p in lean if not p.stem.endswith(("Challenge", "Solution"))]
packages = [str(p) for p in (pathlib.Path(".lake/packages") / x for x in ("AnalysisToolkit/AnalysisToolkit", "TauCeti/TauCeti", "mathlib/Mathlib"))
            if p.exists()]


def package_names():
    """The last components of the names declared in the packages, with the fields of the structures."""
    r = subprocess.run(["grep", "-rhoE", "--include=*.lean",
                        r"\b(theorem|lemma|def|abbrev|instance|structure|class|inductive|alias) +[^ :({\[]+|^ +[^ :({\[]+( [^ :]+)* :|to_additive +[^ \]]+|^ *\| +[^ :]+",
                        *packages], capture_output=True, text=True)
    return {w.rstrip(",]").split(".")[-1] for l in r.stdout.splitlines() for w in l.replace("|", " ").split()}


names_there, bad = None, 0
for f in files:
    t = text.get(f) or f.read_text(encoding="utf-8")
    if f.suffix == ".lean":
        t = "\n".join(re.findall(r"/-[-!].*?-/", t, re.S))
    names = {n for n in re.findall(r"`([^\W\d][\w.']*)`", t) if ("_" in n.strip("_") or "." in n) and not n.endswith((".lean", ".md", ".sh", ".py", ".json", ".yaml", ".toml"))}
    lost = []
    for n in sorted(names - known):
        module = any(pathlib.Path(".lake/packages", p, *n.split(".")).with_suffix(".lean").exists() for p in ("mathlib", "TauCeti", "AnalysisToolkit"))
        if names_there is None and not module:
            names_there = package_names()
        if not module and n.split(".")[-1] not in names_there:
            lost.append(n)
    if lost:
        bad += len(lost)
        print(f"{f}: {', '.join(lost)}")
print("OK: all the names exist" if not bad else f"{bad} name(s) not found")
sys.exit(1 if bad else 0)
