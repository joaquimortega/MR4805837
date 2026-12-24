#!/usr/bin/env python3
"""Write the imports of the root file of a library: all the modules of its folder, sorted. The rest of the file
(licence, docstring) stays.   gen_root.py [LIB]   (default: the main library of the paper)"""
import pathlib, re, sys

import project

lib = sys.argv[1] if len(sys.argv) > 1 else project.root()
root = pathlib.Path(lib + ".lean")
mods = sorted(".".join(p.with_suffix("").parts) for p in pathlib.Path(lib).rglob("*.lean"))
if not mods:
    sys.exit(f"no Lean files in {lib}/")
text = root.read_text(encoding="utf-8") if root.exists() else "module\n"
is_module = bool(re.search(r"^module\s*$", text, re.M))
line = re.compile(r"^(?:public )?import [^\n]*\n?", re.M)
imports = "".join(f"{'public ' if is_module else ''}import {m}\n" for m in mods)
# Imports of other libraries stay.
others = "".join(m[0].rstrip("\n") + "\n" for m in line.finditer(text) if not re.search(rf"import {re.escape(lib)}\.", m[0]))
first = line.search(text)
if first:
    head, tail = text[:first.start()], line.sub("", text[first.start():])
elif m := re.search(r"^module\s*$\n?", text, re.M):
    head, tail = text[:m.end()].rstrip("\n") + "\n\n", text[m.end():]
else:
    head, tail = "", text
tail = tail.strip("\n")
root.write_text(head + others + imports + (f"\n{tail}\n" if tail else ""), encoding="utf-8")
