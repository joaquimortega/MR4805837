#!/usr/bin/env python3
"""List the declarations with more than N lines and the files with more than 1500.   long_proofs.py [N] [LIB]
(default: 100, and the main library of the paper)"""
import glob, re, sys

import project

limit = int(sys.argv[1]) if len(sys.argv) > 1 else 100
lib = sys.argv[2] if len(sys.argv) > 2 else project.root()
PAT = re.compile(r"^(?:@\[[^\]]*\] *)?(?:private |noncomputable |public |protected )*"
                 r"(theorem|lemma|def|structure|end|namespace|section|variable|open|/--|/-!)(?: |$)(\S*)")
for f in sorted(glob.glob(f"{lib}/**/*.lean", recursive=True)):
    lines = open(f, encoding="utf-8").read().split("\n")
    if len(lines) > 1500:
        print(f"{f}: {len(lines)} lines")
    start = name = None
    for i, line in enumerate(lines + ["end"]):
        if m := PAT.match(line):
            last = i
            while last and not lines[last - 1].strip():
                last -= 1
            if name and last - start > limit:
                print(f"{f}:{start + 1}: {name}: {last - start} lines")
            start, name = i, m[2] if m[1] in ("theorem", "lemma", "def") else None
