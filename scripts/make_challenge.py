#!/usr/bin/env python3
"""Generate the self-contained challenge file of a paper that depends on AnalysisToolkit.

  make_challenge.py CONFIG.json

CONFIG.json: {"root": "MyPaper", "challenge": "MyPaperChallenge", "solution": "MyPaperSolution",
              "theorems": ["MyPaper.main_theorem", …]}
Optional: "prefixes" (module prefixes whose definitions are copied; default: the libraries of the
lakefile, AnalysisToolkit and TauCeti), "also" (declarations to copy although no constant mentions
them: coercions, which Lean unfolds), "config" (default comparator/config.json), "hidden" (definitions
whose body is not exposed and that make the heights of others different: `check_constants.sh` shows
`kind or height`; for the Hardy spaces of Tau Ceti, `["TauCeti.hardySubmodule"]`), "without" (`{module: [instances]}`: instances of
Mathlib that the module does not import, or that are declared after it, and that Lean would find in the
challenge file: they are switched off in the part of that module, so that its terms are the ones of the source).

Run from the root of the paper, after building it (packages may be read-only).  The challenge file
imports only Mathlib; it contains, in the order of the imports, the definitions of the paper, of
AnalysisToolkit and of Tau Ceti that the statements need (and the lemmas used by the proofs inside these
definitions), with the `namespace`, `section`, `open` and
`variable` commands of their files, and the statements with `sorry`.  Everything is copied from the
sources by position, nothing by hand; `lake comparator` then compares the elaborated constants.
The comparison is exact, down to the instances and to the height of each definition. Hence the
challenge is a `module` like the sources, and the library imports the whole of Mathlib.
"""
import json, pathlib, re, subprocess, sys

import project
from leansrc import blank, statement_end

HERE = pathlib.Path(__file__).resolve().parent
if len(sys.argv) != 2:
    sys.exit(__doc__)
cfg = json.load(open(sys.argv[1]))
root = cfg["root"]
if root in (cfg["challenge"], cfg["solution"]) or cfg["challenge"] == cfg["solution"]:
    # The files `challenge`.lean and `solution`.lean are written here: they would replace the one of the root.
    sys.exit('"root", "challenge" and "solution" must be three different modules')
own = [l["name"] for l in project.lakefile().get("lean_lib", []) if l["name"] not in (cfg["challenge"], cfg["solution"])]
prefixes = cfg.get("prefixes", list(dict.fromkeys([root, *own, "AnalysisToolkit", "TauCeti"])))


def deps(mod, prefs, thms):
    r = subprocess.run(["lake", "env", "lean", "--run", str(HERE / "ChallengeDeps.lean"), mod, ",".join(prefs), *thms],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stderr + r.stdout)
    sys.stderr.write(r.stderr)
    return [l.split("\t") for l in r.stdout.splitlines()]


def source(mod):
    rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
    for base in [pathlib.Path("."), pathlib.Path(".lake/packages") / mod.split(".")[0]]:
        if (base / rel).exists():
            return (base / rel).read_text(encoding="utf-8")
    sys.exit(f"no source for {mod}")


# Lean gives a name to the small proofs inside a definition (`foo._proof_1`) and uses it again for the
# same proof later in the same file; if the body of `foo` is not exposed, the name is private and
# contains the module (`_private.My.Module.0.foo._proof_1`). The definitions come from several files,
# so where a new file starts the cache of these names is emptied and the name of the module is the one of
# the source: otherwise the constants would not match. Nothing else changes.
RESET = """run_cmd do
  let source := `%s
  Lean.modifyEnv fun env ↦ (Lean.Meta.auxLemmasExt.setState env {}).setMainModule source
  modify fun s ↦ { s with auxDeclNGen := .ofPrefix (Lean.mkPrivateName s.env .anonymous) }"""

MODS = r"(?:public |noncomputable |@\[expose\] )*"
LOCAL = r"local (?:notation3?|infix[lr]?|prefix|postfix)\b"
KEEP = re.compile(rf"^(?:{MODS}section|namespace|end|open|variable|universe|include|omit|set_option|{LOCAL[:-2]}|"
                  r"attribute(?= ?\[local instance))\b")

# Commands that are not copied and could matter: they are listed at the end.
DROP = re.compile(r"^(@\[[^\]]*\]\s*)?(noncomputable )?(attribute \[|local |scoped|notation|infix|prefix|postfix|macro|syntax)")
dropped = []

# `variable … in`, `omit … in`: part of the declaration that follows.
SCOPED = re.compile(r"^(variable|omit|include|open|universe|set_option|attribute)\b")


def scoped_end(lines, n):
    """The last line of the command `… in` that starts at the line `n`, or `None` if it is not one."""
    k = n
    while k < len(lines) and not lines[k - 1].endswith(" in") and lines[k].startswith("  "):
        k += 1
    return k if lines[k - 1].endswith(" in") else None


def sections(text):
    """The names of the sections and namespaces that `text` leaves open."""
    opened = []
    for l in blank(text).split("\n"):
        if m := re.match(rf"^(?:{MODS}section|namespace)\b[ ]*(\S*)", l):
            opened.append(m[1])
        elif re.match(r"^end\b", l):
            opened.pop()
    return opened


def skeleton(mod, keep, decls, sorry=()):
    """The file `mod` with only the declarations at the line ranges `keep`, and `sorry` as proofs."""
    lines = source(mod).split("\n")
    code = blank("\n".join(lines)).split("\n")
    spans = {}
    for a, b in decls:
        spans[a] = max(b, spans.get(a, 0))
    out, n, prefix = [], 1, []
    while n <= len(lines):
        line = code[n - 1].rstrip()
        if n in spans:
            block = lines[n - 1:spans[n]]
            body = "\n".join(code[n - 1:spans[n]]).strip()
            if n in sorry:
                out += prefix + statement(block) + [""]
            elif n in keep or re.match(LOCAL, body):  # a local notation is a declaration for Lean
                out += prefix + block + [""]
            elif DROP.match(body):
                dropped.append(f"{mod}:{n}: {body.splitlines()[0]}")
            prefix, n = [], spans[n]
        elif SCOPED.match(line) and (k := scoped_end([l.rstrip() for l in code], n)):
            prefix += lines[n - 1:k]
            n = k
        elif KEEP.match(line):
            cmd = [lines[n - 1]]
            while n < len(lines) and code[n].startswith("  ") and code[n].strip() and n + 1 not in spans:
                cmd.append(lines[n]); n += 1
            out += ["\n".join(cmd), ""]
        elif DROP.match(line):
            dropped.append(f"{mod}:{n}: {line}")
        n += 1
    text = "\n".join(out) + "\n"
    # The end of the sections that the file leaves open.
    text += "".join(f"\nend {x}".rstrip() + "\n" for x in reversed(sections(text)))
    return f"{RESET % mod}\n\nsection\n\n{text}\nend\n"


COMMAND = r"(?:open|variable|universe|include|omit|set_option|attribute)\b[^\n]*\n(?:  [^\n]*\n)*"


def tidy(text):
    """Drop the sections in which no declaration is left, and the commands after the last declaration:
    nothing uses them, and they can mention names that are not copied."""
    empty = re.compile(rf"^(?:{MODS}section|namespace)\b( \S+)?\n(?:\n|{COMMAND})*end\1\n", re.M)
    last = re.compile(rf"^{COMMAND}(?=\n*(?:end\b[^\n]*\n*)*\Z)", re.M)
    while (m := empty.search(text) or last.search(text)):
        text = text[:m.start()] + text[m.end():]
    return text


def statement(block):
    """Replace the proof by `sorry`."""
    text = "\n".join(block)
    code = blank(text)
    start = re.search(r"\b(theorem|lemma)\b", code).end()
    end = statement_end(code, start)
    if end is None:
        sys.exit("no proof found in:\n" + text)
    return (text[:end].rstrip() + " := by\n  sorry").split("\n")


def only_copied(part, copied, lib):
    """In `open N (a b)`, `open N hiding a` and `attribute [local instance] a`, drop the names of the project or
    of its libraries that are not copied (the sources use them in proofs); drop the command if none is left."""
    def lost(name, space=""):
        full = {f"{space}.{name}".lstrip("."), name}
        found = {x for x in lib for y in full if x == y or x.endswith("." + y)}
        return bool(found) and not found & copied

    def names(m):
        space = m["space"] or ""
        left = [n for n in m["names"].split() if not lost(n, space)]
        return "" if not left else m["before"] + " ".join(left) + m["after"]
    part = re.sub(r"^(?P<before>open (?P<space>[\w.]+) (?:\(|hiding ))(?P<names>[^)\n]*)(?P<after>\)?(?: in)?\n)", names, part, flags=re.M)
    # A local notation for something that is not copied: nothing uses it.
    part = re.sub(rf"^(?:/--(?:(?!-/)[\s\S])*-/\n)?{LOCAL}[^\n]*=>(?P<rhs>[^\n]*(?:\n  [^\n]*)*)\n",
                  lambda m: "" if any(lost(n) for n in re.findall(r"[^\W\d][\w.']*", m["rhs"])) else m[0], part, flags=re.M)
    return re.sub(r"^(?P<before>attribute \[local instance[^\]]*\]\s+)(?P<space>)(?P<names>[^\n]*(?:\n  [^\n]*)*?)(?P<after>(?: in)?\n)",
                  names, part, flags=re.M)


def distinct_notations(text):
    """Two files can have the same local notation, and Lean refuses the second one in a single file: it gets
    a name of its own, which only the parser uses (`check_constants.sh` knows these names)."""
    seen = {}

    def name(m):
        seen[m[3]] = seen.get(m[3], 0) + 1
        return m[0] if seen[m[3]] == 1 or "(name" in m[0] else f"{m[1]}{m[2] or ''} (name := toolkitNotation{sum(seen.values())}) {m[3]}"
    return re.sub(rf"^({LOCAL})(:\S+)? +([^\n]*?)(?= =>)", name, text, flags=re.M)


# Everything is copied by position: the compiled files must be those of the present sources.
if subprocess.run(["lake", "build", "--no-build", root], capture_output=True).returncode:
    sys.exit(f"{root} is not built, or not up to date: build it first")
out = deps(root, prefixes, [*cfg["theorems"], *("+" + n for n in cfg.get("also", []))])
user = lambda name: re.sub(r"^_private\..*?\.0\.", "", name)
need, lemmas = {}, []
for r in out:
    if r[0] == "need":
        _, kind, name, mod, a, b = r
        if kind == "axiom":
            sys.exit(f"the definitions need the axiom {name} ({mod})")
        if kind == "theorem":
            lemmas.append(user(name))
        need.setdefault(mod, set()).add(int(a))
order = [r[1] for r in out if r[0] == "order"]
decls, where = {}, {}
for r in out:
    if r[0] == "decl":
        decls.setdefault(r[2], []).append((int(r[3]), int(r[4])))
    elif r[0] == "where":
        where.setdefault(r[2], set()).add(int(r[3]))
# One part for each module, with its definitions and its main theorems, as in the source.
parts = [skeleton(m, need.get(m, set()), decls[m], where.get(m, set())) for m in order]
for m, insts in cfg.get("without", {}).items():
    if m not in order:
        print(f'"without": nothing is copied from {m}')
        continue
    i = order.index(m)
    parts[i] = parts[i].replace("\nsection\n", "\nsection\n\nattribute [-instance] " + " ".join(insts) + "\n", 1)
copied = {user(r[2]) for r in out if r[0] == "need"} | set(cfg["theorems"])
lib = {r[1] for r in out if r[0] == "lib"}
parts = [tidy(only_copied(p, copied, lib)) for p in parts]
# A definition whose body is not exposed counts as height 0 for the definitions of the other files, because
# they do not see its body. In one file they would see it, and get another height. The names of these
# definitions are given in `"hidden"`; the height is the only thing that changes.
module_of = {user(r[2]): r[3] for r in out if r[0] == "need"}
for n in cfg.get("hidden", []):
    if n not in module_of:
        print(f'"hidden": {n} is not among the copied definitions')
        continue
    parts[order.index(module_of[n])] += f"\nrun_cmd Lean.modifyEnv (Lean.setDefHeightOverride · ``{n} 0)\n"
# An `open` that is kept can name a namespace of the project or of its libraries that has no declaration in the
# file: declare them, empty. The name can be relative (`open Sub` inside `namespace MyPaper`).
opened_ns = {n for l in re.findall(r"^open (?:scoped )?([^\n]*(?:\n  [^\n]*)*)", blank("\n".join(parts)), re.M)
             for n in re.sub(r"\(.*?\)|\b(hiding|renaming)\b.*|\bin\s*$", "", l, flags=re.S).split()
             if re.fullmatch(r"[^\W\d][\w.']*", n)}
spaces = "".join(f".{x}.\n" for x in {x.rpartition(".")[0] for x in lib} | {r[1] for r in out if r[0] == "ns"})
parts.insert(0, "".join(f"namespace {n} end {n}\n" for n in sorted(opened_ns) if f".{n}." in spaces))
text = (f"module\n\npublic import Mathlib\n\n/-!\n# Self-contained statements of the main theorems of `{root}`\n\n"
        "Generated by `make_challenge.py` of AnalysisToolkit: do not edit. The definitions are copied from the\n"
        "sources of the project and of its libraries. The lines `run_cmd` separate the parts that come from\n"
        "different files: they only set how Lean names the auxiliary proofs and computes the heights of the\n"
        "definitions (a hint for the unfolding, which is not part of their meaning), and add nothing.\n-/\n\n"
        + distinct_notations("\n".join(parts))
        + "\n" + RESET % cfg["challenge"] + "\n")
text = re.sub(r"\n{3,}", "\n\n", text)
pathlib.Path(cfg["challenge"] + ".lean").write_text(text, encoding="utf-8")
pathlib.Path(cfg["solution"] + ".lean").write_text(f"import {root}\n", encoding="utf-8")
c = pathlib.Path(cfg.get("config", "comparator/config.json"))
c.parent.mkdir(exist_ok=True)
c.write_text(json.dumps({"challenge_module": cfg["challenge"], "solution_module": cfg["solution"],
                         "theorem_names": cfg["theorems"],
                         "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}, indent=2) + "\n")
if lemmas:
    print("Lemmas copied with their proofs, because a definition contains a proof that uses them (if there are many, "
          "or the challenge file does not build, restate the definition):", *sorted(lemmas), sep="\n  ")
if dropped:
    print("Commands of the sources that are not in the challenge file (look at them if it does not build or a constant "
          "is different):", *sorted(set(dropped)), sep="\n  ")
print(f"{cfg['challenge']}.lean: {len(order)} modules, {len(cfg['theorems'])} theorems")
