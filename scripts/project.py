#!/usr/bin/env python3
"""What the scripts need to know about the paper, read from its files: nothing has to be edited in the
copies of the scripts. Run it, like all of them, from the root of the paper or of one of its worktrees.

  project.py root             the main library (`root` of comparator/challenge.json, or the first default
                              target of the lakefile)
  project.py tag              the tag of AnalysisToolkit in the lakefile
  project.py options FILE     the options of the lakefile for a file, as arguments `-D…` of `lean`
"""
import json, pathlib, sys, tomllib


def lakefile():
    path = pathlib.Path("lakefile.toml")
    if not path.exists():
        sys.exit("no lakefile.toml here: run the script from the root of the paper")
    return tomllib.loads(path.read_text(encoding="utf-8"))


def root():
    cfg = pathlib.Path("comparator/challenge.json")
    if cfg.exists() and (name := json.loads(cfg.read_text(encoding="utf-8")).get("root")):
        return name
    lake = lakefile()
    return (lake.get("defaultTargets") or [lake["lean_lib"][0]["name"]])[0]


def tag():
    for r in lakefile().get("require", []):
        if r["name"] == "AnalysisToolkit":
            return r["rev"]
    sys.exit("the lakefile does not require AnalysisToolkit")


def flat(options, prefix=""):
    for key, value in options.items():
        if isinstance(value, dict):
            yield from flat(value, f"{prefix}{key}.")
        else:
            yield prefix + key, str(value).lower() if isinstance(value, bool) else str(value)


def options(file):
    """Those of the package and of the library of the file; for a file of no library (scratch work),
    those of the main library."""
    lake = lakefile()
    path = pathlib.Path(file).resolve()
    here = pathlib.Path.cwd().resolve()
    first = path.relative_to(here).parts[0].removesuffix(".lean") if path.is_relative_to(here) else ""
    libs = {l["name"]: l for l in lake.get("lean_lib", [])}
    lib = libs.get(first) or libs.get(root(), {})
    return [f"-D{k}={v}" for k, v in {**dict(flat(lake.get("leanOptions", {}))), **dict(flat(lib.get("leanOptions", {})))}.items()]


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["root"]: print(root())
        case ["tag"]: print(tag())
        case ["options", file]: print(*options(file), sep="\n")
        case _: sys.exit(__doc__)
