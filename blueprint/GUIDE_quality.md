# Guide for the quality pass
The proofs are complete (tag `quality-base`). The quality pass improves the code without changing what is proved. Work only in your worktree and only in the files given to you.
The build rules of `GUIDE_impl.md` stay in force: `scripts/lbuild` (one build at a time, memory cap), never `lake update`/`clean`/`cache`, no `leanchecker`, no push, no change in `.lake/packages`.

**Fixed.** `LinearStatistics/Defs.lean`, `Kernels.lean`, `ManifoldDefs.lean`; the names, statements and docstrings of the theorems in `comparator/challenge.json`; the names and statements of public declarations that files outside
your list use. If one of them should change, write it in the report. Do not add `set_option`, `nolint`, `maxHeartbeats`, `native_decide`, axioms or `sorry`.

- **Q1, library duplicates.** For each general-purpose lemma (about `ℝ`, `ℝ≥0∞`, measures, polynomials, inner product spaces, …), private or not: search Mathlib, Tau Ceti and AnalysisToolkit
  (`grep` in `.lake/packages`, and `exact?` in a scratch file, one statement at a time) and use the library lemma if there is one. A timeout of `exact?` is not a proof of absence; say how many.
- **Q2, project duplicates.** The same argument twice in your files (or in another file of the project): one public lemma with docstring in the lowest module. If the other copy is in a file that is
  not yours, only report it.
- **Q3, hypotheses and imports.** Drop hypotheses that are not needed (private lemmas and helpers freely; public ones as above). Remove imports that are not used.
- **Q4, proofs.** Split proofs of more than about 80 lines into named private lemmas that state a mathematical step (use the steps of the blueprint document). Do not split at arbitrary places.
  Replace non-terminal `simp` by `simp only` or a `have`. Remove `classical` and `have`s that are not used.
- **Q5, names and docstrings.** Mathlib naming conventions; every public declaration has a docstring that states the result; the module docstring says what the file proves and how, with the reference
  to the paper. Lines of at most 100 characters. Comments of work in progress go away; the provenance lines of copied code ("copied from", "adapted from") stay.
- **Q6, blueprint.** At the end of `blueprint/Mxx_*.md` of your modules add a short section "Implementation notes": how the final proof differs from the document (only true differences), names that changed.

Commit after each file that builds. At the end: `scripts/lbuild LinearStatistics` without warnings; `python3 scripts/check_statements.py quality-base .` and list every difference that it prints;
`python3 scripts/check_binders.py LinearStatistics`. Report, for each of Q1–Q6: what changed, what was checked and kept, with file and name; problems in files that are not yours; general lemmas that
other papers could reuse. Commit messages end with `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.

Also: the remarks tagged `NOTEBOOK`, `SIMPLIFICATION` or `CORRECTION` in the module docstrings were messages to the coordinator, and they are already in `NOTEBOOK.md`. Rewrite them for a reader: one sentence with the number of the item ("see item 1.6 of `NOTEBOOK.md`"), or delete them. The phrases "frozen statement", "black box", "blueprint step" go away too.
Do not edit `HarmonicEnsemble/` and `BeurlingLandau/` (copies without changes), `NOTEBOOK.md` and `README.md`. Give helper lemmas specific names, `private` where possible: all the modules share one namespace.
Commands should finish soon: build single modules or scratch files, one at a time, with a timeout; the complete build and the checks at the end are not skipped.
