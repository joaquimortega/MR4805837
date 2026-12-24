# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/Mxx_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change). You may add helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Search Mathlib and `.lake/packages/TauCeti` first; finished sibling projects (`../MR*`; Apache-2.0) may be read and copied with a provenance line.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics: work only in your own worktree and branch; build single modules with `scripts/lbuild LinearStatistics.Dir.Name` (memory-capped,
waits for a free slot; never plain `lake`, never `lake update/clean/cache`); never modify `.lake/packages`, the shared store, `Defs.lean` or sibling
projects. If a Tau Ceti module is not compiled ("read-only file system" error), do not try to build it: report its name.
Scratch files in `scratch/` (gitignored). Stage files by name, commit often (a usage limit may interrupt you), do not push. Commit messages end with
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.

* The build lock is shared by all agents: work on scratch files that import only the module you need (`scripts/lbuild --file scratch/x.lean`), several lemmas per round,
  `sorry` for the parts not yet done. No tight polling loops.
* Results of other modules (still `sorry` there) may be used as black boxes. Do not edit files of other modules; prove what else you need as a private helper, or report it.
* Files use the module system (`module`, `public import`, `@[expose] public section`). An unknown identifier is often a missing `public import` of the Tau Ceti file.
* The linters must be silent in your files (unused variables, `simp` warnings, lines ≤ 100).
* If you cannot finish something, say exactly which declarations still contain `sorry`. A hidden gap is not acceptable.
* Follow the written proof; if you find a much shorter one, or the written one is wrong, say so in "Implementation notes" (tag SIMPLIFICATION or CORRECTION).
* `blueprint/README.md` has the notation that every module uses.
* Keep each build short: work with `scripts/lbuild --file scratch/x.lean` on a scratch file that imports only what you need, or build one module, never the whole library.
* Commands should finish soon: build one module or one scratch file at a time, split a long proof into lemmas that you check separately, and set a timeout. All the same, build your whole module at the end and run `check_statements.py`: these checks are never skipped.
* All the Tau Ceti modules that the blueprint names are compiled, except where a build says otherwise. `Defs.lean` and the statement files import `Mathlib` first; keep it so (the comparator needs the same instances).
* The vendored folders `HarmonicEnsemble/` and `BeurlingLandau/` are never edited. They are compiled.
* Keep files under 1000 lines: split a long module into `LinearStatistics/<Module>/<Part>.lean` and keep the frozen statements in `LinearStatistics/<Module>.lean`.
* Numerals in statements: every binder over `ℕ` that is cast must have its type written.
* `HarmonicEnsemble` and `AnalysisToolkit` both define `geoDist`, `Sph`: open only `AnalysisToolkit`.
