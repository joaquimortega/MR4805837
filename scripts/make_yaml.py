#!/usr/bin/env python3
"""Write formalization.yaml from the header below and the list of theorems in comparator/config.json."""
import glob, json, re
T = json.load(open("comparator/config.json"))["theorem_names"]
files = sorted(glob.glob("LinearStatistics/**/*.lean", recursive=True))
src = {f: open(f, encoding="utf-8").read() for f in files}
lines = sum(s.count("\n") for s in src.values())


def where(t):
    n = re.escape(t.removeprefix("LinearStatistics."))
    r = [f for f, s in src.items() if re.search(rf"^theorem {n}(?![\w.'])", s, re.M)]
    r.sort(key=lambda f: f.count("/"))  # helpers with the same name are in subfolders
    assert r and (len(r) == 1 or r[0].count("/") < r[1].count("/")), (t, r)
    return r[0]


HEAD = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# formalization.yaml (v0.4): repo-root metadata for this formalization project. Written by scripts/make_yaml.py.

version: "v0.4"

project:
  name: "Linear statistics of determinantal point processes and norm representations (Levi–Marzo–Ortega-Cerdà 2024)"
  description: >-
    A Lean 4 / Mathlib formalization of M. Levi, J. Marzo, J. Ortega-Cerdà, "Linear statistics of determinantal
    point processes and norm representations", Int. Math. Res. Not. IMRN (2024) (MR4805837).

    Setting. Determinantal point processes given by projection kernels: the harmonic and the spherical ensembles
    on the sphere, the finite and infinite Ginibre ensembles, the Bessel process in ℝ^d, and the spectral
    ensembles of the Laplacian on a compact Riemannian manifold.

    Main results formalized: the asymptotics of the variance of linear statistics, smooth and rough, for all these
    ensembles (Theorems 2.2, 2.3, 2.5 to 2.8 and 2.10 to 2.13); the norm representations of
    Bourgain–Brezis–Mironescu type on the sphere (Theorem 2.4) and in ℝ^d with asymptotically radial mollifiers
    (Theorem 2.9); the almost sure decay of the discrepancy (Proposition 2.1).

    Techniques. The variance as a double integral against |K|², which behaves as a mollifier; Jensen, Fubini and
    polar coordinates for the upper bounds, Fatou for the lower bounds, regularization that does not increase the
    energies; invariance of the Haar measure of O(d+1) instead of Jacobians on the sphere; energy of the solutions
    of the differential equations of Jacobi and Bessel functions; the characteristic function of a linear
    statistic as a determinant, for the central limit theorem.

    The formalization was directed by an author of the paper (J. Ortega-Cerdà). NOTEBOOK.md records the
    errors and gaps, the misprints, and the simplifications; a corrected version of the paper is
    fixed/linear_statistics_fixed.pdf.
  authors:
    - "Claude Opus 5.6 and Claude Sonnet 5.6 (Anthropic), multi-agent run in Claude Code"
    - "Joaquim Ortega-Cerdà (direction)"
  responsible_maintainers:
    - "Joaquim Ortega-Cerdà"
  license: "Apache-2.0"

repository:
  role: "substantive-development"

sources:
  - title: "Linear statistics of determinantal point processes and norm representations"
    authors: ["Matteo Levi", "Jordi Marzo", "Joaquim Ortega-Cerdà"]
    id: "Int. Math. Res. Not. IMRN (2024); doi:10.1093/imrn/rnae182; MR4805837; arXiv:2311.03204"
    type: "article"
    location: "the whole paper"
    relationship: "formalizes"
    note: >-
      The gaps and errors found, and how they are repaired, are in NOTEBOOK.md. Three constants and two kernels
      are corrected.
    author_endorsement: "participated"

related_formalizations:
  - id: "https://github.com/joaquimortega/MR3550366"
    relationship: "builds-on"
    note: >-
      27 files copied without changes in HarmonicEnsemble/ (VENDORED.md): the kernel of the harmonic ensemble,
      zonal integrals and Jacobi polynomials.
  - id: "https://github.com/joaquimortega/MR2956935"
    relationship: "builds-on"
    note: >-
      15 files copied without changes in BeurlingLandau/ (VENDORED.md): eigenfunctions of the Laplacian on a
      compact Riemannian manifold and the local Weyl law.
  - id: "https://github.com/joaquimortega/AnalysisToolkit"
    relationship: "builds-on"
    note: "Dependency (v0.4.0): determinantal processes with n points; it fixes the versions of Mathlib and Tau Ceti."
  - id: "https://github.com/TauCetiProject/TauCeti"
    relationship: "builds-on"
    note: >-
      Dependency (commit b1f62893): functions of bounded variation and sets of finite perimeter, determinantal
      point processes, Riemannian volume and Laplace–Beltrami operator.

classification:
  arxiv: ["math.PR", "math.CA", "math.FA"]
  msc2020: ["60G55", "46E35", "60F05", "33C45"]

status:
  scope: >-
    {len(T)} theorems checked by comparator, without sorry and without hypotheses from the
    literature.
    {len(files)} files, {lines} lines.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: ["propext", "Classical.choice", "Quot.sound"]
  main_results:
'''
TAIL = '''
automation:
  methods:
    - method: "agent"
      models: ["claude-opus-5-6"]
      framework: "Claude Code"
      tool_setup: >-
        One coordinator session: definitions, statements, a proof document per module, merging, the
        corrected paper. Three independent referee agents reviewed the statements and the proof documents, and a fourth one the
        final statements, the notebook and the corrected paper.
        Each implementer worked in its own git worktree with a memory-capped build wrapper; a script listed
        at every merge the statements that had changed.
      cost:
        wall_time: "@WALL@"
        spend_usd: "subscription-based usage"
        hardware: "API-only; Lean builds on one Linux workstation"
      prompting_notes: >-
        Guides for implementers and reviewers (blueprint/GUIDE_*.md); statements frozen after review.
    - method: "agent"
      models: ["claude-sonnet-5-6"]
      framework: "Claude Code"
      tool_setup: "Implementers: proofs of the reviewed scaffold from the module documents, and the quality pass."
      cost:
        wall_time: "included above"
        spend_usd: "subscription-based usage"
        hardware: "API-only"
  spend_usd: "subscription-based usage"

fidelity:
  divergences: >-
    The limits are in [0,∞] and hold for every f in L², L^p or L¹, with ∫|∇f|^p = ∞ when f has no weak
    gradient. The kernel (6) has the phase that the paper omits, and the kernel (7) is normalized so that it is a
    projection; the constants of Theorems 2.3 and 2.13 and of Proposition 2.12 are corrected. The infinite
    processes are arbitrary point processes that are determinantal for the kernel (TauCeti.IsDeterminantal); their
    existence is not proved. For f in L² that is not integrable the statistic is centred, a limit in quadratic
    mean (IsCentredStat). The Riemannian volume and the Laplacian of the manifold statements are defined with
    Mathlib only (ManifoldDefs) and agree with the ones of Tau Ceti.

review:
  status: "agent-reviewed"
  reviewers:
    - "Independent referee agents (reviews/rv1 to rv4)"
  notes: >-
    Definitions, statements and proof documents were reviewed by agents. The few statements added or changed
    in answer to the reviews were not reviewed again. The main statements are checked by lake comparator
    against the self-contained LinearStatisticsChallenge.lean.

alignment:
  namespace: "LinearStatistics"
  note: "Definitions: LinearStatistics/Defs.lean, LinearStatistics/Kernels.lean and LinearStatistics/ManifoldDefs.lean. Correspondence with the paper: README.md."

acknowledgements: >-
  Mathlib; Tau Ceti (TauCetiProject); leanprover/comparator; the formalization.yaml schema of the
  mathlib-initiative.
'''
WALL = open("scripts/wall_time.txt").read().strip() if glob.glob("scripts/wall_time.txt") else "about 5 hours"
body = "".join(f'''    - declaration: "{t}"
      file: "{where(t)}"
      sorry_count: 0
      axioms: ["propext", "Classical.choice", "Quot.sound"]
      comparator_config: "comparator/config.json"
      literature_dependencies: []
''' for t in T)
open("formalization.yaml", "w", encoding="utf-8").write(HEAD + body + TAIL.replace("@WALL@", WALL))
print(len(T), "theorems", len(files), "files", lines, "lines")
