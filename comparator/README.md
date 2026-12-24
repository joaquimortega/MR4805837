# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `LinearStatisticsSolution`
exactly as in `LinearStatisticsChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../LinearStatisticsChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions and the main statements with `sorry`. Generated. |
| `challenge.json` | The list of theorems. |
| `../LinearStatisticsSolution.lean` | Imports the project. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json   # writes the challenge, the solution and config.json
lake build LinearStatisticsChallenge LinearStatisticsSolution
scripts/check_constants.sh                                    # quick comparison of all the constants (optional)
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has links to directories outside the project.

Three optional keys of `challenge.json` are used. They change how the file is generated, not what is compared: the comparator asks for equal constants.

- `also`: the coercion from point measures to measures. Lean unfolds it, so the script cannot find it in the statements.
- `hidden`: two definitions of Tau Ceti whose body other modules do not see.
- `without`: an instance of Mathlib that a module of Tau Ceti does not import, and that Lean would find here.

Propositions 2.1 and 2.14 are stated with the definitions of `LinearStatistics/ManifoldDefs.lean` (volume, Laplacian and eigenbasis of a Riemannian manifold), which use only Mathlib.
