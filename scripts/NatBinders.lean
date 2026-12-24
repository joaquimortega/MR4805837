/-
Lists the variables of type ℕ or ℤ in the main statements of a project and in its own definitions
that they use, read from the compiled files.  Use it to find real quantities that Lean took as
natural numbers: in `∃ R₀ > 0, ∀ R ≥ R₀, …` without `(R₀ : ℝ)`, the radii can be elaborated in ℕ.
(It happened in `lemma3` of MR2297888, and three reviews missed it.)
Usage, from the root of a built project, with the usual memory cap (about 5 s):
  lake env lean --run scripts/NatBinders.lean comparator/config.json
Look at every name that is not an index, a dimension, a multiplicity or an exponent.
It reads `solution_module` and `theorem_names` from the config file.
-/
import Lean
open Lean

/-- Binders of type ℕ or ℤ in an expression. -/
partial def natBinders (e : Expr) : StateM (Array String × Std.HashSet UInt64) Unit := do
  let h := (e.hash)
  if (← get).2.contains h then return
  modify fun s => (s.1, s.2.insert h)
  let isN (t : Expr) := t.isConstOf ``Nat || t.isConstOf ``Int
  let add (k : String) (n : Name) := modify fun s =>
    let x := k ++ toString n.eraseMacroScopes; (if s.1.contains x then s.1 else s.1.push x, s.2)
  match e with
  | .app f a =>
    if f.isAppOfArity ``Exists 1 then
      if let .lam n t b _ := a then
        if isN t then add "∃" n
        natBinders t; natBinders b; return
    natBinders f; natBinders a
  | .forallE n t b _ => if isN t then add "∀" n
                        natBinders t; natBinders b
  | .lam n t b _ => if isN t then add "λ" n
                    natBinders t; natBinders b
  | .letE _ t v b _ => natBinders t; natBinders v; natBinders b
  | .mdata _ b => natBinders b
  | .proj _ _ b => natBinders b
  | _ => return

def external : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `TauCeti, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Lake]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile args[0]!))
  let mod := (← IO.ofExcept (j.getObjValAs? String "solution_module")).toName
  let thms := (← IO.ofExcept (j.getObjValAs? (Array String) "theorem_names")).map String.toName
  let env ← importModules #[{module := mod, importAll := true}] {} (loadExts := false) (level := .private)
  let mut todo := thms.toList
  let mut seen : NameSet := {}
  let mut nd := 0
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | IO.println s!"MISSING {n}"; continue
    if let some i := env.getModuleIdxFor? n then
      if external.contains env.header.moduleNames[i.toNat]!.getRoot then continue
    let es := match c with
      | .defnInfo d => [d.type, d.value]
      | .inductInfo d => d.type :: d.ctors.filterMap fun k => (env.find? k).map ConstantInfo.type
      | c => [c.type]
    nd := nd + 1
    let r := ((es.forM natBinders).run (#[], {})).2.1
    unless r.isEmpty do IO.println s!"{n}: {r.toList}"
    for e in es do todo := e.getUsedConstants.toList ++ todo
  IO.println s!"-- {thms.size} theorems, {nd} statements and definitions examined"
