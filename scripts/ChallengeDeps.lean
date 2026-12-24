/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import Lean

/-!
Which definitions of the project and of its libraries do the statements of some theorems need?

`lake env lean --run ChallengeDeps.lean ROOT PREFIX,PREFIX,… THEOREM… +NAME…` loads the module `ROOT` and
follows the statements of the theorems through the types and values of the definitions that live in
modules with one of the prefixes, and through the proofs that these definitions contain. The declarations `NAME` given with a `+` are needed
too: for instance coercions, which the elaborator unfolds, so that no constant mentions them. It prints, separated by tabs:

* `need KIND NAME MODULE FIRST LAST`: a declaration that is needed, with its lines;
* `decl NAME MODULE FIRST LAST`: every declaration of the modules that appear above;
* `lib NAME`: every constant of the modules with one of the prefixes (without the prefix of the private ones);
* `where NAME MODULE FIRST LAST`: the lines of the theorems themselves;
* `order MODULE`: all these modules, in the order of the imports.

`make_challenge.py` uses this output.
-/

open Lean

/-- The declaration with a position in the source from which `n` was generated. -/
partial def sourceOf (n : Name) : CoreM (Option (Name × DeclarationRanges)) := do
  -- A field of a structure has a position of its own: the structure is what has to be copied.
  if (← getEnv).isProjectionFn n && !n.isAtomic then
    if let some r ← sourceOf n.getPrefix then return some r
  if let some r ← findDeclarationRanges? n then return some (n, r)
  if n.isAtomic || n.isAnonymous then return none
  -- The parent can be private itself: look for it before the prefix `_private` is removed.
  if isPrivateName n && !(privateToUserName n).isAtomic then
    if let some r ← sourceOf n.getPrefix then return some r
  sourceOf (privateToUserName n).getPrefix

/-- The constants in the type and the value of `c`. The proofs count: a definition can contain one, for
instance the closure properties of a submodule, and the lemmas used there are then needed too. -/
def usedBy (c : ConstantInfo) : Array Name :=
  let v := match c with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  c.type.getUsedConstants ++ v

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .defnInfo _ => "def" | _ => "other"

unsafe def main (args : List String) : IO UInt32 := do
  let root :: pre :: names := args | throw <| IO.userError "usage: ROOT PREFIX,PREFIX,… THEOREM…"
  let prefixes := (pre.splitOn ",").map String.toName
  let (extra, thms) := names.partition (·.startsWith "+")
  let also := extra.map fun e ↦ (e.drop 1).toString.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName, importAll := true }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "", fileMap := default }
  let go : CoreM Unit := do
    let env ← getEnv
    let mine (n : Name) : Option Name := do
      let i ← env.getModuleIdxFor? n
      let m := env.header.moduleNames[i.toNat]!
      if prefixes.any (·.isPrefixOf m) then some m else none
    for n in also do
      unless env.contains n do throwError "unknown declaration {n}"
    let mut todo : Array Name := also.toArray
    let mut seen : NameSet := {}
    let mut needed : NameSet := {}
    let mut mods : NameSet := {}
    let main : NameSet := thms.foldl (·.insert ·.toName) {}
    for t in thms do
      let some c := env.find? t.toName | throwError "unknown theorem {t}"
      let some r ← findDeclarationRanges? t.toName | throwError "no position for {t}"
      let some i := env.getModuleIdxFor? t.toName | throwError "no module for {t}"
      let m := env.header.moduleNames[i.toNat]!
      mods := mods.insert m
      IO.println s!"where\t{t}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}"
      todo := todo ++ c.type.getUsedConstants
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some m := mine n | continue
      let some c := env.find? n | continue
      todo := todo ++ usedBy c
      let some (src, r) ← sourceOf n | throwError "no source position for {n}: restate the definition that uses it"
      -- An auxiliary proof of the statement of a main theorem (from a `by` inside it), used again in another
      -- statement: the main theorem is copied anyway, and its proof is not wanted.
      if main.contains src then continue
      if needed.contains src then continue
      needed := needed.insert src
      -- `n` can be a proof that `src` shares with other definitions: the whole of `src` is copied.
      todo := todo.push src
      mods := mods.insert m
      let k := (env.find? src).elim "other" kindOf
      IO.println s!"need\t{k}\t{src}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}"
    for m in env.header.moduleNames do
      if mods.contains m then IO.println s!"order\t{m}"
    -- Namespaces without declarations, for instance with scoped instances only, are not seen in the names.
    let mut withDecls : NameHashSet := {}
    for d in env.header.moduleData do
      for n in d.constNames do withDecls := withDecls.insert n.getPrefix
    for n in env.getNamespaces do
      unless n.isInternal || withDecls.contains n do IO.println s!"ns\t{n}"
    for m in env.header.moduleNames, d in env.header.moduleData do
      if prefixes.any (·.isPrefixOf m) then
        for n in d.constNames do
          let u := privateToUserName n
          unless u.isInternal do IO.println s!"lib\t{u}"
      unless mods.contains m do continue
      for n in d.constNames do
        if let some r ← findDeclarationRanges? n then
          IO.println s!"decl\t{n}\t{m}\t{r.range.pos.line}\t{r.range.endPos.line}"
  let _ ← go.toIO ctx { env }
  return 0
