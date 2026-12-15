import Audit.Solution
open Lean Meta

/-- semantic closure of a statement: constants in its type, in definition bodies, and in constructor types
  (theorem proofs are NOT followed). -/
partial def semClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut cs := ci.type.getUsedConstants.toList
      match ci with
      | .defnInfo d => cs := cs ++ d.value.getUsedConstants.toList
      | .inductInfo i => cs := cs ++ i.ctors
      | .ctorInfo c => cs := cs ++ [c.induct]
      | _ => pure ()
      todo := todo ++ cs
  return seen

#eval show MetaM Unit from do
  let env ← getEnv
  let roots := [``Audit.chain, ``Audit.step1_official, ``Audit.verum, ``Audit.fit_whitebox, ``Audit.six_free,
    ``Audit.twoSAT_formula_free, ``Audit.fit_free_none, ``Audit.nae_free_none]
  let roots := roots.filterMap fun r => (env.find? r).map fun _ => r
  let s := semClosure env roots
  let mut rows : Array String := #[]
  for n in s.toList do
    let some ci := env.find? n | continue
    if ci matches .thmInfo _ then continue
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let ms := mod.toString
    let kind := match ci with
      | .defnInfo _ => "def" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | _ => "other"
    if kind == "ctor" || kind == "rec" then continue
    rows := rows.push s!"{ms}\t{kind}\t{n}"
  for r in rows.qsort (· < ·) do IO.println r
