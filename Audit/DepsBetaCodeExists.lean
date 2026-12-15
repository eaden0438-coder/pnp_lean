import Audit.PABetaEx
open Lean Meta
partial def fullClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut cs := ci.type.getUsedConstants.toList
      match ci.value? (allowOpaque := true) with
      | some v => cs := cs ++ v.getUsedConstants.toList
      | none => pure ()
      match ci with
      | .inductInfo i => cs := cs ++ i.ctors
      | _ => pure ()
      todo := cs ++ todo
  return seen
#eval show MetaM Unit from do
  let env ← getEnv
  for r in [``PCNPStep2.CU.PA_beta_code_exists, ``PCNPStep2.CU.PA_beta_ind, ``PCNPStep2.CU.PA_beta_step, ``PCNPStep2.CU.PA_beta_step_core, ``PCNPStep2.CU.PA_step_copr, ``PCNPStep2.CU.PA_step_rem, ``PCNPStep2.CU.PA_step_dvd, ``PCNPStep2.CU.PA_copr_new, ``PCNPStep2.CU.PA_rem_transfer, ``PCNPStep2.CU.hyp_leib, ``PCNPStep2.CU.hyp_leib2, ``PCNPStep2.CU.term_leib] do
    let s := fullClosure env [r]
    let ffl := s.toList.filter fun n => n.toString.startsWith "FFL"
    let hit := fun (n : Name) => let t := n.toString.toLower
      (t.splitOn "sound").length > 1 || (t.splitOn "complete").length > 1 || (t.splitOn "models_of").length > 1 ||
      (t.splitOn "satisfiable").length > 1 || (t.splitOn "compact").length > 1
    let bad := ffl.filter hit
    let badAll := s.toList.filter fun n => let t := n.toString
      t == "FFL.FirstOrder.Arithmetic.complete" || t == "FFL.FirstOrder.Theory.Proof.sound" ||
      t == "FFL.FirstOrder.models_of_provable" || t == "FFL.FirstOrder.Completeness.complete" ||
      t == "PCNPStep2.models_ind" || t == "PCNPStep2.models_PA_of_Tm"
    IO.println s!"{r}: closure {s.size} consts, {ffl.length} FFL consts"
    IO.println s!"  FFL consts with sound/complete/models_of/satisfiable/compact in name: {bad}"
    IO.println s!"  named semantic bridges present: {badAll}"
#print axioms PCNPStep2.CU.PA_beta_code_exists
#print axioms PCNPStep2.CU.PA_beta_ind
#print axioms PCNPStep2.CU.PA_beta_step
#print axioms PCNPStep2.CU.PA_beta_step_core
#print axioms PCNPStep2.CU.PA_step_copr
#print axioms PCNPStep2.CU.PA_step_rem
#print axioms PCNPStep2.CU.PA_step_dvd
#print axioms PCNPStep2.CU.PA_copr_new
#print axioms PCNPStep2.CU.PA_rem_transfer
#print axioms PCNPStep2.CU.hyp_leib
#print axioms PCNPStep2.CU.hyp_leib2
#print axioms PCNPStep2.CU.term_leib
