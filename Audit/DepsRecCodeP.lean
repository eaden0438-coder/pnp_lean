import Audit.PARec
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
  for r in [``PCNPStep2.CU.PA_beta_code_existsP, ``PCNPStep2.CU.PA_beta_indP, ``PCNPStep2.CU.θP_leib, ``PCNPStep2.CU.ev_G_first, ``PCNPStep2.CU.ev_bad_one, ``PCNPStep2.CU.PA_G_one, ``PCNPStep2.CU.recCodeP_of_inv, ``PCNPStep2.CU.PA_inv_zero, ``PCNPStep2.CU.θR_eq, ``PCNPStep2.CU.θ_exists, ``PCNPStep2.CU.seq_val, ``PCNPStep2.CU.seq_top, ``PCNPStep2.CU.step_transfer, ``PCNPStep2.CU.PA_inv_new, ``PCNPStep2.CU.PA_inv_recode, ``PCNPStep2.CU.PA_inv_step, ``PCNPStep2.CU.PA_inv_succ, ``PCNPStep2.CU.PA_inv_all, ``PCNPStep2.CU.recCodeP_of_tot, ``PCNPStep2.CU.tot_cPrec', ``PCNPStep2.CU.tot_Ex_code', ``PCNPStep2.CU.tot_cCur', ``PCNPStep2.CU.tot_cPow', ``PCNPStep2.CU.tot_cLf', ``PCNPStep2.CU.tot_cOkSearch'] do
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
#print axioms PCNPStep2.CU.PA_beta_code_existsP
#print axioms PCNPStep2.CU.PA_beta_indP
#print axioms PCNPStep2.CU.θP_leib
#print axioms PCNPStep2.CU.ev_G_first
#print axioms PCNPStep2.CU.ev_bad_one
#print axioms PCNPStep2.CU.PA_G_one
#print axioms PCNPStep2.CU.recCodeP_of_inv
#print axioms PCNPStep2.CU.PA_inv_zero
#print axioms PCNPStep2.CU.θR_eq
#print axioms PCNPStep2.CU.θ_exists
#print axioms PCNPStep2.CU.seq_val
#print axioms PCNPStep2.CU.seq_top
#print axioms PCNPStep2.CU.step_transfer
#print axioms PCNPStep2.CU.PA_inv_new
#print axioms PCNPStep2.CU.PA_inv_recode
#print axioms PCNPStep2.CU.PA_inv_step
#print axioms PCNPStep2.CU.PA_inv_succ
#print axioms PCNPStep2.CU.PA_inv_all
#print axioms PCNPStep2.CU.recCodeP_of_tot
#print axioms PCNPStep2.CU.tot_cPrec'
#print axioms PCNPStep2.CU.tot_Ex_code'
#print axioms PCNPStep2.CU.tot_cCur'
#print axioms PCNPStep2.CU.tot_cPow'
#print axioms PCNPStep2.CU.tot_cLf'
#print axioms PCNPStep2.CU.tot_cOkSearch'
