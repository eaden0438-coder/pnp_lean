import Audit.PABeta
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
  for r in [``PCNPStep2.CU.PA_divmod_unique_syn, ``PCNPStep2.CU.PA_add_cancel_syn, ``PCNPStep2.CU.PA_dvd_cancel_syn, ``PCNPStep2.CU.PA_dvd_one_syn, ``PCNPStep2.CU.PA_moduli_coprime_syn, ``PCNPStep2.CU.PA_common_multiple_syn, ``PCNPStep2.CU.PA_LNP_syn, ``PCNPStep2.CU.PA_dvd_trans_syn, ``PCNPStep2.CU.PA_mul_le_mul_syn] do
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
#print axioms PCNPStep2.CU.PA_mul_lt_mul_syn
#print axioms PCNPStep2.CU.PA_add_cancel_syn
#print axioms PCNPStep2.CU.PA_divmod_unique_syn
#print axioms PCNPStep2.CU.PA_dvd_intro
#print axioms PCNPStep2.CU.PA_dvd_trans_syn
#print axioms PCNPStep2.CU.PA_dvd_cancel_syn
#print axioms PCNPStep2.CU.PA_dvd_one_syn
#print axioms PCNPStep2.CU.PA_moduli_ident_syn
#print axioms PCNPStep2.CU.PA_moduli_coprime_syn
#print axioms PCNPStep2.CU.PA_common_multiple_syn
#print axioms PCNPStep2.CU.lnp_step_core
#print axioms PCNPStep2.CU.PA_LNP_syn
#print axioms PCNPStep2.CU.PA_dvd_mul_left_syn
#print axioms PCNPStep2.CU.PA_dvd_congr_syn
#print axioms PCNPStep2.CU.PA_le_trans_syn
#print axioms PCNPStep2.CU.PA_mul_le_mul_syn
#print axioms PCNPStep2.CU.PA_lt_succ_le_syn
