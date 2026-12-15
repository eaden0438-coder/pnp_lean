import Audit.PADiagSent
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
  for r in [``PCNPStep2.CU.bool_AccE, ``PCNPStep2.CU.bool_OkBoolE, ``PCNPStep2.CU.lowbitE, ``PCNPStep2.CU.lowbitC, ``PCNPStep2.CU.pOk_val, ``PCNPStep2.CU.bmP_phase1, ``PCNPStep2.CU.bmP_at, ``PCNPStep2.CU.PA_len0, ``PCNPStep2.CU.PA_okBool, ``PCNPStep2.CU.step_tl, ``PCNPStep2.CU.cur_zero, ``PCNPStep2.CU.cur_succ, ``PCNPStep2.CU.PA_cur_drop, ``PCNPStep2.CU.cur_of_drop, ``PCNPStep2.CU.PA_Lf, ``PCNPStep2.CU.PA_okS, ``PCNPStep2.CU.PA_inputLen, ``PCNPStep2.CU.PA_cpoly_val, ``PCNPStep2.CU.PA_polD_val, ``PCNPStep2.CU.diag_val, ``PCNPStep2.CU.diag_core_w, ``PCNPStep2.CU.PA_diag_core, ``PCNPStep2.CU.diagMat_inst, ``PCNPStep2.CU.PA_diagSent_TH, ``PCNPStep2.CU.PA_not_σOfTH] do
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
#print axioms PCNPStep2.CU.bool_AccE
#print axioms PCNPStep2.CU.bool_OkBoolE
#print axioms PCNPStep2.CU.lowbitE
#print axioms PCNPStep2.CU.lowbitC
#print axioms PCNPStep2.CU.pOk_val
#print axioms PCNPStep2.CU.bmP_phase1
#print axioms PCNPStep2.CU.bmP_at
#print axioms PCNPStep2.CU.PA_len0
#print axioms PCNPStep2.CU.PA_okBool
#print axioms PCNPStep2.CU.step_tl
#print axioms PCNPStep2.CU.cur_zero
#print axioms PCNPStep2.CU.cur_succ
#print axioms PCNPStep2.CU.PA_cur_drop
#print axioms PCNPStep2.CU.cur_of_drop
#print axioms PCNPStep2.CU.PA_Lf
#print axioms PCNPStep2.CU.PA_okS
#print axioms PCNPStep2.CU.PA_inputLen
#print axioms PCNPStep2.CU.PA_cpoly_val
#print axioms PCNPStep2.CU.PA_polD_val
#print axioms PCNPStep2.CU.diag_val
#print axioms PCNPStep2.CU.diag_core_w
#print axioms PCNPStep2.CU.PA_diag_core
#print axioms PCNPStep2.CU.diagMat_inst
#print axioms PCNPStep2.CU.PA_diagSent_TH
#print axioms PCNPStep2.CU.PA_not_σOfTH
