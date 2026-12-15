import Audit.PACur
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
  for r in [``PCNPStep2.CU.PA_pairS_surj, ``PCNPStep2.CU.ev_rfind_below, ``PCNPStep2.CU.G_factors_nz, ``PCNPStep2.CU.GA_eq, ``PCNPStep2.CU.GB_eq, ``PCNPStep2.CU.bad_step_eq, ``PCNPStep2.CU.decode_base_core, ``PCNPStep2.CU.decode_step_core, ``PCNPStep2.CU.PA_G_decode, ``PCNPStep2.CU.stepS_elim, ``PCNPStep2.CU.agree_step, ``PCNPStep2.CU.agree_base, ``PCNPStep2.CU.PA_agree, ``PCNPStep2.CU.cPrec_val, ``PCNPStep2.CU.PA_cPrec_char, ``PCNPStep2.CU.recS_weak, ``PCNPStep2.CU.ev_cPrec_zero, ``PCNPStep2.CU.ev_cPrec_succ, ``PCNPStep2.CU.pair_snd_le, ``PCNPStep2.CU.step_zero, ``PCNPStep2.CU.step_lt, ``PCNPStep2.CU.cur_base, ``PCNPStep2.CU.cur_step, ``PCNPStep2.CU.PA_cur_zero, ``PCNPStep2.CU.tot_cLf'', ``PCNPStep2.CU.tot_cOkSearch'', ``PCNPStep2.CU.PA_okSearch_zero, ``PCNPStep2.CU.tot_cInputLen', ``PCNPStep2.CU.tot_c_poly', ``PCNPStep2.CU.PA_PowE_zero, ``PCNPStep2.CU.PA_PowE_succ, ``PCNPStep2.CU.PA_CntE_zero, ``PCNPStep2.CU.PA_CntE_succ] do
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
#print axioms PCNPStep2.CU.PA_pairS_surj
#print axioms PCNPStep2.CU.ev_rfind_below
#print axioms PCNPStep2.CU.G_factors_nz
#print axioms PCNPStep2.CU.GA_eq
#print axioms PCNPStep2.CU.GB_eq
#print axioms PCNPStep2.CU.bad_step_eq
#print axioms PCNPStep2.CU.decode_base_core
#print axioms PCNPStep2.CU.decode_step_core
#print axioms PCNPStep2.CU.PA_G_decode
#print axioms PCNPStep2.CU.stepS_elim
#print axioms PCNPStep2.CU.agree_step
#print axioms PCNPStep2.CU.agree_base
#print axioms PCNPStep2.CU.PA_agree
#print axioms PCNPStep2.CU.cPrec_val
#print axioms PCNPStep2.CU.PA_cPrec_char
#print axioms PCNPStep2.CU.recS_weak
#print axioms PCNPStep2.CU.ev_cPrec_zero
#print axioms PCNPStep2.CU.ev_cPrec_succ
#print axioms PCNPStep2.CU.pair_snd_le
#print axioms PCNPStep2.CU.step_zero
#print axioms PCNPStep2.CU.step_lt
#print axioms PCNPStep2.CU.cur_base
#print axioms PCNPStep2.CU.cur_step
#print axioms PCNPStep2.CU.PA_cur_zero
#print axioms PCNPStep2.CU.tot_cLf''
#print axioms PCNPStep2.CU.tot_cOkSearch''
#print axioms PCNPStep2.CU.PA_okSearch_zero
#print axioms PCNPStep2.CU.tot_cInputLen'
#print axioms PCNPStep2.CU.tot_c_poly'
#print axioms PCNPStep2.CU.PA_PowE_zero
#print axioms PCNPStep2.CU.PA_PowE_succ
#print axioms PCNPStep2.CU.PA_CntE_zero
#print axioms PCNPStep2.CU.PA_CntE_succ
