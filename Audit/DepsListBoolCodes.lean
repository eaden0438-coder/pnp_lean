import Audit.PALen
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
  for r in [``PCNPStep2.CU.ev_tl_cons, ``PCNPStep2.CU.ev_hd_cons, ``PCNPStep2.CU.drop_zero, ``PCNPStep2.CU.drop_succ, ``PCNPStep2.CU.PA_drop_cons, ``PCNPStep2.CU.facts_nil, ``PCNPStep2.CU.facts_cons1, ``PCNPStep2.CU.facts_cons0, ``PCNPStep2.CU.PA_exF_zero_all, ``PCNPStep2.CU.PA_exF_all, ``PCNPStep2.CU.PA_exF_all2, ``PCNPStep2.CU.ev_nth3, ``PCNPStep2.CU.cnt_core, ``PCNPStep2.CU.cnt_in, ``PCNPStep2.CU.cnt_out, ``PCNPStep2.CU.cnt_zero, ``PCNPStep2.CU.cnt_phase1, ``PCNPStep2.CU.cnt_phase2, ``PCNPStep2.CU.PA_cnt_facts, ``PCNPStep2.CU.PA_cnt_val, ``PCNPStep2.CU.tl_lt, ``PCNPStep2.CU.ev_Bp, ``PCNPStep2.CU.bg_keep, ``PCNPStep2.CU.bg_step, ``PCNPStep2.CU.bg_stop, ``PCNPStep2.CU.bm_zero, ``PCNPStep2.CU.bm_succ, ``PCNPStep2.CU.bd_phase, ``PCNPStep2.CU.PA_len_bound, ``PCNPStep2.CU.bm_phase1, ``PCNPStep2.CU.bm_phase2, ``PCNPStep2.CU.bm_phase3, ``PCNPStep2.CU.bm_at_j, ``PCNPStep2.CU.bm_at_len, ``PCNPStep2.CU.PA_len_facts, ``PCNPStep2.CU.PA_cntL_facts, ``PCNPStep2.CU.PA_lmc_facts, ``PCNPStep2.CU.encF_of_facts, ``PCNPStep2.CU.PA_exEnc, ``PCNPStep2.CU.PA_exEnc_all2] do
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
#print axioms PCNPStep2.CU.ev_tl_cons
#print axioms PCNPStep2.CU.ev_hd_cons
#print axioms PCNPStep2.CU.drop_zero
#print axioms PCNPStep2.CU.drop_succ
#print axioms PCNPStep2.CU.PA_drop_cons
#print axioms PCNPStep2.CU.facts_nil
#print axioms PCNPStep2.CU.facts_cons1
#print axioms PCNPStep2.CU.facts_cons0
#print axioms PCNPStep2.CU.PA_exF_zero_all
#print axioms PCNPStep2.CU.PA_exF_all
#print axioms PCNPStep2.CU.PA_exF_all2
#print axioms PCNPStep2.CU.ev_nth3
#print axioms PCNPStep2.CU.cnt_core
#print axioms PCNPStep2.CU.cnt_in
#print axioms PCNPStep2.CU.cnt_out
#print axioms PCNPStep2.CU.cnt_zero
#print axioms PCNPStep2.CU.cnt_phase1
#print axioms PCNPStep2.CU.cnt_phase2
#print axioms PCNPStep2.CU.PA_cnt_facts
#print axioms PCNPStep2.CU.PA_cnt_val
#print axioms PCNPStep2.CU.tl_lt
#print axioms PCNPStep2.CU.ev_Bp
#print axioms PCNPStep2.CU.bg_keep
#print axioms PCNPStep2.CU.bg_step
#print axioms PCNPStep2.CU.bg_stop
#print axioms PCNPStep2.CU.bm_zero
#print axioms PCNPStep2.CU.bm_succ
#print axioms PCNPStep2.CU.bd_phase
#print axioms PCNPStep2.CU.PA_len_bound
#print axioms PCNPStep2.CU.bm_phase1
#print axioms PCNPStep2.CU.bm_phase2
#print axioms PCNPStep2.CU.bm_phase3
#print axioms PCNPStep2.CU.bm_at_j
#print axioms PCNPStep2.CU.bm_at_len
#print axioms PCNPStep2.CU.PA_len_facts
#print axioms PCNPStep2.CU.PA_cntL_facts
#print axioms PCNPStep2.CU.PA_lmc_facts
#print axioms PCNPStep2.CU.encF_of_facts
#print axioms PCNPStep2.CU.PA_exEnc
#print axioms PCNPStep2.CU.PA_exEnc_all2
