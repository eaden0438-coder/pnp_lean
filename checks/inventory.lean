import PCNPStep2
open Lean Elab Command
partial def collectDeps (env : Environment) (n : Name) (seen : IO.Ref NameSet) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  match env.find? n with
  | some ci =>
    let mut ns := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants
    for m in ns do collectDeps env m seen
  | none => pure ()
elab "#taint " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let seen ← IO.mkRef ({} : NameSet)
  collectDeps env n seen
  let s ← seen.get
  let bad := s.toList.filter fun m =>
    let t := m.toString
    (t.splitOn "Universe").length > 1 || (t.splitOn "zfc_consistent").length > 1 ||
    (t.splitOn "consistent_of_model").length > 1 || (t.splitOn "models_of_provable").length > 1 || (t.splitOn "Soundness").length > 1
  logInfo m!"TAINT {n} :: {bad.length} :: {bad.take 3}"
#taint PCNPStep2.P_C_NP_Core_iff_bridges
#print axioms PCNPStep2.P_C_NP_Core_iff_bridges
#taint PCNPStep2.bounce_8_2_iff_bridge
#print axioms PCNPStep2.bounce_8_2_iff_bridge
#taint PCNPStep2.bounce_8_2_iff_clay_imp
#print axioms PCNPStep2.bounce_8_2_iff_clay_imp
#taint PCNPStep2.bounce_8_2_iff_symbols
#print axioms PCNPStep2.bounce_8_2_iff_symbols
#taint PCNPStep2.bounce_8_2_of_bridge
#print axioms PCNPStep2.bounce_8_2_of_bridge
#taint PCNPStep2.bounce_8_2_of_ne_end_Con
#print axioms PCNPStep2.bounce_8_2_of_ne_end_Con
#taint PCNPStep2.bounce_8_2_of_not_clay
#print axioms PCNPStep2.bounce_8_2_of_not_clay
#taint PCNPStep2.bounce_8_2_or_8_3
#print axioms PCNPStep2.bounce_8_2_or_8_3
#taint PCNPStep2.bounce_8_3_iff_bridge
#print axioms PCNPStep2.bounce_8_3_iff_bridge
#taint PCNPStep2.bounce_8_3_iff_not_clay_imp
#print axioms PCNPStep2.bounce_8_3_iff_not_clay_imp
#taint PCNPStep2.bounce_8_3_iff_symbols
#print axioms PCNPStep2.bounce_8_3_iff_symbols
#taint PCNPStep2.bounce_8_3_of_bridge
#print axioms PCNPStep2.bounce_8_3_of_bridge
#taint PCNPStep2.bounce_8_3_of_clay
#print axioms PCNPStep2.bounce_8_3_of_clay
#taint PCNPStep2.bounce_8_3_of_eq_end_Con
#print axioms PCNPStep2.bounce_8_3_of_eq_end_Con
#taint PCNPStep2.bridge_8_2_or_8_3
#print axioms PCNPStep2.bridge_8_2_or_8_3
#taint PCNPStep2.collision_221
#print axioms PCNPStep2.collision_221
#taint PCNPStep2.core_iff
#print axioms PCNPStep2.core_iff
#taint PCNPStep2.core_iff_SAT
#print axioms PCNPStep2.core_iff_SAT
#taint PCNPStep2.core_iff_bounces
#print axioms PCNPStep2.core_iff_bounces
#taint PCNPStep2.delivery_8_2
#print axioms PCNPStep2.delivery_8_2
#taint PCNPStep2.delivery_8_3
#print axioms PCNPStep2.delivery_8_3
#taint PCNPStep2.delivery_is_shortcut
#print axioms PCNPStep2.delivery_is_shortcut
#taint PCNPStep2.delivery_is_shortcut_SAT
#print axioms PCNPStep2.delivery_is_shortcut_SAT
#taint PCNPStep2.delivery_ne_is_judgement
#print axioms PCNPStep2.delivery_ne_is_judgement
#taint PCNPStep2.delivery_ne_is_judgement_SAT
#print axioms PCNPStep2.delivery_ne_is_judgement_SAT
#taint PCNPStep2.delivery_two_halves
#print axioms PCNPStep2.delivery_two_halves
#taint PCNPStep2.exists_cutFree_proof
#print axioms PCNPStep2.exists_cutFree_proof
#taint PCNPStep2.five_rings_on_delivered
#print axioms PCNPStep2.five_rings_on_delivered
#taint PCNPStep2.forced_8_2
#print axioms PCNPStep2.forced_8_2
#taint PCNPStep2.forced_8_3
#print axioms PCNPStep2.forced_8_3
#taint PCNPStep2.judged_content
#print axioms PCNPStep2.judged_content
#taint PCNPStep2.delivered_content
#print axioms PCNPStep2.delivered_content
#taint PCNPStep2.not_both_ends_Con
#print axioms PCNPStep2.not_both_ends_Con
#taint PCNPStep2.pcnp_lean_complete
#print axioms PCNPStep2.pcnp_lean_complete
#taint PCNPStep2.pcnp_lean_simplified
#print axioms PCNPStep2.pcnp_lean_simplified
#taint PCNPStep2.principal_or_drop
#print axioms PCNPStep2.principal_or_drop
#taint PCNPStep2.propA_on_delivered
#print axioms PCNPStep2.propA_on_delivered
#taint PCNPStep2.propC_reading
#print axioms PCNPStep2.propC_reading
#taint PCNPStep2.propE_execute
#print axioms PCNPStep2.propE_execute
#taint PCNPStep2.reasoning1_in_E
#print axioms PCNPStep2.reasoning1_in_E
#taint PCNPStep2.reasoning2_n_appears
#print axioms PCNPStep2.reasoning2_n_appears
#taint PCNPStep2.reasoning3_no_adapt
#print axioms PCNPStep2.reasoning3_no_adapt
#taint PCNPStep2.reasoning4_le_U
#print axioms PCNPStep2.reasoning4_le_U
#taint PCNPStep2.reasoning5_not_instant
#print axioms PCNPStep2.reasoning5_not_instant
#taint PCNPStep2.reasoning6_two_rules
#print axioms PCNPStep2.reasoning6_two_rules
#taint PCNPStep2.sec222_process
#print axioms PCNPStep2.sec222_process
#taint PCNPStep2.sec223_relation
#print axioms PCNPStep2.sec223_relation
#taint PCNPStep2.sec224_max_digit
#print axioms PCNPStep2.sec224_max_digit
#taint PCNPStep2.sec231_k_not_locked
#print axioms PCNPStep2.sec231_k_not_locked
#taint PCNPStep2.sec232_step5
#print axioms PCNPStep2.sec232_step5
#taint PCNPStep2.sec232_steps1to4
#print axioms PCNPStep2.sec232_steps1to4
#taint PCNPStep2.sec233_same_tail
#print axioms PCNPStep2.sec233_same_tail
#taint PCNPStep2.sec23_each_amount
#print axioms PCNPStep2.sec23_each_amount
#taint PCNPStep2.sec24_order
#print axioms PCNPStep2.sec24_order


#taint PCNPStep2.step221_eighth
#print axioms PCNPStep2.step221_eighth
#taint PCNPStep2.step221_fifth
#print axioms PCNPStep2.step221_fifth
#taint PCNPStep2.step221_first
#print axioms PCNPStep2.step221_first
#taint PCNPStep2.step221_fourth
#print axioms PCNPStep2.step221_fourth
#taint PCNPStep2.step221_second
#print axioms PCNPStep2.step221_second
#taint PCNPStep2.step221_seventh
#print axioms PCNPStep2.step221_seventh
#taint PCNPStep2.step221_sixth
#print axioms PCNPStep2.step221_sixth
#taint PCNPStep2.step221_third
#print axioms PCNPStep2.step221_third
#taint PCNPStep2.steps221_one_M
#print axioms PCNPStep2.steps221_one_M
#taint PCNPStep2.stuck_at_delivery
#print axioms PCNPStep2.stuck_at_delivery
#taint PCNPStep2.propA_compression
#print axioms PCNPStep2.propA_compression
#taint PCNPStep2.stmtF_task_holds
#print axioms PCNPStep2.stmtF_task_holds
#taint PCNPStep2.no_final_U
#print axioms PCNPStep2.no_final_U
#taint PCNPStep2.endpoint_8_2_is_step_t
#print axioms PCNPStep2.endpoint_8_2_is_step_t
#taint PCNPStep2.endpoint_8_3_is_step_t
#print axioms PCNPStep2.endpoint_8_3_is_step_t
#taint PCNPStep2.written_out_t_internal
#print axioms PCNPStep2.written_out_t_internal
#taint PCNPStep2.step_t_not_written_out
#print axioms PCNPStep2.step_t_not_written_out
#taint PCNPStep2.formula_step_t_is_target
#print axioms PCNPStep2.formula_step_t_is_target
