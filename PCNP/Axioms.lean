/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.Lemmas
import PCNP.PolyBound
import PCNP.PsubsetNP
import PCNP.PsubsetNPSim
import PCNP.PsubsetNPLang
import PCNP.CslibTM
import PCNP.ToSingleTape
import PCNP.ToSingleTapeSim
import PCNP.ToSingleTapeTM
import PCNP.ToSingleTapeCorrect
import PCNP.Encoding
import PCNP.Sanity
import PCNP.Faithfulness

/-!
Axiom footprint of the main theorems. Each `#print axioms` command is
executed at compile time; the output is recorded in `STEP1_REPORT.md`.
-/

#print axioms Env.run_stable_of_halting
#print axioms Env.isHalting_of_accept
#print axioms Env.TM_le_iff
#print axioms Env.RunsInPolynomialTime_iff_forall_input
#print axioms Env.tM_eq_top_iff
#print axioms Env.InP_iff
#print axioms Env.InNP_iff
#print axioms Env.PeqNP_iff
#print axioms Env.PeqNP_iff_mem
#print axioms Env.checkWord_takeWhile_sep
#print axioms Env.checkWord_drop_sep
#print axioms Env.filterMap_inl_map
#print axioms Env.filterMap_inr_map
#print axioms Env.checkWord_injective
#print axioms Env.two_pow_ge_self
#print axioms Env.exists_cookBound_ge_cookBound_add_affine
#print axioms Env.runsInPolynomialTime_of_TM_le_cookBound_add_affine
#print axioms Env.tM_ne_top_of_runsInPolynomialTime
#print axioms Env.tM_le_cookBound_of_runsInPolynomialTime
#print axioms Env.step_eq_applyDelta
#print axioms Env.applyDelta_right
#print axioms Env.applyDelta_right_end
#print axioms Env.applyDelta_left
#print axioms Env.applyDelta_left_end
#print axioms Env.step_scan_inl
#print axioms Env.step_scan_sep
#print axioms Env.emptyCert_eq
#print axioms Env.emptyCert_length
#print axioms Env.emptyCert_ne_nil
#print axioms Env.inputWord_length

#print axioms Env.run_scan
#print axioms Env.step_afterSep_blank
#print axioms Env.step_rewind_sep_left
#print axioms Env.step_rewind_sep_end
#print axioms Env.step_rewind_inl_left
#print axioms Env.step_rewind_inl_end
#print axioms Env.step_rewind_work
#print axioms Env.init_emptyCert
#print axioms Env.run_at_sep
#print axioms Env.run_scan_sep
#print axioms Env.run_afterSep
#print axioms Env.run_rewind_after_sep_nil
#print axioms Env.run_rewind_after_sep_ne
#print axioms Env.run_rewind_pos
#print axioms Env.run_rewind_zero
#print axioms Env.run_preamble

#print axioms Env.represents_preamble
#print axioms Env.represents_step
#print axioms Env.represents_run
#print axioms Env.not_isHalting_of_lt_preamble
#print axioms Env.tM_le_coe_iff
#print axioms Env.verifierTM_accepts_emptyCert
#print axioms Env.tM_verifier_emptyCert
#print axioms Env.run_scan_inls
#print axioms Env.verifierTM_of_not_emptyCert
#print axioms Env.acceptedLanguage_verifierTM
#print axioms Env.runsInPolynomialTime_verifierTM
#print axioms Env.P_subset_NP

#print axioms Env.ofCslibDir_toCslibDir
#print axioms Env.toCslibDir_ofCslibDir
#print axioms Env.representsTM_init
#print axioms Env.representsTM_step
#print axioms Env.representsTM_run
#print axioms Env.accepts_iff_cslib_halt_accept
#print axioms Env.tCslib_eq_tM
#print axioms Env.tM_le_iff_cslib_halt
#print axioms Env.representsWork_init
#print axioms Env.fromCslib_step_halt
#print axioms Env.fromCslib_step_move
#print axioms Env.fromCslib_step_stay
#print axioms Env.fromCslib_sim
#print axioms Env.accepts_fromCslib_iff_halts
#print axioms Env.tM_fromCslib_le

#print axioms Env.MultiToSingle.applyWork_eq_action_apply
#print axioms Env.MultiToSingle.InWindow_init
#print axioms Env.MultiToSingle.InWindow_apply
#print axioms Env.MultiToSingle.InWindow_applyActions_of
#print axioms Env.MultiToSingle.InWindow_applyActions_init
#print axioms Env.MultiToSingle.simTime_le_quadratic
#print axioms Env.MultiToSingle.simTime_le_of_pow_bound
#print axioms Env.length_encWord
#print axioms Env.length_le_length_encWord
#print axioms Env.eval_cookCertPoly
#print axioms Env.encWord_cert_length_le
#print axioms Env.padded_false_length
#print axioms Env.exists_padded_encWord_cert
#print axioms Env.cookCert_padded_iff
#print axioms Env.MultiToSingle.length_simEncode
#print axioms Env.MultiToSingle.simEncode_injective
#print axioms Env.MultiToSingle.simDecode_simEncodeOutput

#print axioms Env.MultiToSingle.simEncode_get
#print axioms Env.MultiToSingle.simEncode_injective
#print axioms Env.MultiToSingle.simDecode_simEncodeOutput
#print axioms Env.MultiToSingle.tapeLook_moveRight
#print axioms Env.MultiToSingle.tapeLook_moveLeft
#print axioms Env.MultiToSingle.tapeLook_mk₁
#print axioms Env.MultiToSingle.tapeLook_simEncode
#print axioms Env.MultiToSingle.tapeLook_simEncode_start
#print axioms Env.MultiToSingle.toSingleTapeTM_q₀
#print axioms Env.MultiToSingle.toSingleTapeTM_init_head
#print axioms Env.MultiToSingle.toSingleTapeTM_init_tape
#print axioms Env.MultiToSingle.toSingleTapeTM_tr
#print axioms Env.MultiToSingle.simTr_collect_not_right
#print axioms Env.MultiToSingle.initCfg_head_initialCell
#print axioms Env.MultiToSingle.step_apply_simTr
#print axioms Env.MultiToSingle.initCfg_eq
#print axioms Env.MultiToSingle.inputSymbol_eq_inputAt
#print axioms Env.MultiToSingle.InSegment_init
#print axioms Env.MultiToSingle.cycleCell_blank_outside
#print axioms Env.MultiToSingle.cycleCell_init
#print axioms Env.MultiToSingle.RepresentsTape_init
#print axioms Env.MultiToSingle.collect_step_mid
#print axioms Env.MultiToSingle.collect_step_right
#print axioms Env.MultiToSingle.collect_pass_from
#print axioms Env.MultiToSingle.collect_pass
#print axioms Env.MultiToSingle.updL_apply_eq
#print axioms Env.MultiToSingle.RepresentsUpdL_of_RepresentsTape
#print axioms Env.MultiToSingle.RepresentsUpdL_write_moveLeft
#print axioms Env.MultiToSingle.official_moveInputPos_clamped
#print axioms Env.MultiToSingle.official_left_boundary_stays
#print axioms Env.MultiToSingle.official_right_boundary_stays
#print axioms Env.MultiToSingle.atInputLeftBound_cycleCell
#print axioms Env.MultiToSingle.inputAt_isNone_at_inputPos


#print axioms Env.acceptAll_runsInPolynomialTime
#print axioms Env.acceptedLanguage_acceptAll
#print axioms Env.univ_mem_P
#print axioms Env.MultiToSingle.toSingleTapeTM_outputsWithinTime

#print axioms Env.steps_eq_configs_sub_one
#print axioms Env.not_Accepts_of_tM_eq_top
#print axioms Env.tM_le_TM
#print axioms Env.exists_word_tM_eq_TM

