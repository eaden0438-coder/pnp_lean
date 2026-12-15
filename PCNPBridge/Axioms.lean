/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.Classes
import PCNPBridge.EncodeSimP
import PCNPBridge.EncodeSimNP
import PCNPBridge.PeqNPEquiv
import PCNPBridge.ClayEquiv

/-!
Axiom footprint of the bridge theorems. These `#print axioms` commands
are executed when the `PCNPBridge` target is built; they are not axiom
declarations.
-/

#print axioms Env.MultiToSingle.polynomiallyBounded_simTime
#print axioms Env.isVerifier_cookCert_of_padding
#print axioms Env.PeqNP_encWord_of_cslibPeqNP

#print axioms Env.run_encode_ready_le
#print axioms Env.run_encodeSim_outputs
#print axioms Env.encodeSim_accepts_iff
#print axioms Env.runsInPolynomialTime_encodeSim
#print axioms Env.mem_P_of_mem_cslibP
#print axioms Env.mem_P_iff_mem_cslibP

#print axioms Env.mem_cslibNP_of_mem_NP
#print axioms Env.mem_NP_of_mem_cslibNP
#print axioms Env.mem_NP_iff_mem_cslibNP

#print axioms Env.PeqNP_iff_PeqNP_encWord
#print axioms Env.CslibPeqNP_of_PeqNP_encWord
#print axioms Env.PeqNP_encWord_iff_CslibPeqNP
#print axioms Env.PeqNP_iff_CslibPeqNP

#print axioms Env.PeqNP_encWord_iff_bridge
#print axioms Env.PeqNP_iff_ClayPVersusNP
#print axioms Env.CslibPeqNP_iff_ClayPVersusNP
