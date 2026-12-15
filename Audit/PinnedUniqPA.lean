import Audit.PATH
import Audit.PAInd

/-! # instances of (c) for the pinned codes, in 𝗣𝗔 (syntactic). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

/-- (c) for the diagonal's characteristic code. -/
theorem uniq_c_diagTH : 𝗣𝗔 ⊢ codeUniqSent Pin.c_diagTH := codeUniqSent_PA _

/-- (c) for the pinned acceptance code. -/
theorem uniq_c_acc : 𝗣𝗔 ⊢ codeUniqSent Pin.c_acc := codeUniqSent_PA _

/-- (c) for the pinned polynomial-bound code. -/
theorem uniq_c_poly : 𝗣𝗔 ⊢ codeUniqSent Pin.c_poly := codeUniqSent_PA _

end PCNPStep2.CU
