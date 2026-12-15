import Audit.RulesM
/-! stage 3 (not words): the m + 1 cells of a candidate, read off cslib's own
  encodings: a candidate is an element of the finite type Fin m → Bool, which cslib encodes (`Encoding.encFintype`)
  with clog₂ 2^m = m bits; its verdict is a Boolean, which cslib encodes (`Encoding.encBool`) with 1 bit; m is the
  number of distinct variables of the cslib CNF that the input encodes (`encCNF`, `varCount_encCNF`). Not in the
  default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section CandidateCells

/-! ### stage 3: m + 1 cells from cslib's encodings -/

/-- cslib's finite-type encoding writes a candidate of {0,1}^m with exactly m bits. -/
theorem encFintype_cand_length {m : ℕ} (t : Fin m → Bool) :
    (Encoding.encFintype (Fin m → Bool) t).length = m := by
  rw [Encoding.length_encFintype]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.clog_pow 2 m one_lt_two

/-- the candidate's cells are cslib's code of it. -/
theorem candCells_official {m : ℕ} (t : Fin m → Bool) :
    candCells t = (Encoding.encFintype (Fin m → Bool) t).length := by
  rw [candCells_eq, encFintype_cand_length]

/-- per candidate: cslib's code of the candidate plus cslib's code of its verdict, m + 1 cells, with m read off the
  cslib-encoded input. -/
theorem candTotalCells_official (φ : CNF ℕ) (t : Fin (varCount (encode (encCNF φ))) → Bool) :
    candTotalCells (encode (encCNF φ)) t =
        (Encoding.encFintype (Fin (varCount (encode (encCNF φ))) → Bool) t).length +
          (Encoding.encBool (verdict (encode (encCNF φ)) t)).length ∧
      candTotalCells (encode (encCNF φ)) t = varC φ + 1 := by
  refine ⟨?_, by rw [candTotalCells_eq, varCount_encCNF]⟩
  rw [candTotalCells, candCells_official]; rfl

end CandidateCells
end PCNPStep2
