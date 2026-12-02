import PCP.HarshaSudan.PCPClass
import CslibFrontier.Foundations.Data.BitString.Binary

/-! # Little-endian ranks of random tapes -/

namespace PCP.HarshaSudan

/-- The little-endian rank of a bit tape of length `r`, as an equivalence with `Fin (2^r)`. -/
abbrev primeTapeRankEquiv (r : ℕ) : RandTape r ≃ Fin (2^r) :=
  Cslib.BitString.equivFin r

theorem primeTapeRankEquiv_val {r : ℕ} (R : RandTape r) :
    (primeTapeRankEquiv r R).val = (List.ofFn R).foldr Nat.bit 0 := by
  rw [← Cslib.BitString.lsbValue_eq_foldr_bit]
  exact (Cslib.BitString.lsbValue_ofFn R).symm

end PCP.HarshaSudan
