import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks

/-!
# Correctness of the Frontier amplification sum
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS
open scoped BigOperators

/-- The `i`-th grid answer on the flat answer tape `flat`: its `i`-th field slot of width
`lower.length`. -/
def amplificationAnswer (lower flat : List Bool) (i : ℕ) : List Bool :=
  tapeFieldSlotProgram (wirePair (List.replicate lower.length false)
    (wirePair (List.replicate i false) flat))


open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierAmplification_reflect (lower base tape : List Bool) (count : ℕ) :
    AdjoinRoot.mk (modulus lower) (decode (frontierAmplification lower base tape count)) =
      ∑ j ∈ Finset.range count,
        AdjoinRoot.mk (modulus lower) (decode (amplificationAnswer lower tape j)) *
          (AdjoinRoot.mk (modulus lower) (decode base)) ^ (j + 1) := by
  let φ := fun w => AdjoinRoot.mk (modulus lower) (decode w)
  have mul (a b : List Bool) : φ (frontierGraphModularMul lower a b) = φ a * φ b := by
    unfold φ frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
  have add (a b : List Bool) : φ (polyAdd a b) = φ a + φ b := by
    unfold φ
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add]
  have slot (j : ℕ) : frontierFieldSlot lower.length tape j = amplificationAnswer lower tape j := by
    simp only [frontierFieldSlot, amplificationAnswer, tapeFieldSlotProgram_eq_wire,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, Nat.mul_comm]
  have scan (n : ℕ) :
      let s := (List.range n).foldl (frontierAmplificationStep lower base tape) (base, [])
      φ s.1 = φ base ^ (n + 1) ∧
        φ s.2 = ∑ j ∈ Finset.range n, φ (amplificationAnswer lower tape j) * φ base ^ (j + 1) := by
    induction n with
    | zero => simp [φ, decode]
    | succ j ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [frontierAmplificationStep, mul, add, slot, ih.1, ih.2, Finset.sum_range_succ]
      exact ⟨(pow_succ' (φ base) (j + 1)).symm, trivial⟩
  exact (scan count).2


end BinaryPolynomial
end
end PCP.HarshaSudan
