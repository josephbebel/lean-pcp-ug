import Boolean.Noise.PairExpectation
import Games.MoshkovitzSSE.NoisyCube.Boundary

/-!
# Independent flips in the Moshkovitz SSE model

The Boolean noise library supplies the kernel used by the game-to-cube bridge.
This module keeps the kernel names available to existing game code.
-/

namespace Games.MoshkovitzSSE.NoisyCube

open Boolean.Cube
open scoped BigOperators

export Boolean.Cube (xorPt xorPt_false xorPt_flipAt coordWt kern flipKern kern_univ
  kern_eq_mul_erase kern_flipAt_eq_mul_erase kern_insert sum_flipAt_reindex
  Tρ_on_eq_kern Tρ_eq_flipKern sum_flipKern)

/-- The correlated-pair expectation in the game model as an explicit double sum. -/
theorem pairExp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ)
    (F : Ω ι → Ω ι → ℝ) :
    pairExp ρ F = avg (fun x => ∑ z : Ω ι, flipKern ρ z * F x (xorPt x z)) :=
  noisePairExpectation_eq_sum ρ F

end Games.MoshkovitzSSE.NoisyCube
