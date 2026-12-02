import PCP.Max3Lin.UniformCover

/-!
# Multiplicity representations of Håstad's noise

When the noise parameter `ρ` of Håstad's verifier is rational, `ρ = t / (f + t)`, the Bernoulli
noise bit equals the distribution `multiplicityDist` that gives `false` weight `f` and `true`
weight `t`, and the independent noise cube equals the distribution with the product weights.  These
identities let the verifier's distribution be written with natural-number multiplicities, which is
how the weighted MAX-3LIN instance of `PCP.Hastad.Max3LinMultiplicity` is built.
-/

namespace PCP.Hastad

open scoped BigOperators
open Probability

noncomputable section

namespace FDist
open PCP.FDist

/-- The weights of the Bernoulli noise bit: `falseCopies` copies of `false` and `trueCopies`
copies of `true`. -/
def noiseBitMultiplicity (falseCopies trueCopies : ℕ) : Bool → ℕ
  | false => falseCopies
  | true => trueCopies

/-- A positive total number of bit copies gives a positive bit multiplicity. -/
theorem noiseBitMultiplicity_pos {falseCopies trueCopies : ℕ}
    (hpos : 0 < falseCopies + trueCopies) :
    ∃ b, 0 < noiseBitMultiplicity falseCopies trueCopies b := by
  by_cases hf : 0 < falseCopies
  · exact ⟨false, hf⟩
  · have ht : 0 < trueCopies := by omega
    exact ⟨true, ht⟩

/-- If `1 - ρ = f / (f + t)` and `ρ = t / (f + t)`, the Bernoulli noise bit `noiseBit ρ` equals
the multiplicity distribution with weights `f` on `false` and `t` on `true`. -/
theorem noiseBit_eq_multiplicityDist
    (ρ : NNReal) (hρ : ρ ≤ 1) (falseCopies trueCopies : ℕ)
    (hpos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    noiseBit ρ hρ =
      multiplicityDist (noiseBitMultiplicity falseCopies trueCopies)
        (noiseBitMultiplicity_pos hpos) := by
  classical
  apply FDist.ext
  intro b
  cases b
  · simp [noiseBit, noiseBitMultiplicity, multiplicityDist, hfalse, add_comm]
  · simp [noiseBit, noiseBitMultiplicity, multiplicityDist, htrue, add_comm]

/-- The weight of a noise cube point `z`: the product over coordinates of the bit weights of
`z a`. -/
def noiseCubeMultiplicity {α : Type*} [Fintype α]
    (falseCopies trueCopies : ℕ) (z : BoolCube α) : ℕ :=
  ∏ a : α, noiseBitMultiplicity falseCopies trueCopies (z a)

/-- A positive total number of bit copies gives a positive cube multiplicity. -/
theorem noiseCubeMultiplicity_pos {α : Type*} [Fintype α]
    {falseCopies trueCopies : ℕ} (hpos : 0 < falseCopies + trueCopies) :
    ∃ z : BoolCube α, 0 < noiseCubeMultiplicity falseCopies trueCopies z := by
  by_cases hf : 0 < falseCopies
  · refine ⟨fun _ => false, ?_⟩
    unfold noiseCubeMultiplicity
    exact Finset.prod_pos fun _ _ => hf
  · have ht : 0 < trueCopies := by omega
    refine ⟨fun _ => true, ?_⟩
    unfold noiseCubeMultiplicity
    exact Finset.prod_pos fun _ _ => ht

/-- The total cube multiplicity factors coordinatewise. -/
theorem sum_noiseCubeMultiplicity {α : Type*} [Fintype α] [DecidableEq α]
    (falseCopies trueCopies : ℕ) :
    ∑ z : BoolCube α, (noiseCubeMultiplicity falseCopies trueCopies z : NNReal) =
      ∏ _a : α, ∑ b : Bool, (noiseBitMultiplicity falseCopies trueCopies b : NNReal) := by
  classical
  calc
    ∑ z : BoolCube α, (noiseCubeMultiplicity falseCopies trueCopies z : NNReal)
        = ∑ z : BoolCube α,
            ∏ a : α, (noiseBitMultiplicity falseCopies trueCopies (z a) : NNReal) := by
          simp [noiseCubeMultiplicity, Nat.cast_prod]
    _ = ∏ _a : α, ∑ b : Bool, (noiseBitMultiplicity falseCopies trueCopies b : NNReal) := by
          rw [Fintype.prod_sum]

/-- If `1 - ρ = f / (f + t)` and `ρ = t / (f + t)`, the independent noise cube `noiseCube α ρ`
equals the multiplicity distribution with weights `noiseCubeMultiplicity f t`. -/
theorem noiseCube_eq_multiplicityDist
    (α : Type*) [Fintype α] [DecidableEq α]
    (ρ : NNReal) (hρ : ρ ≤ 1) (falseCopies trueCopies : ℕ)
    (hpos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    noiseCube α ρ hρ =
      multiplicityDist (noiseCubeMultiplicity falseCopies trueCopies)
        (noiseCubeMultiplicity_pos (α := α) hpos) := by
  classical
  apply FDist.ext
  intro z
  rw [multiplicityDist_apply]
  unfold noiseCube
  rw [FDist.pi_apply]
  rw [sum_noiseCubeMultiplicity]
  unfold noiseCubeMultiplicity
  have hcoord : ∀ a : α,
      (noiseBit ρ hρ).p (z a) =
        (noiseBitMultiplicity falseCopies trueCopies (z a) : NNReal) /
          (∑ b : Bool, (noiseBitMultiplicity falseCopies trueCopies b : NNReal)) := by
    intro a
    have hbit := congrFun (congrArg FDist.p
      (noiseBit_eq_multiplicityDist ρ hρ falseCopies trueCopies hpos hfalse htrue)) (z a)
    simpa [multiplicityDist] using hbit
  calc
    ∏ a : α, (noiseBit ρ hρ).p (z a)
        = ∏ a : α,
            (noiseBitMultiplicity falseCopies trueCopies (z a) : NNReal) /
              (∑ b : Bool, (noiseBitMultiplicity falseCopies trueCopies b : NNReal)) := by
          exact Finset.prod_congr rfl (by intro a _; exact hcoord a)
    _ = (∏ a : α, (noiseBitMultiplicity falseCopies trueCopies (z a) : NNReal)) /
          (∏ _a : α, ∑ b : Bool, (noiseBitMultiplicity falseCopies trueCopies b : NNReal)) := by
          rw [Finset.prod_div_distrib]
    _ = (↑(∏ a : α, noiseBitMultiplicity falseCopies trueCopies (z a))) /
          (∏ _a : α, ∑ b : Bool, (noiseBitMultiplicity falseCopies trueCopies b : NNReal)) := by
          rw [Nat.cast_prod]

end FDist

end

end PCP.Hastad
