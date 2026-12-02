import Invariance.Mossel.LongCode.PartitionOverlap
import UniqueGames.InfluenceList.Product.InvarianceMeanError

/-!
# Mossel product-overlap soundness from the linear invariance theorem

This file connects the ConstantRegime two-endpoint product-invariance theorem
to the Mossel paper-facing small product-overlap statement.  The analytic
replacement theorem gives a local bound with a linear product-overlap penalty;
small product overlap absorbs that penalty into the requested error budget.
-/

namespace Invariance
section
open Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames

noncomputable section

/-- Threshold that makes a nonnegative linear product-overlap penalty small. -/
def _root_.UniqueGames.ConstantRegime.linearPenaltyThreshold (η Λ : ℝ) : ℝ :=
  if Λ = 0 then 1 else (η / 2) / Λ
open UniqueGames.ConstantRegime

theorem _root_.UniqueGames.ConstantRegime.linearPenaltyThreshold_pos {η Λ : ℝ}
    (hη : 0 < η) (hΛ : 0 ≤ Λ) :
    0 < linearPenaltyThreshold η Λ := by
  unfold linearPenaltyThreshold
  by_cases hΛ_zero : Λ = 0
  · simp [hΛ_zero]
  · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ (Ne.symm hΛ_zero)
    have hη_half : 0 < η / 2 := by positivity
    simp [hΛ_zero, div_pos hη_half hΛ_pos]

theorem _root_.UniqueGames.ConstantRegime.linearPenalty_le_half_of_le_threshold {η Λ t : ℝ}
    (hη : 0 < η) (hΛ : 0 ≤ Λ)
    (ht : t ≤ linearPenaltyThreshold η Λ) :
    Λ * t ≤ η / 2 := by
  unfold linearPenaltyThreshold at ht
  by_cases hΛ_zero : Λ = 0
  · subst Λ
    have hη_half_nonneg : 0 ≤ η / 2 := by positivity
    simpa using hη_half_nonneg
  · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ (Ne.symm hΛ_zero)
    have ht' : t ≤ (η / 2) / Λ := by
      simpa [hΛ_zero] using ht
    have hmul : Λ * t ≤ Λ * ((η / 2) / Λ) :=
      mul_le_mul_of_nonneg_left ht' hΛ
    have hright : Λ * ((η / 2) / Λ) = η / 2 := by
      field_simp [ne_of_gt hΛ_pos]
    simpa [hright] using hmul

/--
Linear two-endpoint product-invariance implies the Mossel product-overlap
soundness surface.

The proof uses the approximate-mean replacement theorem with error split
`η/4 + η/4`, giving the Borell partition benchmark with `η/2`, and then
chooses the product-overlap threshold so that the remaining linear penalty is
at most `η/2`.
-/
theorem _root_.UniqueGames.ConstantRegime.partitionProductOverlapSoundness_of_linearProductInvarianceWithMeanError
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ)
    (hη : 0 < η) :
    PartitionProductOverlapSoundnessQary q ρ
      ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) := by
  let eps : ℝ := η / 4
  have heps : 0 < eps := by
    unfold eps
    positivity
  rcases H (epsMean := eps) (epsReplace := eps) heps heps with
    ⟨L, Λ, δ, _hδ, ⟨Hlin⟩, hΛ⟩
  have hprod :
      LongCodeProductInfluenceModulusLocalBound q ρ
        (longCodeBorellPartitionBenchmark q ρ (eps + eps))
        (fun t : ℝ => Λ * t) L :=
    productModulusLocalBound_of_twoEndpointProductInvarianceWithMeanError
      (q := q) (ρ := ρ) (epsMean := eps) (epsReplace := eps)
      (Phi := fun t : ℝ => Λ * t) (L := L) (δ := δ) Hlin
  refine ⟨L, linearPenaltyThreshold η Λ,
    linearPenaltyThreshold_pos hη hΛ, ?_⟩
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal hoverlap
  have hacc :=
    hprod π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hpenalty :
      Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 ≤ η / 2 :=
    linearPenalty_le_half_of_le_threshold hη hΛ hoverlap
  have hbench :
      longCodeBorellPartitionBenchmark q ρ (eps + eps) =
        (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2 := by
    unfold longCodeBorellPartitionBenchmark borelGamma eps
    ring
  calc
    longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
        ≤
      longCodeBorellPartitionBenchmark q ρ (eps + eps) +
        Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := hacc
    _ ≤ ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2) + η / 2 := by
      linarith
    _ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
      ring

end

end
end Invariance
