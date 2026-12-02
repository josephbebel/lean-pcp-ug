import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Filter.RankCutoffParameterized
import Grassmann.BilinearForms.Fiber.Fourier.LowRConditionalOrthogonality
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripOutput

/-! Actual elevated-cutoff Fourier support and retained correlation. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The literal parameterized multiplier acting on a finite frequency set. -/
def elevatedSoftTensorProjection {p q r : ℕ} (d : ℕ)
    (Gamma : Finset (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  ∑ A ∈ Gamma, tensorRankCutoffMultiplier d A * tensorFourierCoeff f A * tensorCharacter A x

/-- Orthogonality recovers the actual signed retained coefficient. -/
theorem tensorFourierCoeff_elevatedSoftTensorProjection {p q r : ℕ}
    (d : ℕ) (Gamma : Finset (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r) :
    tensorFourierCoeff (elevatedSoftTensorProjection d Gamma f) A =
      if A ∈ Gamma then tensorRankCutoffMultiplier d A * tensorFourierCoeff f A else 0 := by
  have hchar (B : TensorSpace p q r) :
      tensorFourierCoeff (tensorCharacter B) A = if B = A then 1 else 0 := by
    unfold tensorFourierCoeff tensorCharacter
    simp [matrixFourierCoeff_character]
  rw [show elevatedSoftTensorProjection d Gamma f = fun x =>
      ∑ B : TensorSpace p q r,
        (if B ∈ Gamma then tensorRankCutoffMultiplier d B * tensorFourierCoeff f B else 0) *
          tensorCharacter B x by
    funext x
    simp [elevatedSoftTensorProjection]]
  rw [tensorFourierCoeff_sum]
  simp only [tensorFourierCoeff_const_mul, hchar]
  simp

/-- The actual softened centered strip has no coefficient at any low rank. -/
theorem elevatedSoftCentered_coefficient_ne_zero_support {p q r : ℕ}
    (d : ℕ) (a : NonzeroVector p) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r)
    (h : tensorFourierCoeff (elevatedSoftTensorProjection d Finset.univ
      (tensorCenteredStripProjection a b f)) A ≠ 0) :
    A ∈ tensorStrip a.val b.val ∧
      d < (tensorFlattenU p q r A).rank ∧ d < (tensorFlattenV p q r A).rank ∧
      d < (tensorFlattenUV p q r A).rank := by
  rw [tensorFourierCoeff_elevatedSoftTensorProjection] at h
  simp only [Finset.mem_univ, ite_true] at h
  have hm := (mul_ne_zero_iff.mp h).1
  have hc := (mul_ne_zero_iff.mp h).2
  rw [tensorFourierCoeff_centeredStrip] at hc
  have hs : A ∈ tensorStrip a.val 0 ⊔ tensorStrip 0 b.val := by
    by_contra hn
    simp [hn] at hc
  rw [tensorStrip_sup_axes] at hs
  refine ⟨hs, ?_, ?_, ?_⟩
  · by_contra hn
    exact hm (tensorRankCutoffMultiplier_low d A (Or.inl (Nat.le_of_not_gt hn)))
  · by_contra hn
    exact hm (tensorRankCutoffMultiplier_low d A (Or.inr (Or.inl (Nat.le_of_not_gt hn))))
  · by_contra hn
    exact hm (tensorRankCutoffMultiplier_low d A (Or.inr (Or.inr (Nat.le_of_not_gt hn))))

/-- Corollary 2.2: the exact cutoff kills both removed axes, so the complete
strip and its centered residual give the same actual softened function. -/
theorem elevatedSoftTensorProjection_complete_eq_centered {p q r : ℕ}
    (d : ℕ) (hd : 1 ≤ d) (a : NonzeroVector p) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) :
    elevatedSoftTensorProjection d Finset.univ
      (tensorSubmoduleProjection (tensorStrip a.val b.val) f) =
    elevatedSoftTensorProjection d Finset.univ (tensorCenteredStripProjection a b f) := by
  funext x
  unfold elevatedSoftTensorProjection
  apply Finset.sum_congr rfl
  intro A _
  rw [tensorFourierCoeff_tensorSubmoduleProjection,
    tensorFourierCoeff_centeredStrip, tensorStrip_sup_axes]
  by_cases hU : A ∈ tensorStrip a.val 0
  · have hm : tensorRankCutoffMultiplier d A = 0 := by
      obtain ⟨D, rfl⟩ := (mem_tensorStrip_row_iff _ _).mp hU
      apply tensorRankCutoffMultiplier_low
      left
      rw [tensorFlattenU_tensorOfU]
      exact (rank_outerProduct_le_one _ _).trans hd
    simp [hm]
  · by_cases hV : A ∈ tensorStrip 0 b.val
    · have hm : tensorRankCutoffMultiplier d A = 0 := by
        obtain ⟨D, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hV
        apply tensorRankCutoffMultiplier_low
        right; left
        rw [tensorFlattenV_tensorOfV]
        exact (rank_outerProduct_le_one _ _).trans hd
      simp [hm]
    · simp [hU, hV]

/-- The literal cutoff-five family has zero on the old transverse rank-three
obstruction block, for every original function. -/
theorem elevatedSoftTensorProjection_cutoff_five_lowR_zero {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hR : (tensorFlattenUV p q r X).rank ≤ 3) (hX : ¬ IsPartitionRankAtMostTwo X) :
    tensorFourierCoeff (fun x =>
      (∑ s : NonzeroVector p × NonzeroVector q,
        elevatedSoftTensorProjection 5 Finset.univ
          (tensorCenteredStripProjection s.1 s.2 f) x)^2) X = 0 := by
  apply tensorStrip_cutoff_five_lowR_rank_three_zero _ _ X hR hX
  intro s A h
  exact elevatedSoftCentered_coefficient_ne_zero_support 5 s.1 s.2 f A h

/-- Signed Fourier correlation is the positive weighted original energy. -/
theorem elevatedSoftTensorProjection_correlation {p q r : ℕ}
    (d : ℕ) (Gamma : Finset (TensorSpace p q r)) (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => f x * elevatedSoftTensorProjection d Gamma f x) =
      ∑ A ∈ Gamma, tensorRankCutoffMultiplier d A * tensorFourierCoeff f A ^ 2 := by
  unfold elevatedSoftTensorProjection
  simp_rw [Finset.mul_sum]
  have hsum (v : TensorSpace p q r → TensorSpace p q r → ℝ) :
      Probability.avg (fun x => ∑ A ∈ Gamma, v x A) = ∑ A ∈ Gamma, Probability.avg (fun x => v x A) := by
    unfold Probability.avg
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro A _
  calc
    _ = tensorRankCutoffMultiplier d A * tensorFourierCoeff f A *
        Probability.avg (fun x => f x * tensorCharacter A x) := by
      rw [← Probability.avg_mul_left]
      apply Probability.avg_eq_of_const
      intro x
      ring
    _ = _ := by rw [← tensorFourierCoeff_eq_avg_mul_character]; ring

/-- Theorem 2.3: retained energy forces a fourth moment through correlation,
with the uniform constant independent of the elevated cutoff. -/
theorem elevatedSoftTensorProjection_fourth_moment_ge {p q r : ℕ}
    (d : ℕ) (S : TensorSpace p q r → Bool) (Gamma : Finset (TensorSpace p q r))
    (hGamma : ∀ A ∈ Gamma, d < (tensorFlattenU p q r A).rank ∧
      d < (tensorFlattenV p q r A).rank ∧ d < (tensorFlattenUV p q r A).rank)
    (kappa : ℝ) (hkappa : 0 ≤ kappa) (hmu : 0 < Probability.avg (Probability.boolIndicator S))
    (henergy : kappa * Probability.avg (Probability.boolIndicator S) ≤
      ∑ A ∈ Gamma, tensorFourierCoeff (Probability.boolIndicator S) A ^ 2) :
    kappa ^ 4 / 64 ^ 4 * Probability.avg (Probability.boolIndicator S) ≤
      Probability.avg (fun x => elevatedSoftTensorProjection d Gamma (Probability.boolIndicator S) x ^ 4) := by
  have hc : (1 / 64 : ℝ) * (∑ A ∈ Gamma, tensorFourierCoeff (Probability.boolIndicator S) A ^ 2) ≤
      Probability.avg (fun x => Probability.boolIndicator S x *
        elevatedSoftTensorProjection d Gamma (Probability.boolIndicator S) x) := by
    rw [elevatedSoftTensorProjection_correlation, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A hA
    obtain ⟨hu, hv, hr⟩ := hGamma A hA
    exact mul_le_mul_of_nonneg_right
      (tensorRankCutoffMultiplier_high d A hu hv hr).1 (sq_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 1 / 64)
  have hret : (kappa / 64) * Probability.avg (Probability.boolIndicator S) ≤
      Probability.avg (fun x => Probability.boolIndicator S x *
        elevatedSoftTensorProjection d Gamma (Probability.boolIndicator S) x) := by linarith
  have h := Probability.kappa_pow_four_mul_density_le_avg_pow_four S
    (elevatedSoftTensorProjection d Gamma (Probability.boolIndicator S)) (kappa / 64)
    (by positivity) hmu hret
  rw [div_pow] at h
  exact h

end Grassmann.BilinearForms
