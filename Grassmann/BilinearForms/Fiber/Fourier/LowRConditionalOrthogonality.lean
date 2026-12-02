import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Strip.TransverseStripRankSeparation
import Grassmann.BilinearForms.Fiber.Fourier.RepeatedTransverseRankSeparation
import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct

/-! Theorems 3.2--3.3: transverse off-diagonal vanishing before squaring. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Every off-diagonal product coefficient vanishes below the transverse
threshold. The support assumptions are exactly those of Theorem 3.2. -/
theorem tensorStrip_offDiagonal_lowR_coefficient_zero {p q r d t : ℕ}
    (g : NonzeroVector p × NonzeroVector q → TensorSpace p q r → ℝ)
    (hsupport : ∀ s A, tensorFourierCoeff (g s) A ≠ 0 →
      A ∈ tensorStrip s.1.val s.2.val ∧
      d < (tensorFlattenU p q r A).rank ∧
      d < (tensorFlattenV p q r A).rank ∧
      d < (tensorFlattenUV p q r A).rank)
    (hdt : t + 2 ≤ d) (s s' : NonzeroVector p × NonzeroVector q)
    (hne : s ≠ s') (X : TensorSpace p q r)
    (hX : (tensorFlattenUV p q r X).rank ≤ t) :
    tensorFourierCoeff (fun x => g s x * g s' x) X = 0 := by
  rw [tensorFourierCoeff_mul]
  apply Finset.sum_eq_zero
  intro A _
  by_contra hn
  obtain ⟨hA, hp, hq, hr⟩ := hsupport s A (mul_ne_zero_iff.mp hn).1
  obtain ⟨hA', _⟩ := hsupport s' (A + X) (mul_ne_zero_iff.mp hn).2
  have hx : A + (A + X) = X := by
    ext i j k
    simp only [Pi.add_apply, ← add_assoc, f2_add_self, zero_add]
  by_cases ha : s.1 = s'.1
  · have hb : s.2 ≠ s'.2 := fun hb => hne (Prod.ext ha hb)
    rw [← ha] at hA'
    have hh := tensorStrip_same_left_rankP_le s.1 s.2 s'.2 hb A (A + X) hA hA'
    rw [hx] at hh
    omega
  · by_cases hb : s.2 = s'.2
    · rw [← hb] at hA'
      have hh := tensorStrip_same_right_rankQ_le s.1 s'.1 s.2 ha A (A + X) hA hA'
      rw [hx] at hh
      omega
    · have hh := tensor_distinctStrip_rankR_le_sum_add_two
        s.1 s'.1 s.2 s'.2 ha hb A (A + X) hA hA'
      rw [hx] at hh
      omega

/-- The low-transverse coefficient of the intact square equals that of the
diagonal square function, with no Fourier absolute-value majorant. -/
theorem tensorStrip_lowR_square_coefficient_eq {p q r d t : ℕ}
    (g : NonzeroVector p × NonzeroVector q → TensorSpace p q r → ℝ)
    (hsupport : ∀ s A, tensorFourierCoeff (g s) A ≠ 0 →
      A ∈ tensorStrip s.1.val s.2.val ∧
      d < (tensorFlattenU p q r A).rank ∧
      d < (tensorFlattenV p q r A).rank ∧
      d < (tensorFlattenUV p q r A).rank)
    (hdt : t + 2 ≤ d) (X : TensorSpace p q r)
    (hX : (tensorFlattenUV p q r X).rank ≤ t) :
    tensorFourierCoeff (fun x => (∑ s, g s x)^2) X =
      tensorFourierCoeff (fun x => ∑ s, g s x ^ 2) X := by
  have hexpand : (fun x => (∑ s, g s x)^2) =
      (fun x => ∑ s, ∑ s', g s x * g s' x) := by
    funext x
    rw [pow_two, Finset.sum_mul_sum]
  rw [hexpand, tensorFourierCoeff_sum]
  simp_rw [tensorFourierCoeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single s]
  · congr 1
    funext x
    rw [pow_two]
  · intro s' _ hne
    exact tensorStrip_offDiagonal_lowR_coefficient_zero g hsupport hdt s s' hne.symm X hX
  · simp

/-- Parseval bounds all low-transverse outputs at once, after the exact
off-diagonal cancellation. No window-incidence factor occurs. -/
theorem tensorStrip_lowR_square_energy_le {p q r d t : ℕ}
    (g : NonzeroVector p × NonzeroVector q → TensorSpace p q r → ℝ)
    (hsupport : ∀ s A, tensorFourierCoeff (g s) A ≠ 0 →
      A ∈ tensorStrip s.1.val s.2.val ∧
      d < (tensorFlattenU p q r A).rank ∧
      d < (tensorFlattenV p q r A).rank ∧
      d < (tensorFlattenUV p q r A).rank)
    (hdt : t + 2 ≤ d) :
    (∑ X : TensorSpace p q r, if (tensorFlattenUV p q r X).rank ≤ t then
      tensorFourierCoeff (fun x => (∑ s, g s x)^2) X ^ 2 else 0) ≤
      Probability.avg (fun x => (∑ s, g s x ^ 2)^2) := by
  rw [tensorFourier_parseval]
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : (tensorFlattenUV p q r X).rank ≤ t
  · simp [hx, tensorStrip_lowR_square_coefficient_eq g hsupport hdt X hx]
  · simp [hx, sq_nonneg]

/-- A diagonal strip product cannot have an output of partition rank
greater than two. This is a support fact, before squaring coefficients. -/
theorem tensorStrip_diagonal_coefficient_zero {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (g : TensorSpace p q r → ℝ)
    (hsupport : ∀ A, tensorFourierCoeff g A ≠ 0 → A ∈ tensorStrip a.val b.val)
    (X : TensorSpace p q r) (hX : ¬ IsPartitionRankAtMostTwo X) :
    tensorFourierCoeff (fun x => g x ^ 2) X = 0 := by
  simp_rw [pow_two]
  rw [tensorFourierCoeff_mul]
  apply Finset.sum_eq_zero
  intro A _
  by_contra hn
  have ha := hsupport A (mul_ne_zero_iff.mp hn).1
  have hb := hsupport (A + X) (mul_ne_zero_iff.mp hn).2
  have hx : X ∈ tensorStrip a.val b.val := by
    have hh := (tensorStrip a.val b.val).add_mem ha hb
    have heq : A + (A + X) = X := by
      ext i j k
      simp only [Pi.add_apply, ← add_assoc, f2_add_self, zero_add]
    rw [heq] at hh
    exact hh
  obtain ⟨B, C, hc⟩ := hx
  exact hX ⟨tensorOfU a.val B, tensorOfV b.val C,
    Or.inl ⟨a.val, B, rfl⟩, Or.inr (Or.inl ⟨b.val, C, rfl⟩), hc⟩

/-- Theorem 3.3: above cutoff five, the entire transverse-rank-at-most-three
output block of partition rank greater than two vanishes exactly. -/
theorem tensorStrip_cutoff_five_lowR_rank_three_zero {p q r : ℕ}
    (g : NonzeroVector p × NonzeroVector q → TensorSpace p q r → ℝ)
    (hsupport : ∀ s A, tensorFourierCoeff (g s) A ≠ 0 →
      A ∈ tensorStrip s.1.val s.2.val ∧
      5 < (tensorFlattenU p q r A).rank ∧
      5 < (tensorFlattenV p q r A).rank ∧
      5 < (tensorFlattenUV p q r A).rank)
    (X : TensorSpace p q r) (hR : (tensorFlattenUV p q r X).rank ≤ 3)
    (hX : ¬ IsPartitionRankAtMostTwo X) :
    tensorFourierCoeff (fun x => (∑ s, g s x)^2) X = 0 := by
  rw [tensorStrip_lowR_square_coefficient_eq g hsupport (by omega) X hR,
    tensorFourierCoeff_sum]
  apply Finset.sum_eq_zero
  intro s _
  exact tensorStrip_diagonal_coefficient_zero s.1 s.2 (g s)
    (fun A h => (hsupport s A h).1) X hX

end Grassmann.BilinearForms
