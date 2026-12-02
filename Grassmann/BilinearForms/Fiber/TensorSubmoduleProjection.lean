import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Tensor.RankOneWalkInverse
import Grassmann.BilinearForms.PartitionRank.Energy
import Grassmann.BilinearForms.PartitionRank.PacketKernel

/-! Actual tensor submodule projections and their physical conditional means. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms
open Classical
open scoped BigOperators

/-- Complete Fourier projection onto a literal frequency subspace. -/
def tensorSubmoduleProjection {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  ∑ d : H, tensorFourierCoeff f d.1 * tensorCharacter d.1 x

/-- The conditional mean of `f` on the physical annihilator coset through `x`.
Both averages are over the whole physical tensor space. -/
def tensorFiberDensity {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  Probability.avg (fun y => f y * tensorPacketKernelIndicator H (y + x)) /
    Probability.avg (fun y => tensorPacketKernelIndicator H (y + x))

/-- Exact signed Fourier-to-physical-kernel identity. -/
theorem tensorSubmoduleProjection_eq_kernel_avg {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection H f x = (Fintype.card H : ℝ) *
      Probability.avg (fun y => f y * tensorPacketKernelIndicator H (y + x)) := by
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum (y : TensorSpace p q r) :
      (∑ d : H, tensorCharacter d.1 (y + x)) =
        (Fintype.card H : ℝ) * tensorPacketKernelIndicator H (y + x) := by
    have h := avg_tensorCharacter_submodule H (y + x)
    unfold Probability.avg at h
    exact (div_eq_iff hcard).mp h |>.trans (mul_comm _ _)
  unfold tensorSubmoduleProjection
  simp_rw [tensorFourierCoeff_eq_avg_mul_character]
  calc
    _ = ∑ d : H, Probability.avg (fun y =>
        f y * tensorCharacter d.1 (y + x)) := by
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [tensorCharacter_add]
      unfold Probability.avg
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      apply congrArg (fun z : ℝ => z / Fintype.card (TensorSpace p q r))
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = Probability.avg (fun y => f y * ∑ d : H, tensorCharacter d.1 (y + x)) := by
      rw [← Probability.avg_sum_comm]
      congr 1
      funext y
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [hsum, ← mul_assoc]
      rw [show (fun y => f y * (Fintype.card H : ℝ) *
          tensorPacketKernelIndicator H (y + x)) =
          fun y => (Fintype.card H : ℝ) *
            (f y * tensorPacketKernelIndicator H (y + x)) by
        funext y
        ring]
      rw [Probability.avg_mul_left]

/-- The constant function is preserved by every complete frequency projection. -/
theorem tensorSubmoduleProjection_one {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (x : TensorSpace p q r) :
    tensorSubmoduleProjection H (fun _ => 1) x = 1 := by
  have hc (d : TensorSpace p q r) :
      tensorFourierCoeff (fun _ => 1) d = if d = 0 then 1 else 0 := by
    unfold tensorFourierCoeff matrixFourierCoeff
    have h := avg_matrixCharacter_mul_matrixCharacter
      (tensorFlattenUV p q r d) 0
    simp only [matrixCharacter_zero, mul_one] at h
    simp only [one_mul]
    rw [h]
    congr 1
    apply propext
    change (tensorFlattenUV p q r d = tensorFlattenUV p q r 0) ↔ d = 0
    exact (tensorFlattenUV p q r).injective.eq_iff
  unfold tensorSubmoduleProjection
  simp_rw [hc]
  rw [Finset.sum_eq_single (0 : H)]
  · simp [tensorCharacter]
  · intro d _ hd
    have hd' : d.1 ≠ 0 := by
      intro h
      apply hd
      exact Subtype.ext h
    simp [hd']
  · simp

/-- The physical annihilator coset has exactly reciprocal subspace density. -/
theorem avg_tensorPacketKernelIndicator_translate {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (x : TensorSpace p q r) :
    Probability.avg (fun y => tensorPacketKernelIndicator H (y + x)) =
      1 / (Fintype.card H : ℝ) := by
  have h := tensorSubmoduleProjection_eq_kernel_avg H (fun _ => 1) x
  rw [tensorSubmoduleProjection_one] at h
  simp only [one_mul] at h
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply (eq_div_iff hcard).2
  rw [mul_comm]
  exact h.symm

/-- A complete Fourier projection is exactly the actual physical fiber mean. -/
theorem tensorSubmoduleProjection_eq_fiberDensity {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection H f x = tensorFiberDensity H f x := by
  rw [tensorSubmoduleProjection_eq_kernel_avg, tensorFiberDensity,
    avg_tensorPacketKernelIndicator_translate]
  simp [div_eq_mul_inv, mul_comm]

/-- Nonnegative input has nonnegative complete submodule projection. -/
theorem tensorSubmoduleProjection_nonneg {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (hf : ∀ y, 0 ≤ f y) (x : TensorSpace p q r) :
    0 ≤ tensorSubmoduleProjection H f x := by
  rw [tensorSubmoduleProjection_eq_kernel_avg]
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Probability.avg_nonneg
  intro y
  exact mul_nonneg (hf y) (by unfold tensorPacketKernelIndicator; split <;> norm_num)

/-- Complete projection preserves a pointwise upper bound through its actual
nonnegative normalized conditional kernel. -/
theorem tensorSubmoduleProjection_le_const {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (c : ℝ) (hf : ∀ y, f y ≤ c) (x : TensorSpace p q r) :
    tensorSubmoduleProjection H f x ≤ c := by
  rw [tensorSubmoduleProjection_eq_kernel_avg]
  calc
    _ ≤ (Fintype.card H : ℝ) *
        Probability.avg (fun y => c * tensorPacketKernelIndicator H (y + x)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Probability.avg_le_avg
      intro y
      apply mul_le_mul_of_nonneg_right (hf y)
      unfold tensorPacketKernelIndicator
      split <;> norm_num
    _ = c := by
      rw [Probability.avg_mul_left, avg_tensorPacketKernelIndicator_translate]
      have hcard : (Fintype.card H : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      field_simp

/-- Signed modulation is dominated by the genuine nonnegative conditional
mean. This keeps the affine packet's character until after conditioning. -/
theorem abs_tensorSubmoduleProjection_modulation_le {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (hf : ∀ y, 0 ≤ f y) (a x : TensorSpace p q r) :
    |tensorSubmoduleProjection H (fun y => f y * tensorCharacter a y) x| ≤
      tensorSubmoduleProjection H f x := by
  rw [tensorSubmoduleProjection_eq_kernel_avg, tensorSubmoduleProjection_eq_kernel_avg,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ Probability.avg (fun y => |f y * tensorCharacter a y *
        tensorPacketKernelIndicator H (y + x)|) := Probability.abs_avg_le_avg_abs _
    _ = _ := by
      apply Probability.avg_eq_of_const
      intro y
      have hchar : |tensorCharacter a y| = 1 := by
        apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
        simp [tensorCharacter]
      have hk : 0 ≤ tensorPacketKernelIndicator H (y + x) := by
        unfold tensorPacketKernelIndicator
        split <;> norm_num
      rw [abs_mul, abs_mul, abs_of_nonneg (hf y), hchar, mul_one,
        abs_of_nonneg hk]

end Grassmann.BilinearForms
