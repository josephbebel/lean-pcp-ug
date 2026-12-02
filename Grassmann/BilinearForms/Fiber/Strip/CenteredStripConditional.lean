import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Fourier.ConditionalBessel
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripGeometry
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripOutput

/-! The complete rank-one baseline and actual centered-strip row bound. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The complete Q-flattening rank-one projection, including its constant mode. -/
def tensorColumnRankOneProjection {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  Probability.avg f + ∑ b : NonzeroVector q,
    (tensorSubmoduleProjection (tensorStrip 0 b.val) f x - Probability.avg f)

/-- Scalar multiplication passes through the actual conditional projection. -/
theorem tensorSubmoduleProjection_const_mul {p q r : ℕ}
    (R : Submodule F2 (TensorSpace p q r)) (c : ℝ)
    (f : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection R (fun y => c * f y) x =
      c * tensorSubmoduleProjection R f x := by
  simp only [tensorSubmoduleProjection, tensorFourierCoeff_const_mul, mul_assoc,
    Finset.mul_sum]

/-- Conditioning preserves the actual constant baseline. -/
theorem tensorSubmoduleProjection_const {p q r : ℕ}
    (R : Submodule F2 (TensorSpace p q r)) (c : ℝ) (x) :
    tensorSubmoduleProjection R (fun _ => c) x = c := by
  have h := tensorSubmoduleProjection_const_mul R c (fun _ => 1) x
  simp only [mul_one, tensorSubmoduleProjection_one] at h
  exact h

/-- CSF equation (D): off-column terms cancel inside the complete baseline. -/
theorem tensorColumnRankOneProjection_baseline {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (x) :
    tensorSubmoduleProjection (tensorStrip a.val b.val) (tensorColumnRankOneProjection f) x -
      tensorSubmoduleProjection (tensorStrip a.val 0) (tensorColumnRankOneProjection f) x =
    tensorSubmoduleProjection (tensorStrip 0 b.val) f x -
      tensorSubmoduleProjection (tensorStrip a.val 0 ⊓ tensorStrip 0 b.val) f x := by
  unfold tensorColumnRankOneProjection
  rw [tensorSubmoduleProjection_add, tensorSubmoduleProjection_add,
    tensorSubmoduleProjection_sum, tensorSubmoduleProjection_sum]
  simp only [tensorSubmoduleProjection_sub, tensorSubmoduleProjection_const,
    tensorSubmoduleProjection_inter, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single b]
  · have hC : tensorStrip (p := p) (r := r) 0 b.val ≤ tensorStrip a.val b.val := by
      rw [← tensorStrip_sup_axes a.val b.val]
      exact le_sup_right
    rw [inf_eq_right.mpr hC]
    ring
  · intro b' _ hb'
    rw [tensorStrip_inf_other_column a.val b b' (Ne.symm hb')]
    ring
  · simp

/-- The actual nonnegative conditional kernel preserves pointwise order. -/
theorem tensorSubmoduleProjection_mono {p q r : ℕ}
    (R : Submodule F2 (TensorSpace p q r)) (f g : TensorSpace p q r → ℝ)
    (hfg : ∀ y, f y ≤ g y) (x) :
    tensorSubmoduleProjection R f x ≤ tensorSubmoduleProjection R g x := by
  simp only [tensorSubmoduleProjection_eq_kernel_avg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Probability.avg_le_avg
  intro y
  apply mul_le_mul_of_nonneg_right (hfg y)
  unfold tensorPacketKernelIndicator
  split <;> norm_num

/-- CSF equation (E), with the actual indicator bound and no geometric output
hypotheses: the complete row is conditioned before being charged. -/
theorem tensorCenteredRowEnergy_le_conditional_rankOne {p q r : ℕ}
    (a : NonzeroVector p) (f : TensorSpace p q r → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x) :
    tensorCenteredRowEnergy a f x ≤
      2 * tensorSubmoduleProjection (tensorStrip a.val 0) f x +
      2 * tensorSubmoduleProjection (tensorStrip a.val 0)
        (fun y => tensorColumnRankOneProjection f y ^ 2) x := by
  let R : Submodule F2 (TensorSpace p q r) := tensorStrip a.val 0
  let S (b : NonzeroVector q) : Submodule F2 (TensorSpace p q r) := tensorStrip a.val b.val
  let h (b : NonzeroVector q) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (S b) f y - tensorSubmoduleProjection R f y
  let l (b : NonzeroVector q) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (S b) (tensorColumnRankOneProjection f) y -
      tensorSubmoduleProjection R (tensorColumnRankOneProjection f) y
  have hRS (b) : R ≤ S b := by
    dsimp [R, S]
    rw [← tensorStrip_sup_axes a.val b.val]
    exact le_sup_left
  have hinter (b b') (hbb' : b ≠ b') : S b ⊓ S b' = R :=
    tensorStrip_inf_same_left a.val b b' hbb'
  have hbf := tensorSubmoduleProjection_conditional_bessel R S hRS hinter f x
  have hbq := tensorSubmoduleProjection_conditional_bessel R S hRS hinter
    (tensorColumnRankOneProjection f) x
  have hk (b) (y) : tensorCenteredStripProjection a b f y = h b y - l b y := by
    dsimp [h, l, S, R]
    rw [tensorColumnRankOneProjection_baseline]
    unfold tensorCenteredStripProjection
    rw [tensorMixedFamilyProjection_eq, tensorStrip_sup_axes]
    ring
  have hpoint (y) : (∑ b : NonzeroVector q, tensorCenteredStripProjection a b f y ^ 2) ≤
      2 * (∑ b, h b y ^ 2) + 2 * (∑ b, l b y ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    rw [hk]
    nlinarith only [sq_nonneg (h b y + l b y)]
  have hp := tensorSubmoduleProjection_mono R _ _ hpoint x
  simp only [tensorSubmoduleProjection_add, tensorSubmoduleProjection_const_mul,
    tensorSubmoduleProjection_sum] at hp
  have hpf := tensorSubmoduleProjection_mono R (fun y => f y ^ 2) f
    (fun y => by nlinarith only [(hf y).1, (hf y).2]) x
  change (∑ b, tensorSubmoduleProjection R (fun y => h b y ^ 2) x) ≤
    tensorSubmoduleProjection R (fun y => f y ^ 2) x -
      (tensorSubmoduleProjection R f x) ^ 2 at hbf
  change (∑ b, tensorSubmoduleProjection R (fun y => l b y ^ 2) x) ≤
    tensorSubmoduleProjection R (fun y => tensorColumnRankOneProjection f y ^ 2) x -
      (tensorSubmoduleProjection R (tensorColumnRankOneProjection f) x) ^ 2 at hbq
  change tensorSubmoduleProjection R
    (fun y => ∑ b, tensorCenteredStripProjection a b f y ^ 2) x ≤ _
  rw [tensorSubmoduleProjection_sum]
  nlinarith only [hp, hbf, hbq, hpf, sq_nonneg (tensorSubmoduleProjection R f x),
    sq_nonneg (tensorSubmoduleProjection R (tensorColumnRankOneProjection f) x)]

end Grassmann.BilinearForms
