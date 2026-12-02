import Gaussian.Hermite.Approximants.HalfspaceBasics
import Gaussian.Hermite.Multi.ApproximantGrowth

namespace Gaussian

open GaussianBV

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma halfspaceApprox_mul_hermiteMulti_has_poly_growth
    (a : Fin n → ℝ) (b : ℝ) (k : ℕ) (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n),
        ‖halfspaceApprox (n := n) a b k x * hermiteMulti (n := n) α x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  have hA_bound : ∀ x : Rn(n), ‖halfspaceApprox (n := n) a b k x‖ ≤ 1 := by
    intro x
    have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
    have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  exact boundedApproximant_mul_hermiteMulti_has_poly_growth (n := n)
    (A := halfspaceApprox (n := n) a b k) (α := α) hA_bound

/--
Polynomial growth for the Frechet derivative of `x ↦ halfspaceApprox(x) * H_α(x)`.

This is the input needed to apply `Gaussian.Hermite.hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit`.
-/
lemma fderiv_halfspaceApprox_mul_hermiteMulti_has_poly_growth
    (a : Fin n → ℝ) (b : ℝ) (k : ℕ) (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n),
        ‖fderiv ℝ (fun z : Rn(n) => halfspaceApprox (n := n) a b k z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  classical
  have hsmoothA : ContDiff ℝ 1 (halfspaceApprox (n := n) a b k) :=
    halfspaceApprox_contDiff (n := n) (a := a) (b := b) (k := k)
  have hA_bound : ∀ x : Rn(n), ‖halfspaceApprox (n := n) a b k x‖ ≤ 1 := by
    intro x
    have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
    have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
      (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  have hA_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n),
          ‖gradient' (halfspaceApprox (n := n) a b k) x i‖ ≤ C * (1 + ‖x‖ ^ m) := by
    rcases abs_oneSidedKernel_le_bound (ε := epsSeq k) (hε := epsSeq_pos k) with ⟨M, hM0, hM⟩
    let CA : ℝ := (M + 1) * ((∑ i : Fin n, |a i|) + 1)
    have hCA_pos : 0 < CA := by
      have hM1 : 0 < M + 1 := by linarith [hM0]
      have hsum : 0 < (∑ i : Fin n, |a i|) + 1 := by
        have : 0 ≤ (∑ i : Fin n, |a i|) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      exact mul_pos hM1 hsum
    refine ⟨CA, 0, hCA_pos, by norm_num, ?_⟩
    intro i x
    let u : Rn(n) → ℝ := fun x : Rn(n) => ∑ i : Fin n, a i * x i
    have hu_smooth : ContDiff ℝ 1 u := by
      refine contDiff_finset_sum (n := n) Finset.univ (fun i x => a i * x i) ?_
      intro j _hj
      have hcoord : ContDiff ℝ 1 (fun x : Rn(n) => x j) := by
        simpa using (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (n := (1 : WithTop ℕ∞)) j)
      simpa [mul_comm, mul_left_comm, mul_assoc] using (contDiff_const.mul hcoord)
    have hgrad :
        gradient' (halfspaceApprox (n := n) a b k) x i =
          oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - b) * a i := by
      have h0 :
          gradient' (fun x : Rn(n) =>
              oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) (u x - b)) x i =
            oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - b) * gradient' u x i := by
        simpa using
          (gradient'_oneSidedSmoothStep_sub (n := n) (u := u) (t := b) (ε := epsSeq k)
            (hε := epsSeq_pos k) hu_smooth x i)
      have hu_grad : gradient' u x i = a i := by
        simpa [u] using (gradient'_linearForm (n := n) (a := a) (x := x) (i := i))
      rw [← hu_grad]
      exact h0
    have hk : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - b)| ≤ M := hM _
    have hk' : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - b)| ≤ M + 1 :=
      le_trans hk (by linarith)
    have ha : |a i| ≤ (∑ j : Fin n, |a j|) + 1 := by
      have ha' : |a i| ≤ ∑ j : Fin n, |a j| := by
        simpa using (Finset.single_le_sum (f := fun j : Fin n => |a j|)
          (fun j _ => abs_nonneg (a j)) (by simp : i ∈ (Finset.univ : Finset (Fin n))))
      linarith
    calc
      ‖gradient' (halfspaceApprox (n := n) a b k) x i‖
          = |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - b)| * |a i| := by
              simp [hgrad, norm_mul]
      _ ≤ (M + 1) * ((∑ j : Fin n, |a j|) + 1) := by
            exact mul_le_mul hk' ha (abs_nonneg _) (by linarith)
      _ ≤ CA * (1 + ‖x‖ ^ (0 : ℝ)) := by
            have hCA0 : 0 ≤ CA := hCA_pos.le
            have : (M + 1) * ((∑ j : Fin n, |a j|) + 1) ≤ CA * (1 + (1 : ℝ)) := by
              simpa [CA, mul_assoc, mul_left_comm, mul_comm] using
                (show CA ≤ CA * (1 + (1 : ℝ)) by nlinarith [hCA0])
            simpa [pow_zero] using this
  exact fderiv_boundedApproximant_mul_hermiteMulti_has_poly_growth_of_grad_has_poly_growth
    (n := n) (A := halfspaceApprox (n := n) a b k) (α := α)
    (hA_smooth := hsmoothA) (hA_bound := hA_bound) (hA_grad_growth := hA_grad_growth)


end BV

end

end Gaussian
