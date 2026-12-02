import Gaussian.Perimeter.Approximation.Superlevel
import Gaussian.Perimeter.Coarea.StrictStep
import Gaussian.Hermite.Approximants.HalfspaceGradient
import Gaussian.RobustBorell.Poincare.SideHermiteGrowth
import Gaussian.RobustBorell.Poincare.SideVtBasics
import Gaussian.RobustBorell.Poincare.SideHermiteVt
import Gaussian.BakryLedoux.Growth.Polynomial
import Gaussian.Hermite.Expansion.DerivativeCoeff

/-!
# Hermite coefficient bookkeeping for smooth strict-superlevel approximants

To apply the Hermite/Poincare lemma `Gaussian.poincare_gradient_correlated` to the concrete smooth-step
approximants

* `BV.superlevelApprox u t k` (strict superlevel `{u > t}`)

we need the two integration-by-parts bookkeeping identities from `Gaussian.Hermite.Expansion.DerivativeCoeff`:

* `expectedGradient f i = hermiteCoeff f (unitMultiIndex i)`
* `hermiteCoeff (∂ᵢ f) α = sqrt(α i + 1) * hermiteCoeff f (addUnit α i)`

This file provides the corresponding hypotheses for `superlevelApprox` by proving the required
polynomial-growth bounds from the chain rule identity
`gradient'_oneSidedSmoothStep_sub`.

No set-level wrapper statements live here.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma superlevelApprox_contDiff
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (superlevelApprox (n := n) u t k) := by
  have hΦ : ContDiff ℝ 1 (oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)) :=
    contDiff_oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)
  have hv : ContDiff ℝ 1 (fun x : Rn(n) => u x - t) := hu_smooth.sub contDiff_const
  exact hΦ.comp hv

lemma superlevelApprox_growth
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n), ‖superlevelApprox (n := n) u t k x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
  intro x
  have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
    (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
  have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
    (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
  have : ‖superlevelApprox (n := n) u t k x‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  simpa using (this.trans (by simp))

/--
Coordinate gradient-growth bound for `superlevelApprox`, assuming a coordinate gradient-growth bound
for `u`.
-/
lemma superlevelApprox_grad_has_poly_growth_of_grad_has_poly_growth
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i : Fin n, ∀ x : Rn(n),
        ‖gradient' (superlevelApprox (n := n) u t k) x i‖ ≤ C * (1 + ‖x‖ ^ m) := by
  classical
  rcases hu_grad_growth with ⟨C0, m0, hC0, hm0, h0⟩
  rcases abs_oneSidedKernel_le_bound (ε := epsSeq k) (epsSeq_pos k) with ⟨M, hM0, hM⟩
  refine ⟨(M + 1) * C0, m0, ?_, hm0, ?_⟩
  · have hM1 : 0 < M + 1 := by linarith
    exact mul_pos hM1 hC0
  intro i x
  have hgrad :
      gradient' (superlevelApprox (n := n) u t k) x i =
        oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - t) * gradient' u x i := by
    exact gradient'_oneSidedSmoothStep_sub (n := n) (u := u) (t := t) (ε := epsSeq k)
      (hε := epsSeq_pos k) hu_smooth x i
  have hkernel : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - t)| ≤ M := hM _
  calc
    ‖gradient' (superlevelApprox (n := n) u t k) x i‖
        = ‖oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - t) * gradient' u x i‖ := by
              simp [hgrad]
    _ = |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - t)| * ‖gradient' u x i‖ := by
          simp [norm_mul]
    _ ≤ (M + 1) * (C0 * (1 + ‖x‖ ^ m0)) := by
          have hMle : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - t)| ≤ M + 1 := by
            exact le_trans hkernel (by linarith)
          have h0' : ‖gradient' u x i‖ ≤ C0 * (1 + ‖x‖ ^ m0) := h0 i x
          exact mul_le_mul hMle h0' (norm_nonneg _) (by linarith)
    _ = ((M + 1) * C0) * (1 + ‖x‖ ^ m0) := by ring

lemma superlevelApprox_fderiv_growth_of_grad_has_poly_growth
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n), ‖fderiv ℝ (superlevelApprox (n := n) u t k) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  have hsmooth : ContDiff ℝ 1 (superlevelApprox (n := n) u t k) :=
    superlevelApprox_contDiff (n := n) (u := u) (t := t) (k := k) hu_smooth
  rcases superlevelApprox_grad_has_poly_growth_of_grad_has_poly_growth (n := n)
      (u := u) (t := t) (k := k) (hu_smooth := hu_smooth) hu_grad_growth with
    ⟨C, m, hC, hm, hgrad⟩
  -- Convert coordinate gradient bounds into an `fderiv` bound.
  refine ⟨(n.succ : ℝ) * C, m, mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) hC, hm, ?_⟩
  intro x
  have hfderiv0 :
      ‖fderiv ℝ (superlevelApprox (n := n) u t k) x‖ ≤
        (n : ℝ) * C * (1 + ‖x‖ ^ m) :=
    OrnsteinUhlenbeck.norm_fderiv_le_of_forall_norm_gradient_le (n := n)
      (g := superlevelApprox (n := n) u t k) hsmooth (C := C) (m := m)
      (by
        intro i y
        exact hgrad i y) x
  have hn : (n : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.le_succ n
  have hfac : 0 ≤ C * (1 + ‖x‖ ^ m) := by
    have : 0 ≤ 1 + ‖x‖ ^ m := by
      have : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
      linarith
    exact mul_nonneg hC.le this
  have hn' :
      (n : ℝ) * (C * (1 + ‖x‖ ^ m)) ≤ (n.succ : ℝ) * (C * (1 + ‖x‖ ^ m)) :=
    mul_le_mul_of_nonneg_right hn hfac
  -- massage into the desired shape
  have : ‖fderiv ℝ (superlevelApprox (n := n) u t k) x‖ ≤
      (n.succ : ℝ) * C * (1 + ‖x‖ ^ m) := by
    have : ‖fderiv ℝ (superlevelApprox (n := n) u t k) x‖ ≤ (n : ℝ) * (C * (1 + ‖x‖ ^ m)) := by
      simpa [mul_assoc] using hfderiv0
    exact this.trans (by simpa [mul_assoc] using hn')
  simpa [mul_assoc] using this

theorem superlevelApprox_expectedGradient_eq_hermiteCoeff_unitMultiIndex
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) (i : Fin n)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m)) :
    expectedGradient (n := n) (superlevelApprox (n := n) u t k) i =
      hermiteCoeff (n := n) (superlevelApprox (n := n) u t k) (unitMultiIndex (n := n) i) := by
  have hsmooth : ContDiff ℝ 1 (superlevelApprox (n := n) u t k) :=
    superlevelApprox_contDiff (n := n) (u := u) (t := t) (k := k) hu_smooth
  have hgrowth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x : Rn(n), ‖superlevelApprox (n := n) u t k x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    superlevelApprox_growth (n := n) (u := u) (t := t) (k := k)
  have hfderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x : Rn(n), ‖fderiv ℝ (superlevelApprox (n := n) u t k) x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    superlevelApprox_fderiv_growth_of_grad_has_poly_growth (n := n)
      (u := u) (t := t) (k := k) (hu_smooth := hu_smooth) hu_grad_growth
  simpa using
    (Gaussian.Hermite.expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n)
      (f := superlevelApprox (n := n) u t k) (i := i)
      (hf_smooth := hsmooth) (hf_growth := hgrowth) (hf_fderiv_growth := hfderiv_growth))
end BV

end

end Gaussian
