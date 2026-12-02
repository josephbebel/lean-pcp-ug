import Gaussian.Perimeter.Approximation.Superlevel
import Gaussian.Perimeter.Coarea.StrictStep
import Gaussian.RobustBorell.Poincare.SideHermiteGrowth
import Gaussian.RobustBorell.Poincare.SideVtBasics
import Gaussian.RobustBorell.Poincare.SideHermiteVt
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.Hermite.Expansion.DerivativeCoeff

/-!
# Hermite coefficient bookkeeping for smooth halfspace approximants

The Section 6 GMT/Poincare argument for smooth-step halfspace approximants uses
two integration-by-parts identities from `Gaussian.Hermite.Expansion.DerivativeCoeff`:

* `expectedGradient f i = hermiteCoeff f (unitMultiIndex i)`
* `hermiteCoeff (∂ᵢ f) α = sqrt(α i + 1) * hermiteCoeff f (addUnit α i)`

This module bounds `BV.halfspaceApprox` and its first derivative, then
applies the first identity to identify its expected gradient with its degree-one
Hermite coefficient. Applying the second identity additionally requires growth
bounds for products with general Hermite polynomials and their derivatives.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma abs_oneSidedKernel_le_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |oneSidedKernel (ε := ε) hε s| ≤ M := by
  classical
  -- Bound on a compact set containing the support, plus `= 0` outside.
  set c : ℝ := ε / 2
  set r : ℝ := ε / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith [hε.le]
  have hsupp :
      Function.support (oneSidedKernel (ε := ε) hε) ⊆ Metric.closedBall c r := by
    intro s hs
    have : s ∈ Metric.ball c r := by
      simpa [c, r, support_oneSidedKernel (ε := ε) hε] using hs
    exact Metric.ball_subset_closedBall this
  have hcont : Continuous fun s : ℝ => |oneSidedKernel (ε := ε) hε s| := by
    simpa using (continuous_oneSidedKernel (ε := ε) hε).abs
  have hcompact : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  have hne : (Metric.closedBall c r).Nonempty := by
    refine ⟨c, ?_⟩
    simp [Metric.mem_closedBall, hr]
  rcases hcompact.exists_isMaxOn hne (hcont.continuousOn) with ⟨s0, hs0, hs0max⟩
  refine ⟨|oneSidedKernel (ε := ε) hε s0|, abs_nonneg _, ?_⟩
  intro s
  by_cases hs : s ∈ Metric.closedBall c r
  · exact hs0max hs
  · have hnot_supp : s ∉ Function.support (oneSidedKernel (ε := ε) hε) := by
      intro hsupp_s
      exact hs (hsupp hsupp_s)
    have hzero : oneSidedKernel (ε := ε) hε s = 0 := by
      simpa [Function.support] using hnot_supp
    simp [hzero]

lemma norm_fderiv_le_sqrt_n_mul_l2Norm_gradient' (f : Rn(n) → ℝ) (x : Rn(n))
    (hf : ContDiff ℝ 1 f) :
    ‖fderiv ℝ f x‖ ≤
      Real.sqrt n * l2Norm (n := n) (fun i => gradient' f x i) := by
  classical
  have hM0 :
      0 ≤ Real.sqrt n * l2Norm (n := n) (fun i => gradient' f x i) := by
    exact mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg (n := n) _)
  refine (ContinuousLinearMap.opNorm_le_iff (f := fderiv ℝ f x)
    (M := Real.sqrt n * l2Norm (n := n) (fun i => gradient' f x i)) hM0).2 ?_
  intro v
  have hsum :
      (∑ i : Fin n, gradient' f x i * v i) = fderiv ℝ f x v :=
    inner_gradient'_eq_fderiv (n := n) f hf x v
  have habs :
      ‖fderiv ℝ f x v‖ ≤
        l2Norm (n := n) (fun i => gradient' f x i) * l2Norm (n := n) v := by
    -- Reduce to the absolute-value estimate on `ℝ`.
    have :
        |fderiv ℝ f x v| ≤
          l2Norm (n := n) (fun i => gradient' f x i) * l2Norm (n := n) v := by
      -- Rewrite and apply the `l2Norm` Cauchy–Schwarz lemma from the BV layer.
      have hcs :
          |∑ i : Fin n, gradient' f x i * v i| ≤
            l2Norm (n := n) (fun i => gradient' f x i) * l2Norm (n := n) v := by
        simpa using
          (BV.abs_sum_mul_le_l2Norm_mul_l2Norm (n := n)
            (v := fun i => gradient' f x i) (w := v))
      have hsum' : fderiv ℝ f x v = ∑ i : Fin n, gradient' f x i * v i := by
        simpa using hsum.symm
      simpa [hsum'] using hcs
    simpa [Real.norm_eq_abs] using this
  have hv :
      l2Norm (n := n) v ≤ Real.sqrt n * ‖v‖ :=
    l2Norm_le_sqrt_card_mul_norm (n := n) v
  calc
    ‖fderiv ℝ f x v‖
        ≤ l2Norm (n := n) (fun i => gradient' f x i) * l2Norm (n := n) v := habs
    _ ≤ l2Norm (n := n) (fun i => gradient' f x i) * (Real.sqrt n * ‖v‖) := by
          exact mul_le_mul_of_nonneg_left hv (l2Norm_nonneg (n := n) _)
    _ = (Real.sqrt n * l2Norm (n := n) (fun i => gradient' f x i)) * ‖v‖ := by ring

lemma gradient'_linearForm (a : Fin n → ℝ) (x : Rn(n)) (i : Fin n) :
    gradient' (fun x : Rn(n) => ∑ j : Fin n, a j * x j) x i = a i := by
  classical
  -- Unfold `gradient'` and compute the 1D derivative in the updated coordinate.
  -- The function of `t` is affine: `t ↦ a i * t + const`.
  simp only [gradient']
  set g : ℝ → ℝ := fun t => (∑ j : Fin n, a j * (Function.update x i t) j)
  have hg :
      g = fun t =>
        a i * t + ((∑ j : Fin n, a j * x j) - a i * x i) := by
    funext t
    dsimp [g]
    -- Split out the `i` term.
    have hsplit :
        (∑ j : Fin n, a j * (Function.update x i t) j) =
          a i * (Function.update x i t) i +
            Finset.sum (Finset.univ.erase i) (fun j => a j * (Function.update x i t) j) := by
      exact (Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
        (f := fun j : Fin n => a j * (Function.update x i t) j) (Finset.mem_univ i)).symm
    rw [hsplit]
    -- Simplify the updated coordinate.
    have hi : Function.update x i t i = t := by simp [Function.update]
    rw [hi]
    -- On the erased part, the update is constant.
    have hrest :
        Finset.sum (Finset.univ.erase i) (fun j => a j * (Function.update x i t) j) =
          Finset.sum (Finset.univ.erase i) (fun j => a j * x j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update, hji]
    rw [hrest]
    -- Rewrite the erase-sum as total sum minus the `i` term.
    have hsum_erase :
        Finset.sum (Finset.univ.erase i) (fun j => a j * x j) =
          (∑ j : Fin n, a j * x j) - a i * x i := by
      exact (Finset.sum_erase_eq_sub (s := (Finset.univ : Finset (Fin n)))
        (f := fun j : Fin n => a j * x j) (Finset.mem_univ i))
    -- Finish.
    simp [hsum_erase, sub_eq_add_neg]
  have hderiv : deriv g (x i) = a i := by
    -- `g` is affine, so the derivative is the slope.
    rw [hg]
    have hlin : HasDerivAt (fun t : ℝ => a i * t) (a i) (x i) := by
      simpa using (hasDerivAt_const_mul (x := x i) (c := a i))
    simpa using (hlin.add_const ((∑ j : Fin n, a j * x j) - a i * x i)).deriv
  -- Convert `deriv` back to `fderiv ... 1`.
  simpa [g, Function.comp_def, fderiv_apply_one_eq_deriv] using hderiv

lemma halfspaceApprox_contDiff (a : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (halfspaceApprox (n := n) a b k) := by
  -- Smooth-step profile is `C^1`, composed with an affine map.
  have hΦ :
      ContDiff ℝ 1 (oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)) :=
    contDiff_oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)
  have hlin : ContDiff ℝ 1 (fun x : Rn(n) => (∑ i : Fin n, a i * x i) - b) := by
    -- finite sum of smooth coordinate projections
    classical
    have : ContDiff ℝ 1 (fun x : Rn(n) => ∑ i : Fin n, a i * x i) := by
      refine contDiff_finset_sum (n := n) Finset.univ (fun i x => a i * x i) ?_
      intro i hi
      have hcoord : ContDiff ℝ 1 (fun x : Rn(n) => x i) := by
        simpa using (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (n := (1 : WithTop ℕ∞)) i)
      simpa [mul_comm, mul_left_comm, mul_assoc] using (contDiff_const.mul hcoord)
    simpa using this.sub contDiff_const
  exact hΦ.comp hlin

lemma halfspaceApprox_growth (a : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n), ‖halfspaceApprox (n := n) a b k x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
  intro x
  have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
    (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
  have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
    (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
  have : ‖halfspaceApprox (n := n) a b k x‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  calc
    ‖halfspaceApprox (n := n) a b k x‖ ≤ 1 := this
    _ ≤ (1 : ℝ) * (1 + ‖x‖ ^ (0 : ℝ)) := by simp

/-!
## First-derivative growth

The smooth-step kernel has compact support and is uniformly bounded. Its chain
rule gives a uniform bound on the gradient of `halfspaceApprox`, and the operator
norm estimate converts this to polynomial growth with exponent zero.
-/

/-- Polynomial growth of the derivative map, with a uniform bound in the spatial variable. -/
lemma halfspaceApprox_fderiv_growth (a : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n), ‖fderiv ℝ (halfspaceApprox (n := n) a b k) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  -- We use a general estimate: `‖Df(x)‖ ≤ √n * l2Norm (∇'f(x))` for the sup norm on `Rn(n)`,
  -- then compute/bound `∇' (halfspaceApprox)` explicitly via the smooth-step chain rule.
  classical
  -- Uniform bound on the one-sided kernel.
  rcases abs_oneSidedKernel_le_bound (ε := epsSeq k) (hε := epsSeq_pos k) with ⟨M, hM0, hM⟩
  -- Choose `m = 0` and a positive `C`.
  refine ⟨1 + Real.sqrt n * M * l2Norm (n := n) a, 0, ?_, by norm_num, ?_⟩
  · have hX0 : 0 ≤ Real.sqrt n * M * l2Norm (n := n) a := by
      have h1 : 0 ≤ Real.sqrt n * M := mul_nonneg (Real.sqrt_nonneg _) hM0
      exact mul_nonneg h1 (l2Norm_nonneg (n := n) a)
    have h1 : (0 : ℝ) < 1 := by norm_num
    have hle : (1 : ℝ) ≤ 1 + Real.sqrt n * M * l2Norm (n := n) a :=
      le_add_of_nonneg_right hX0
    exact lt_of_lt_of_le h1 hle
  intro x
  have hsmooth : ContDiff ℝ 1 (halfspaceApprox (n := n) a b k) :=
    halfspaceApprox_contDiff (n := n) (a := a) (b := b) (k := k)
  have hDf :
      ‖fderiv ℝ (halfspaceApprox (n := n) a b k) x‖ ≤
        Real.sqrt n *
          l2Norm (n := n) (fun i => gradient' (halfspaceApprox (n := n) a b k) x i) :=
    norm_fderiv_le_sqrt_n_mul_l2Norm_gradient' (n := n)
      (f := halfspaceApprox (n := n) a b k) x hsmooth
  -- Compute the gradient and bound its `l2Norm`.
  have hgrad :
      l2Norm (n := n) (fun i => gradient' (halfspaceApprox (n := n) a b k) x i) ≤
        |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ i : Fin n, a i * x i) - b)| *
          l2Norm (n := n) a := by
    -- Use the strict-side chain rule lemma already in the BV layer.
    -- Here `u(x) = ∑ i, a i * x i` has constant gradient `a`.
    let u : Rn(n) → ℝ := fun x : Rn(n) => ∑ i : Fin n, a i * x i
    have hu_smooth : ContDiff ℝ 1 u := by
      classical
      refine contDiff_finset_sum (n := n) Finset.univ (fun i x => a i * x i) ?_
      intro i hi
      have hcoord : ContDiff ℝ 1 (fun x : Rn(n) => x i) := by
        simpa using (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (n := (1 : WithTop ℕ∞)) i)
      simpa [mul_comm, mul_left_comm, mul_assoc] using (contDiff_const.mul hcoord)
    have hl2 : l2Norm (n := n) (fun i => gradient' u x i) = l2Norm (n := n) a := by
      classical
      have hcomp : (fun i => gradient' u x i) = a := by
        ext i
        simpa [u] using (gradient'_linearForm (n := n) (a := a) (x := x) (i := i))
      simp [hcomp]
    have hEq :=
      l2Norm_grad_oneSidedSmoothStep_sub (n := n)
        (u := u) (t := b) (ε := epsSeq k) (hε := epsSeq_pos k)
        (hu_smooth := hu_smooth) x
    have hEq' :
        l2Norm (n := n) (fun i => gradient' (halfspaceApprox (n := n) a b k) x i) =
          |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) (u x - b)| *
            l2Norm (n := n) a := by
      rw [← hl2]
      exact hEq
    simpa [u] using le_of_eq hEq'
  have hgradM :
      l2Norm (n := n) (fun i => gradient' (halfspaceApprox (n := n) a b k) x i) ≤
        M * l2Norm (n := n) a := by
    -- Use `|kernel| ≤ M`.
    have hk : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ i : Fin n, a i * x i) - b)| ≤ M :=
      hM _
    have : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ i : Fin n, a i * x i) - b)| *
        l2Norm (n := n) a ≤ M * l2Norm (n := n) a := by
      exact mul_le_mul_of_nonneg_right hk (l2Norm_nonneg (n := n) a)
    exact le_trans hgrad this
  -- Combine bounds and finish with the `m = 0` growth form.
  have : ‖fderiv ℝ (halfspaceApprox (n := n) a b k) x‖ ≤
      Real.sqrt n * (M * l2Norm (n := n) a) := by
    calc
      ‖fderiv ℝ (halfspaceApprox (n := n) a b k) x‖
          ≤ Real.sqrt n * l2Norm (n := n) (fun i => gradient' (halfspaceApprox (n := n) a b k) x i) := hDf
      _ ≤ Real.sqrt n * (M * l2Norm (n := n) a) := by
            exact mul_le_mul_of_nonneg_left hgradM (Real.sqrt_nonneg _)
  calc
    ‖fderiv ℝ (halfspaceApprox (n := n) a b k) x‖
        ≤ Real.sqrt n * (M * l2Norm (n := n) a) := this
    _ ≤ (1 + Real.sqrt n * M * l2Norm (n := n) a) * (1 + ‖x‖ ^ (0 : ℝ)) := by
          have hX0 : 0 ≤ Real.sqrt n * (M * l2Norm (n := n) a) := by
            exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM0 (l2Norm_nonneg (n := n) a))
          -- `1 + ‖x‖^0 = 2` and `X ≤ 2 * (1 + X)` for `X ≥ 0`.
          have : Real.sqrt n * (M * l2Norm (n := n) a) ≤
              (1 + Real.sqrt n * M * l2Norm (n := n) a) * (1 + (1 : ℝ)) := by
            -- Expand and use `hX0`.
            nlinarith [hX0]
          simpa [pow_zero] using this
    _ = (1 + Real.sqrt n * M * l2Norm (n := n) a) * (1 + ‖x‖ ^ (0 : ℝ)) := rfl

theorem halfspaceApprox_expectedGradient_eq_hermiteCoeff_unitMultiIndex
    (a : Fin n → ℝ) (b : ℝ) (k : ℕ) (i : Fin n) :
    expectedGradient (n := n) (halfspaceApprox (n := n) a b k) i =
      hermiteCoeff (n := n) (halfspaceApprox (n := n) a b k) (unitMultiIndex (n := n) i) := by
  -- Use the general IBP lemma from `Gaussian.Hermite.Expansion.DerivativeCoeff`.
  have hsmooth : ContDiff ℝ 1 (halfspaceApprox (n := n) a b k) :=
    halfspaceApprox_contDiff (n := n) (a := a) (b := b) (k := k)
  have hgrowth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖halfspaceApprox (n := n) a b k x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    halfspaceApprox_growth (n := n) (a := a) (b := b) (k := k)
  have hfderiv_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x, ‖fderiv ℝ (halfspaceApprox (n := n) a b k) x‖ ≤ C * (1 + ‖x‖ ^ m) :=
    halfspaceApprox_fderiv_growth (n := n) (a := a) (b := b) (k := k)
  simpa using
    (Gaussian.Hermite.expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n)
      (f := halfspaceApprox (n := n) a b k) (i := i)
      (hf_smooth := hsmooth) (hf_growth := hgrowth) (hf_fderiv_growth := hfderiv_growth))

end BV

end

end Gaussian
