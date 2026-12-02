import Gaussian.RobustBorell.PerLevel.PoincareGMTFromPoincare
import Gaussian.RobustBorell.PerLevel.Approximation.Concrete
import Gaussian.Hermite.Approximants.SuperlevelGradient
import Gaussian.Hermite.Approximants.HalfspaceGradient
import Gaussian.Perimeter.Approximation.Superlevel

/-!
# Section 6 (borell.tex): `L²` core bound for smooth-step approximants

This file isolates the *analytic* `L²` step needed in the Section 6 GMT/per-level pipeline:

* for smooth functions `v,w` with matching Gaussian means,
  `∫ (v-w)^2 dγ ≤ (1/(1-ρ)) * E_ρ[|∇v(X) - ∇w(Y)|^2]`

We package it in the concrete form used by the strict-superlevel smooth-step approximants
`superlevelApprox u t k` and strict-halfspace smooth-step approximants `halfspaceApprox a b k`.

No set-level wrapper statements live here; this is purely the function-level inequality.
-/

namespace Gaussian

open RobustBorell
open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma expectedValue_eq_halfspaceApproxMean (a : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    expectedValue (n := n) (halfspaceApprox (n := n) a b k) =
      halfspaceApproxMean (n := n) a k b := by
  simp [expectedValue, gaussianMean, _root_.gaussianMean, halfspaceApproxMean, gaussianPi,
    _root_.gaussianPi]

lemma expectedValue_eq_halfspaceApproxMean' (a : Fin n → ℝ) (k : ℕ) (b : ℝ) :
    expectedValue (n := n) (halfspaceApprox (n := n) a b k) =
      halfspaceApproxMean (n := n) a k b := by
  simp [expectedValue, gaussianMean, _root_.gaussianMean, halfspaceApproxMean, gaussianPi,
    _root_.gaussianPi]

/--
`L²(γ)` bound for the smooth-step approximants `superlevelApprox` and `halfspaceApprox`,
assuming the Hermite side conditions required by `poincare_gradient_correlated`.

This is a direct application of
`Gaussian.RobustBorell.l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_of_expectedValue_eq`.

The remaining Section 6 work is to (1) choose `b = b(k)` so the means match, and (2) discharge the
Hermite identities (`deg1` / `gradCoeff`) for these smooth-step approximants.
-/
theorem l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 : MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n))
    (hw_L2 : MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n))
    (hmean :
      expectedValue (n := n) (superlevelApprox (n := n) u t k) =
        expectedValue (n := n) (halfspaceApprox (n := n) a b k)) :
    expectedValue (n := n)
        (fun x => (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2) ≤
      (1 / (1 - ρ)) *
        gaussianExpectation ρ (fun x y => ∑ i,
          (gradient' (superlevelApprox (n := n) u t k) x i -
            gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) := by
  have hv_deg1 :
      ∀ i : Fin n,
        expectedGradient (n := n) (superlevelApprox (n := n) u t k) i =
          hermiteCoeff (n := n) (superlevelApprox (n := n) u t k) (unitMultiIndex (n := n) i) :=
    fun i =>
      superlevelApprox_expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n)
        (u := u) (t := t) (k := k) (i := i) (hu_smooth := hu_smooth) hu_grad_growth
  have hw_deg1 :
      ∀ i : Fin n,
        expectedGradient (n := n) (halfspaceApprox (n := n) a b k) i =
          hermiteCoeff (n := n) (halfspaceApprox (n := n) a b k) (unitMultiIndex (n := n) i) :=
    fun i => halfspaceApprox_expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n) (a := a) (b := b) (k := k) (i := i)
  have hv_gradCoeff :
      ∀ i : Fin n, ∀ α : Fin n → ℕ,
        hermiteCoeff (n := n) (fun x => gradient' (superlevelApprox (n := n) u t k) x i) α =
          Real.sqrt (α i + 1 : ℝ) *
            hermiteCoeff (n := n) (superlevelApprox (n := n) u t k) (addUnit (n := n) α i) :=
    fun i α =>
      superlevelApprox_hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n)
        (u := u) (t := t) (k := k) (hu_smooth := hu_smooth) (hu_grad_growth := hu_grad_growth)
        (i := i) (α := α) (hgrad_L2 := hgradv_L2 i)
  have hw_gradCoeff :
      ∀ i : Fin n, ∀ α : Fin n → ℕ,
        hermiteCoeff (n := n) (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) α =
          Real.sqrt (α i + 1 : ℝ) *
            hermiteCoeff (n := n) (halfspaceApprox (n := n) a b k) (addUnit (n := n) α i) :=
    fun i α =>
      halfspaceApprox_hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n)
        (a := a) (b := b) (k := k) (i := i) (α := α) (hgrad_L2 := hgradw_L2 i)
  let hvData : HermitePoincareData n (superlevelApprox (n := n) u t k) :=
    { memLp := hv_L2
      gradMemLp := hgradv_L2
      deg1 := hv_deg1
      gradCoeff := hv_gradCoeff }
  let hwData : HermitePoincareData n (halfspaceApprox (n := n) a b k) :=
    { memLp := hw_L2
      gradMemLp := hgradw_L2
      deg1 := hw_deg1
      gradCoeff := hw_gradCoeff }
  -- This is a direct specialization of the general Poincare consequence.
  simpa using
    (l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_of_expectedValue_eq (n := n)
      (v := superlevelApprox (n := n) u t k) (w := halfspaceApprox (n := n) a b k)
      (ρ := ρ) (hρ := hρ)
      (hvData := hvData) (hwData := hwData)
      (hmean := hmean))

/--
Mean-mismatch `L²(γ)` bound for the smooth-step approximants `superlevelApprox` and
`halfspaceApprox`.

This is a direct application of
`Gaussian.RobustBorell.l2dist_sq_le_two_div_one_sub_rho_mul_gradDiffEnergy_add_two_meanDiff_sq`.

Unlike `l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox`,
this lemma does **not** assume matching Gaussian means.
-/
theorem l2dist_sq_le_two_div_one_sub_rho_mul_gradDiffEnergy_add_two_meanDiff_sq_superlevelApprox_halfspaceApprox
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (a : Fin n → ℝ) (b : ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 : MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n))
    (hw_L2 : MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n))
    (hgradw_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n)) :
    expectedValue (n := n)
        (fun x => (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2) ≤
      (2 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i,
            (gradient' (superlevelApprox (n := n) u t k) x i -
              gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) +
        2 * (expectedValue (n := n) (superlevelApprox (n := n) u t k) -
              expectedValue (n := n) (halfspaceApprox (n := n) a b k)) ^ 2 := by
  have hv_deg1 :
      ∀ i : Fin n,
        expectedGradient (n := n) (superlevelApprox (n := n) u t k) i =
          hermiteCoeff (n := n) (superlevelApprox (n := n) u t k) (unitMultiIndex (n := n) i) :=
    fun i =>
      superlevelApprox_expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n)
        (u := u) (t := t) (k := k) (i := i) (hu_smooth := hu_smooth) hu_grad_growth
  have hw_deg1 :
      ∀ i : Fin n,
        expectedGradient (n := n) (halfspaceApprox (n := n) a b k) i =
          hermiteCoeff (n := n) (halfspaceApprox (n := n) a b k) (unitMultiIndex (n := n) i) :=
    fun i => halfspaceApprox_expectedGradient_eq_hermiteCoeff_unitMultiIndex (n := n) (a := a) (b := b) (k := k) (i := i)
  have hv_gradCoeff :
      ∀ i : Fin n, ∀ α : Fin n → ℕ,
        hermiteCoeff (n := n) (fun x => gradient' (superlevelApprox (n := n) u t k) x i) α =
          Real.sqrt (α i + 1 : ℝ) *
            hermiteCoeff (n := n) (superlevelApprox (n := n) u t k) (addUnit (n := n) α i) :=
    fun i α =>
      superlevelApprox_hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n)
        (u := u) (t := t) (k := k) (hu_smooth := hu_smooth) (hu_grad_growth := hu_grad_growth)
        (i := i) (α := α) (hgrad_L2 := hgradv_L2 i)
  have hw_gradCoeff :
      ∀ i : Fin n, ∀ α : Fin n → ℕ,
        hermiteCoeff (n := n) (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) α =
          Real.sqrt (α i + 1 : ℝ) *
            hermiteCoeff (n := n) (halfspaceApprox (n := n) a b k) (addUnit (n := n) α i) :=
    fun i α =>
      halfspaceApprox_hermiteCoeff_gradient_eq_sqrt_mul_hermiteCoeff_addUnit (n := n)
        (a := a) (b := b) (k := k) (i := i) (α := α) (hgrad_L2 := hgradw_L2 i)
  let hvData : HermitePoincareData n (superlevelApprox (n := n) u t k) :=
    { memLp := hv_L2
      gradMemLp := hgradv_L2
      deg1 := hv_deg1
      gradCoeff := hv_gradCoeff }
  let hwData : HermitePoincareData n (halfspaceApprox (n := n) a b k) :=
    { memLp := hw_L2
      gradMemLp := hgradw_L2
      deg1 := hw_deg1
      gradCoeff := hw_gradCoeff }
  simpa using
    (l2dist_sq_le_two_div_one_sub_rho_mul_gradDiffEnergy_add_two_meanDiff_sq (n := n)
      (v := superlevelApprox (n := n) u t k) (w := halfspaceApprox (n := n) a b k)
      (ρ := ρ) (hρ := hρ)
      (hvData := hvData) (hwData := hwData))

/--
Existential mean-matching for `halfspaceApprox` at a prescribed mean `m ∈ (0,1)`.

This is the direct mean-matching ingredient needed in the Section 6 smooth-step approximant route.
-/
theorem exists_b_halfspaceApprox_expectedValue_eq
    (a : Fin n → ℝ) (k : ℕ) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    ∃ b : ℝ, expectedValue (n := n) (halfspaceApprox (n := n) a b k) = m := by
  rcases exists_halfspaceApproxMean_eq (n := n) (a := a) (k := k) (m := m) hm0 hm1 with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  simpa [expectedValue, gaussianMean, halfspaceApproxMean] using hb

/--
Mean-match `halfspaceApprox a b k` to `superlevelApprox u t k` and then apply the paper-faithful
correlated Poincaré inequality.

This removes the ad hoc `hmean` hypothesis from the public API: mean matching is supplied by
choosing a suitable threshold `b` (for the fixed `k`).
-/
theorem exists_b_l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (a : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m))
    (hv_L2 : MeasureTheory.MemLp (superlevelApprox (n := n) u t k) 2 (gaussianPi n))
    (hgradv_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (superlevelApprox (n := n) u t k) x i) 2 (gaussianPi n))
    (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1)
    (hm :
      expectedValue (n := n) (superlevelApprox (n := n) u t k) = m) :
    ∃ b : ℝ,
      expectedValue (n := n) (halfspaceApprox (n := n) a b k) = m ∧
        expectedValue (n := n)
            (fun x =>
              (superlevelApprox (n := n) u t k x - halfspaceApprox (n := n) a b k x) ^ 2) ≤
          (1 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i,
              (gradient' (superlevelApprox (n := n) u t k) x i -
                gradient' (halfspaceApprox (n := n) a b k) y i) ^ 2) := by
  rcases exists_b_halfspaceApprox_expectedValue_eq (n := n) (a := a) (k := k) (m := m) hm0 hm1 with
    ⟨b, hb⟩
  have hw_L2 : MeasureTheory.MemLp (halfspaceApprox (n := n) a b k) 2 (gaussianPi n) := by
    -- `halfspaceApprox` is bounded by `1`.
    have hmeas : Measurable (halfspaceApprox (n := n) a b k) :=
      halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)
    have hbound : ∀ᵐ x ∂(gaussianPi n), ‖halfspaceApprox (n := n) a b k x‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hx0 : 0 ≤ halfspaceApprox (n := n) a b k x :=
        (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
      have hx1 : halfspaceApprox (n := n) a b k x ≤ 1 :=
        (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
    exact MeasureTheory.MemLp.of_bound (p := (2 : ENNReal)) (μ := gaussianPi n)
      hmeas.aestronglyMeasurable 1 hbound
  have hgradw_L2 :
      ∀ i : Fin n,
        MeasureTheory.MemLp (fun x => gradient' (halfspaceApprox (n := n) a b k) x i) 2 (gaussianPi n) := by
    intro i
    -- `∂ᵢ halfspaceApprox = kernel * a i`, and the kernel is bounded.
    rcases abs_oneSidedKernel_le_bound (ε := epsSeq k) (epsSeq_pos k) with ⟨M, hM0, hM⟩
    have hlin_smooth : ContDiff ℝ 1 (fun x : Rn(n) => ∑ j : Fin n, a j * x j) := by
      classical
      -- finite sum of smooth coordinate projections
      have hcoord (j : Fin n) : ContDiff ℝ 1 (fun x : Rn(n) => x j) := by
        simpa using (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (n := (1 : WithTop ℕ∞)) j)
      have hterm : ∀ j : Fin n, ContDiff ℝ 1 fun x : Rn(n) => a j * x j := by
        intro j
        simpa [mul_comm, mul_left_comm, mul_assoc] using (contDiff_const.mul (hcoord j))
      -- Use the helper lemma from `IndicatorPerimeterStrengthApprox.lean`.
      refine BV.contDiff_finset_sum (n := n) (s := Finset.univ) (f := fun j x => a j * x j) ?_
      intro j hj
      simpa using (hterm j)
    have hmeas :
        Measurable fun x : Rn(n) =>
          gradient' (halfspaceApprox (n := n) a b k) x i := by
      -- We rewrite `∂ᵢ halfspaceApprox` by the chain rule and use continuity.
      have hgrad :
          (fun x : Rn(n) => gradient' (halfspaceApprox (n := n) a b k) x i) =
            fun x : Rn(n) =>
              oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) * a i := by
        funext x
        have : gradient' (halfspaceApprox (n := n) a b k) x i =
            oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) * a i := by
          -- Use `gradient'_oneSidedSmoothStep_sub` with `u = linear form`, `t = b`.
          have h' :
              gradient' (halfspaceApprox (n := n) a b k) x i =
                oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) *
                  gradient' (fun x : Rn(n) => ∑ j : Fin n, a j * x j) x i := by
            exact gradient'_oneSidedSmoothStep_sub (n := n)
                (u := fun x : Rn(n) => ∑ j : Fin n, a j * x j) (t := b)
                (ε := epsSeq k) (hε := epsSeq_pos k)
                (hu_smooth := hlin_smooth) x i
          -- Now `∂ᵢ (∑ aⱼ xⱼ) = a i`.
          simpa using (h'.trans (by simp [gradient'_linearForm (n := n) (a := a)]))
        simpa using this
      -- Now the RHS is continuous, hence measurable.
      have hΦ : Continuous fun x : Rn(n) =>
          oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) * a i := by
        have hK : Continuous (oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)) :=
          (contDiff_oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)).continuous
        have hlin : Continuous fun x : Rn(n) => (∑ j : Fin n, a j * x j) - b := by
          exact hlin_smooth.continuous.sub continuous_const
        have : Continuous fun x : Rn(n) =>
            a i * oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) :=
          continuous_const.mul (hK.comp hlin)
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      simpa [hgrad] using hΦ.measurable
    have hbound : ∀ᵐ x ∂(gaussianPi n),
        ‖(fun x : Rn(n) => gradient' (halfspaceApprox (n := n) a b k) x i) x‖ ≤
          (M * ‖a i‖ : ℝ) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hgrad :
          gradient' (halfspaceApprox (n := n) a b k) x i =
            oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) * a i := by
        have h' :
            gradient' (halfspaceApprox (n := n) a b k) x i =
              oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) *
                gradient' (fun x : Rn(n) => ∑ j : Fin n, a j * x j) x i := by
          exact gradient'_oneSidedSmoothStep_sub (n := n)
              (u := fun x : Rn(n) => (∑ j : Fin n, a j * x j)) (t := b)
              (ε := epsSeq k) (hε := epsSeq_pos k)
              (hu_smooth := hlin_smooth) x i
        simpa using (h'.trans (by simp [gradient'_linearForm (n := n) (a := a)]))
      have hk : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b)| ≤ M := hM _
      calc
        ‖gradient' (halfspaceApprox (n := n) a b k) x i‖
            = ‖oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b) * a i‖ := by
                simp [hgrad]
        _ = |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b)| * ‖a i‖ := by
              simp [norm_mul]
        _ ≤ M * ‖a i‖ := by
              have : |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k) ((∑ j : Fin n, a j * x j) - b)| * ‖a i‖ ≤
                  M * ‖a i‖ := by
                exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
              simpa [mul_assoc] using this
    exact MeasureTheory.MemLp.of_bound (p := (2 : ENNReal)) (μ := gaussianPi n)
      hmeas.aestronglyMeasurable (M * ‖a i‖) hbound
  refine ⟨b, ?_, ?_⟩
  · exact hb
  -- Apply the mean-matched `L²` inequality.
  have hmean :
      expectedValue (n := n) (superlevelApprox (n := n) u t k) =
        expectedValue (n := n) (halfspaceApprox (n := n) a b k) := by
    -- both sides equal `m`
    simp [hm, hb]
  exact l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_superlevelApprox_halfspaceApprox
    (n := n) (u := u) (t := t) (k := k) (a := a) (b := b) (ρ := ρ) (hρ := hρ)
    (hu_smooth := hu_smooth) (hu_grad_growth := hu_grad_growth)
    (hv_L2 := hv_L2) (hw_L2 := hw_L2)
    (hgradv_L2 := hgradv_L2) (hgradw_L2 := hgradw_L2)
    (hmean := hmean)

end BV

end

end Gaussian
