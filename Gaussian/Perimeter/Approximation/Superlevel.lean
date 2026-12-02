import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import Gaussian.Perimeter.SmoothStep
import Gaussian.Perimeter.Coarea.StrictStep
import Gaussian.Perimeter.Coarea.Strict
import Gaussian.NoiseStability.Indicator
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perimeter-strength smooth indicator approximations (Gaussian)

This file provides the concrete approximation sequences used in the Section 6 GMT pipeline.

The key objects are the strict one-sided smooth-step approximants

`x ↦ oneSidedSmoothStep (ε_k) (u x - t)`    with `ε_k = 1/(k+1)`.

They converge pointwise to the strict indicator `1_{t < u x}` and satisfy the exact gradient
identity `∇(step ∘ (u - t)) = kernel(u-t) * ∇u`. Together with `strictCoareaIoc_perLevel`
these are the “perimeter-strength” approximations for strict superlevel sets.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

/-! ## Strict superlevel approximants -/

/-- Strict superlevel smooth-step approximant `x ↦ step_{ε_k}(u x - t)`. -/
def superlevelApprox (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) : Rn(n) → ℝ :=
  fun x => oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) (u x - t)

lemma superlevelApprox_measurable (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ)
    (hu_smooth : ContDiff ℝ 1 u) :
    Measurable (superlevelApprox (n := n) u t k) := by
  have hΦ : ContDiff ℝ 1 (oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)) :=
    contDiff_oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)
  have hv : ContDiff ℝ 1 (fun x : Rn(n) => u x - t) := hu_smooth.sub contDiff_const
  have hcont : Continuous fun x : Rn(n) =>
      oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) (u x - t) :=
    (hΦ.continuous.comp hv.continuous)
  exact hcont.measurable

lemma superlevelApprox_range_Icc (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) (x : Rn(n)) :
    superlevelApprox (n := n) u t k x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have := oneSidedSmoothStep_nonneg (ε := epsSeq k) (epsSeq_pos k) (u x - t)
    simpa [superlevelApprox] using this
  · have := oneSidedSmoothStep_le_one (ε := epsSeq k) (epsSeq_pos k) (u x - t)
    simpa [superlevelApprox] using this

lemma tendsto_superlevelApprox (u : Rn(n) → ℝ) (t : ℝ) (x : Rn(n)) :
    Tendsto (fun k : ℕ => superlevelApprox (n := n) u t k x) atTop
      (nhds (if t < u x then (1 : ℝ) else 0)) := by
  -- `0 < u x - t` iff `t < u x`.
  have : (if 0 < u x - t then (1 : ℝ) else 0) = (if t < u x then (1 : ℝ) else 0) := by
    by_cases h : t < u x
    · have : 0 < u x - t := by linarith
      simp [h, this]
    · have : ¬ 0 < u x - t := by
        intro hpos
        have : t < u x := by linarith
        exact h this
      simp [h, this]
  simpa [superlevelApprox, this] using (tendsto_oneSidedSmoothStep_epsSeq (s := u x - t))

lemma tendsto_superlevelApprox_gaussianIndicator
    (u : Rn(n) → ℝ) (t : ℝ) (x : Rn(n)) :
    Tendsto (fun k : ℕ => superlevelApprox (n := n) u t k x) atTop
      (nhds (gaussianIndicator (n := n) (superlevelSet (n := n) u t) x)) := by
  have htend := tendsto_superlevelApprox (n := n) (u := u) (t := t) (x := x)
  have hind :
      (if t < u x then (1 : ℝ) else 0) =
        gaussianIndicator (n := n) (superlevelSet (n := n) u t) x := by
    by_cases hx : t < u x
    · simp [gaussianIndicator, setIndicator', superlevelSet, hx]
    · have : x ∉ superlevelSet (n := n) u t := by
        simpa [superlevelSet] using hx
      simp [gaussianIndicator, setIndicator', superlevelSet, hx]
  simpa [hind] using htend

lemma tendsto_integral_abs_superlevelApprox_sub_indicator
    (u : Rn(n) → ℝ)
    (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u) :
    Tendsto
        (fun k : ℕ =>
          ∫ x : Rn(n),
            |superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x|
            ∂gaussianPi n)
        atTop (nhds (0 : ℝ)) := by
  classical
  let μ : MeasureTheory.Measure (Rn(n)) := gaussianPi n
  let A : Set (Rn(n)) := superlevelSet (n := n) u t
  let F : ℕ → Rn(n) → ℝ := fun k x =>
    |superlevelApprox (n := n) u t k x - gaussianIndicator (n := n) A x|
  have hu_meas : Measurable u := hu_smooth.continuous.measurable
  have hA_meas : MeasurableSet A := measurableSet_superlevelSet (n := n) hu_meas t
  have hF_meas : ∀ k, MeasureTheory.AEStronglyMeasurable (F k) μ := by
    intro k
    have hmeas1 : Measurable fun x : Rn(n) => superlevelApprox (n := n) u t k x :=
      superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth
    have hmeas2 : Measurable fun x : Rn(n) => gaussianIndicator (n := n) A x := by
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hA_meas measurable_const measurable_const
    have : Measurable fun x : Rn(n) =>
        |superlevelApprox (n := n) u t k x - gaussianIndicator (n := n) A x| :=
      (hmeas1.sub hmeas2).abs
    exact this.aestronglyMeasurable
  have hbound_int : MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ)) μ := by
    simp
  have hbound : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ (fun _ => (1 : ℝ)) x := by
    intro k
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx0 : 0 ≤ superlevelApprox (n := n) u t k x := (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
    have hx1 : superlevelApprox (n := n) u t k x ≤ 1 := (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
    have hdiff : F k x ≤ 1 := by
      simpa [F] using abs_sub_gaussianIndicator_le_one_of_mem_Icc (n := n) A x ⟨hx0, hx1⟩
    have hnonneg : 0 ≤ F k x := by
      dsimp [F]
      exact abs_nonneg _
    have : ‖F k x‖ ≤ 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hdiff
    simpa using this
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ => F k x) atTop (nhds (0 : ℝ)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have htend := tendsto_superlevelApprox_gaussianIndicator (n := n) (u := u) (t := t) (x := x)
    -- `F k x` is the absolute value of the difference; continuity of `abs` gives convergence to `0`.
    have : Tendsto (fun k : ℕ =>
        superlevelApprox (n := n) u t k x - gaussianIndicator (n := n) A x) atTop
          (nhds (0 : ℝ)) := by
      have hconst :
          Tendsto (fun _k : ℕ => gaussianIndicator (n := n) A x) atTop
            (nhds (gaussianIndicator (n := n) A x)) := tendsto_const_nhds
      have := htend.sub hconst
      simpa [A] using this
    simpa [F] using this.abs
  -- dominated convergence in `ℝ`
  have hconv :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
      (bound := fun _x : Rn(n) => (1 : ℝ))
      (F := F) (f := fun _x : Rn(n) => (0 : ℝ))
      hF_meas hbound_int hbound hlim
  simpa [F] using hconv

lemma tendsto_integral_sq_superlevelApprox_sub_indicator
    (u : Rn(n) → ℝ)
    (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u) :
    Tendsto
        (fun k : ℕ =>
          ∫ x : Rn(n),
            (superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x) ^ 2
            ∂gaussianPi n)
        atTop (nhds (0 : ℝ)) := by
  -- Since `|a-b| ≤ 1`, we have `(a-b)^2 ≤ |a-b|`, so this follows from the `L¹` convergence.
  have hL1 := tendsto_integral_abs_superlevelApprox_sub_indicator
    (n := n) (u := u) (t := t) hu_smooth
  have hbound : ∀ k,
      (∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x) ^ 2
          ∂gaussianPi n) ≤
        ∫ x : Rn(n),
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x|
          ∂gaussianPi n := by
    intro k
    have hpoint :
        ∀ x : Rn(n),
          (superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x) ^ 2 ≤
            |superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| := by
      intro x
      -- `|d| ≤ 1` since both terms are in `[0,1]`.
      have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
        (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
      have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
        (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
      have hI : gaussianIndicator (n := n) (superlevelSet (n := n) u t) x = 0 ∨
          gaussianIndicator (n := n) (superlevelSet (n := n) u t) x = 1 := by
        by_cases hxA : x ∈ superlevelSet (n := n) u t <;>
          simp [gaussianIndicator, setIndicator', hxA]
      have hdiff : |superlevelApprox (n := n) u t k x -
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| ≤ 1 := by
        rcases hI with (h0 | h1)
        · simp [h0, abs_of_nonneg hx0, hx1]
        · have : |superlevelApprox (n := n) u t k x - 1| ≤ 1 := by
            have hle0 : superlevelApprox (n := n) u t k x - 1 ≤ 0 := by linarith [hx1]
            have hle1 : superlevelApprox (n := n) u t k x - 1 ≤ 1 := by linarith
            have hge : -1 ≤ superlevelApprox (n := n) u t k x - 1 := by linarith [hx0]
            exact abs_le.2 ⟨hge, hle1⟩
          simpa [h1] using this
      -- For `|d| ≤ 1`, `d^2 ≤ |d|`.
      have : (|superlevelApprox (n := n) u t k x -
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x|) ^ 2 ≤
          |superlevelApprox (n := n) u t k x -
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| := by
        have hnonneg : 0 ≤ |superlevelApprox (n := n) u t k x -
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| := abs_nonneg _
        nlinarith [hdiff, hnonneg]
      -- Switch to `(a-b)^2`.
      simpa [pow_two, abs_mul_self] using this
    -- Integrate the pointwise inequality.
    have hInt :
        MeasureTheory.Integrable
          (fun x : Rn(n) =>
            |superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x|)
          (gaussianPi n) := by
      -- bounded by `1`
      refine ForMathlib.MeasureTheory.integrable_of_ae_abs_le_const (μ := gaussianPi n)
        (g := fun x : Rn(n) =>
          |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x|) (C := (1 : ℝ)) ?_ ?_
      · have hmeas : Measurable fun x : Rn(n) =>
            |superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| := by
          have hmeas1 : Measurable (superlevelApprox (n := n) u t k) :=
            superlevelApprox_measurable (n := n) (u := u) (t := t) (k := k) hu_smooth
          have hA_meas : MeasurableSet (superlevelSet (n := n) u t) :=
            measurableSet_superlevelSet (n := n) (hu_smooth.continuous.measurable) t
          have hmeas2 : Measurable (gaussianIndicator (n := n) (superlevelSet (n := n) u t)) := by
            classical
            unfold gaussianIndicator setIndicator'
            exact Measurable.ite hA_meas measurable_const measurable_const
          exact (hmeas1.sub hmeas2).abs
        exact hmeas.aestronglyMeasurable
      · refine MeasureTheory.ae_of_all _ ?_
        intro x
        have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
          (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
        have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
          (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
        have hI : gaussianIndicator (n := n) (superlevelSet (n := n) u t) x = 0 ∨
            gaussianIndicator (n := n) (superlevelSet (n := n) u t) x = 1 := by
          by_cases hxA : x ∈ superlevelSet (n := n) u t <;>
            simp [gaussianIndicator, setIndicator', hxA]
        have : |superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| ≤ 1 := by
          rcases hI with (h0 | h1)
          · simp [h0, abs_of_nonneg hx0, hx1]
          · have : |superlevelApprox (n := n) u t k x - 1| ≤ 1 := by
              have hle0 : superlevelApprox (n := n) u t k x - 1 ≤ 0 := by linarith [hx1]
              have hle1 : superlevelApprox (n := n) u t k x - 1 ≤ 1 := by linarith
              have hge : -1 ≤ superlevelApprox (n := n) u t k x - 1 := by linarith [hx0]
              exact abs_le.2 ⟨hge, hle1⟩
            simpa [h1] using this
        simpa [abs_abs] using this
    have hnonneg_ae :
        ∀ᵐ x : Rn(n) ∂gaussianPi n,
          0 ≤
            (superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x) ^ 2 := by
      refine Filter.Eventually.of_forall ?_
      intro x
      exact sq_nonneg _
    have hle_ae :
        ∀ᵐ x : Rn(n) ∂gaussianPi n,
          (superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x) ^ 2 ≤
            |superlevelApprox (n := n) u t k x -
                gaussianIndicator (n := n) (superlevelSet (n := n) u t) x| := by
      refine Filter.Eventually.of_forall ?_
      intro x
      exact hpoint x
    exact
      MeasureTheory.integral_mono_of_nonneg (μ := gaussianPi n) hnonneg_ae hInt hle_ae
  -- squeeze
  have hnonneg :
      ∀ k,
        0 ≤ ∫ x : Rn(n),
          (superlevelApprox (n := n) u t k x -
              gaussianIndicator (n := n) (superlevelSet (n := n) u t) x) ^ 2
            ∂gaussianPi n := by
    intro k
    refine MeasureTheory.integral_nonneg ?_
    intro x
    exact sq_nonneg _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds) hL1 ?_ ?_
  · intro k
    exact hnonneg k
  · intro k
    exact hbound k

/-! ## Perimeter-strength (BV-COAREA-STRICT-1) input for strict superlevel sets -/

/--
`P6-GMT-APPROX-1b`: strict-side perimeter control for the smooth-step strict superlevel approximants.

This is the form needed downstream: the Gaussian perimeter of the strict superlevel set is bounded
by the `liminf` of the (Gaussian) `L¹` norms of the gradients of the concrete smooth approximants.
-/
theorem gaussianPerimeter_superlevelSet_le_liminf_lintegral_l2Norm_grad_superlevelApprox
    (u : Rn(n) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable
        (fun x : Rn(n) => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≤
      Filter.liminf
          (fun k : ℕ =>
            ∫⁻ x : Rn(n),
              ENNReal.ofReal
                (l2Norm (n := n) (fun i =>
                  gradient' (superlevelApprox (n := n) u t k) x i))
              ∂(gaussianPi n))
          Filter.atTop := by
  -- Start from strict coarea, which bounds perimeter by the `liminf` of the one-sided kernel weights.
  have hCoarea :=
    strictCoareaIoc_perLevel (n := n) (u := u) hu_meas hu_smooth hu01 hu_int (t := t) ht
  -- Rewrite each kernel-weighted integrand as the `l2Norm` of the gradient of `superlevelApprox`.
  have hEq :
      (fun k : ℕ =>
          ∫⁻ x : Rn(n),
            ENNReal.ofReal
                (oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)
                  (u x - t)) *
              ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i))
            ∂(gaussianPi n)) =
        (fun k : ℕ =>
          ∫⁻ x : Rn(n),
            ENNReal.ofReal
              (l2Norm (n := n) (fun i =>
                gradient' (superlevelApprox (n := n) u t k) x i))
            ∂(gaussianPi n)) := by
    funext k
    refine MeasureTheory.lintegral_congr fun x => ?_
    have hnorm :
        l2Norm (n := n) (fun i =>
              gradient' (superlevelApprox (n := n) u t k) x i) =
          |oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)
              (u x - t)| *
            l2Norm (n := n) (fun i => gradient' u x i) := by
      -- Expand `superlevelApprox` and use the gradient-norm identity from `CoareaStrictStep`.
      exact l2Norm_grad_oneSidedSmoothStep_sub (n := n)
        (u := u) (t := t) (ε := epsSeq k) (hε := epsSeq_pos k) hu_smooth x
    -- Drop the absolute value on the kernel (it is nonnegative).
    have hk_nn :
        0 ≤ oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)
            (u x - t) := oneSidedKernel_nonneg (ε := epsSeq k)
              (epsSeq_pos k) (u x - t)
    have hnorm' :
        l2Norm (n := n) (fun i =>
              gradient' (superlevelApprox (n := n) u t k) x i) =
            (oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)
              (u x - t)) *
            l2Norm (n := n) (fun i => gradient' u x i) := by
      simpa [abs_of_nonneg hk_nn, mul_assoc] using hnorm
    -- Convert the `ofReal` of a product into a product of `ofReal`s (both factors are nonnegative).
    have hkernel_ofReal :
        ENNReal.ofReal
            ((oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)
                  (u x - t)) *
              l2Norm (n := n) (fun i => gradient' u x i)) =
          ENNReal.ofReal
              (oneSidedKernel (ε := epsSeq k) (epsSeq_pos k)
                (u x - t)) *
            ENNReal.ofReal (l2Norm (n := n) (fun i => gradient' u x i)) := by
      simp [ENNReal.ofReal_mul hk_nn]
    -- Finish.
    simp [hnorm', hkernel_ofReal]
  simpa [hEq] using hCoarea

/-! ## Halfspace approximants with exact mean matching -/

/-- `ContDiff` of a finite sum, as a small local lemma (mathlib does not provide a named one). -/
lemma contDiff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Rn(n) → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x : Rn(n) => s.sum fun i => f i x) := by
  classical
  -- Do the induction with `hf` as an extra parameter.
  have h :
      ∀ s : Finset ι,
        (∀ i ∈ s, ContDiff ℝ 1 (f i)) →
          ContDiff ℝ 1 (fun x : Rn(n) => s.sum fun i => f i x) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _hf
      simp
      simpa using contDiff_const
    · intro a s ha ih hf
      have hf_a : ContDiff ℝ 1 (f a) := hf a (by simp [ha])
      have hf_s : ∀ i ∈ s, ContDiff ℝ 1 (f i) := by
        intro i hi
        exact hf i (by simp [hi])
      have hsum : ContDiff ℝ 1 (fun x : Rn(n) => s.sum fun i => f i x) := ih hf_s
      simpa [Finset.sum_insert ha] using (hf_a.add hsum)
  exact h s hf

/-- Smooth-step approximant to the (strict) halfspace `{x | ∑ i, a i * x i > b}`. -/
def halfspaceApprox (a : Fin n → ℝ) (b : ℝ) (k : ℕ) : Rn(n) → ℝ :=
  fun x => oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) ((∑ i : Fin n, a i * x i) - b)

lemma halfspaceApprox_measurable (a : Fin n → ℝ) (b : ℝ) (k : ℕ) :
    Measurable (halfspaceApprox (n := n) a b k) := by
  have hΦ : ContDiff ℝ 1 (oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)) :=
    contDiff_oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)
  have hlin : ContDiff ℝ 1 (fun x : Rn(n) => (∑ i : Fin n, a i * x i) - b) := by
    -- `x ↦ ∑ i, a i * x i` is smooth, then subtract a constant.
    have : ContDiff ℝ 1 (fun x : Rn(n) => ∑ i : Fin n, a i * x i) := by
      -- finite sum of smooth coordinate projections
      classical
      refine contDiff_finset_sum (n := n) Finset.univ (fun i x => a i * x i) ?_
      intro i hi
      have hcoord : ContDiff ℝ 1 (fun x : Rn(n) => x i) := by
        simpa using (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (n := (1 : WithTop ℕ∞)) i)
      simpa [mul_comm, mul_left_comm, mul_assoc] using (contDiff_const.mul hcoord)
    simpa using this.sub contDiff_const
  have hcont : Continuous fun x : Rn(n) =>
      oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) ((∑ i : Fin n, a i * x i) - b) :=
    (hΦ.continuous.comp hlin.continuous)
  exact hcont.measurable

lemma halfspaceApprox_range_Icc (a : Fin n → ℝ) (b : ℝ) (k : ℕ) (x : Rn(n)) :
    halfspaceApprox (n := n) a b k x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have := oneSidedSmoothStep_nonneg (ε := epsSeq k) (epsSeq_pos k)
      ((∑ i : Fin n, a i * x i) - b)
    simpa [halfspaceApprox] using this
  · have := oneSidedSmoothStep_le_one (ε := epsSeq k) (epsSeq_pos k)
      ((∑ i : Fin n, a i * x i) - b)
    simpa [halfspaceApprox] using this

/-- Mean of the halfspace approximant. -/
def halfspaceApproxMean (a : Fin n → ℝ) (k : ℕ) (b : ℝ) : ℝ :=
  ∫ x : Rn(n), halfspaceApprox (n := n) a b k x ∂gaussianPi n

lemma continuous_halfspaceApproxMean (a : Fin n → ℝ) (k : ℕ) :
    Continuous (halfspaceApproxMean (n := n) a k) := by
  classical
  -- Continuity via dominated convergence on `nhds b`.
  refine continuous_iff_continuousAt.2 ?_
  intro b
  let μ : MeasureTheory.Measure (Rn(n)) := gaussianPi n
  let F : ℝ → Rn(n) → ℝ := fun b' x => halfspaceApprox (n := n) a b' k x
  have hmeas : ∀ b' : ℝ, MeasureTheory.AEStronglyMeasurable (F b') μ := by
    intro b'
    have : Measurable (F b') := halfspaceApprox_measurable (n := n) (a := a) (b := b') (k := k)
    exact this.aestronglyMeasurable
  have hbound : ∀ᶠ b' in nhds b, ∀ᵐ x ∂μ, ‖F b' x‖ ≤ (fun _x : Rn(n) => (1 : ℝ)) x := by
    refine Filter.Eventually.of_forall ?_
    intro b'
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx0 : 0 ≤ F b' x := (halfspaceApprox_range_Icc (n := n) (a := a) (b := b') (k := k) x).1
    have hx1 : F b' x ≤ 1 := (halfspaceApprox_range_Icc (n := n) (a := a) (b := b') (k := k) x).2
    have : ‖F b' x‖ ≤ (1 : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
    simpa [F] using this
  have hbound_int : MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ)) μ := by simp
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun b' : ℝ => F b' x) (nhds b) (nhds (F b x)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    -- pointwise continuity in `b'` since `oneSidedSmoothStep` is continuous
    have hΦ : Continuous (oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)) :=
      (contDiff_oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k)).continuous
    have hlin : Continuous fun b' : ℝ => ((∑ i : Fin n, a i * x i) - b') := by
      exact continuous_const.sub continuous_id
    have hcomp : Continuous fun b' : ℝ =>
        oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) ((∑ i : Fin n, a i * x i) - b') :=
      hΦ.comp hlin
    have : Tendsto (fun b' : ℝ => F b' x) (nhds b) (nhds (F b x)) := by
      simpa [F, halfspaceApprox] using hcomp.continuousAt.tendsto
    exact this
  have htend :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := nhds b)
      (bound := fun _x : Rn(n) => (1 : ℝ))
      (F := fun b' x => F b' x) (f := fun x => F b x)
      (hF_meas := Filter.Eventually.of_forall hmeas) (h_bound := hbound)
      (bound_integrable := hbound_int) (h_lim := hlim)
  -- rewrite
  exact htend

lemma tendsto_halfspaceApproxMean_atTop (a : Fin n → ℝ) (k : ℕ) :
    Tendsto (fun b : ℝ => halfspaceApproxMean (n := n) a k b) atTop (nhds (0 : ℝ)) := by
  classical
  let μ : MeasureTheory.Measure (Rn(n)) := gaussianPi n
  let F : ℝ → Rn(n) → ℝ := fun b x => halfspaceApprox (n := n) a b k x
  have hmeas : ∀ b : ℝ, MeasureTheory.AEStronglyMeasurable (F b) μ := by
    intro b
    exact (halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)).aestronglyMeasurable
  have hbound : ∀ᶠ b in atTop, ∀ᵐ x ∂μ, ‖F b x‖ ≤ (fun _x : Rn(n) => (1 : ℝ)) x := by
    refine Filter.Eventually.of_forall ?_
    intro b
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx0 : 0 ≤ F b x := (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
    have hx1 : F b x ≤ 1 := (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
    have : ‖F b x‖ ≤ (1 : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
    simpa [F] using this
  have hbound_int : MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ)) μ := by simp
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun b : ℝ => F b x) atTop (nhds (0 : ℝ)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    -- For `b` large, `((∑ a_i x_i) - b) ≤ 0`, so the smooth step is eventually `0`.
    have hEv : ∀ᶠ b : ℝ in atTop, F b x = 0 := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨(∑ i : Fin n, a i * x i), ?_⟩
      intro b hb
      have : (∑ i : Fin n, a i * x i) - b ≤ 0 := by linarith
      simpa [F, halfspaceApprox] using
        oneSidedSmoothStep_eq_zero_of_le_zero (ε := epsSeq k) (epsSeq_pos k) this
    have hEq : (fun _b : ℝ => (0 : ℝ)) =ᶠ[atTop] fun b => F b x := by
      filter_upwards [hEv] with b hb
      simp [hb]
    have : Tendsto (fun b : ℝ => F b x) atTop (nhds (0 : ℝ)) :=
      (tendsto_const_nhds.congr' hEq)
    simpa using this
  have htend :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (bound := fun _x : Rn(n) => (1 : ℝ))
      (F := fun b x => F b x) (f := fun _x : Rn(n) => (0 : ℝ))
      (hF_meas := Filter.Eventually.of_forall hmeas) (h_bound := hbound)
      (bound_integrable := hbound_int) (h_lim := hlim)
  simpa [halfspaceApproxMean, F] using htend

lemma tendsto_halfspaceApproxMean_atBot (a : Fin n → ℝ) (k : ℕ) :
    Tendsto (fun b : ℝ => halfspaceApproxMean (n := n) a k b) atBot (nhds (1 : ℝ)) := by
  classical
  let μ : MeasureTheory.Measure (Rn(n)) := gaussianPi n
  let F : ℝ → Rn(n) → ℝ := fun b x => halfspaceApprox (n := n) a b k x
  have hmeas : ∀ b : ℝ, MeasureTheory.AEStronglyMeasurable (F b) μ := by
    intro b
    exact (halfspaceApprox_measurable (n := n) (a := a) (b := b) (k := k)).aestronglyMeasurable
  have hbound : ∀ᶠ b in atBot, ∀ᵐ x ∂μ, ‖F b x‖ ≤ (fun _x : Rn(n) => (1 : ℝ)) x := by
    refine Filter.Eventually.of_forall ?_
    intro b
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx0 : 0 ≤ F b x := (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).1
    have hx1 : F b x ≤ 1 := (halfspaceApprox_range_Icc (n := n) (a := a) (b := b) (k := k) x).2
    have : ‖F b x‖ ≤ (1 : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
    simpa [F] using this
  have hbound_int : MeasureTheory.Integrable (fun _x : Rn(n) => (1 : ℝ)) μ := by simp
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun b : ℝ => F b x) atBot (nhds (1 : ℝ)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hEv : ∀ᶠ b : ℝ in atBot, F b x = 1 := by
      refine Filter.eventually_atBot.2 ?_
      refine ⟨(∑ i : Fin n, a i * x i) - (epsSeq k), ?_⟩
      intro b hb
      have : epsSeq k ≤ (∑ i : Fin n, a i * x i) - b := by linarith
      simpa [F, halfspaceApprox] using
        oneSidedSmoothStep_eq_one_of_le (ε := epsSeq k) (epsSeq_pos k) this
    have hEq : (fun _b : ℝ => (1 : ℝ)) =ᶠ[atBot] fun b => F b x := by
      filter_upwards [hEv] with b hb
      simp [hb]
    have : Tendsto (fun b : ℝ => F b x) atBot (nhds (1 : ℝ)) :=
      (tendsto_const_nhds.congr' hEq)
    simpa using this
  have htend :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atBot)
      (bound := fun _x : Rn(n) => (1 : ℝ))
      (F := fun b x => F b x) (f := fun _x : Rn(n) => (1 : ℝ))
      (hF_meas := Filter.Eventually.of_forall hmeas) (h_bound := hbound)
      (bound_integrable := hbound_int) (h_lim := hlim)
  simpa [halfspaceApproxMean, F] using htend

lemma exists_halfspaceApproxMean_eq
    (a : Fin n → ℝ) (k : ℕ) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    ∃ b : ℝ, halfspaceApproxMean (n := n) a k b = m := by
  classical
  let f : ℝ → ℝ := halfspaceApproxMean (n := n) a k
  have hcont : Continuous f := continuous_halfspaceApproxMean (n := n) (a := a) (k := k)
  have htop : Tendsto f atTop (nhds (0 : ℝ)) := tendsto_halfspaceApproxMean_atTop (n := n) (a := a) (k := k)
  have hbot : Tendsto f atBot (nhds (1 : ℝ)) := tendsto_halfspaceApproxMean_atBot (n := n) (a := a) (k := k)

  have hEv_lt : ∀ᶠ b in atTop, f b < m := by
    have : Set.Iio m ∈ nhds (0 : ℝ) := Iio_mem_nhds hm0
    exact htop.eventually this
  have hEv_gt : ∀ᶠ b in atBot, m < f b := by
    have : Set.Ioi m ∈ nhds (1 : ℝ) := Ioi_mem_nhds hm1
    exact hbot.eventually this

  rcases Filter.eventually_atTop.1 hEv_lt with ⟨Bpos, hBpos⟩
  rcases Filter.eventually_atBot.1 hEv_gt with ⟨Bneg, hBneg⟩
  let L : ℝ := min Bneg Bpos
  let R : ℝ := max Bneg Bpos
  have hLR : L ≤ R := by
    simp [L, R]
  have hL : m < f L := by
    have hLb : L ≤ Bneg := min_le_left _ _
    exact hBneg L hLb
  have hR : f R < m := by
    have hRb : Bpos ≤ R := le_max_right _ _
    exact hBpos R hRb
  have hmIcc : m ∈ Set.Icc (f R) (f L) := by
    refine ⟨le_of_lt hR, le_of_lt hL⟩
  have hIVT :
      m ∈ f '' Set.Icc L R := by
    -- Unordered IVT in the case `f L ≥ m ≥ f R`.
    have hsub :=
      intermediate_value_Icc' (a := L) (b := R) (f := f) hLR (hcont.continuousOn)
    exact hsub hmIcc
  rcases hIVT with ⟨b, hbIcc, hbf⟩
  exact ⟨b, hbf⟩

end BV

end
end Gaussian
