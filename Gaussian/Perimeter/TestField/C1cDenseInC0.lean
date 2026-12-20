import Gaussian.Perimeter.TestField.Functions
import Gaussian.Perimeter.TestField.CcEmbedding
import Gaussian.Perimeter.TestField.C0Embedding
import ForMathlib.MeasureTheory.SignedRMK.CcDenseInC0
import ForMathlib.Topology.MetricSpace.CthickeningTsupport

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Gaussian.Perimeter.ConvolutionTsupport

/-!
# Density of `C¹_c` in `C₀` on `ℝⁿ`

This file proves that compactly supported `C¹` functions are dense in the space `C₀(ℝⁿ, ℝ)` of
continuous functions vanishing at infinity (`C1cScalar.denseRange_toC0`). It is used to extend
bounded linear functionals from the `C¹_c` test space to `C₀`.

The proof has two steps:
1. a `C_c` function is uniformly approximated by its mollification with a smooth bump kernel,
   which is `C¹_c` (`exists_c1c_norm_sub_lt_of_cc`, and a version with support control,
   `exists_c1c_norm_sub_lt_of_cc_tsupport_subset_cthickening`);
2. `C_c` is dense in `C₀`.
-/

namespace Gaussian

open scoped ZeroAtInfty CompactlySupported
open scoped Convolution

noncomputable section

namespace C1cScalar
open ForMathlib

open Topology _root_.Metric _root_.MeasureTheory

variable {n : ℕ}

local notation3 "E" => (Fin n → ℝ)

local instance instSubC0C1cDense : Sub (C₀(E, ℝ)) := ZeroAtInftyContinuousMap.instSub
local instance instAddGroupC0C1cDense : AddGroup (C₀(E, ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup
local instance instNormedAddCommGroupC0C1cDense : NormedAddCommGroup (C₀(E, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup

lemma isCompact_closure_support_toContinuousMap (f : C_c(E, ℝ)) :
    IsCompact (closure (Function.support (ContinuousMap.ofClass f))) := by
  simpa [HasCompactSupport, tsupport] using (f.hasCompactSupport' : HasCompactSupport (f : E → ℝ))

lemma exists_closedBall_subset_of_isCompact {K : Set E} (hK : IsCompact K) :
    ∃ R : ℝ, K ⊆ closedBall (0 : E) R := by
  rcases hK.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  exact ⟨R, hR⟩

/-- Every `C_c` function on `ℝⁿ` is approximated in `C₀` norm within any `ε > 0` by a `C¹_c`
function, namely its convolution with a normalized smooth bump of small radius. -/
lemma exists_c1c_norm_sub_lt_of_cc (f : C_c(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C1cScalar n, ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ < ε := by
  classical
  borelize E
  let μ : MeasureTheory.Measure E := .addHaar
  have hε2 : 0 < ε / 2 := half_pos hε

  let K : Set E := tsupport (f : E → ℝ)
  have hKc : IsCompact K := by
    simpa [K, HasCompactSupport] using (f.hasCompactSupport' : HasCompactSupport (f : E → ℝ))
  have hKclosed : IsClosed K := by
    simpa [K] using (isClosed_tsupport (f := (f : E → ℝ)))

  -- Use uniform continuity on the compact `cthickening 2 K`.
  let K2 : Set E := cthickening (2 : ℝ) K
  have hK2c : IsCompact K2 := hKc.cthickening
  have hUC2 : UniformContinuousOn (f : E → ℝ) K2 :=
    hK2c.uniformContinuousOn_of_continuous (by
      simpa using (f.toContinuousMap.continuous.continuousOn : ContinuousOn (f : E → ℝ) K2))
  rcases Metric.uniformContinuousOn_iff.mp hUC2 (ε / 2) hε2 with ⟨δ, hδpos, hδ⟩

  -- Choose a mollifier radius `r ≤ min δ 1`.
  set r : ℝ := min δ 1 with hr
  have hrpos : 0 < r := lt_min hδpos zero_lt_one
  have hr0 : 0 ≤ r := hrpos.le
  have hr_le_δ : r ≤ δ := by simp [r]
  have hr_le_one : r ≤ 1 := by simp [r]

  -- Bump kernel of outer radius `r` and inner radius `r/2`.
  let φb : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩
  have hφbout : φb.rOut = r := rfl

  -- The mollified function `g = φ_r ⋆ f`.
  let g : E → ℝ := (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → ℝ))

  have hf_aesm : AEStronglyMeasurable (f : E → ℝ) μ :=
    (f.toContinuousMap.continuous.aestronglyMeasurable : AEStronglyMeasurable (f : E → ℝ) μ)

  have hg_smooth : ContDiff ℝ 1 g := by
    have hφ_smooth : ContDiff ℝ (1 : ℕ∞) (fun x : E => φb.normed μ x) :=
      φb.contDiff_normed
    have hφ_comp : HasCompactSupport (fun x : E => φb.normed μ x) := φb.hasCompactSupport_normed
    have hf_loc : LocallyIntegrable (f : E → ℝ) μ :=
      (f.toContinuousMap.continuous.locallyIntegrable (μ := μ))
    have hg' : ContDiff ℝ (1 : ℕ∞) g := by
      simpa [g] using
        (hφ_comp.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
          hφ_smooth hf_loc)
    simpa using hg'

  have hg_comp : HasCompactSupport g := by
    have hcf : HasCompactSupport (fun x : E => φb.normed μ x) := φb.hasCompactSupport_normed
    have hcg : HasCompactSupport (f : E → ℝ) := f.hasCompactSupport'
    simpa [g] using (hcf.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) hcg)

  -- Oscillation estimate needed for the bump convolution bound.
  have hosc : ∀ x₀ : E, ∀ x ∈ ball x₀ φb.rOut, dist (f x) (f x₀) ≤ ε / 2 := by
    intro x₀ x hx
    by_cases hx0K1 : x₀ ∈ cthickening (1 : ℝ) K
    · -- Inside a thickening, both points lie in `K2`.
      have hx0K2 : x₀ ∈ K2 := by
        exact Metric.cthickening_mono (show (1 : ℝ) ≤ 2 by linarith) K hx0K1
      have hx_dist : dist x x₀ ≤ r := by
        have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
        have : dist x x₀ < r := by simpa [hφbout] using this
        exact le_of_lt this
      have hxK2 : x ∈ K2 := by
        -- `x ∈ cthickening (r+1) K ⊆ cthickening 2 K`.
        have hxK1thick : x ∈ cthickening r (cthickening (1 : ℝ) K) :=
          mem_cthickening_of_dist_le x x₀ r (cthickening (1 : ℝ) K) hx0K1 hx_dist
        have hxKrad : x ∈ cthickening (r + 1) K :=
          mem_cthickening_add_of_mem_cthickening_cthickening (α := E) (x := x)
            (hε := hr0) (hδ := by linarith) hxK1thick
        have hrad : cthickening (r + 1) K ⊆ cthickening (2 : ℝ) K := by
          have : r + 1 ≤ (2 : ℝ) := by linarith [hr_le_one]
          exact Metric.cthickening_mono this K
        exact hrad hxKrad
      have hx_lt_δ : dist x x₀ < δ := by
        have : dist x x₀ < r := by
          have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
          simpa [hφbout] using this
        exact lt_of_lt_of_le this hr_le_δ
      exact (hδ x hxK2 x₀ hx0K2 hx_lt_δ).le
    · -- Outside the thickening radius `1`, both values are `0`.
      have hx0_notK : x₀ ∉ K := by
        intro hx0K
        exact hx0K1 ((Metric.self_subset_cthickening (δ := (1 : ℝ)) K) hx0K)
      have hx0_zero : f x₀ = 0 := Cc.eq_zero_of_notMem_tsupport (f := f) (x := x₀) (by
        simpa [K] using hx0_notK)
      have hx_notK : x ∉ K := by
        -- `x` is within distance `r ≤ 1`, so if `x ∈ K` then `x₀ ∈ cthickening 1 K`, contradiction.
        exact notMem_of_notMem_cthickening_of_dist_le (α := E) (s := K) (x₀ := x₀) (x := x)
          (hs := hKclosed) (hx₀ := hx0K1) (hx := by
            have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
            have : dist x x₀ < r := by simpa [hφbout] using this
            exact le_of_lt this)
          (hr := hr_le_one)
      have hx_zero : f x = 0 := Cc.eq_zero_of_notMem_tsupport (f := f) (x := x) (by
        simpa [K] using hx_notK)
      simp [hx0_zero, hx_zero, hε2.le]

  have hdist : ∀ x₀ : E, dist (g x₀) (f x₀) ≤ ε / 2 := by
    intro x₀
    refine ContDiffBump.dist_normed_convolution_le (φ := φb) (μ := μ) (x₀ := x₀)
      (g := (f : E → ℝ)) hf_aesm ?_
    intro x hx
    exact hosc x₀ x hx

  let φ : C1cScalar n := ⟨g, hg_smooth, hg_comp⟩
  refine ⟨φ, ?_⟩

  -- Convert pointwise bound to a `C₀`-norm bound.
  have hnorm : ‖((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF‖ ≤ ε / 2 := by
    refine (BoundedContinuousFunction.norm_le
      (f := ((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF) (le_of_lt hε2)).2 ?_
    intro x
    have h := hdist x
    have h' : ‖g x - f x‖ ≤ ε / 2 := by
      simpa [dist_eq_norm] using h
    have : ‖((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ) x‖ ≤ ε / 2 := by
      have h'' : ‖f x - g x‖ ≤ ε / 2 := by
        simpa [norm_sub_rev] using h'
      simpa [C1cScalar.toC0, φ, g, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h''
    simpa using this
  have : ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ ≤ ε / 2 := by
    simpa using hnorm
  exact lt_of_le_of_lt this (half_lt_self hε)

/-- A `C_c` function `f` is approximated in `C₀` norm within `ε` by a `C¹_c` function whose
topological support lies in the closed `δ`-thickening of `tsupport f`.

The support control is what keeps supports pairwise disjoint when disjoint `C_c` bumps are
replaced by `C¹_c` bumps (`C1cScalar.exists_c1c_of_cc_pairwiseDisjoint_tsupport`). -/
lemma exists_c1c_norm_sub_lt_of_cc_tsupport_subset_cthickening
    (f : C_c(E, ℝ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ φ : C1cScalar n,
      ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ < ε ∧
        tsupport (φ : E → ℝ) ⊆ _root_.Metric.cthickening δ (tsupport (f : E → ℝ)) := by
  classical
  borelize E
  let μ : MeasureTheory.Measure E := .addHaar
  have hε2 : 0 < ε / 2 := half_pos hε

  let K : Set E := tsupport (f : E → ℝ)
  have hKc : IsCompact K := by
    simpa [K, HasCompactSupport] using (f.hasCompactSupport' : HasCompactSupport (f : E → ℝ))
  have hKclosed : IsClosed K := by
    simpa [K] using (isClosed_tsupport (f := (f : E → ℝ)))

  -- Use uniform continuity on the compact `cthickening 2 K`.
  let K2 : Set E := cthickening (2 : ℝ) K
  have hK2c : IsCompact K2 := hKc.cthickening
  have hUC2 : UniformContinuousOn (f : E → ℝ) K2 :=
    hK2c.uniformContinuousOn_of_continuous (by
      simpa using (f.toContinuousMap.continuous.continuousOn : ContinuousOn (f : E → ℝ) K2))
  rcases Metric.uniformContinuousOn_iff.mp hUC2 (ε / 2) hε2 with ⟨δ₀, hδ₀pos, hδ₀⟩

  -- Choose a mollifier radius `r ≤ min δ₀ 1` and also `r ≤ δ` (for support control).
  set r : ℝ := min (min δ₀ 1) δ with hr
  have hrpos : 0 < r := by
    have hminpos : 0 < min δ₀ 1 := lt_min hδ₀pos zero_lt_one
    exact lt_min hminpos hδ
  have hr0 : 0 ≤ r := hrpos.le
  have hr_le_δ₀ : r ≤ δ₀ := by
    have : r ≤ min δ₀ 1 := by simp [r]
    exact le_trans this (min_le_left δ₀ 1)
  have hr_le_one : r ≤ 1 := by
    have : r ≤ min δ₀ 1 := by simp [r]
    exact le_trans this (min_le_right δ₀ 1)
  have hr_le_δ : r ≤ δ := by simp only [inf_le_right, r]

  -- Bump kernel of outer radius `r` and inner radius `r/2`.
  let φb : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩
  have hφbout : φb.rOut = r := rfl

  -- The mollified function `g = φ_r ⋆ f`.
  let g : E → ℝ := (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → ℝ))

  have hf_aesm : AEStronglyMeasurable (f : E → ℝ) μ :=
    (f.toContinuousMap.continuous.aestronglyMeasurable : AEStronglyMeasurable (f : E → ℝ) μ)

  have hg_smooth : ContDiff ℝ 1 g := by
    have hφ_smooth : ContDiff ℝ (1 : ℕ∞) (fun x : E => φb.normed μ x) :=
      φb.contDiff_normed
    have hφ_comp : HasCompactSupport (fun x : E => φb.normed μ x) := φb.hasCompactSupport_normed
    have hf_loc : LocallyIntegrable (f : E → ℝ) μ :=
      (f.toContinuousMap.continuous.locallyIntegrable (μ := μ))
    have hg' : ContDiff ℝ (1 : ℕ∞) g := by
      simpa [g] using
        (hφ_comp.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
          hφ_smooth hf_loc)
    simpa using hg'

  have hg_comp : HasCompactSupport g := by
    have hcf : HasCompactSupport (fun x : E => φb.normed μ x) := φb.hasCompactSupport_normed
    have hcg : HasCompactSupport (f : E → ℝ) := f.hasCompactSupport'
    simpa [g] using (hcf.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) hcg)

  -- Support control.
  have htsupp_g :
      tsupport g ⊆ _root_.Metric.cthickening δ (tsupport (f : E → ℝ)) := by
    have hsmall :
        tsupport (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → ℝ)) ⊆
          _root_.Metric.cthickening φb.rOut (tsupport (f : E → ℝ)) := by
      simpa [g] using
        (Gaussian.tsupport_convolution_bump_normed_subset_cthickening (n := n) (μ := μ) φb (f := (f : E → ℝ)))
    have hmono :
        _root_.Metric.cthickening φb.rOut (tsupport (f : E → ℝ)) ⊆
          _root_.Metric.cthickening δ (tsupport (f : E → ℝ)) := by
      refine _root_.Metric.cthickening_mono ?_ (tsupport (f : E → ℝ))
      simpa [hφbout] using hr_le_δ
    exact hsmall.trans hmono

  -- Oscillation estimate needed for the bump convolution bound.
  have hosc : ∀ x₀ : E, ∀ x ∈ ball x₀ φb.rOut, dist (f x) (f x₀) ≤ ε / 2 := by
    intro x₀ x hx
    by_cases hx0K1 : x₀ ∈ cthickening (1 : ℝ) K
    · -- Inside a thickening, both points lie in `K2`.
      have hx0K2 : x₀ ∈ K2 := by
        exact Metric.cthickening_mono (show (1 : ℝ) ≤ 2 by linarith) K hx0K1
      have hx_dist : dist x x₀ ≤ r := by
        have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
        have : dist x x₀ < r := by simpa [hφbout] using this
        exact le_of_lt this
      have hxK2 : x ∈ K2 := by
        -- `x ∈ cthickening (r+1) K ⊆ cthickening 2 K`.
        have hxK1thick : x ∈ cthickening r (cthickening (1 : ℝ) K) :=
          mem_cthickening_of_dist_le x x₀ r (cthickening (1 : ℝ) K) hx0K1 hx_dist
        have hxKrad : x ∈ cthickening (r + 1) K :=
          mem_cthickening_add_of_mem_cthickening_cthickening (α := E) (x := x)
            (hε := hr0) (hδ := by linarith) hxK1thick
        have hrad : cthickening (r + 1) K ⊆ cthickening (2 : ℝ) K := by
          have : r + 1 ≤ (2 : ℝ) := by linarith [hr_le_one]
          exact Metric.cthickening_mono this K
        exact hrad hxKrad
      have hx_lt_δ₀ : dist x x₀ < δ₀ := by
        have : dist x x₀ < r := by
          have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
          simpa [hφbout] using this
        exact lt_of_lt_of_le this hr_le_δ₀
      exact (hδ₀ x hxK2 x₀ hx0K2 hx_lt_δ₀).le
    · -- Outside the thickening radius `1`, both values are `0`.
      have hx0_notK : x₀ ∉ K := by
        intro hx0K
        exact hx0K1 ((Metric.self_subset_cthickening (δ := (1 : ℝ)) K) hx0K)
      have hx0_zero : f x₀ = 0 := Cc.eq_zero_of_notMem_tsupport (f := f) (x := x₀) (by
        simpa [K] using hx0_notK)
      have hx_notK : x ∉ K := by
        exact notMem_of_notMem_cthickening_of_dist_le (α := E) (s := K) (x₀ := x₀) (x := x)
          (hs := hKclosed) (hx₀ := hx0K1) (hx := by
            have : dist x x₀ < φb.rOut := by simpa [Metric.mem_ball] using hx
            have : dist x x₀ < r := by simpa [hφbout] using this
            exact le_of_lt this)
          (hr := hr_le_one)
      have hx_zero : f x = 0 := Cc.eq_zero_of_notMem_tsupport (f := f) (x := x) (by
        simpa [K] using hx_notK)
      simp [hx0_zero, hx_zero, hε2.le]

  have hdist : ∀ x₀ : E, dist (g x₀) (f x₀) ≤ ε / 2 := by
    intro x₀
    refine ContDiffBump.dist_normed_convolution_le (φ := φb) (μ := μ) (x₀ := x₀)
      (g := (f : E → ℝ)) hf_aesm ?_
    intro x hx
    exact hosc x₀ x hx

  let φ : C1cScalar n := ⟨g, hg_smooth, hg_comp⟩
  refine ⟨φ, ?_, ?_⟩
  · -- convert pointwise bound to a `C₀`-norm bound as in `exists_c1c_norm_sub_lt_of_cc`
    have hnorm : ‖((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF‖ ≤ ε / 2 := by
      refine (BoundedContinuousFunction.norm_le
        (f := ((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ).toBCF) (le_of_lt hε2)).2 ?_
      intro x
      have h := hdist x
      have h' : ‖g x - f x‖ ≤ ε / 2 := by
        simpa [dist_eq_norm] using h
      have : ‖((ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ) x‖ ≤ ε / 2 := by
        have h'' : ‖f x - g x‖ ≤ ε / 2 := by
          simpa [norm_sub_rev] using h'
        simpa [C1cScalar.toC0, φ, g, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h''
      simpa using this
    have : ‖(ZeroAtInftyContinuousMap.ofClass f) - C1cScalar.toC0 (n := n) φ‖ ≤ ε / 2 := by
      simpa using hnorm
    exact lt_of_le_of_lt this (half_lt_self hε)
  · -- support control
    simpa [C1cScalar.toC0, φ] using htsupp_g

/-- `C¹_c` functions are dense in `C₀(ℝⁿ, ℝ)`. -/
theorem denseRange_toC0 :
    DenseRange (fun φ : C1cScalar n => C1cScalar.toC0 (n := n) φ) := by
  classical
  refine Metric.denseRange_iff.2 ?_
  intro f ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases SignedRMK.exists_cc_norm_sub_lt (X := E) f hε2 with ⟨g, hg⟩
  rcases exists_c1c_norm_sub_lt_of_cc (n := n) g hε2 with ⟨φ, hφ⟩
  refine ⟨φ, ?_⟩
  have htri :
      dist f (C1cScalar.toC0 (n := n) φ) ≤
        dist f (ZeroAtInftyContinuousMap.ofClass g) + dist (ZeroAtInftyContinuousMap.ofClass g) (C1cScalar.toC0 (n := n) φ) := by
    simpa using dist_triangle f (ZeroAtInftyContinuousMap.ofClass g) (C1cScalar.toC0 (n := n) φ)
  have : dist f (C1cScalar.toC0 (n := n) φ) < ε / 2 + ε / 2 := by
    refine lt_of_le_of_lt htri ?_
    exact add_lt_add_of_lt_of_lt (by simpa [dist_eq_norm] using hg) (by simpa [dist_eq_norm] using hφ)
  simpa [two_mul] using this

end C1cScalar

end

end Gaussian
