import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.Cutoff.LinearSumPoly
import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.CubeGaussian.Lindeberg.RhsBound
import Invariance.FKMW.CubeGaussian.Bridge
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.GaussianMollifyError
import Invariance.FKMW.Cutoff.Mass.CubeParameterChoice
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

local notation "Measure" => MeasureTheory.Measure
local notation "IsProbabilityMeasure" => MeasureTheory.IsProbabilityMeasure
local notation "LocallyIntegrable" => MeasureTheory.LocallyIntegrable
local notation "volume" => MeasureTheory.volume

section

open CutoffBump StandardizedWeight LipschitzSmoothApprox1D

noncomputable section

/-!
# Cube-side lower bound on the cutoff mass

A step of the cutoff argument in the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer. This file proves the lower bound
`σ/32 ≤ cubeMeanP n p (fun x => triBump σ (SBool n r p x))` on the cube expectation of the
cutoff of the standardized Hamming weight, for `n` large in terms of `σ` and `p`.

The cube expectation is compared with the Gaussian one (bounded below in
`Invariance.FKMW.Cutoff.Mass.LowerBound`) by the smooth Lindeberg replacement applied to the
linear functional `x ↦ (∑ i, x i) / √n`, on the common probability space of
`Invariance.FKMW.CubeGaussian.Telescoped`, after mollifying the cutoff.

## Main results

* `abs_cubeMeanP_mollify_triBump_sub_gaussianMean_mollify_triBump`: the replacement bound for
  the mollified cutoff.
* `cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo`: the lower bound, given an error budget.
* `cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n`: the lower bound for large `n`.
-/

namespace CutoffMassCube
open Boolean

variable {n r : ℕ}

/-! ### The linear functional as a multilinear polynomial -/
-- `linearSumPoly`, `linearSumPoly_eval`, and the supporting coefficient/`polySplitB` lemmas are
-- provided by `Invariance.FKMW.Cutoff.LinearSumPoly`.

/-! ### Evaluate the linear functional on standardized Bool inputs -/

lemma linearSumPoly_eval_stdBool_eq_SBool
    {n r : ℕ} (hn_pos : 0 < n) (p0 : ℝ) (hp : p0 = (r : ℝ) / n) (x : Fin n → Bool) :
    (linearSumPoly n).eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p0 (x i)) =
      StandardizedWeight.SBool n r p0 x := by
  classical
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  -- Rewrite the slice-size parameter `r` as `n*p0`.
  have hr : (r : ℝ) = (n : ℝ) * p0 :=
    StandardizedWeight.cast_r_eq_n_mul_p_of_hp (n := n) (r := r) hn_pos (p := p0) hp
  -- Expand both sides; it remains to match the two normalizations.
  simp only [CubeGaussian.stdBool, div_eq_mul_inv, linearSumPoly_eval, one_mul, SBool_def, hr,
    mul_comm, mul_left_comm]
  -- The cube sum of indicators is `hammingWeight x`.
  have hsum_bool :
      (∑ i : Fin n, (if x i then (1 : ℝ) else 0)) = (hammingWeight x : ℝ) := by
    classical
    have hfilter :
        (∑ i ∈ (Finset.univ : Finset (Fin n)) with x i, (1 : ℝ)) =
          ∑ i ∈ (Finset.univ : Finset (Fin n)), (if x i then (1 : ℝ) else 0) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
    simp [hammingWeight]

  have hsum_sub :
      (∑ i : Fin n, ((if x i then (1 : ℝ) else 0) - p0)) =
        (hammingWeight x : ℝ) - p0 * (n : ℝ) := by
    classical
    have hsub :
        (∑ i ∈ (Finset.univ : Finset (Fin n)), ((if x i then (1 : ℝ) else 0) - p0)) =
          (∑ i ∈ (Finset.univ : Finset (Fin n)), (if x i then (1 : ℝ) else 0)) -
            ∑ _i ∈ (Finset.univ : Finset (Fin n)), p0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.sum_sub_distrib, hsum_bool, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]

  have hinv_sqrt :
      (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (p0 * (1 - p0)))⁻¹ =
        (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ := by
    have harg : p0 * ((n : ℝ) * (1 - p0)) = (n : ℝ) * (p0 * (1 - p0)) := by
      ring_nf
    have hsqrt_mul :
        Real.sqrt ((n : ℝ) * (p0 * (1 - p0))) = Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0)) := by
      have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
      simp
    calc
      (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (p0 * (1 - p0)))⁻¹
          = (Real.sqrt (p0 * (1 - p0)))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
              simp [mul_comm]
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (p0 * (1 - p0)))⁻¹ := by
            simp only [mul_comm, mul_inv_rev]
      _ = (Real.sqrt ((n : ℝ) * (p0 * (1 - p0))))⁻¹ := by
            simp [hsqrt_mul]
      _ = (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ := by
            simp [harg]

  -- The `if ... = true` form can appear after the earlier `simp`; normalize it first.
  have : (∑ i : Fin n, ((if x i = true then 1 else 0) - p0)) =
      (hammingWeight x : ℝ) - p0 * (n : ℝ) := by
    simpa using hsum_sub
  have hsum_mul :
      (∑ i : Fin n, ((if x i = true then 1 else 0) - p0) * (Real.sqrt (p0 * (1 - p0)))⁻¹) =
        (∑ i : Fin n, ((if x i = true then 1 else 0) - p0)) * (Real.sqrt (p0 * (1 - p0)))⁻¹ := by
    simpa using
      (Finset.sum_mul (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => ((if x i = true then 1 else 0) - p0))
        (a := (Real.sqrt (p0 * (1 - p0)))⁻¹)).symm
  rw [hsum_mul, this]
  -- A `calc` keeps `simp` from trying cancellation lemmas.
  set T : ℝ := (hammingWeight x : ℝ) - p0 * (n : ℝ)
  calc
    (Real.sqrt (n : ℝ))⁻¹ * (T * (Real.sqrt (p0 * (1 - p0)))⁻¹) =
        T * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (p0 * (1 - p0)))⁻¹) := by
          simp only [mul_comm, mul_assoc, T]
    _ = T * (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ := by
          simp [hinv_sqrt, T]
    _ = (Real.sqrt (p0 * ((n : ℝ) * (1 - p0))))⁻¹ * T := by
          simp [mul_comm, T]

/-! ### `polySplitB` for the linear functional is constant -/

-- `polySplitB_linearSumPoly` is provided by `Invariance.FKMW.Cutoff.LinearSumPoly`.

/-! ### Smooth replacement bound for the standardized sum -/

open CubeGaussian

variable {p : ℝ}

/-- Smooth replacement for the standardized sum: for the mollified cutoff
`ψs = mollify k (triBump σ)`, the cube expectation of `ψs(SBool)` and the Gaussian expectation of
`ψs((∑ i, z i)/√n)` differ by at most `(M/6) · (1/√(p(1-p)) + 3) / √n`, where
`M = ∫ |(mollifierKernel k)'''|`. -/
lemma abs_cubeMeanP_mollify_triBump_sub_gaussianMean_mollify_triBump
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hrp : p = (r : ℝ) / n)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (k : ℕ) :
    let ψs : ℝ → ℝ := mollify k (triBump σ)
    |cubeMeanP n p (fun x => ψs (SBool n r p x))
        - Gaussian.gaussianMean n (fun z => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
      ≤
      ((∫ t, |iteratedDeriv 3 (mollifierKernel k) t|
          ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
        ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
  intro ψs
  classical
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := le_of_lt hp_lt_one
  have : IsProbabilityMeasure (μΩ (n := n) p) :=
    CubeGaussian.μ_isProbabilityMeasure (n := n) (p := p) hp0 hp1

  -- Smoothness and uniform derivative bounds for `ψs`.
  have htri_cont : Continuous (triBump σ) := by
    -- Lipschitz implies continuous.
    exact (CutoffBump.lipschitzWith_triBump σ).continuous
  have htri_bdd : ∀ t : ℝ, |triBump σ t| ≤ 1 := by
    intro t
    by_cases hσ0 : σ = 0
    · simp [triBump, hσ0]
    · have hσ' : 0 < σ := lt_of_le_of_ne (le_of_lt hσ_pos) (Ne.symm hσ0)
      simpa using (CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ' t)
  have hψs_cont : Continuous ψs := by
    -- `mollify` of a continuous function is smooth, hence continuous.
    have hloc : MeasureTheory.LocallyIntegrable (triBump σ) (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
      htri_cont.locallyIntegrable (μ := (volume : Measure ℝ))
    exact (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := triBump σ) hloc).continuous
  have hψs_bdd : ∀ t : ℝ, |ψs t| ≤ 1 := by
    simpa [ψs] using
      (LipschitzSmoothApprox1D.abs_mollify_le_one_of_abs_le_one (k := k) (f := triBump σ)
        htri_cont htri_bdd)
  have hψs_smooth : ContDiff ℝ 3 ψs := by
    have hloc : MeasureTheory.LocallyIntegrable (triBump σ) (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
      htri_cont.locallyIntegrable (μ := (volume : Measure ℝ))
    refine (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := triBump σ) hloc).of_le ?_
    -- The goal carries an extra `WithTop` layer from coercions; reduce it to `3 ≤ ⊤` in `ℕ∞` by
    -- `change`, since `simp` would rewrite `a ≤ ⊤` to `True`.
    change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact (WithTop.coe_le_coe (α := ℕ∞)).2 le_top
  have hM : ∀ z, |iteratedDeriv 3 ψs z|
      ≤ ∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ) := by
    intro z
    simpa [ψs] using
      (LipschitzSmoothApprox1D.abs_iteratedDeriv_three_mollify_le (k := k) (f := triBump σ)
        htri_cont htri_bdd z)
  have hA1 : ∀ t : ℝ, |deriv ψs t|
      ≤ ∫ u, |deriv (mollifierKernel k) u| ∂(volume : Measure ℝ) := by
    intro t
    simpa [ψs] using
      (LipschitzSmoothApprox1D.abs_deriv_mollify_le (k := k) (f := triBump σ) htri_cont htri_bdd t)
  have hA2 : ∀ t : ℝ, |iteratedDeriv 2 ψs t|
      ≤ ∫ u, |iteratedDeriv 2 (mollifierKernel k) u| ∂(volume : Measure ℝ) := by
    intro t
    simpa [ψs] using
      (LipschitzSmoothApprox1D.abs_iteratedDeriv_two_mollify_le (k := k) (f := triBump σ) htri_cont htri_bdd t)

  -- The smooth cube-to-Gaussian invariance bound on the common space, for the linear polynomial.
  set poly : MultilinearPoly n := linearSumPoly n
  set M : ℝ := ∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)
  have htel :=
    CubeGaussian.abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap
      (n := n) (poly := poly) (p0 := p) (hp0 := hp_pos) (hp1 := hp_lt_one)
      (ψ := ψs) (hψ := hψs_smooth) (M := M) (hM := by simpa [M] using hM)
      (A0 := (1 : ℝ))
      (A1 := ∫ u, |deriv (mollifierKernel k) u| ∂(volume : Measure ℝ))
      (A2 := ∫ u, |iteratedDeriv 2 (mollifierKernel k) u| ∂(volume : Measure ℝ))
      (hψ_bdd := by simpa using hψs_bdd)
      (hderiv_bdd := by simpa using hA1)
      (hderiv2_bdd := by simpa using hA2)

  -- Bound the Lindeberg RHS for the linear polynomial explicitly.
  have hstep_bound :
      (∑ k0 : Fin n,
          LindebergTelescope.stepSup (n := n)
              (fun s k0 =>
                (M / 6) *
                  ∫ ω,
                      (|Lindeberg.polySplitB poly k0 (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)) *
                        ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k0 ω| ^ (3 : ℕ)) +
                          (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k0 s) k0 ω| ^ (3 : ℕ)))
                      ∂(μΩ (n := n) p))
              k0)
        ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
    classical
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (ne_of_gt (Real.sqrt_pos.2 hn0))
    -- Each `polySplitB` is the constant `1/√n`, so `∫ |polySplitB|^3 = (1/√n)^3`.
    have hpolySplitB_const (k0 : Fin n) (s : Finset (Fin n)) :
        (∫ ω : CubeGaussian.Ω n,
            (|Lindeberg.polySplitB poly k0 (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤ |(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ) := by
      have hconst :
          (fun ω : CubeGaussian.Ω n =>
              (|Lindeberg.polySplitB poly k0 (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)))
            = fun _ => |(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ) := by
        funext ω
        simp [poly, polySplitB_linearSumPoly]
      simp [hconst]
    -- Bound each stage integral uniformly by `|(1/√n)|^3 * ((1/√(p(1-p)))+3)`.
    have hstage_bound (k0 : Fin n) :
        LindebergTelescope.stepSup (n := n)
            (fun s k0 =>
              (M / 6) *
                ∫ ω : CubeGaussian.Ω n,
                    (|Lindeberg.polySplitB poly k0 (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k0 ω| ^ (3 : ℕ)) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k0 s) k0 ω| ^ (3 : ℕ)))
                    ∂(μΩ (n := n) p))
            k0
          ≤ (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) := by
      classical
      unfold LindebergTelescope.stepSup
      refine
        (Finset.sup'_le_iff (s := (Finset.univ.powerset : Finset (Finset (Fin n))))
          (H := by simp)
          (f := fun s => if k0 ∈ s then 0 else
            (M / 6) *
              ∫ ω : CubeGaussian.Ω n,
                  (|Lindeberg.polySplitB poly k0 (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)) *
                    ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k0 ω| ^ (3 : ℕ)) +
                      (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k0 s) k0 ω| ^ (3 : ℕ)))
                  ∂(μΩ (n := n) p))
          (a := (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
              ((1 / Real.sqrt (p * (1 - p))) + 3))).2 ?_
      intro s hs
      by_cases hk0 : k0 ∈ s
      · simp [hk0]
        have hM0 : 0 ≤ M := by
          refine MeasureTheory.integral_nonneg ?_
          intro t
          exact abs_nonneg _
        have hM6_nonneg : 0 ≤ M / 6 := by
          exact div_nonneg hM0 (by norm_num)
        have : 0 ≤ (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) := by
          have hp_mul : 0 < p * (1 - p) := Invariance.FKMW.p_mul_one_sub_p_pos hp_pos hp_lt_one
          have : 0 ≤ (1 / Real.sqrt (p * (1 - p))) + 3 := by
            have : 0 ≤ (1 / Real.sqrt (p * (1 - p))) := by
              have : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hp_mul
              positivity
            positivity
          positivity
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      · have hk0' : k0 ∉ s := hk0
        have hle_int :
            (∫ ω : CubeGaussian.Ω n,
                (|Lindeberg.polySplitB poly k0 (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)) *
                  ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k0 ω| ^ (3 : ℕ)) +
                    (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k0 s) k0 ω| ^ (3 : ℕ)))
                ∂(μΩ (n := n) p))
              ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
                  ((1 / Real.sqrt (p * (1 - p))) + 3) := by
          have :=
            CubeGaussian.integral_abs_polySplitB_pow_three_mul_abs_coord_add_le_of_polySplitB_bound
              (n := n) (p0 := p) (s := s) (k := k0) (hp0 := hp_pos) (hp1 := hp_lt_one)
              (poly := poly) hk0' (C := (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)))
              (hC := hpolySplitB_const (k0 := k0) (s := s))
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hM6_nonneg : 0 ≤ M / 6 := by
          have : 0 ≤ M := by
            refine MeasureTheory.integral_nonneg ?_
            intro t
            exact abs_nonneg _
          exact div_nonneg this (by norm_num)
        have := mul_le_mul_of_nonneg_left hle_int hM6_nonneg
        simpa [hk0, mul_assoc, mul_left_comm, mul_comm] using this
    -- Sum over `k0` and simplify `n * (1/√n)^3 = 1/√n`.
    have hsum_le :
        (∑ k0 : Fin n,
            LindebergTelescope.stepSup (n := n)
                (fun s k0 =>
                  (M / 6) *
                    ∫ ω : CubeGaussian.Ω n,
                        (|Lindeberg.polySplitB poly k0 (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ)) *
                          ((|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s k0 ω| ^ (3 : ℕ)) +
                            (|LindebergTelescope.replaceOn (n := n) (X n p) (Y n) (insert k0 s) k0 ω| ^ (3 : ℕ)))
                        ∂(μΩ (n := n) p))
                k0)
          ≤
          ∑ k0 : Fin n, (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) := by
      refine Finset.sum_le_sum ?_
      intro k0 hk0
      exact hstage_bound (k0 := k0)

    have habs_sqrt :
        |(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ) = (1 / Real.sqrt (n : ℝ)) ^ (3 : ℕ) := by
      have hpos : 0 ≤ (1 / Real.sqrt (n : ℝ)) := by positivity
      simp only [one_div, abs_inv, inv_pow, inv_inj, abs_nonneg, sqrt_nonneg, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, pow_left_inj₀, abs_eq_self]

    have hn_simp :
        (n : ℝ) * ((1 / Real.sqrt (n : ℝ)) ^ (3 : ℕ)) = (1 / Real.sqrt (n : ℝ)) := by
      have hsqrt_ne0 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn0)
      have hn_eq : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ (2 : ℕ) := by
        have : (Real.sqrt (n : ℝ)) ^ (2 : ℕ) = (n : ℝ) := by
          have : 0 ≤ (n : ℝ) := by positivity
          simp [this]
        simp [this]
      calc
        (n : ℝ) * (1 / Real.sqrt (n : ℝ)) ^ (3 : ℕ)
            = (Real.sqrt (n : ℝ)) ^ (2 : ℕ) * (1 / Real.sqrt (n : ℝ)) ^ (3 : ℕ) := by
                simp
        _ = (1 / Real.sqrt (n : ℝ)) := by
              field_simp [hsqrt_ne0]

    have hsum :
        (∑ k0 : Fin n, (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            ((1 / Real.sqrt (p * (1 - p))) + 3))
          =
          (n : ℝ) * ((M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            ((1 / Real.sqrt (p * (1 - p))) + 3)) := by
      simp only [one_div, abs_inv, inv_pow, mul_comm, mul_left_comm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

    have hsum_simp :
        (∑ k0 : Fin n, (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            ((1 / Real.sqrt (p * (1 - p))) + 3))
          = (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
      rw [hsum, habs_sqrt]
      calc
        (n : ℝ) *
            ((M / 6) * ((1 / Real.sqrt (n : ℝ)) ^ (3 : ℕ)) *
              ((1 / Real.sqrt (p * (1 - p))) + 3))
            =
            (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
              ((n : ℝ) * ((1 / Real.sqrt (n : ℝ)) ^ (3 : ℕ))) := by
              simp [mul_assoc, mul_left_comm, mul_comm]
        _ =
            (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (1 / Real.sqrt (n : ℝ)) := by
              rw [hn_simp]
        _ =
            (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
              simp only [div_eq_mul_inv, mul_comm, one_mul, mul_left_comm]

    have hsum_bound :
        (∑ k0 : Fin n, (M / 6) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) *
            ((1 / Real.sqrt (p * (1 - p))) + 3))
          ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) :=
      le_of_eq hsum_simp
    exact le_trans hsum_le hsum_bound

  -- Turn the Lindeberg RHS bound into the desired cube-vs-Gaussian expectation inequality.
  have hmain : |∫ ω, ψs (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) Finset.univ i ω))
                  ∂(μΩ (n := n) p)
                - ∫ ω, ψs (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω))
                  ∂(μΩ (n := n) p)|
              ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
    exact le_trans htel hstep_bound

  -- Identify the endpoints with `cubeMeanP` and `gaussianMean`.
  have hempty :
    (∫ ω, ψs (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω))
        ∂(μΩ (n := n) p))
      =
    cubeMeanP n p (fun x => ψs (SBool n r p x)) := by
    -- `replaceOn ∅ = X`; then map along `projBool`.
    have hx :
        (fun ω : CubeGaussian.Ω n =>
          ψs (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) ∅ i ω)))
          =
        fun ω : CubeGaussian.Ω n => ψs (poly.eval (fun i => X n p i ω)) := by
      funext ω
      simp [LindebergTelescope.replaceOn]
    have hproj :=
      integral_comp_projBool_eq_cubeMeanP (n := n) (p := p) (hp0 := hp0) (hp1 := hp1)
        (g := fun x : Fin n → Bool =>
          ψs (poly.eval (fun i => stdBool p (x i))))
    -- rewrite `poly.eval` as `SBool` using `linearSumPoly_eval` and `p = r/n`.
    have hS :
        (fun x : Fin n → Bool => ψs (poly.eval (fun i => stdBool p (x i))))
          =
        fun x : Fin n → Bool => ψs (SBool n r p x) := by
      funext x
      have hnorm :
          poly.eval (fun i => Invariance.FKMW.CubeGaussian.stdBool p (x i)) = SBool n r p x := by
        simpa [poly] using
          (CutoffMassCube.linearSumPoly_eval_stdBool_eq_SBool (n := n) (r := r) hn_pos (p0 := p)
            (hp := hrp) x)
      simp [hnorm]
    simpa [μΩ, X, projBool, hx, hS] using hproj
  have huniv :
      (∫ ω, ψs (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) Finset.univ i ω))
          ∂(μΩ (n := n) p))
        =
      Gaussian.gaussianMean n (fun z => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) := by
    -- `replaceOn univ = Y`; then map along `projGauss`.
    have hy :
        (fun ω : CubeGaussian.Ω n =>
          ψs (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) Finset.univ i ω)))
          =
        fun ω : CubeGaussian.Ω n => ψs (poly.eval (fun i => Y n i ω)) := by
      funext ω
      simp [LindebergTelescope.replaceOn]
    have hproj :=
      CubeGaussian.integral_comp_projGauss_eq_gaussianMean (n := n) (p := p) hp0 hp1
        (F := fun z : Fin n → ℝ => ψs (poly.eval z))
        (hF := by
          have hψs_meas : Measurable ψs := hψs_cont.measurable
          exact hψs_meas.comp (MultilinearPoly.measurable_eval (n := n) poly))
    have hpoly :
        (fun z : Fin n → ℝ => ψs (poly.eval z))
          =
        fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) := by
      funext z
      simp only [linearSumPoly_eval, div_eq_mul_inv, one_mul, mul_comm, poly]
    simpa [μΩ, projGauss_eq, Y, hy, hpoly] using hproj

  have hmain' :
      |Gaussian.gaussianMean n (fun z => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x => ψs (SBool n r p x))|
        ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
    have hemptyX :
        (∫ ω, ψs (poly.eval (fun i => X n p i ω)) ∂(μΩ (n := n) p)) =
          cubeMeanP n p (fun x => ψs (SBool n r p x)) := by
      simpa [LindebergTelescope.replaceOn] using hempty
    have hunivY :
        (∫ ω, ψs (poly.eval (fun i => Y n i ω)) ∂(μΩ (n := n) p)) =
          Gaussian.gaussianMean n (fun z => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) := by
      simpa [LindebergTelescope.replaceOn] using huniv
    have hmainYX :
        |(∫ ω, ψs (poly.eval (fun i => Y n i ω)) ∂(μΩ (n := n) p)) -
            (∫ ω, ψs (poly.eval (fun i => X n p i ω)) ∂(μΩ (n := n) p))|
          ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
      simpa [LindebergTelescope.replaceOn] using hmain
    simpa [hunivY, hemptyX, abs_sub_comm] using hmainYX
  have hmain'' :
      |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
          Gaussian.gaussianMean n (fun z => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
        ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) := by
    simpa [abs_sub_comm] using hmain'
  simpa [M, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmain''

end CutoffMassCube

/-! ### Quantitative cube-side cutoff-mass lower bound for raw `triBump` -/

namespace CutoffMassCubeLowerBound
open Boolean

open CutoffBump StandardizedWeight LipschitzSmoothApprox1D

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma abs_cubeMeanP_sub_le_of_pointwise_sub_le
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (F G : (Fin n → Bool) → ℝ) (δ : ℝ)
    (hδ : ∀ x, |F x - G x| ≤ δ) :
    |cubeMeanP n p F - cubeMeanP n p G| ≤ δ := by
  classical
  -- Normalize the `DecidableEq (Fin n)` instance to avoid definitional-equality issues in
  -- `cubeWeight_sum_eq_one`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst

  have hlin : cubeMeanP n p F - cubeMeanP n p G = cubeMeanP n p (fun x => F x - G x) := by
    unfold cubeMeanP
    symm
    simp only [sub_mul, Finset.sum_sub_distrib]

  have habs :
      |cubeMeanP n p F - cubeMeanP n p G| = |cubeMeanP n p (fun x => F x - G x)| := by
    simp only [hlin]
  rw [habs]

  have h_abs := Boolean.abs_cubeMeanP_le (n := n) (p := p) hp_pos hp_lt_one (fun x => F x - G x)
  have hle :
      cubeMeanP n p (fun x => |F x - G x|) ≤ cubeMeanP n p (fun _ => δ) := by
    unfold cubeMeanP
    refine Finset.sum_le_sum ?_
    intro x hx
    have hw_nonneg :
        0 ≤ (∏ i : Fin n, if x i then p else (1 - p)) :=
      Boolean.cubeWeight_nonneg (n := n) (p := p) hp_pos hp_lt_one x
    have : |F x - G x| * (∏ i : Fin n, if x i then p else (1 - p))
        ≤ δ * (∏ i : Fin n, if x i then p else (1 - p)) :=
      mul_le_mul_of_nonneg_right (hδ x) hw_nonneg
    simpa [mul_assoc] using this
  have hδ' : cubeMeanP n p (fun _ : (Fin n → Bool) => δ) = δ := by
    have hone : cubeMeanP n p (fun _ : (Fin n → Bool) => (1 : ℝ)) = 1 :=
      Boolean.cubeMeanP_const_one (n := n) (p := p)
    have hscale : cubeMeanP n p (fun _ : (Fin n → Bool) => δ) = δ * cubeMeanP n p (fun _ => (1 : ℝ)) := by
      classical
      unfold cubeMeanP
      simp only [one_mul, Finset.mul_sum]
    simp only [hscale, hone, mul_one]
  calc
    |cubeMeanP n p (fun x => F x - G x)|
        ≤ cubeMeanP n p (fun x => |F x - G x|) := h_abs
    _ ≤ cubeMeanP n p (fun _ => δ) := hle
    _ = δ := hδ'

/-- The cube and Gaussian expectations of the raw cutoff `triBump σ` of the standardized sum differ
by at most `BE + 2δ`, where `BE` is the smooth replacement error for the mollified cutoff
`mollify k (triBump σ)` and `δ = (1/σ) · rOut` bounds the mollification error pointwise. -/
lemma abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta
    (hn_pos : 0 < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hrp : p = (r : ℝ) / n)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (k : ℕ) :
    let ψ : ℝ → ℝ := triBump σ
    let δ : ℝ := (‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut
    let BE : ℝ :=
      ((∫ t, |iteratedDeriv 3 (mollifierKernel k) t|
          ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)
    |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
      ≤ BE + 2 * δ := by
  intro ψ δ BE
  classical
  let ψs : ℝ → ℝ := mollify k ψ

  have hpoint : ∀ t : ℝ, |ψs t - ψ t| ≤ δ := by
    intro t
    have hLip : LipschitzWith ‖((1 / σ : ℝ))‖₊ ψ := by
      simpa [ψ] using (CutoffBump.lipschitzWith_triBump σ)
    have := LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith (f := ψ) hLip k t
    simpa [ψs, δ, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using this

  have hcube_moll :
      |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
          cubeMeanP n p (fun x => ψs (SBool n r p x))| ≤ δ := by
    have hδ :
        ∀ x : Fin n → Bool, |ψ (SBool n r p x) - ψs (SBool n r p x)| ≤ δ := by
      intro x
      simpa [abs_sub_comm] using (hpoint (SBool n r p x))
    simpa [abs_sub_comm] using
      (abs_cubeMeanP_sub_le_of_pointwise_sub_le (n := n) (p := p) hp_pos hp_lt_one
        (F := fun x => ψ (SBool n r p x)) (G := fun x => ψs (SBool n r p x)) (δ := δ) hδ)

  have hgauss_moll :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ δ := by
    have hψ_cont : Continuous ψ := by
      simpa [ψ] using (CutoffBump.lipschitzWith_triBump σ).continuous
    have hψs_cont : Continuous ψs := by
      have hloc : MeasureTheory.LocallyIntegrable ψ (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
        hψ_cont.locallyIntegrable (μ := (volume : Measure ℝ))
      simpa [ψs] using
        (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψ) hloc).continuous
    have hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1 := by
      intro t
      simpa [ψ] using (CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos t)
    have hψs_bdd : ∀ t : ℝ, |ψs t| ≤ 1 + δ := by
      intro t
      have htri : |ψ t| ≤ 1 := hψ_bdd t
      have hdiff : |ψs t - ψ t| ≤ δ := hpoint t
      have : |ψs t| ≤ |ψs t - ψ t| + |ψ t| := by
        have hdecomp : ψs t = (ψs t - ψ t) + ψ t := by ring
        have habs : |ψs t| = |(ψs t - ψ t) + ψ t| := congrArg abs hdecomp
        calc
          |ψs t| = |(ψs t - ψ t) + ψ t| := habs
          _ ≤ |ψs t - ψ t| + |ψ t| := abs_add_le _ _
      have hδ1 : |ψs t| ≤ δ + 1 := by
        exact le_trans this (add_le_add hdiff htri)
      simpa [add_comm] using hδ1
    exact Cutoff.abs_gaussianMean_linearSum_sub_le_of_pointwise_sub_le
      (n := n) (ψ := ψ) (ψs := ψs) (Bψ := 1) (Bψs := 1 + δ) (δ := δ)
      hψ_cont hψs_cont hψ_bdd hψs_bdd (fun t => by simpa [abs_sub_comm] using hpoint t)

  have hBE :
      |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ BE := by
    have h :=
      (CutoffMassCube.abs_cubeMeanP_mollify_triBump_sub_gaussianMean_mollify_triBump (n := n) (r := r)
        (hn_pos := hn_pos) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hrp := hrp)
        (σ := σ) (hσ_pos := hσ_pos) (k := k))
    simpa [ψ, ψs, BE] using h

  -- Combine the three bounds.
  have htriangle :
      |(cubeMeanP n p (fun x => ψ (SBool n r p x))) -
          (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))|
        ≤
        |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
            cubeMeanP n p (fun x => ψs (SBool n r p x))| +
          |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| +
          |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| := by
    -- Expand `a - d` into a telescoping sum and apply `abs_add_le` twice.
    have htel :
        (cubeMeanP n p (fun x => ψ (SBool n r p x)) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))
          =
        (cubeMeanP n p (fun x => ψ (SBool n r p x)) -
              cubeMeanP n p (fun x => ψs (SBool n r p x))) +
          (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
              Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))) +
          (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
              Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))) := by
      ring
    have : |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
          =
          |(cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))) +
            (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))) +
            (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))| := by
      simp
    calc
      |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
          = |(cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))) +
            (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))) +
            (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))| := this
      _ ≤
          |(cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))) +
            (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))| +
            |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| := by
          simpa [add_assoc] using
            (abs_add_le
              ((cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                  cubeMeanP n p (fun x => ψs (SBool n r p x))) +
                (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                  Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))))
              (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))))
      _ ≤
          (|cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))| +
            |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|) +
            |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| := by
          gcongr
          exact abs_add_le _ _

  have habs_gauss :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ δ := by
    simpa [abs_sub_comm] using hgauss_moll

  have habs_total :
      |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
        ≤ (δ + BE) + δ := by
    refine le_trans htriangle ?_
    have h12 :
        |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
              cubeMeanP n p (fun x => ψs (SBool n r p x))| +
            |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
              Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
          ≤ δ + BE := add_le_add hcube_moll hBE
    have h123 :
        (|cubeMeanP n p (fun x => ψ (SBool n r p x)) -
              cubeMeanP n p (fun x => ψs (SBool n r p x))| +
            |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
              Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|)
            +
          |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
              Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
          ≤ (δ + BE) + δ := add_le_add h12 habs_gauss
    simpa [add_assoc] using h123
  have hsum : (δ + BE) + δ = BE + 2 * δ := by ring
  rw [hsum] at habs_total
  exact habs_total

/-- Cube-side cutoff mass lower bound for a given smoothing parameter `k`: if the replacement
error `BE` plus twice the mollification error is at most `σ/32`, then
`σ/32 ≤ 𝔼_p[triBump σ (SBool)]`. It follows from the Gaussian lower bound `σ/16` and
`abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta`. -/
lemma cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo
    (hn_pos : 0 < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hrp : p = (r : ℝ) / n)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (k : ℕ)
    (hErr :
      (((∫ t, |iteratedDeriv 3 (mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut) ≤ σ / 32) :
    (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => triBump σ (SBool n r p x)) := by
  classical
  let ψ : ℝ → ℝ := triBump σ
  let ψs : ℝ → ℝ := mollify k ψ
  let δ : ℝ := (‖((1 / σ : ℝ))‖₊ : ℝ) * (mollifierBump k).rOut
  let BE : ℝ :=
    ((∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ)) / 6) *
        ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)

  have hδ_nonneg : 0 ≤ δ := by
    have : 0 ≤ (‖((1 / σ : ℝ))‖₊ : ℝ) := by exact_mod_cast (show (0 : NNReal) ≤ ‖((1 / σ : ℝ))‖₊ from bot_le)
    exact mul_nonneg this (le_of_lt (mollifierRadius_pos k))

  have hpoint : ∀ t : ℝ, |ψs t - ψ t| ≤ δ := by
    intro t
    have hLip : LipschitzWith ‖((1 / σ : ℝ))‖₊ ψ := by
      simpa [ψ] using (CutoffBump.lipschitzWith_triBump σ)
    have := LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith (f := ψ) hLip k t
    simpa [ψs, δ, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using this

  have hcube_moll :
      |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
          cubeMeanP n p (fun x => ψ (SBool n r p x))| ≤ δ := by
    refine abs_cubeMeanP_sub_le_of_pointwise_sub_le (n := n) (p := p) hp_pos hp_lt_one
      (F := fun x => ψs (SBool n r p x)) (G := fun x => ψ (SBool n r p x)) (δ := δ) ?_
    intro x
    simpa using (hpoint (SBool n r p x))

  have hgauss_moll :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ δ := by
    have hψ_cont : Continuous ψ := by
      simpa [ψ] using (CutoffBump.lipschitzWith_triBump σ).continuous
    have hψs_cont : Continuous ψs := by
      have hloc : MeasureTheory.LocallyIntegrable ψ (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
        hψ_cont.locallyIntegrable (μ := (volume : Measure ℝ))
      simpa [ψs] using
        (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψ) hloc).continuous
    have hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1 := by
      intro t
      simpa [ψ] using (CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos t)
    have hψs_bdd : ∀ t : ℝ, |ψs t| ≤ 1 + δ := by
      intro t
      have htri : |ψ t| ≤ 1 := hψ_bdd t
      have hdiff : |ψs t - ψ t| ≤ δ := hpoint t
      have : |ψs t| ≤ |ψs t - ψ t| + |ψ t| := by
        have hdecomp : ψs t = (ψs t - ψ t) + ψ t := by ring
        have habs : |ψs t| = |(ψs t - ψ t) + ψ t| := congrArg abs hdecomp
        calc
          |ψs t| = |(ψs t - ψ t) + ψ t| := habs
          _ ≤ |ψs t - ψ t| + |ψ t| := abs_add_le _ _
      have hδ1 : |ψs t| ≤ δ + 1 := by
        exact le_trans this (add_le_add hdiff htri)
      simpa [add_comm] using hδ1
    exact Cutoff.abs_gaussianMean_linearSum_sub_le_of_pointwise_sub_le
      (n := n) (ψ := ψs) (ψs := ψ) (Bψ := 1 + δ) (Bψs := 1) (δ := δ)
      hψs_cont hψ_cont hψs_bdd hψ_bdd (fun t => by simpa using hpoint t)

  have hBE :
      |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ BE := by
    -- The smooth replacement bound
    -- `abs_cubeMeanP_mollify_triBump_sub_gaussianMean_mollify_triBump`, rewritten for `ψ`/`ψs`.
    have h :=
      (CutoffMassCube.abs_cubeMeanP_mollify_triBump_sub_gaussianMean_mollify_triBump (n := n) (r := r)
        (hn_pos := hn_pos) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hrp := hrp)
        (σ := σ) (hσ_pos := hσ_pos) (k := k))
    simpa [ψ, ψs, BE] using h

  -- Combine the three bounds to control `|cubeMeanP ψ - gaussianMean ψ|`.
  have htotal :
      |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
        ≤ BE + 2 * δ := by
    -- Triangle inequality through `ψs`, on both the cube and the Gaussian side.
    have h1 :
        |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
            cubeMeanP n p (fun x => ψs (SBool n r p x))| ≤ δ := by
      simpa [abs_sub_comm] using hcube_moll
    have h2 :
        |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ BE := hBE
    have h3 :
        |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤ δ := hgauss_moll
    have :=
      calc
        |cubeMeanP n p (fun x => ψ (SBool n r p x)) -
            Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
            =
            |(cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))) +
              (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))) +
              (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))| := by
                refine congrArg abs ?_
                ring
        _ = |((cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))) +
              (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))) +
              (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))| := by
                simp only [SBool_def, Nat.cast_nonneg, sqrt_mul', sub_add_sub_cancel]
        _ ≤
            |(cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))) +
              (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))))| +
              |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| := by
              simpa using (abs_add_le
                ((cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                    cubeMeanP n p (fun x => ψs (SBool n r p x))) +
                  (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                    Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))))
                (Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                    Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))))
        _ ≤
            (|cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                cubeMeanP n p (fun x => ψs (SBool n r p x))| +
              |cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|) +
              |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
                Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| := by
              gcongr
              simpa using (abs_add_le
                (cubeMeanP n p (fun x => ψ (SBool n r p x)) -
                    cubeMeanP n p (fun x => ψs (SBool n r p x)))
                (cubeMeanP n p (fun x => ψs (SBool n r p x)) -
                    Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψs ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))))
        _ ≤ (δ + BE) + δ := by
              gcongr
        _ = BE + 2 * δ := by ring
    exact this

  have hgauss_lb :
      (σ / 16 : ℝ) ≤ Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) := by
    simpa [ψ] using
      (Invariance.FKMW.gaussianMean_triBump_sum_div_sqrt_ge_sigma_div_sixteen (n := n) hn_pos σ hσ_pos hσ_le_one)

  -- Convert `|A - D| ≤ ...` into a lower bound on the cube expectation.
  have hA_ge :
      Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) - (BE + 2 * δ)
        ≤ cubeMeanP n p (fun x => ψ (SBool n r p x)) := by
    -- from `|A - D| ≤ E` we have `D - A ≤ E`, hence `D - E ≤ A`
    have hDA : Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) -
        cubeMeanP n p (fun x => ψ (SBool n r p x)) ≤ BE + 2 * δ := by
      have := htotal
      have : |Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) -
            cubeMeanP n p (fun x => ψ (SBool n r p x))| ≤ BE + 2 * δ := by
        simpa [abs_sub_comm] using this
      exact (abs_sub_le_iff.1 this).1
    have hDA' := (sub_le_iff_le_add').mp hDA
    simpa [add_assoc, add_left_comm, add_comm] using hDA'

  -- Plug in the Gaussian lower bound and the assumed error budget.
  have : (σ / 32 : ℝ) ≤ Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) -
      (BE + 2 * δ) := by
    -- `σ/16 - (BE+2δ) ≥ σ/32` since `BE+2δ ≤ σ/32`.
    have : BE + 2 * δ ≤ σ / 32 := by
      simpa [BE, δ, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hErr
    have hsum :
        σ / 32 + (BE + 2 * δ) ≤
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) := by
      calc
        σ / 32 + (BE + 2 * δ) ≤ σ / 32 + σ / 32 := by gcongr
        _ = σ / 16 := by ring
        _ ≤ Gaussian.gaussianMean n (fun z : Fin n → ℝ => ψ ((∑ i, z i) / Real.sqrt (n : ℝ))) := hgauss_lb
    exact (le_sub_iff_add_le).2 hsum
  exact le_trans (le_trans this hA_ge) (le_rfl)

/-- Cube-side cutoff mass lower bound for large `n`: if
`64 · (130³ · M₀ / 6) · (1/√(p(1-p)) + 3) · σ⁻⁷ ≤ √n`, with `M₀ = ∫ |(mollifierKernel 0)'''|`,
then `σ/32 ≤ 𝔼_p[triBump σ (SBool)]`. The smoothing parameter is chosen as
`k = ⌈128/σ²⌉`. This is a quantitative form of the cutoff mass estimate of FKMW (CCC 2016); the
exponent of `σ` is not optimized. -/
lemma cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n
    (hn_pos : 0 < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hrp : p = (r : ℝ) / n)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hn_large :
      (64 : ℝ) *
          ((130 : ℝ) ^ (3 : ℕ) *
              (∫ t, |iteratedDeriv 3 (mollifierKernel 0) t|
                ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (σ⁻¹ ^ (7 : ℕ))
        ≤ Real.sqrt (n : ℝ)) :
    (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => triBump σ (SBool n r p x)) := by
  classical
  let k : ℕ := Nat.ceil (128 / (σ ^ (2 : ℕ)))
  exact
    cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo (n := n) (r := r)
      (hn_pos := hn_pos) (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hrp := hrp)
      (σ := σ) (hσ_pos := hσ_pos) (hσ_le_one := hσ_le_one) (k := k)
      (CutoffMassCube.triBump_error_budget_le_sigma_div_thirtytwo_of_large_n
        (n := n) (hn_pos := hn_pos)
        (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_le_one := hσ_le_one)
        (hn_large := hn_large))

end CutoffMassCubeLowerBound

end

end

end Invariance.FKMW
