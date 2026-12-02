import Invariance.FKMW.Cutoff.Core
import Invariance.FKMW.Cutoff.Mass.CubeLowerBound
import Invariance.FKMW.TwoVariable.TriBumpSBool
import Invariance.FKMW.Lipschitz.Numerator
import Invariance.FKMW.Influence.CubeSumBound
import Invariance.FKMW.Influence.RemoveCubeSliceNoMean
open Finset

/-!
# Invariance bound for Lipschitz test functions via the cutoff

The final estimates of the proof of the main invariance theorem (Theorem 5.8) of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*.

This file instantiates the abstract cutoff inequality
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds` (`Invariance.FKMW.Cutoff.Core`) with concrete
numerator and denominator bounds, first for smooth `ψ`, then for Lipschitz `ψ` with `ψ 0 = 0`
under a cube-influence bound, then under a slice-influence bound, and finally for arbitrary
Lipschitz `ψ` by centering. The parameters are chosen in `Invariance.FKMW.ParameterChoice.Basic`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CutoffBump
open GaussianFactorization

variable {n r : ℕ}
-- No generic `DecidableEq (Fin n)` parameter: the canonical instance is used, so that results
-- from different files combine without instance mismatches.

/-! ### Cutoff bound with concrete numerator and denominator bounds (smooth `ψ`) -/

set_option maxHeartbeats 30000 in
/-- Cutoff invariance bound for a `C³` test function `ψ` with bounds `Aψ0, Aψ1, Aψ2, Mψ` on `ψ`
and its first three derivatives, under a cube-influence bound `τcube` on the Boolean harmonic
extension. The abstract inequality `abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds` is
instantiated with the smooth two-variable invariance numerator bound
(`Invariance.FKMW.TwoVariable.TriBumpSBool`) and the Berry–Esseen-type denominator comparison
(`Invariance.FKMW.Cutoff.Mass.CubeLowerBound`), with smoothing indices `kNum`, `kDen`.
As stated, the conclusion only asserts that *some* `En Ed` work and places no constraint on
them, so it is trivially satisfiable; the proof constructs explicit values of the
numerator error `En` and denominator error `Ed`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_contDiff
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τcube : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (kNum kDen : ℕ)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (hψ : ContDiff ℝ 3 ψ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ) :
    ∃ En Ed : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  classical
  let T : ℝ := (d : ℝ) / (p * (1 - p)) * (10 : ℝ)
  let En : ℝ :=
    (1 / 6 : ℝ) *
        (((Mψ * (1 : ℝ)) *
                  ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d)) *
                        Real.sqrt τcube * T) +
              (3 * Aψ2 *
                    (∫ u, |deriv (LipschitzSmoothApprox1D.mollifierKernel kNum) u|
                      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ))) *
                  |(1 / Real.sqrt (n : ℝ))| *
                    ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) ^ ((2 : ℝ) / 3)) * T) +
                (3 * Aψ1 *
                      (∫ u, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kNum) u|
                        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ))) *
                    (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                      ((Real.sqrt (((Invariance.FKMW.CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) ^ ((1 : ℝ) / 3)) *
                            Real.sqrt (n : ℝ) * Real.sqrt T) +
                (Aψ0 *
                      (∫ u, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kNum) u|
                        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ))) *
                    (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
          ((1 / Real.sqrt (p * (1 - p))) + 3)) +
      2 * Aψ0 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kNum).rOut)
  let Ed : ℝ :=
    (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kDen) t|
          ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
        ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
      2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kDen).rOut)
  refine ⟨En, Ed, ?_⟩
  -- Denominator lower bound (independent of `kDen`).
  have hden_lb :
      (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => triBump σ (StandardizedWeight.SBool n r p x)) := by
    simpa [StandardizedWeight.SBool] using
      (CutoffMassCubeLowerBound.cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp σ hσ_pos hσ_le_one hMass_large)

  -- Restate `hdeg` with the canonical `DecidableEq (Fin n)` instance.
  have hdeg' : ∀ s : ℕ, d < s → degreeProj s f = 0 := by
    intro s hs
    simpa using hdeg s hs

  have hSumInfl :
      (∑ k : Fin n,
          MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ≤ T := by
    -- Use the dedicated `O_p(d)` sum-of-influences bound for the Boolean harmonic extension.
    simpa [T] using
      (Invariance.FKMW.sum_cubeInfluenceBool_harmonicExtensionBool_le
        (n := n) (r := r)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg')
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (hn_large := hn_large)
        (hVar := hVar))

  -- Numerator bound (smooth two-variable invariance + cutoff mollification).
  have hnum :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (StandardizedWeight.SBool n r p x))|
        ≤ En := by
    simpa [En] using
      (TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_mollify
        (n := n) (r := r) hn_pos
        (f := f) (p0 := p) hp hp_pos hp_lt_one
        (d := d) (hd := hd) (hdeg := hdeg')
        (τ := τcube) (h_infl_le := h_infl_le)
        (T := T) (hSumInfl := hSumInfl)
        (σ := σ) (hσ_pos := hσ_pos) (k := kNum)
        (ψ := ψ) (hψ := hψ)
        (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
        (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      )

  -- Denominator comparison bound (cube-vs-Gaussian cutoff mass).
  have hden :
      |cubeMeanP n p (fun x => triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        Ed := by
    simpa [Ed] using
      (CutoffMassCubeLowerBound.abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp (σ := σ) hσ_pos (k := kDen))

  have h :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds
    (n := n) (r := r)
    (hrn := hrn) (hn_pos := hn_pos)
    (f := f) (d := d) (hd := hd) (hdeg := hdeg)
    (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
    (hn_large := hn_large)
    (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
    (hVar := hVar)
    (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one)
    (hden_lb := hden_lb)
    (En := En)
    (hnum := hnum)
    (Ed := Ed)
    (hden := hden)
  -- `h` is stated using `let`-bound names (`gaussVal`, `sliceVal`, ...); unfold them.
  simpa using h

/-! ### Cutoff bound with concrete numerator and denominator bounds (Lipschitz `ψ`) -/

/-- The bound of `abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_contDiff` for a `C`-Lipschitz
`ψ` with `ψ 0 = 0` (as in the paper, without loss of generality), truncated at height `M`. The
smoothness hypotheses are removed by the truncate-and-mollify lemma
`abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify`
(`Invariance.FKMW.Lipschitz.Numerator`). As stated, the conclusion only asserts that *some*
`En Ed` work and places no constraint on them, so it is trivially satisfiable; the proof
constructs explicit values, with `En` built from `EnSmooth_prod_triBump_mollify`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ0 : ψ 0 = 0)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τcube : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (kNum kDen : ℕ)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (M : ℝ) (hM : 0 < M) :
    ∃ En Ed : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  classical
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩

  -- Denominator error bound (cube-vs-Gaussian cutoff mass).
  let Ed : ℝ :=
    (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kDen) t|
          ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
        ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
      2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kDen).rOut)

  -- Denominator lower bound (independent of `kDen`).
  have hden_lb :
      (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => triBump σ (StandardizedWeight.SBool n r p x)) := by
    simpa [StandardizedWeight.SBool] using
      (CutoffMassCubeLowerBound.cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp σ hσ_pos hσ_le_one hMass_large)

  -- Restate `hdeg` with the canonical `DecidableEq (Fin n)` instance.
  have hdeg' : ∀ s : ℕ, d < s → degreeProj s f = 0 := by
    intro s hs
    simpa using hdeg s hs

  -- Numerator bound (truncate+mollify Lipschitz `ψ` + cutoff mollification on `triBump`).
  have hnum_exists :
      ∃ EnSmooth : ℝ,
        EnSmooth = EnSmooth_prod_triBump_mollify n p d τcube σ M kNum kNum ∧
        |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
              ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
                triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
            cubeMeanP n p (fun x : Fin n → Bool =>
              ψ (harmonicExtensionBool (n := n) (r := r) f x) *
                triBump σ (StandardizedWeight.SBool n r p x))|
          ≤
            ((Cnn : ℝ) ^ 2 / M) *
                Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                  (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
              ((Cnn : ℝ) ^ 2 / M) *
                cubeMeanP n p (fun x : Fin n → Bool =>
                  (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
              (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kNum).rOut)) +
              EnSmooth := by
    -- `centeredAtZero ψ = ψ` since `ψ 0 = 0`.
    simpa [StandardizedWeight.SBool, centeredAtZero, hψ0, sub_eq_add_neg] using
      (Invariance.FKMW.abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify
        (n := n) (r := r) (hn_pos := hn_pos)
        (f := f) (p0 := p) (hp := hp) (hp0 := hp_pos) (hp1 := hp_lt_one)
        (d := d) (hd := hd) (hdeg := hdeg')
        (hn_large := hn_large) (hVar := hVar)
        (τ := τcube) (h_infl_le := h_infl_le)
        (σ := σ) (hσ_pos := hσ_pos)
        (C := Cnn) (ψ := ψ) (hψ := hψ_lip)
        (M := M) (hM := hM)
        (kPsi := kNum) (kChi := kNum))

  rcases hnum_exists with ⟨EnSmooth, hEnSmooth, hnum_bound⟩
  have hnum_bound' :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (StandardizedWeight.SBool n r p x))|
        ≤
          ((Cnn : ℝ) ^ 2 / M) *
              Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
            ((Cnn : ℝ) ^ 2 / M) *
              cubeMeanP n p (fun x : Fin n → Bool =>
                (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kNum).rOut)) +
            EnSmooth_prod_triBump_mollify n p d τcube σ M kNum kNum := by
    simpa [hEnSmooth] using hnum_bound
  clear hnum_bound EnSmooth hEnSmooth
  let En : ℝ :=
      ((Cnn : ℝ) ^ 2 / M) *
          Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
        ((Cnn : ℝ) ^ 2 / M) *
          cubeMeanP n p (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
        (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kNum).rOut)) +
        EnSmooth_prod_triBump_mollify n p d τcube σ M kNum kNum
  have hnum :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (StandardizedWeight.SBool n r p x))|
        ≤ En := by
    simpa [En] using hnum_bound'

  -- Denominator comparison bound (cube-vs-Gaussian cutoff mass).
  have hden :
      |cubeMeanP n p (fun x => triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        Ed := by
    simpa [Ed] using
      (CutoffMassCubeLowerBound.abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp (σ := σ) hσ_pos (k := kDen))

  refine ⟨En, Ed, ?_⟩
  have := abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds
    (n := n) (r := r)
    (hrn := hrn) (hn_pos := hn_pos)
    (f := f) (d := d) (hd := hd) (hdeg := hdeg)
    (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
    (hn_large := hn_large)
    (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
    (hVar := hVar)
    (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one)
    (hden_lb := hden_lb)
    (En := En)
    (hnum := hnum)
    (Ed := Ed)
    (hden := hden)
  simpa [abs_sub_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

/-! ### The same bound under a slice-influence hypothesis -/

/-- The bound of `abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz` with the
cube-influence hypothesis replaced by slice influences at most `τslice`: the cube influences of the
Boolean harmonic extension are then at most `A * τslice + B` (affine transfer bound), and the
Lipschitz bound is applied with `τcube = A * τslice + B`. As stated, the conclusion only asserts
that *some* `En Ed` work and places no constraint on them, so it is trivially satisfiable; the
proof constructs explicit values. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψ0 : ψ 0 = 0)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (kNum kDen : ℕ)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (M : ℝ) (hM : 0 < M) :
    ∃ En Ed : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  classical
  -- Normalize `DecidableEq` to match the influence-transfer lemma.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  -- First derive a uniform cube influence bound `τcube` from the slice influence hypothesis.
  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  let τcube : ℝ :=
    ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube := by
    intro k
    -- Coefficients in the affine transfer bound.
    let A : ℝ :=
      ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)))
    let B : ℝ :=
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
    have h_aff :=
      cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree_noMean
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (hd_small := hd_small)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar) k
    have hk : sliceInfluence (n := n) (r := r) f k ≤ τslice := h_low_influence k
    have hA_nonneg : 0 ≤ A := by
      have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have hd_le_n : d ≤ n := by
        -- `d ≤ 2*d ≤ n`
        exact
          le_trans (Nat.le_mul_of_pos_left (m := d) (n := 2) (by decide : 0 < 2)) hd_small
      have hd_lt_nR : (d : ℝ) < (n : ℝ) := by
        have hd_lt_n : d < n := by omega
        exact_mod_cast hd_lt_n
      have hn_sub_d_pos : 0 < ((n - d : ℕ) : ℝ) := by
        have hd_lt_n : d < n := by exact_mod_cast hd_lt_nR
        exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd_lt_n)
      have hden_pos : 0 < p * (1 - p) * ((n - d : ℕ) : ℝ) := mul_pos hp1p_pos hn_sub_d_pos
      have hfrac_nonneg : 0 ≤ (2 * (n : ℝ) / (p * (1 - p) * ((n - d : ℕ) : ℝ))) := by
        have hn0 : 0 ≤ (2 * (n : ℝ)) := by positivity
        exact div_nonneg hn0 (le_of_lt hden_pos)
      have hbr_nonneg : 0 ≤ (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
        have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
        have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
        have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
        have hden_pos' : 0 < p * (1 - p) * (n : ℝ) := mul_pos hp1p_pos hn_posR
        have hterm_nonneg : 0 ≤ 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) := by
          have : 0 ≤ (4 : ℝ) * (d ^ 2 : ℝ) := by positivity
          exact div_nonneg this (le_of_lt hden_pos')
        exact add_nonneg (by positivity) hterm_nonneg
      -- `A = frac * bracket`.
      simpa [A, Nat.cast_sub hd_le_n] using mul_nonneg hfrac_nonneg hbr_nonneg

    -- Plug `sliceInfluence ≤ τslice` into the affine bound.
    have hplug :
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k ≤
          A * τslice + B := by
      calc
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k
            ≤ A * sliceInfluence (n := n) (r := r) f k + B := by
                -- Unfold the constants in `h_aff`.
                simpa [A, B, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h_aff
        _ ≤ A * τslice + B := by
              gcongr
    -- Conclude with `τcube = A*τslice + B`.
    simpa [τcube, A, B] using hplug

  -- The Lipschitz cutoff bound with this `τcube`.
  simpa [τcube] using
    (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip) (hψ0 := hψ0)
      (hVar := hVar)
      (τcube := τcube) (h_infl_le := h_infl_le)
      (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
      (kNum := kNum) (kDen := kDen) (hMass_large := hMass_large)
      (M := M) (hM := hM))

/-! ### Removing the assumption `ψ 0 = 0` by centering -/

/-- The bound of `abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence` for
an arbitrary `C`-Lipschitz `ψ`: it is applied to `centeredAtZero ψ`, which leaves the difference of
means unchanged, so the Gaussian mean in the error term is that of `centeredAtZero ψ`.
As stated, the conclusion only asserts that *some* `En Ed` work and places no constraint on
them, so it is trivially satisfiable; the proof constructs explicit values. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (kNum kDen : ℕ)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (M : ℝ) (hM : 0 < M) :
    ∃ En Ed : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  classical
  -- Center `ψ` at 0: this does not change the LHS difference, and enforces `ψ0 0 = 0`.
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  have hψ0_zero : ψ0 0 = 0 := by simpa [ψ0] using (centeredAtZero_zero ψ)
  have hψ0_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ0 :=
    LipschitzWith.centeredAtZeroFn (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ_lip

  -- Apply the `ψ 0 = 0` lemma to `ψ0`.
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ0) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ0_lip) (hψ0 := hψ0_zero)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
        (kNum := kNum) (kDen := kDen) (hMass_large := hMass_large)
        (M := M) (hM := hM)
    with ⟨En, Ed, hbound⟩
  refine ⟨En, Ed, ?_⟩

  -- Rewrite the LHS: both terms subtract the same constant `ψ 0`.
  have hslice0 :
      sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) =
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) - ψ 0 := by
    simpa [ψ0] using
      (sliceAvgBool_centeredAtZero_eq_sub_const (n := n) (r := r) (hrn := hrn)
        (ψ := ψ) (g := fun x => harmonicExtensionBool (n := n) (r := r) f x))
  have hgauss0 :
      gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) =
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) - ψ 0 := by
    have h_int :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
            ψ (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      simpa [Gaussian.gaussianPi] using
        (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
          (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := ⟨C, le_of_lt hC_pos⟩) hψ_lip)
    simpa [ψ0] using
      (gaussianMeanP_centeredAtZero_eq_sub_const (n := n) (p := p) (g := harmonicExtension f)
        (ψ := ψ) (h_int := h_int))
  have hdiff :
      gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) =
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
    rw [hgauss0, hslice0]
    ring

  -- Rewrite the `|gaussianMeanP ...|` term to expose `centeredAtZero ψ`.
  simpa [ψ0, hdiff] using hbound

end

end

end

end Invariance.FKMW
