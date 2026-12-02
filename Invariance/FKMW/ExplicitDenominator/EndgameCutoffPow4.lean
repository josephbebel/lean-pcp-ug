import Invariance.FKMW.ExplicitDenominator.Endgame
import Invariance.FKMW.ParameterChoice.Pow4
open Finset

/-!
# Explicit-`Ed` invariance bound with a smaller cutoff-mollification radius

A variant of `Invariance.FKMW.ExplicitDenominator.Endgame` in the proof of the invariance theorem
of Filmus–Kindler–Mossel–Wimmer, with a smaller mollification radius for the cutoff.

The numerator bound `abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify`
depends on two smoothing indices:

* `kPsi` for mollifying the truncated Lipschitz test function `ψ`, and
* `kChi` for mollifying the cutoff bump `triBump σ`.

`Invariance.FKMW.ExplicitDenominator.Endgame` sets `kPsi = kChi = kFromSigma σ` (so
`rOut ≍ σ^2`), which makes the cutoff mollification error scale like
`δχ = ‖1/σ‖ * rOut = O(σ)`. After the optimization of the truncation height `M`, this term
contributes `σ^{-1/2}`, which is too large for the paper's choice of `σ`.

This file proves the same explicit-`Ed` bound with `kChi := kFromSigmaPow4 σ` (so
`rOut ≍ σ^4`), improving `δχ` to `O(σ^3)`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean Probability

open CubeGaussian

/-! ### Modified numerator error term (two smoothing indices) -/

/-- The numerator error `En` with separate smoothing indices `kPsi` for `ψ` and `kChi` for the
cutoff bump: the two truncation errors `(C²/M) · E[f̃²]` (Gaussian and cube), the mollification
error `2 C rOut(kPsi)` of `ψ`, and the smooth invariance error
`EnSmooth_prod_triBump_mollify n p d τcube σ M kPsi kChi`. -/
noncomputable def En_prod_triBump_trunc_mollify_twoK
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ) (d : ℕ)
    (τcube : ℝ) (σ : ℝ) (M : ℝ) (C : NNReal) (kPsi kChi : ℕ) : ℝ :=
  ((C : ℝ) ^ 2 / M) *
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
    ((C : ℝ) ^ 2 / M) *
        cubeMeanP n p (fun x : Fin n → Bool =>
          (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
    (2 * ((C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
    EnSmooth_prod_triBump_mollify n p d τcube σ M kPsi kChi

/-! ### The bound with explicit `En` and `Ed`, using `kChi := kFromSigmaPow4 σ` -/

/-- The explicit-`En`/`Ed` invariance bound of
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen`
with the cutoff smoothing index `kChi = kFromSigmaPow4 σ`: the numerator error is
`En_prod_triBump_trunc_mollify_twoK` with `kPsi = kFromSigma σ`, and
`Ed = Ed_triBump_SBool n p σ kDen`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen_cutoffPow4
    {n r : ℕ}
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
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (kDen : ℕ)
    (M : ℝ) (hM : 0 < M) :
    ∃ En Ed : ℝ,
      En =
        (let τcube : ℝ := Invariance.FKMW.τcubeCCC2016 n p d τslice
         let kPsi : ℕ := kFromSigma σ
         let kChi : ℕ := kFromSigmaPow4 σ
         En_prod_triBump_trunc_mollify_twoK
            (n := n) (r := r) (p := p) (f := f) (d := d)
            (τcube := τcube) (σ := σ) (M := M) (C := ⟨C, le_of_lt hC_pos⟩)
            (kPsi := kPsi) (kChi := kChi)) ∧
      Ed = Ed_triBump_SBool n p σ kDen ∧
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
  -- Center `ψ` so `ψ0 0 = 0`.
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  have hψ0_zero : ψ0 0 = 0 := by simpa [ψ0] using (centeredAtZero_zero ψ)
  have hψ0_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ0 :=
    LipschitzWith.centeredAtZeroFn (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ_lip

  -- Normalize `DecidableEq` to match influence-transfer lemmas.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  -- Uniform cube influence bound derived from the slice influences.
  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  let τcube : ℝ := τcubeCCC2016 n p d τslice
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
      have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
      have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have hd_le_n : d ≤ n := by
        -- `d ≤ 2*d ≤ n`
        exact le_trans (Nat.le_mul_of_pos_left (m := d) (n := 2) (by decide : 0 < 2)) hd_small
      have hd_lt_n : d < n := by
        cases d with
        | zero =>
            simpa using hn_pos
        | succ d =>
            -- `d+1 < (d+1)+(d+1) = 2*(d+1) ≤ n`.
            have hlt : Nat.succ d < Nat.succ d + Nat.succ d :=
              Nat.lt_add_of_pos_right (Nat.succ_pos d)
            have hlt' : Nat.succ d < 2 * Nat.succ d := by
              simp [two_mul]
            exact lt_of_lt_of_le hlt' hd_small
      have hn_sub_d_pos : 0 < ((n - d : ℕ) : ℝ) := by
        exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd_lt_n)
      have hden_pos : 0 < p * (1 - p) * ((n - d : ℕ) : ℝ) := mul_pos hp1p_pos hn_sub_d_pos
      have hfrac_nonneg : 0 ≤ (2 * (n : ℝ) / (p * (1 - p) * ((n - d : ℕ) : ℝ))) := by
        have hn0 : 0 ≤ (2 * (n : ℝ)) := by positivity
        exact div_nonneg hn0 (le_of_lt hden_pos)
      have hbr_nonneg : 0 ≤ (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
        have hden_pos' : 0 < p * (1 - p) * (n : ℝ) := mul_pos hp1p_pos hn_posR
        have hterm_nonneg : 0 ≤ 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) := by
          have : 0 ≤ (4 : ℝ) * (d ^ 2 : ℝ) := by positivity
          exact div_nonneg this (le_of_lt hden_pos')
        exact add_nonneg (by norm_num) hterm_nonneg
      -- `A = frac * bracket`.
      simpa [A, Nat.cast_sub hd_le_n] using mul_nonneg hfrac_nonneg hbr_nonneg
    -- Plug `sliceInfluence ≤ τslice` into the affine bound.
    have hplug :
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k ≤
          A * τslice + B := by
      calc
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k ≤
            A * sliceInfluence (n := n) (r := r) f k + B := by
              simpa [A, B] using h_aff
        _ ≤ A * τslice + B := by
              gcongr
              -- `gcongr` uses `hk` to replace `sliceInfluence f k` by `τslice`.
    simpa [τcube, τcubeCCC2016, A, B] using hplug

  -- Smoothing indices.
  let kPsi : ℕ := kFromSigma σ
  let kChi : ℕ := kFromSigmaPow4 σ
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩

  -- Denominator lower bound and explicit comparison witness.
  have hden_lb :
      (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) := by
    simpa [StandardizedWeight.SBool] using
      (CutoffMassCubeLowerBound.cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp
        (σ := σ) hσ_pos hσ_le_one hMass_large)

  let Ed : ℝ := Ed_triBump_SBool n p σ kDen
  have hden :
      |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        Ed := by
    simpa [Ed, CutoffBump.triBump] using
      (abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_Ed_triBump_SBool
        (n := n) (r := r) (hn_pos := hn_pos)
        (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hrp := hp)
        (σ := σ) (hσ_pos := hσ_pos)
        (k := kDen))

  -- Numerator bound (truncate+mollify Lipschitz `ψ0` and smooth invariance with `kPsi`,`kChi`).
  have hnum_exists :
      ∃ EnSmooth : ℝ,
        EnSmooth = EnSmooth_prod_triBump_mollify n p d τcube σ M kPsi kChi ∧
        |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
              ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
                CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
            cubeMeanP n p (fun x : Fin n → Bool =>
              ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
                CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
          ≤
            ((Cnn : ℝ) ^ 2 / M) *
                Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                  (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
              ((Cnn : ℝ) ^ 2 / M) *
                cubeMeanP n p (fun x : Fin n → Bool =>
                  (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
              (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
              EnSmooth := by
    simpa [StandardizedWeight.SBool, centeredAtZero, hψ0_zero, ψ0, sub_eq_add_neg] using
      (Invariance.FKMW.abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify
        (n := n) (r := r) (hn_pos := hn_pos)
        (f := f) (p0 := p) (hp := hp) (hp0 := hp_pos) (hp1 := hp_lt_one)
        (d := d) (hd := hd) (hdeg := hdeg)
        (hn_large := hn_large) (hVar := hVar)
        (τ := τcube) (h_infl_le := h_infl_le)
        (σ := σ) (hσ_pos := hσ_pos)
        (C := Cnn) (ψ := ψ0) (hψ := hψ0_lip)
        (M := M) (hM := hM)
        (kPsi := kPsi) (kChi := kChi))
  rcases hnum_exists with ⟨EnSmooth, hEnSmooth, hnum_bound⟩
  have hnum_bound' :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
              CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
        ≤
          ((Cnn : ℝ) ^ 2 / M) *
              Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
            ((Cnn : ℝ) ^ 2 / M) *
              cubeMeanP n p (fun x : Fin n → Bool =>
                (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
            EnSmooth_prod_triBump_mollify n p d τcube σ M kPsi kChi := by
    simpa [hEnSmooth] using hnum_bound
  clear hnum_bound EnSmooth hEnSmooth

  -- The numerator error `En`.
  let En : ℝ := En_prod_triBump_trunc_mollify_twoK n r p f d τcube σ M Cnn kPsi kChi
  have hnum :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
              CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
        ≤ En := by
    simpa [En, En_prod_triBump_trunc_mollify_twoK, add_assoc, add_left_comm, add_comm] using hnum_bound'

  -- Apply the fixed-width cutoff inequality with the explicit `Ed`.
  have hmain0 :
      |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * Ed) /
            (σ / 32) := by
    have hdeg' : ∀ s : ℕ, d < s → degreeProj s f = 0 := by
      intro s hs; simpa using hdeg s hs
    simpa [CutoffBump.triBump, StandardizedWeight.SBool, ψ0] using
      (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg')
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ0) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ0_lip)
        (hVar := hVar)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one)
        (hden_lb := hden_lb)
        (En := En) (hnum := hnum)
        (Ed := Ed) (hden := by simpa [abs_sub_comm] using hden))

  -- Rewrite back to the original `ψ` (constants cancel).
  have h_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n) := by
    simpa [Gaussian.gaussianPi] using
      (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
        (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := ⟨C, le_of_lt hC_pos⟩) hψ_lip)

  have hgauss0 :
      gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) =
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) - ψ 0 := by
    simpa [ψ0] using
      (gaussianMeanP_centeredAtZero_eq_sub_const (n := n) (p := p) (g := harmonicExtension f)
        (ψ := ψ) (h_int := h_int))
  have hslice0 :
      sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) =
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) - ψ 0 := by
    simpa [ψ0] using
      (sliceAvgBool_centeredAtZero_eq_sub_const (n := n) (r := r) (hrn := hrn)
        (ψ := ψ) (g := fun x => harmonicExtensionBool (n := n) (r := r) f x))

  -- Provide the witnesses `En` and `Ed`.
  refine ⟨En, Ed, ?_, rfl, ?_⟩
  ·
    -- unfold the chosen `En` witness
    simp [En, En_prod_triBump_trunc_mollify_twoK, τcube, kPsi, kChi, Cnn]
  ·
    have hmain1 :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x =>
              centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
      simpa [hgauss0, hslice0, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, ψ0] using hmain0
    simpa [ψ0] using hmain1

end

end

end

end Invariance.FKMW
