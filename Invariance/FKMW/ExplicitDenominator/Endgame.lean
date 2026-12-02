import Invariance.FKMW.ParameterChoice.Basic
import Invariance.FKMW.Helpers.CubeBudgetSigns
import Invariance.FKMW.Cutoff.Mass.CubeLowerBound
open Finset

/-!
# Invariance bound with an explicit denominator error

The final estimate of the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer,
keeping an explicit (Berry–Esseen type) error term `Ed` for the cutoff denominator
`E[φσ(S)]`.

The `..._noEd` lemmas of `Invariance.FKMW.ParameterChoice.Basic` bound `Ed` crudely by `σ/32`.
That is too lossy for the paper's choice of the cutoff width `σ`, which needs the quantitative
behaviour `Ed = O(σ^{-1/2} n^{-1/6} + σ)`.

The lemmas here produce
* an explicit numerator error `En` and
* an explicit denominator error `Ed := BE + 2δ` (`Ed_triBump_SBool`),
so that the final bound has the form of the paper,
`mixture + (En + |E_gauss[centeredAtZero ψ]| * Ed) / (σ/32)`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Probability

/-! ### Explicit Denominator Error Term -/

/-- The denominator error `Ed = BE + 2δ` for the cutoff mass: `BE` is the Berry–Esseen type
replacement error for the mollified cutoff `mollify k (triBump σ)` and `δ = (1/σ) · rOut` bounds
the mollification error. -/
noncomputable def Ed_triBump_SBool (n : ℕ) (p σ : ℝ) (k : ℕ) : ℝ :=
  let δ : ℝ := (‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut
  let BE : ℝ :=
    ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
      ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)
  BE + 2 * δ

/-- The cube and Gaussian cutoff masses of `triBump σ` differ by at most
`Ed_triBump_SBool n p σ k`. -/
lemma abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_Ed_triBump_SBool
    {n r : ℕ} (hn_pos : 0 < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hrp : p = (r : ℝ) / n)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (k : ℕ) :
    |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
      ≤ Ed_triBump_SBool n p σ k := by
  classical
  -- Apply the Berry–Esseen plus mollification bound.
  simpa [Ed_triBump_SBool, CutoffBump.triBump, StandardizedWeight.SBool] using
    (Invariance.FKMW.CutoffMassCubeLowerBound.abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta
      (n := n) (r := r) (hn_pos := hn_pos)
      (p := p) hp_pos hp_lt_one hrp
      (σ := σ) hσ_pos
      (k := k))

/-! ### The bound with explicit `En` and `Ed` -/

/-- The invariance bound with explicit error terms, for a denominator smoothing index `kDen` and
a truncation height `M > 0`. For a `C`-Lipschitz `ψ`, a slice function `f` of degree at most `d`
with `Var f ≤ 1` and slice influences at most `τslice`, `n` large in terms of `d`, `p` and `σ`,
the `𝒢_p` Gaussian expectation and the slice average of `ψ ∘ f` differ by at most
`mixture + (En + |gaussianMeanP (centeredAtZero ψ ∘ f̃)| · Ed) / (σ/32)`, where `En` is the
numerator error `En_prod_triBump_trunc_mollify` (with smoothing index `kFromSigma σ`) and
`Ed = Ed_triBump_SBool n p σ kDen`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen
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
         Invariance.FKMW.En_prod_triBump_trunc_mollify
            (n := n) (r := r) (p := p) (f := f) (d := d)
            (τcube := τcube) (σ := σ) (M := M) (C := ⟨C, le_of_lt hC_pos⟩) (k := kFromSigma σ)) ∧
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
  -- The proof follows
  -- `abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd`,
  -- but keeps the explicit Berry–Esseen error `Ed := BE + 2*δ` instead of replacing it by `σ/32`.

  -- Work with the centered-at-zero function `ψ0`, so that `ψ0 0 = 0`.
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  have hψ0_zero : ψ0 0 = 0 := by simpa [ψ0] using (centeredAtZero_zero ψ)
  have hψ0_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ0 :=
    LipschitzWith.centeredAtZeroFn (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ_lip

  -- Normalize `DecidableEq` to match the influence-transfer lemma.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  -- Derive a uniform cube influence bound `τcube` from the slice influence hypothesis.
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
      have hd_le_n : d ≤ n := by
        -- `d ≤ 2*d ≤ n`
        exact le_trans (Nat.le_mul_of_pos_left (m := d) (n := 2) (by decide : 0 < 2)) hd_small
      -- `A = frac * bracket`.
      simpa [A, Nat.cast_sub hd_le_n] using
        tauCubeAffineCoeffNonneg (n := n) (d := d) (p := p) hn_pos hd_small hp_pos hp_lt_one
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
    simpa [τcube, τcubeCCC2016, A, B] using hplug

  -- Fix the numerator smoothing index `kNum = kFromSigma σ`.
  let kNum : ℕ := kFromSigma σ
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩

  -- Denominator error witness `Ed`.
  let Ed : ℝ := Ed_triBump_SBool n p σ kDen

  -- Denominator lower bound.
  have hden_lb :
      (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) := by
    simpa [StandardizedWeight.SBool] using
      (CutoffMassCubeLowerBound.cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp
        (σ := σ) hσ_pos hσ_le_one hMass_large)

  -- Denominator comparison bound witnessed by `Ed`.
  have hden :
      |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        Ed := by
    -- `Ed := BE + 2*δ`.
    simpa [Ed, CutoffBump.triBump] using
      (abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_Ed_triBump_SBool
        (n := n) (r := r) (hn_pos := hn_pos)
        (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hrp := hp)
        (σ := σ) (hσ_pos := hσ_pos)
        (k := kDen))

  -- Numerator bound (truncate+mollify for Lipschitz `ψ0` and cutoff mollification on `triBump`).
  have hnum_exists :
      ∃ EnSmooth : ℝ,
        EnSmooth = EnSmooth_prod_triBump_mollify n p d τcube σ M kNum kNum ∧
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
              (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kNum).rOut)) +
              EnSmooth := by
    -- `centeredAtZero ψ0 = ψ0` since `ψ0 0 = 0`.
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
        (kPsi := kNum) (kChi := kNum))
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
            (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kNum).rOut)) +
            EnSmooth_prod_triBump_mollify n p d τcube σ M kNum kNum := by
    simpa [hEnSmooth] using hnum_bound
  clear hnum_bound EnSmooth hEnSmooth

  -- The numerator error `En`.
  let En : ℝ := En_prod_triBump_trunc_mollify n r p f d τcube σ M Cnn kNum
  have hnum :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
              CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
        ≤ En := by
    simpa [En, En_prod_triBump_trunc_mollify] using hnum_bound'

  -- Apply the fixed-width cutoff inequality with the explicit `Ed`.
  have hmain0 :
      |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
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
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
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

  refine ⟨En, Ed, ?_, rfl, ?_⟩
  · simp [En, τcube, τcubeCCC2016, Cnn, kNum]
  ·
    have hmain1 :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
      simpa [hgauss0, hslice0, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, ψ0] using hmain0
    simpa [ψ0] using hmain1

/-- The bound of
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen`
with the denominator smoothing index `kDen = kFromSigma σ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd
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
    (M : ℝ) (hM : 0 < M) :
    ∃ En Ed : ℝ,
      En =
        (let τcube : ℝ := Invariance.FKMW.τcubeCCC2016 n p d τslice
         Invariance.FKMW.En_prod_triBump_trunc_mollify
            (n := n) (r := r) (p := p) (f := f) (d := d)
            (τcube := τcube) (σ := σ) (M := M) (C := ⟨C, le_of_lt hC_pos⟩) (k := kFromSigma σ)) ∧
      Ed = Ed_triBump_SBool n p σ (kFromSigma σ) ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  simpa using
    (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_kDen
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
      (hMass_large := hMass_large)
      (kDen := kFromSigma σ)
      (M := M) (hM := hM))

end

end

end

end Invariance.FKMW
