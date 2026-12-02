import Invariance.FKMW.TwoVariable.TriBumpSBool
import Invariance.FKMW.TwoVariable.TriBumpMollify
import Invariance.FKMW.Influence.CubeSumBound
import Invariance.FKMW.Truncation.Product
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Mathlib.Analysis.Convolution
open Finset

/-!
# Numerator invariance for Lipschitz tests

The numerator of the cutoff argument in the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer compares `E[ψ(f) · triBump σ (S)]` under the Gaussian and the cube.
The smooth version of this comparison needs `ψ ∈ C³` with derivative bounds; this file removes
those hypotheses for Lipschitz `ψ` by the standard truncate-and-mollify argument
(`abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify`):

1. Center `ψ` at 0: `ψ0 t := ψ t - ψ 0` (same Lipschitz constant, and compatible with the
   truncation error bound).
2. Truncate `ψ0` at height `M` to obtain a bounded Lipschitz function `ψtr`.
3. Mollify `ψtr` to obtain a smooth bounded function
   `ψsm = LipschitzSmoothApprox1D.mollify kPsi ψtr`, with explicit derivative bounds coming from
   the kernel integrals.
4. Apply the smooth product invariance lemma to `ψsm`.
5. Bound the truncation and mollification errors using the product truncation lemmas and the
   uniform approximation bound for mollification of Lipschitz functions.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean Probability

open CutoffBump StandardizedWeight LipschitzSmoothApprox1D

variable {n r : ℕ}

lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  -- Proved by repeated `abs_add_le` rather than `nlinarith`, to keep elaboration fast.
  have hab : |a + b| ≤ |a| + |b| := abs_add_le _ _
  have habc : |a + b + c| ≤ |a| + |b| + |c| := by
    calc
      |a + b + c| = |(a + b) + c| := by simp [add_assoc]
      _ ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ (|a| + |b|) + |c| := by
            exact add_le_add_left hab |c|
      _ = |a| + |b| + |c| := by ring
  have habcd : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    calc
      |a + b + c + d| = |(a + b + c) + d| := by simp [add_assoc]
      _ ≤ |a + b + c| + |d| := abs_add_le _ _
      _ ≤ (|a| + |b| + |c|) + |d| := by
            exact add_le_add_left habc |d|
      _ = |a| + |b| + |c| + |d| := by ring
  calc
    |a + b + c + d + e| = |(a + b + c + d) + e| := by simp [add_assoc]
    _ ≤ |a + b + c + d| + |e| := abs_add_le _ _
    _ ≤ (|a| + |b| + |c| + |d|) + |e| := by
          exact add_le_add_left habcd |e|
    _ = |a| + |b| + |c| + |d| + |e| := by ring

-- `LipschitzSmoothApprox1D.mollify` is linear in its input function (real scalars).
lemma mollify_const_mul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    LipschitzSmoothApprox1D.mollify k (fun x => c * f x) =
      fun x => c * LipschitzSmoothApprox1D.mollify k f x := by
  -- Use the general convolution scaling lemma instead of unfolding integrals.
  ext x
  simpa [LipschitzSmoothApprox1D.mollify, Pi.smul_def, smul_eq_mul] using
    congrArg (fun h : ℝ → ℝ => h x)
      (MeasureTheory.convolution_smul (f := LipschitzSmoothApprox1D.mollifierKernel k)
        (g := f) (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (y := c))

/-!
### Truncation and mollification error terms

Helper lemmas for `abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify`, kept
small and single-purpose to limit the elaboration cost of that theorem.
-/

lemma truncation_error_gaussian_prod_triBump
    (f : Slice n r → ℝ) (p0 : ℝ)
    {C : NNReal} {ψ ψ0 ψtr : ℝ → ℝ}
    (hψ : LipschitzWith C ψ)
    (hψ0 : ψ0 = centeredAtZero ψ)
    (hψtr : ψtr = LipschitzTruncation.truncate M ψ0)
    (σ : ℝ) (hσ_pos : 0 < σ) (hM : 0 < M) :
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
      ≤ ((C : ℝ) ^ 2 / M) *
          Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) ^ (2 : ℕ)) := by
  subst hψ0
  subst hψtr
  -- Use the dedicated product truncation lemma on the Gaussian side.
  simpa [centeredAtZero] using
    (abs_gaussianMean_centeredAtZero_prod_triBump_sum_div_sqrt_sub_truncate_le
      (n := n) (r := r) (f := f) (p := p0) (C := C) (ψ := ψ) hψ
      (M := M) (σ := σ) hM hσ_pos)

lemma truncation_error_cubeMeanP_prod_triBump
    (f : Slice n r → ℝ) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    {C : NNReal} {ψ ψ0 ψtr : ℝ → ℝ}
    (hψ : LipschitzWith C ψ)
    (hψ0 : ψ0 = centeredAtZero ψ)
    (hψtr : ψtr = LipschitzTruncation.truncate M ψ0)
    (σ : ℝ) (hσ_pos : 0 < σ) (hM : 0 < M) :
    |cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψ0 (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)) -
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))|
      ≤ ((C : ℝ) ^ 2 / M) *
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
  subst hψ0
  subst hψtr
  simpa [centeredAtZero] using
    (abs_cubeMeanP_centeredAtZero_prod_triBump_SBool_sub_truncate_le
      (n := n) (r := r) (p := p0) hp0 hp1 (f := f) (C := C) (ψ := ψ) hψ
      (M := M) (σ := σ) hM hσ_pos)

lemma mollify_pointwise_error_of_lipschitzWith
    (k : ℕ) {C : NNReal} {ψtr ψsm : ℝ → ℝ}
    (hψtr : LipschitzWith C ψtr)
    (hψsm : ψsm = LipschitzSmoothApprox1D.mollify k ψtr) :
    ∀ t : ℝ, |ψsm t - ψtr t| ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
  intro t
  subst hψsm
  -- `|mollify - id| ≤ C * rOut` for a `C`-Lipschitz function.
  simpa [sub_eq_add_neg, abs_sub_comm] using
    (LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith
      (f := ψtr) (C := C) hψtr k t)

lemma delta_mollify_nonneg (k : ℕ) (C : NNReal) :
    0 ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
  have hC_nonneg : 0 ≤ (C : ℝ) := by
    exact_mod_cast (show (0 : NNReal) ≤ C from bot_le)
  have hrOut_nonneg : 0 ≤ (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    have hrOut_pos : 0 < (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
      simpa [LipschitzSmoothApprox1D.mollifierBump_rOut] using
        (LipschitzSmoothApprox1D.mollifierRadius_pos k)
    exact le_of_lt hrOut_pos
  exact mul_nonneg hC_nonneg hrOut_nonneg

lemma mollify_error_cubeMeanP_of_pointwise
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (F G : (Fin n → Bool) → ℝ) (δ : ℝ)
    (hpoint : ∀ x, |F x - G x| ≤ δ) :
    |cubeMeanP n p0 F - cubeMeanP n p0 G| ≤ δ := by
  classical
  simpa using
    (Invariance.FKMW.TwoVarInvariance.CutoffMollify.abs_cubeMeanP_sub_le_of_pointwise_sub_le
      (n := n) (p0 := p0) hp0 hp1 (F := F) (G := G) (δ := δ) hpoint)

lemma continuous_mollify_of_continuous (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (LipschitzSmoothApprox1D.mollify k f) := by
  have hf_loc :
      MeasureTheory.LocallyIntegrable f (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    hf.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (LipschitzSmoothApprox1D.mollify k f) :=
    LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := f) hf_loc
  exact hcd.continuous

lemma mollify_error_gaussianMean_prod_triBump_of_pointwise
    (f : Slice n r → ℝ) (p0 : ℝ)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (ψtr ψsm : ℝ → ℝ) (δψ M : ℝ)
    (hM0 : 0 ≤ M)
    (hψtr_cont : Continuous ψtr)
    (hψtr_bdd : ∀ t, |ψtr t| ≤ M)
    (hψsm_cont : Continuous ψsm)
    (hmol_point : ∀ t : ℝ, |ψsm t - ψtr t| ≤ δψ)
    (hδψ_nonneg : 0 ≤ δψ) :
    |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
            triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
      ≤ δψ := by
  classical
  -- Use the general Gaussian pointwise-sub bound.
  let HE : (Fin n → ℝ) → ℝ :=
    fun z =>
      harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)
  let tri : (Fin n → ℝ) → ℝ :=
    fun z => triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))
  let F : (Fin n → ℝ) → ℝ := fun z => ψtr (HE z) * tri z
  let G : (Fin n → ℝ) → ℝ := fun z => ψsm (HE z) * tri z

  have htri : ∀ z : Fin n → ℝ, |tri z| ≤ 1 := by
    intro z
    simpa [tri] using
      CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos
        ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))

  have hpoint : ∀ z : Fin n → ℝ, |F z - G z| ≤ δψ := by
    intro z
    have hx : |ψtr (HE z) - ψsm (HE z)| ≤ δψ := by
      -- `hmol_point` is stated as `|ψsm - ψtr| ≤ δψ`.
      simpa [abs_sub_comm] using (hmol_point (HE z))
    have htriz : |tri z| ≤ 1 := htri z
    calc
      |F z - G z|
          = |(ψtr (HE z) - ψsm (HE z)) * tri z| := by
              dsimp [F, G]
              ring_nf
      _ = |ψtr (HE z) - ψsm (HE z)| * |tri z| := by
            simp [abs_mul]
      _ ≤ δψ * 1 := by
            have h1 : |ψtr (HE z) - ψsm (HE z)| * |tri z| ≤ δψ * |tri z| :=
              mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            have h2 : δψ * |tri z| ≤ δψ * 1 :=
              mul_le_mul_of_nonneg_left htriz hδψ_nonneg
            exact le_trans h1 h2
      _ = δψ := by ring

  have hF_int :
      MeasureTheory.Integrable F
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    -- bound by `M` using `|ψtr| ≤ M` and `|tri| ≤ 1`
    have hF_meas : MeasureTheory.AEStronglyMeasurable F (Gaussian.gaussianPi n) := by
      -- `Measurable` suffices for real-valued functions.
      have hcontHE : Continuous (fun z : Fin n → ℝ => HE z) := by
        have hcontHE' : Continuous (harmonicExtension (n := n) (r := r) f) :=
          MultilinearPoly.harmonicExtension_continuous f
        have hcontScale :
            Continuous (fun z : Fin n → ℝ => fun i => Real.sqrt (p0 * (1 - p0)) * z i) := by
          refine continuous_pi ?_
          intro i
          exact continuous_const.mul (continuous_apply i)
        simpa [Function.comp_def, HE] using (hcontHE'.comp hcontScale)
      have hcontTri : Continuous tri := by
        have hcont_sum : Continuous (fun z : Fin n → ℝ => ∑ i : Fin n, z i) := by
          simpa using
            (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i (z : Fin n → ℝ) => z i)
              (by
                intro i hi
                simpa using (continuous_apply i)))
        have hcont_arg :
            Continuous (fun z : Fin n → ℝ => (∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) :=
          hcont_sum.div_const (Real.sqrt (n : ℝ))
        have hcont_triB : Continuous (fun t : ℝ => triBump σ t) :=
          (CutoffBump.lipschitzWith_triBump σ).continuous
        simpa [Function.comp_def, tri] using (hcont_triB.comp hcont_arg)
      have hmeasF : Measurable F := by
        exact (hψtr_cont.measurable.comp hcontHE.measurable).mul hcontTri.measurable
      -- Convert to the `gaussianPi` measure used by `gaussianMean`.
      simpa [Gaussian.gaussianPi] using hmeasF.aestronglyMeasurable
    have hbound : ∀ᵐ z : Fin n → ℝ ∂Gaussian.gaussianPi n, ‖F z‖ ≤ M := by
      refine Filter.Eventually.of_forall ?_
      intro z
      have htriz : |tri z| ≤ 1 := htri z
      have hψz : |ψtr (HE z)| ≤ M := hψtr_bdd (HE z)
      -- `‖F z‖ = |ψtr(HE z) * tri z| ≤ M`
      calc
        ‖F z‖ = |ψtr (HE z) * tri z| := by simp [F, Real.norm_eq_abs]
        _ ≤ |ψtr (HE z)| * |tri z| := by simp [abs_mul]
        _ ≤ M * 1 := by
              have h1 : |ψtr (HE z)| * |tri z| ≤ M * |tri z| :=
                mul_le_mul_of_nonneg_right hψz (abs_nonneg _)
              have h2 : M * |tri z| ≤ M * 1 :=
                mul_le_mul_of_nonneg_left htriz hM0
              exact le_trans h1 h2
        _ = M := by ring
    have hF_int' : MeasureTheory.Integrable F (Gaussian.gaussianPi n) :=
      MeasureTheory.Integrable.of_bound (μ := Gaussian.gaussianPi n) (f := F) hF_meas M hbound
    simpa [Gaussian.gaussianPi] using hF_int'
  have hG_int :
      MeasureTheory.Integrable G
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    -- bound by `M + δψ` using `|ψsm| ≤ |ψtr| + |ψsm-ψtr|`
    have hG_meas : MeasureTheory.AEStronglyMeasurable G (Gaussian.gaussianPi n) := by
      have hmeasG : Measurable G := by
        have hmeasψsm : Measurable ψsm := hψsm_cont.measurable
        -- reuse measurability of `HE`/`tri` from above via continuity
        have hcontHE : Continuous (fun z : Fin n → ℝ => HE z) := by
          have hcontHE' : Continuous (harmonicExtension (n := n) (r := r) f) :=
            MultilinearPoly.harmonicExtension_continuous f
          have hcontScale :
              Continuous (fun z : Fin n → ℝ => fun i => Real.sqrt (p0 * (1 - p0)) * z i) := by
            refine continuous_pi ?_
            intro i
            exact continuous_const.mul (continuous_apply i)
          simpa [Function.comp_def, HE] using (hcontHE'.comp hcontScale)
        have hcontTri : Continuous tri := by
          have hcont_sum : Continuous (fun z : Fin n → ℝ => ∑ i : Fin n, z i) := by
            simpa using
              (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
                (f := fun i (z : Fin n → ℝ) => z i)
                (by
                  intro i hi
                  simpa using (continuous_apply i)))
          have hcont_arg :
              Continuous (fun z : Fin n → ℝ => (∑ i : Fin n, z i) / Real.sqrt (n : ℝ)) :=
            hcont_sum.div_const (Real.sqrt (n : ℝ))
          have hcont_triB : Continuous (fun t : ℝ => triBump σ t) :=
            (CutoffBump.lipschitzWith_triBump σ).continuous
          simpa [Function.comp_def, tri] using (hcont_triB.comp hcont_arg)
        exact (hmeasψsm.comp hcontHE.measurable).mul hcontTri.measurable
      simpa [Gaussian.gaussianPi] using hmeasG.aestronglyMeasurable
    have hbound : ∀ᵐ z : Fin n → ℝ ∂Gaussian.gaussianPi n, ‖G z‖ ≤ (M + δψ) := by
      refine Filter.Eventually.of_forall ?_
      intro z
      have htriz : |tri z| ≤ 1 := htri z
      have hψz : |ψtr (HE z)| ≤ M := hψtr_bdd (HE z)
      have hmolz : |ψsm (HE z) - ψtr (HE z)| ≤ δψ := hmol_point (HE z)
      have hψsmz : |ψsm (HE z)| ≤ M + δψ := by
        -- `ψsm = ψtr + (ψsm - ψtr)` and then use `|a+b| ≤ |a|+|b|`.
        calc
          |ψsm (HE z)| = |ψtr (HE z) + (ψsm (HE z) - ψtr (HE z))| := by ring_nf
          _ ≤ |ψtr (HE z)| + |ψsm (HE z) - ψtr (HE z)| := abs_add_le _ _
          _ ≤ M + δψ := add_le_add hψz hmolz
      have hMδ_nonneg : 0 ≤ M + δψ := add_nonneg hM0 hδψ_nonneg
      calc
        ‖G z‖ = |ψsm (HE z) * tri z| := by simp [G, Real.norm_eq_abs]
        _ ≤ |ψsm (HE z)| * |tri z| := by simp [abs_mul]
        _ ≤ (M + δψ) * 1 := by
              have h1 : |ψsm (HE z)| * |tri z| ≤ (M + δψ) * |tri z| :=
                mul_le_mul_of_nonneg_right hψsmz (abs_nonneg _)
              have h2 : (M + δψ) * |tri z| ≤ (M + δψ) * 1 :=
                mul_le_mul_of_nonneg_left htriz hMδ_nonneg
              exact le_trans h1 h2
        _ = (M + δψ) := by ring
    have hG_int' : MeasureTheory.Integrable G (Gaussian.gaussianPi n) :=
      MeasureTheory.Integrable.of_bound (μ := Gaussian.gaussianPi n) (f := G) hG_meas (M + δψ) hbound
    simpa [Gaussian.gaussianPi] using hG_int'

  have :=
    Invariance.FKMW.TwoVarInvariance.CutoffMollify.abs_gaussianMean_sub_le_of_pointwise_sub_le
      (n := n) (F := F) (G := G) (δ := δψ) hF_int hG_int hpoint
  simpa [F, G, HE, tri] using this

/-- The explicit error term `EnSmooth` of the smooth product invariance bound
(`smooth_invariance_bound_prod_triBump_mollify`) for the mollified test `mollify kPsi ψtr`
with `|ψtr| ≤ M`, cube influences at most `τ`, and the cutoff `triBump σ` mollified with index
`kChi`. It is linear in `M` (`EnSmooth_prod_triBump_mollify_eq_mul`). -/
noncomputable def EnSmooth_prod_triBump_mollify
    (n : ℕ) (p0 : ℝ) (d : ℕ) (τ : ℝ) (σ : ℝ) (M : ℝ) (kPsi kChi : ℕ) : ℝ :=
  let δχ : ℝ := (‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kChi).rOut
  let Aχ1 : ℝ :=
    ∫ u, |deriv (LipschitzSmoothApprox1D.mollifierKernel kChi) u|
      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let Aχ2 : ℝ :=
    ∫ u, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kChi) u|
      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let Mχ : ℝ :=
    ∫ u, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kChi) u|
      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let A : ℝ := (((Invariance.FKMW.CubeGaussian.replaceOnK p0) ^ (2 : ℕ)) ^ d)
  -- The bound `10 d / (p(1-p))` on the total cube influence of a degree-`d` slice function of
  -- variance at most `1`, valid for `n ≥ d²/(p(1-p))`
  -- (`sum_cubeInfluenceBool_harmonicExtensionBool_le`).
  let T : ℝ := (d : ℝ) / (p0 * (1 - p0)) * (10 : ℝ)
  (1 / 6 : ℝ) *
        (((((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M) * (1 : ℝ)) *
                ((Real.sqrt A * Real.sqrt τ) * T) +
            (3 *
                  ((∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
                      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M) * Aχ1) *
                |(1 / Real.sqrt (n : ℝ))| *
                ((Real.sqrt A ^ ((2 : ℝ) / 3)) * T) +
            (3 *
                  ((∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
                      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M) * Aχ2) *
                (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                ((Real.sqrt A ^ ((1 : ℝ) / 3)) * Real.sqrt (n : ℝ) * Real.sqrt T) +
            (M * Mχ) * (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
          ((1 / Real.sqrt (p0 * (1 - p0))) + 3)) +
      2 * M * δχ

lemma EnSmooth_prod_triBump_mollify_eq_mul
    (n : ℕ) (p0 : ℝ) (d : ℕ) (τ : ℝ) (σ : ℝ) (M : ℝ) (kPsi kChi : ℕ) :
    EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi =
      M * EnSmooth_prod_triBump_mollify n p0 d τ σ 1 kPsi kChi := by
  -- Pure algebra: every occurrence of `M` in the definition is multiplicative.
  simp [EnSmooth_prod_triBump_mollify, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm]

/-- Smooth product invariance for the mollified test `ψsm = mollify kPsi ψtr` with `|ψtr| ≤ M`:
the Gaussian and cube means of `ψsm(f) * triBump σ (S)` differ by at most
`EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi`, for `f` of degree at most `d`, variance at
most `1`, cube influences at most `τ` and `n ≥ d²/(p(1-p))`. -/
lemma smooth_invariance_bound_prod_triBump_mollify
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ) (p0 : ℝ) (hp : p0 = (r : ℝ) / n) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p0 * (1 - p0)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p0
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (M : ℝ) (hM : 0 < M)
    (kPsi kChi : ℕ)
    (ψtr : ℝ → ℝ) (hψtr_cont : Continuous ψtr) (hψtr_bdd : ∀ t, |ψtr t| ≤ M) :
    let ψsm : ℝ → ℝ := LipschitzSmoothApprox1D.mollify kPsi ψtr;
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψsm (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (SBool n r p0 x))|
        ≤ EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi := by
  intro ψsm
  classical
  -- Smooth invariance for `ψsm` (derivative bounds from kernel integrals and the height `M`).
  -- Match the exact RHS produced by `Invariance.FKMW.TwoVariable.TriBumpSBool`.
  let δχ : ℝ := (‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kChi).rOut
  let Aχ1 : ℝ :=
    ∫ u, |deriv (LipschitzSmoothApprox1D.mollifierKernel kChi) u|
      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let Aχ2 : ℝ :=
    ∫ u, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kChi) u|
      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let Mχ : ℝ :=
    ∫ u, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kChi) u|
      ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let EnSmooth : ℝ := EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi
  have hsm :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψsm (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (SBool n r p0 x))|
        ≤ EnSmooth := by
    -- Prepare the derivative bounds for `ψsm = LipschitzSmoothApprox1D.mollify kPsi ψtr`.
    have hf_loc :
        MeasureTheory.LocallyIntegrable ψtr (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      hψtr_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    have hψsm_cd : ContDiff ℝ 3 ψsm := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) ψsm :=
        LipschitzSmoothApprox1D.mollify_contDiff (k := kPsi) (f := ψtr) hf_loc
      refine hcd.of_le ?_
      exact WithTop.coe_le_coe.2 (show (3 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
    -- Bounding `ψsm` and its derivatives by scaling the `|f| ≤ 1` lemmas.
    let g : ℝ → ℝ := fun x => (1 / M) * ψtr x
    have hg_cont : Continuous g := by
      simpa [Pi.mul_def, g] using (continuous_const.mul hψtr_cont)
    have hg_bdd : ∀ x, |g x| ≤ 1 := by
      intro x
      have hx := hψtr_bdd x
      have hM' : 0 ≤ M := le_of_lt hM
      have hnonneg : 0 ≤ (1 / M) := one_div_nonneg.mpr hM'
      have hmul : (1 / M) * |ψtr x| ≤ (1 / M) * M :=
        mul_le_mul_of_nonneg_left hx hnonneg
      have hMne : M ≠ 0 := ne_of_gt hM
      calc
        |g x| = |(1 / M) * ψtr x| := by simp [g]
        _ = (1 / M) * |ψtr x| := by
              have habs : |(1 / M)| = (1 / M) := abs_of_nonneg hnonneg
              -- Multiply the equality `|1/M| = 1/M` by `|ψtr x|`.
              simpa [one_div, abs_mul, abs_inv, mul_assoc, mul_left_comm, mul_comm] using
                congrArg (fun t => t * |ψtr x|) habs
        _ ≤ (1 / M) * M := hmul
        _ = 1 := by simpa using (one_div_mul_cancel hMne)
    have hψtr_eq : ψtr = fun x => M * g x := by
      funext x
      have hMne : M ≠ 0 := ne_of_gt hM
      have h : M * ((1 / M) * ψtr x) = ψtr x := by
        -- Cancel `M` using `M ≠ 0`.
        simpa [one_div, mul_assoc] using (mul_inv_cancel_left₀ (a := M) (b := ψtr x) hMne)
      have : ψtr x = M * ((1 / M) * ψtr x) := h.symm
      simpa [g, mul_assoc] using this
    have hψsm_eq : ψsm = fun x => M * LipschitzSmoothApprox1D.mollify kPsi g x := by
      -- linearity of mollification
      simp only [hψtr_eq, mollify_const_mul, ψsm]
    have hψsm0 : ∀ t, |ψsm t| ≤ M := by
      intro t
      have h1 : |LipschitzSmoothApprox1D.mollify kPsi g t| ≤ 1 :=
        abs_mollify_le_one_of_abs_le_one (k := kPsi) (f := g) hg_cont hg_bdd t
      have hM' : 0 ≤ M := le_of_lt hM
      calc
        |ψsm t| = |M * LipschitzSmoothApprox1D.mollify kPsi g t| := by simp [hψsm_eq]
        _ = M * |LipschitzSmoothApprox1D.mollify kPsi g t| := by simp [abs_mul, abs_of_nonneg hM']
        _ ≤ M * 1 := by gcongr
        _ = M := by ring
    have hψsm1 : ∀ t, |deriv ψsm t| ≤ (∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M := by
      intro t
      have h1 :
          |deriv (LipschitzSmoothApprox1D.mollify kPsi g) t| ≤
            ∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
        (abs_deriv_mollify_le (k := kPsi) (f := g) hg_cont hg_bdd) t
      have hψsm_d :
          deriv ψsm t = M * deriv (LipschitzSmoothApprox1D.mollify kPsi g) t := by
        -- `deriv (M * h) = M * deriv h`
        rw [hψsm_eq]
        exact
          deriv_const_mul_field (u := M) (v := LipschitzSmoothApprox1D.mollify kPsi g) (x := t)
      have hM' : 0 ≤ M := le_of_lt hM
      calc
        |deriv ψsm t|
            = |M * deriv (LipschitzSmoothApprox1D.mollify kPsi g) t| := by simp [hψsm_d]
        _ = M * |deriv (LipschitzSmoothApprox1D.mollify kPsi g) t| := by simp [abs_mul, abs_of_nonneg hM']
        _ ≤ M * (∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by gcongr
        _ = (∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M := by ring
    have hψsm2 : ∀ t, |iteratedDeriv 2 ψsm t| ≤
        (∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M := by
      intro t
      have h1 :
          |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollify kPsi g) t| ≤
            ∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
        (abs_iteratedDeriv_two_mollify_le (k := kPsi) (f := g) hg_cont hg_bdd) t
      have hM' : 0 ≤ M := le_of_lt hM
      have hsm :
          iteratedDeriv 2 ψsm t = M * iteratedDeriv 2 (LipschitzSmoothApprox1D.mollify kPsi g) t := by
        rw [hψsm_eq]
        exact
          iteratedDeriv_const_mul_field (n := 2) (c := M) (f := LipschitzSmoothApprox1D.mollify kPsi g)
            (x := t)
      calc
        |iteratedDeriv 2 ψsm t|
            = |M * iteratedDeriv 2 (LipschitzSmoothApprox1D.mollify kPsi g) t| := by simp [hsm]
        _ = M * |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollify kPsi g) t| := by simp [abs_mul, abs_of_nonneg hM']
        _ ≤ M * (∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by gcongr
        _ = (∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M := by ring
    have hψsm3 : ∀ t, |iteratedDeriv 3 ψsm t| ≤
        (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M := by
      intro t
      have h1 :
          |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollify kPsi g) t| ≤
            ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
        (abs_iteratedDeriv_three_mollify_le (k := kPsi) (f := g) hg_cont hg_bdd) t
      have hM' : 0 ≤ M := le_of_lt hM
      have hsm :
          iteratedDeriv 3 ψsm t = M * iteratedDeriv 3 (LipschitzSmoothApprox1D.mollify kPsi g) t := by
        rw [hψsm_eq]
        exact
          iteratedDeriv_const_mul_field (n := 3) (c := M) (f := LipschitzSmoothApprox1D.mollify kPsi g)
            (x := t)
      calc
        |iteratedDeriv 3 ψsm t|
            = |M * iteratedDeriv 3 (LipschitzSmoothApprox1D.mollify kPsi g) t| := by simp [hsm]
        _ = M * |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollify kPsi g) t| := by simp [abs_mul, abs_of_nonneg hM']
        _ ≤ M * (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by gcongr
        _ = (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M := by ring
    -- Apply the smooth invariance lemma (triBump mollification uses `kChi`).
    have hdeg' : ∀ s : ℕ, d < s → degreeProj s f = 0 := by
      intro s hs; exact hdeg s hs
    have hSumInfl :
        (∑ k : Fin n,
            MultilinearPoly.cubeInfluenceBool n p0
              (harmonicExtensionBool (n := n) (r := r) f) k) ≤
          (d : ℝ) / (p0 * (1 - p0)) * (10 : ℝ) := by
      -- For `n ≥ d²/(p(1-p))` the total cube influence is `O_p(d)`, by the Poincaré inequality on
      -- the cube and L² invariance.
      simpa using
        (Invariance.FKMW.sum_cubeInfluenceBool_harmonicExtensionBool_le
          (n := n) (r := r) (f := f)
          (d := d) (hd := hd) (hdeg := hdeg')
          (p := p0) (hp := hp) (hp_pos := hp0) (hp_lt_one := hp1)
          (hn_large := hn_large) (hVar := hVar))
    simpa [EnSmooth, EnSmooth_prod_triBump_mollify, δχ, Aχ1, Aχ2, Mχ, ψsm,
      LipschitzSmoothApprox1D.mollifierKernel] using
      (Invariance.FKMW.TwoVarInvariance.abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_mollify
        (n := n) (r := r) (hn_pos := hn_pos)
        (f := f) (p0 := p0) (hp := hp) (hp0 := hp0) (hp1 := hp1)
        (d := d) (hd := hd) (hdeg := hdeg')
        (T := (d : ℝ) / (p0 * (1 - p0)) * (10 : ℝ)) (hSumInfl := hSumInfl)
        (τ := τ) (h_infl_le := h_infl_le)
        (σ := σ) (hσ_pos := hσ_pos) (k := kChi)
        (ψ := ψsm) (hψ := hψsm_cd)
        (Aψ0 := M) (Aψ1 := (∫ t, |deriv (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M)
        (Aψ2 := (∫ t, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M)
        (Mψ := (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel kPsi) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) * M)
        (hψ0 := hψsm0)
        (hψ1 := fun t => by simpa [mul_comm, mul_left_comm, mul_assoc] using hψsm1 t)
        (hψ2 := fun t => by simpa [mul_comm, mul_left_comm, mul_assoc] using hψsm2 t)
        (hψ3 := fun t => by simpa [mul_comm, mul_left_comm, mul_assoc] using hψsm3 t))
  simpa [EnSmooth] using hsm

/-- Numerator invariance for a bounded Lipschitz test: for a `C`-Lipschitz `ψtr` with `|ψtr| ≤ M`,
the Gaussian and cube means of `ψtr(f) * triBump σ (S)` differ by at most `2 δψ + EnSmooth`,
where `δψ = C / (kPsi + 1)`; the proof mollifies `ψtr` only and takes
`EnSmooth = EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi`. As stated, `EnSmooth` is only
quantified existentially, with no constraint, so the statement itself is trivially satisfiable.

This avoids the `(C^2/M) * E[f^2]` terms that arise when truncation is introduced; it applies when
`ψtr` is already bounded by `M` (e.g. `truncate M (centeredAtZero ψ)`). -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_mollify_bounded
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ) (p0 : ℝ) (hp : p0 = (r : ℝ) / n) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p0 * (1 - p0)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p0
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (σ : ℝ) (hσ_pos : 0 < σ)
    {C : NNReal} (ψtr : ℝ → ℝ) (hψtr : LipschitzWith C ψtr)
    (M : ℝ) (hM : 0 < M) (hψtr_bdd : ∀ t, |ψtr t| ≤ M)
    (kPsi kChi : ℕ) :
    let δψ : ℝ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut
    ∃ EnSmooth : ℝ,
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψtr (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (SBool n r p0 x))|
        ≤ (2 * δψ) + EnSmooth := by
  intro δψ
  classical
  let ψsm : ℝ → ℝ := LipschitzSmoothApprox1D.mollify kPsi ψtr
  have hM0 : 0 ≤ M := le_of_lt hM
  have hψtr_cont : Continuous ψtr := hψtr.continuous
  have hψsm_cont : Continuous ψsm := by
    simpa [ψsm] using continuous_mollify_of_continuous (k := kPsi) (f := ψtr) hψtr_cont
  have hmol_point : ∀ t : ℝ, |ψsm t - ψtr t| ≤ δψ := by
    simpa [δψ, ψsm] using
      (mollify_pointwise_error_of_lipschitzWith (k := kPsi) (C := C) (ψtr := ψtr) (ψsm := ψsm)
        hψtr rfl)
  have hδψ_nonneg : 0 ≤ δψ := by
    simpa [δψ] using delta_mollify_nonneg (k := kPsi) C

  -- Mollification error (Gaussian mean, product with `triBump`): bounded by the pointwise error.
  have hmol_gauss :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
        ≤ δψ := by
    simpa using
      (mollify_error_gaussianMean_prod_triBump_of_pointwise (n := n) (r := r)
        (f := f) (p0 := p0) (σ := σ) hσ_pos
        (ψtr := ψtr) (ψsm := ψsm) (δψ := δψ) (M := M)
        hM0 hψtr_cont hψtr_bdd hψsm_cont hmol_point hδψ_nonneg)

  -- Mollification error (cube mean, product with `triBump`): bounded by the pointwise error.
  have hmol_cube :
      |cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))|
        ≤ δψ := by
    refine mollify_error_cubeMeanP_of_pointwise (n := n) (p0 := p0) hp0 hp1
      (F := fun x =>
        ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))
      (G := fun x =>
        ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))
      (δ := δψ) ?_
    intro x
    have htri : |triBump σ (SBool n r p0 x)| ≤ 1 := by
      simpa using CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos (SBool n r p0 x)
    have hx : |ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
        ψsm (harmonicExtensionBool (n := n) (r := r) f x)| ≤ δψ := by
      simpa [abs_sub_comm] using hmol_point (harmonicExtensionBool (n := n) (r := r) f x)
    calc
      |ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x) -
          ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)|
          = |(ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
                ψsm (harmonicExtensionBool (n := n) (r := r) f x)) *
              triBump σ (SBool n r p0 x)| := by ring_nf
      _ = |ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
              ψsm (harmonicExtensionBool (n := n) (r := r) f x)| *
            |triBump σ (SBool n r p0 x)| := by simp [abs_mul]
      _ ≤ δψ * 1 := by
            have h1 :
                |ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
                      ψsm (harmonicExtensionBool (n := n) (r := r) f x)| *
                    |triBump σ (SBool n r p0 x)| ≤ δψ * |triBump σ (SBool n r p0 x)| :=
              mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            have h2 : δψ * |triBump σ (SBool n r p0 x)| ≤ δψ * 1 :=
              mul_le_mul_of_nonneg_left htri hδψ_nonneg
            exact le_trans h1 h2
      _ = δψ := by simp

  -- Smooth invariance for the mollified test `ψsm` (with explicit `EnSmooth`).
  let EnSmooth : ℝ := EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi
  have hsm_bound :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψsm (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (SBool n r p0 x))|
        ≤ EnSmooth := by
    -- unfold `EnSmooth` and apply the smooth-invariance lemma
    simpa [EnSmooth, ψsm] using
      (smooth_invariance_bound_prod_triBump_mollify (n := n) (r := r)
        (hn_pos := hn_pos)
        (f := f) (p0 := p0) (hp := hp) (hp0 := hp0) (hp1 := hp1)
        (d := d) (hd := hd) (hdeg := hdeg)
        (hn_large := hn_large) (hVar := hVar)
        (τ := τ) (h_infl_le := h_infl_le)
        (σ := σ) (hσ_pos := hσ_pos)
        (M := M) (hM := hM)
        (kPsi := kPsi) (kChi := kChi)
        (ψtr := ψtr) (hψtr_cont := hψtr_cont) (hψtr_bdd := hψtr_bdd))

  refine ⟨EnSmooth, ?_⟩
  -- Triangle inequality: `ψtr` vs `ψsm` on both sides.
  let A : ℝ :=
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
      ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
        triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
  let B : ℝ :=
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
      ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
        triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))
  let Cc : ℝ :=
    cubeMeanP n p0 (fun x : Fin n → Bool =>
      ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))
  let D : ℝ :=
    cubeMeanP n p0 (fun x : Fin n → Bool =>
      ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))

  have hAB : |A - B| ≤ δψ := by
    simpa [A, B] using hmol_gauss
  have hBD : |B - D| ≤ EnSmooth := by
    simpa [B, D] using hsm_bound
  have hDC : |D - Cc| ≤ δψ := by
    -- `hmol_cube` is stated as `|Cc - D| ≤ δψ`.
    simpa [Cc, D, abs_sub_comm] using hmol_cube
  have hBC : |B - Cc| ≤ EnSmooth + δψ := by
    calc
      |B - Cc| ≤ |B - D| + |D - Cc| := abs_sub_le B D Cc
      _ ≤ EnSmooth + δψ := add_le_add hBD hDC
  have hAC : |A - Cc| ≤ δψ + (EnSmooth + δψ) := by
    calc
      |A - Cc| ≤ |A - B| + |B - Cc| := abs_sub_le A B Cc
      _ ≤ δψ + (EnSmooth + δψ) := add_le_add hAB hBC
  calc
    |A - Cc| ≤ δψ + (EnSmooth + δψ) := hAC
    _ = (2 * δψ) + EnSmooth := by ring

/-- Numerator invariance for a `C`-Lipschitz test `ψ`: with `ψ0 = centeredAtZero ψ`, truncation
height `M` and mollifier indices `kPsi`, `kChi`, the Gaussian and cube means of
`ψ0(f) * triBump σ (S)` differ by at most
`(C²/M) (E_𝒢[f²] + E_μ[f²]) + 2 δψ + EnSmooth`, where `δψ = C / (kPsi + 1)` is the mollification
error and `EnSmooth = EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi`. -/
theorem abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ) (p0 : ℝ) (hp : p0 = (r : ℝ) / n) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p0 * (1 - p0)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τ : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p0
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (σ : ℝ) (hσ_pos : 0 < σ)
    {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ)
    (M : ℝ) (hM : 0 < M)
    (kPsi kChi : ℕ) :
    let ψ0 : ℝ → ℝ := centeredAtZero ψ
    let δψ : ℝ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut
    ∃ EnSmooth : ℝ,
      EnSmooth = EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi ∧
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (SBool n r p0 x))|
        ≤
          ((C : ℝ) ^ 2 / M) *
              Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) ^ (2 : ℕ)) +
            ((C : ℝ) ^ 2 / M) *
              cubeMeanP n p0 (fun x : Fin n → Bool =>
                (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            (2 * δψ) +
            EnSmooth := by
  intro ψ0 δψ
  classical
  let ψtr : ℝ → ℝ := LipschitzTruncation.truncate M ψ0
  -- Basic Lipschitz/continuity facts for the centered/truncated test.
  have hψ0 : LipschitzWith C ψ0 := LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
  have hψtr : LipschitzWith C ψtr := by
    -- truncation preserves the Lipschitz constant
    simpa [ψtr] using (LipschitzTruncation.LipschitzWith.truncate (C := C) (ψ := ψ0) hψ0 M)
  have hψtr_cont : Continuous ψtr := hψtr.continuous
  have hψtr_bdd : ∀ t, |ψtr t| ≤ M := by
    intro t
    simpa [ψtr] using
      (LipschitzTruncation.abs_truncate_le (M := M) (ψ := ψ0) (t := t) (le_of_lt hM))
  let ψsm : ℝ → ℝ := LipschitzSmoothApprox1D.mollify kPsi ψtr

  -- 1) truncation error (Gaussian side)
  have htr_gauss :=
    truncation_error_gaussian_prod_triBump (n := n) (r := r) (M := M)
      (f := f) (p0 := p0) (C := C) (ψ := ψ) (ψ0 := ψ0) (ψtr := ψtr)
      hψ rfl rfl (σ := σ) hσ_pos hM

  -- 2) truncation error (cube side)
  have htr_cube :=
    truncation_error_cubeMeanP_prod_triBump (n := n) (r := r) (M := M)
      (f := f) (p0 := p0) hp0 hp1 (C := C) (ψ := ψ) (ψ0 := ψ0) (ψtr := ψtr)
      hψ rfl rfl (σ := σ) hσ_pos hM

  -- 3) mollification error bound (pointwise)
  have hmol_point : ∀ t : ℝ, |ψsm t - ψtr t| ≤ δψ := by
    simpa [δψ, ψsm] using
      (mollify_pointwise_error_of_lipschitzWith (k := kPsi) (C := C) (ψtr := ψtr) (ψsm := ψsm)
        hψtr rfl)
  have hδψ_nonneg : 0 ≤ δψ := by
    simpa [δψ] using delta_mollify_nonneg (k := kPsi) C

  -- 4) mollification error (cube mean): bounded by the pointwise bound.
  have hmol_cube :
      |cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))|
        ≤ δψ := by
    classical
    -- Use the pointwise-sub bound for `cubeMeanP` from the cutoff-mollification toolkit.
    refine mollify_error_cubeMeanP_of_pointwise (n := n) (p0 := p0) hp0 hp1
      (F := fun x =>
        ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))
      (G := fun x =>
        ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x))
      (δ := δψ) ?_
    intro x
    have htri : |triBump σ (SBool n r p0 x)| ≤ 1 := by
      simpa using CutoffBump.triBump_abs_le_one_of_pos (σ := σ) hσ_pos (SBool n r p0 x)
    have hx :
        |ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
            ψsm (harmonicExtensionBool (n := n) (r := r) f x)| ≤ δψ := by
      -- `hmol_point` is stated as `|ψsm - ψtr| ≤ δψ`.
      simpa [abs_sub_comm] using (hmol_point (harmonicExtensionBool (n := n) (r := r) f x))
    -- Expand `F-G` and use `|ab| = |a||b|`, then `|tri| ≤ 1`.
    calc
      |ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x) -
          ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)| =
          |(ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
                ψsm (harmonicExtensionBool (n := n) (r := r) f x)) *
              triBump σ (SBool n r p0 x)| := by
            ring_nf
      _ = |ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
              ψsm (harmonicExtensionBool (n := n) (r := r) f x)| *
            |triBump σ (SBool n r p0 x)| := by
            simp [abs_mul]
      _ ≤ δψ * 1 := by
            have h1 : |ψtr (harmonicExtensionBool (n := n) (r := r) f x) -
                ψsm (harmonicExtensionBool (n := n) (r := r) f x)| * |triBump σ (SBool n r p0 x)|
                ≤ δψ * |triBump σ (SBool n r p0 x)| :=
              mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            have h2 : δψ * |triBump σ (SBool n r p0 x)| ≤ δψ * 1 :=
              mul_le_mul_of_nonneg_left htri hδψ_nonneg
            exact le_trans h1 h2
      _ = δψ := by ring

  -- 5) mollification error (Gaussian mean): dominated by the pointwise bound `δψ`.
  have hψsm_cont : Continuous ψsm := by
    simpa [ψsm] using continuous_mollify_of_continuous (k := kPsi) (f := ψtr) hψtr_cont
  have hmol_gauss :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))|
        ≤ δψ := by
    simpa using
      (mollify_error_gaussianMean_prod_triBump_of_pointwise (n := n) (r := r)
        (f := f) (p0 := p0) (σ := σ) hσ_pos
        (ψtr := ψtr) (ψsm := ψsm) (δψ := δψ) (M := M) (hM0 := le_of_lt hM)
        (hψtr_cont := hψtr_cont) (hψtr_bdd := hψtr_bdd) (hψsm_cont := hψsm_cont)
        (hmol_point := hmol_point) (hδψ_nonneg := hδψ_nonneg))

  -- 6) Smooth invariance for `ψsm` (explicit `EnSmooth`).
  let EnSmooth : ℝ := EnSmooth_prod_triBump_mollify n p0 d τ σ M kPsi kChi
  have hsm :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
              triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p0 (fun x : Fin n → Bool =>
            ψsm (harmonicExtensionBool (n := n) (r := r) f x) *
              triBump σ (SBool n r p0 x))|
        ≤ EnSmooth := by
    simpa [EnSmooth, ψsm] using
      (smooth_invariance_bound_prod_triBump_mollify (n := n) (r := r)
        (hn_pos := hn_pos) (f := f) (p0 := p0) (hp := hp) (hp0 := hp0) (hp1 := hp1)
        (d := d) (hd := hd) (hdeg := hdeg)
        (hn_large := hn_large) (hVar := hVar)
        (τ := τ) (h_infl_le := h_infl_le)
        (σ := σ) (hσ_pos := hσ_pos) (M := M) (hM := hM)
        (kPsi := kPsi) (kChi := kChi) (ψtr := ψtr)
        (hψtr_cont := hψtr_cont) (hψtr_bdd := hψtr_bdd))



  -- Final triangle inequality (five comparisons).
  refine ⟨EnSmooth, rfl, ?_⟩
  set A : ℝ :=
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) with hA
  set Atr : ℝ :=
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψtr (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) with hAtr
  set Asm : ℝ :=
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        ψsm (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) *
          triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) with hAsm
  set Bsm : ℝ :=
      cubeMeanP n p0 (fun x : Fin n → Bool =>
        ψsm (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)) with hBsm
  set Btr : ℝ :=
      cubeMeanP n p0 (fun x : Fin n → Bool =>
        ψtr (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)) with hBtr
  set B : ℝ :=
      cubeMeanP n p0 (fun x : Fin n → Bool =>
        ψ0 (harmonicExtensionBool (n := n) (r := r) f x) * triBump σ (SBool n r p0 x)) with hB
  have hdecomp : A - B = (A - Atr) + (Atr - Asm) + (Asm - Bsm) + (Bsm - Btr) + (Btr - B) := by
    ring
  have habs :
      |A - B| ≤ |A - Atr| + |Atr - Asm| + |Asm - Bsm| + |Bsm - Btr| + |Btr - B| := by
    -- Avoid `simp` recursion here: rewrite first, then apply `abs_add5_le`.
    rw [hdecomp]
    simpa using abs_add5_le (A - Atr) (Atr - Asm) (Asm - Bsm) (Bsm - Btr) (Btr - B)
  -- translate the five bounds we already proved to the `A/Atr/...` names.
  have h1 : |A - Atr| ≤ ((C : ℝ) ^ 2 / M) *
      Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) ^ (2 : ℕ)) := by
    simpa using htr_gauss
  have h2 : |Atr - Asm| ≤ δψ := by
    simpa using hmol_gauss
  have h3 : |Asm - Bsm| ≤ EnSmooth := by
    simpa using hsm
  have h4 : |Bsm - Btr| ≤ δψ := by
    -- `hmol_cube` is oriented as `|Btr - Bsm|`.
    simpa [abs_sub_comm] using hmol_cube
  have h5 : |Btr - B| ≤ ((C : ℝ) ^ 2 / M) *
      cubeMeanP n p0 (fun x : Fin n → Bool =>
        (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    -- `htr_cube` is oriented as `|B - Btr|`.
    simpa [abs_sub_comm] using htr_cube
  have hsum :
      |A - B| ≤
        ((C : ℝ) ^ 2 / M) *
            Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
              (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) ^ (2 : ℕ)) +
          ((C : ℝ) ^ 2 / M) *
            cubeMeanP n p0 (fun x : Fin n → Bool =>
              (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
          (2 * δψ) +
          EnSmooth := by
    let r1 : ℝ :=
      ((C : ℝ) ^ 2 / M) *
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p0 * (1 - p0)) * z i)) ^ (2 : ℕ))
    let r5 : ℝ :=
      ((C : ℝ) ^ 2 / M) *
        cubeMeanP n p0 (fun x : Fin n → Bool =>
          (harmonicExtensionBool (n := n) (r := r) f x) ^ 2)
    have hAB : |A - B| ≤ r1 + δψ + EnSmooth + δψ + r5 := by
      refine le_trans habs ?_
      simpa [add_assoc, r1, r5] using
        add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    have hreorder : r1 + δψ + EnSmooth + δψ + r5 = r1 + r5 + (2 * δψ) + EnSmooth := by
      ring
    -- avoid `simp` unfolding large `r1`/`r5` expressions
    exact le_trans hAB (le_of_eq hreorder)
  simpa [A, B] using hsum

end

end

end

end Invariance.FKMW
