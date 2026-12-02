import Invariance.FKMW.CubeGaussian.Endgame.Lipschitz
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Lipschitz.MollifierConstants
import Invariance.FKMW.Influence.SumBounds
open Finset

/-!
# Cube ↔ Gaussian comparison bounded by the sum of cube influences

Variants of the cube-versus-Gaussian bounds of
`abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence` in which the
Lindeberg replacement terms are summed using a bound `T ≥ ∑ᵢ Inf_i` on the total cube influence of
the harmonic extension, instead of `n` times the largest influence. Each per-coordinate term is at
most `√(K(p)^{2d} Inf_i³) ≤ √(K(p)^{2d}) √τcube · Inf_i`, so the sum is at most
`√(K(p)^{2d}) √τcube · T`.

In the regime of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*,
`T = O_p(d)` (`sum_cubeInfluenceBool_harmonicExtensionBool_le`), which avoids losing a factor `n`.

* `abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_sumInfluence`: the bound for a
  `C³` test function with bounded third derivative;
* `abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence_sumInfluence`:
  the bound for a Lipschitz test function, by truncation and mollification.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean

open CubeGaussian
open LipschitzSmoothApprox1D

/-! ### Smooth cube → Gaussian bound from the sum of cube influences -/

set_option maxHeartbeats 100000 in
/-- Smooth cube-versus-Gaussian bound via the total influence. Let `f` have degree at most `d`, and
let the harmonic extension `F` have cube influences at most `τcube` with sum at most `T`. For `ψ` of
class `C³` with `|ψ'''| ≤ M` and `ψ`, `ψ'`, `ψ''` bounded,
`|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)| ≤ (M/6) (1/√(p(1-p)) + 3) · √(K(p)^{2d}) √τcube · T`, where
`K(p) = replaceOnK p`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_sumInfluence
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τcube : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube)
    (T : ℝ)
    (hSumInfl :
      (∑ k : Fin n,
          MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ≤ T)
    {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (A0 A1 A2 : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤
      (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T) := by
  classical
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (iteratedDeriv 3 ψ 0)) (hM 0)

  -- The Lindeberg telescoping inequality, with the explicit `stepSup` right-hand side.
  have hraw :=
    (CubeGaussian.cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_telescoped_of_bounded
      (n := n) (f := f) (p := p) hp_pos hp_lt_one
      (ψ := ψ) (hψ := hψ) (M := M) (hM := hM)
      (A0 := A0) (A1 := A1) (A2 := A2)
      (hψ_bdd := hψ_bdd) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))
  -- Replace the `stepSup` terms by `polySplitBThirdMomentSup`.
  have hpoly :=
    CubeGaussian.cubeMeanP_harmonicExtensionBool_close_gaussianMeanP_of_rawStepSup_and_polySplitB_sup
      (n := n) (r := r) (f := f) (p := p) hp_pos hp_lt_one
      (ψ := ψ) (M := M) (hM_nonneg := hM_nonneg) (hraw := hraw)

  -- Bound the sum of the `polySplitBThirdMomentSup` terms by the total influence:
  -- `Ck ≤ √(A I³) ≤ √A √τ I`, so `∑ Ck ≤ √A √τ ∑ I ≤ √A √τ T`.
  set Ck : Fin n → ℝ := fun k =>
    CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
  set I : Fin n → ℝ := fun k =>
    MultilinearPoly.cubeInfluenceBool n p
      (harmonicExtensionBool (n := n) (r := r) f) k
  set A : ℝ := ((replaceOnK p) ^ (2 : ℕ)) ^ d
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hI_nonneg : ∀ k : Fin n, 0 ≤ I k := by
    intro k
    dsimp [I]
    unfold MultilinearPoly.cubeInfluenceBool
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
    have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have hfac_nonneg : 0 ≤ (1 / (p * (1 - p) : ℝ)) := one_div_nonneg.2 (le_of_lt hpq_pos)
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
            (if k ∈ S then
              (MultilinearPoly.cubeFourierCoeff n p
                (harmonicExtensionBool (n := n) (r := r) f) S) ^ (2 : ℕ)
            else 0) := by
      exact Finset.sum_nonneg (fun _S _ => by split_ifs <;> positivity)
    exact mul_nonneg hfac_nonneg hsum_nonneg

  have hCk_base :
      ∀ k : Fin n, Ck k ≤ Real.sqrt (A * (I k) ^ (3 : ℕ)) := by
    intro k
    simpa [Ck, A, I] using
      (CubeGaussian.lowDegree_implies_polySplitBThirdMomentSup_le_of_cubeInfluence
        (n := n) (r := r) (f := f) (p := p) hp_pos hp_lt_one
        (d := d) hd hdeg k)

  have hsumCk :
      (∑ k : Fin n, Ck k) ≤ (Real.sqrt A * Real.sqrt τcube) * T := by
    exact InfluenceSumBounds.sum_le_sqrtA_sqrtτ_mul_sumI_of_pointwise_cuberoot
      (ι := Fin n) hA_nonneg hI_nonneg
      (fun k => by simpa [I] using h_infl_le k) hSumInfl hCk_base

  have hconst_nonneg :
      0 ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
    have hM6 : 0 ≤ (M / 6 : ℝ) := by
      exact div_nonneg hM_nonneg (by norm_num)
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
    have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := by
      exact Real.sqrt_pos.2 (mul_pos hp_pos hp1_pos)
    have hconst : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := le_of_lt (one_div_pos.mpr hsqrt_pos)
      positivity
    exact mul_nonneg hM6 hconst

  have hpoly' :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * (∑ k : Fin n, Ck k) := by
    -- `hpoly` is a sum of terms with the same prefactor; factor it out.
    have :
        |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
          ≤ ∑ k : Fin n, (M / 6) * (((1 / Real.sqrt (p * (1 - p))) + 3) * Ck k) := by
      simpa [Ck, mul_assoc, mul_left_comm, mul_comm] using hpoly
    have hrewrite :
        (∑ k : Fin n, (M / 6) * (((1 / Real.sqrt (p * (1 - p))) + 3) * Ck k))
          =
        (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * (∑ k : Fin n, Ck k) := by
      set const : ℝ := (1 / Real.sqrt (p * (1 - p))) + 3
      calc
        (∑ k : Fin n, (M / 6) * (const * Ck k))
            = (M / 6) * (∑ k : Fin n, const * Ck k) := by
                simp only [Finset.mul_sum]
        _ = (M / 6) * (const * (∑ k : Fin n, Ck k)) := by
              congr 1
              simp only [Finset.mul_sum]
        _ = (M / 6) * const * (∑ k : Fin n, Ck k) := by simp [mul_assoc]
    have h' := le_trans this (le_of_eq hrewrite)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h'

  -- Apply the sum bound and normalize `A`.
  have hmul :=
    mul_le_mul_of_nonneg_left hsumCk hconst_nonneg
  -- `A = (replaceOnK^2)^d`
  have hA : Real.sqrt A = Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) := by
    simp [A]
  have :
      (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * (∑ k : Fin n, Ck k)
        ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T) := by
    have hsumCk' :
        (∑ k : Fin n, Ck k) ≤ Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T := by
      simpa [A, mul_assoc, mul_left_comm, mul_comm] using hsumCk
    exact mul_le_mul_of_nonneg_left hsumCk' hconst_nonneg
  exact le_trans hpoly' this

/-! ### Lipschitz cube → Gaussian comparison (truncate + mollify), sum-influence form -/

set_option maxHeartbeats 100000 in
/-- Lipschitz cube-versus-Gaussian bound via the total influence. Under the influence hypotheses of
`abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_sumInfluence`, for a `C`-Lipschitz `ψ`,
mollifier index `k` and truncation height `M > 0`, `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` is at most
`M (I₃(k)/6) (1/√(p(1-p)) + 3) √(K(p)^{2d}) √τcube T + 2C r_k + (C²/M)(E_{μ_p} F² + E_{𝒢_p} F²)`,
with `I₃(k)` the `L¹` norm of the third derivative of the mollifier kernel and `r_k` its radius.
The proof centers `ψ` at `0`, truncates it at height `M`, mollifies, and applies the smooth
bound. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence_sumInfluence
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τcube : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube)
    (T : ℝ)
    (hSumInfl :
      (∑ k : Fin n,
          MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ≤ T)
    (ψ : ℝ → ℝ) (C : NNReal) (hψ : LipschitzWith C ψ)
    (k : ℕ) (Mtr : ℝ) (hMtr : 0 < Mtr) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤
      (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) *
          (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T))
        +
      (2 * (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
        +
      ((C : ℝ) ^ 2 / Mtr) *
        (cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
          gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ))) := by
  classical
  -- Center the test (constants cancel).
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  have hψ0 : LipschitzWith C ψ0 := LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
  have hcenter :
      cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))
        =
      cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)) := by
    have h_int :
        MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              ψ
                (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      simpa [Gaussian.gaussianPi] using
        (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
          (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := C) hψ)
    simpa [ψ0] using
      (cubeMeanP_sub_gaussianMeanP_centeredAtZero_eq
        (n := n) (p := p)
        (gCube := harmonicExtensionBool (n := n) (r := r) f)
        (gGauss := harmonicExtension (n := n) (r := r) f)
        (ψ := ψ) h_int)

  have habs :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        =
      |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := by
    simp [hcenter]
  rw [habs]

  -- Truncate and mollify the centered test.
  let ψT : ℝ → ℝ := LipschitzTruncation.truncate Mtr ψ0
  let ψTn : ℝ → ℝ := fun t => (1 / Mtr) * ψT t
  let ψsmN : ℝ → ℝ := LipschitzSmoothApprox1D.mollify k ψTn
  let ψsm : ℝ → ℝ := fun t => Mtr * ψsmN t

  have hψT_lip : LipschitzWith C ψT := by
    simpa [ψT] using
      (LipschitzTruncation.LipschitzWith.truncate (ψ := ψ0) (C := C) hψ0 Mtr)
  have hψTn_cont : Continuous ψTn := by
    have : Continuous ψT := hψT_lip.continuous
    simpa [Pi.mul_def, ψTn] using (continuous_const.mul this)
  have hψTn_bdd : ∀ t : ℝ, |ψTn t| ≤ (1 : ℝ) := by
    intro t
    have ht : |ψT t| ≤ Mtr := by
      simpa [ψT] using LipschitzTruncation.abs_truncate_le Mtr (le_of_lt hMtr) ψ0 t
    have hMtr0 : 0 ≤ (Mtr : ℝ) := le_of_lt hMtr
    have hconst_nonneg : 0 ≤ (1 / Mtr : ℝ) := one_div_nonneg.2 hMtr0
    have habs : |ψTn t| = (1 / Mtr : ℝ) * |ψT t| := by
      have habs_const : |(1 / Mtr : ℝ)| = (1 / Mtr : ℝ) := abs_of_nonneg hconst_nonneg
      calc
        |ψTn t| = |(1 / Mtr : ℝ) * ψT t| := by simp [ψTn]
        _ = |(1 / Mtr : ℝ)| * |ψT t| := by simp only [one_div, abs_mul, abs_inv]
        _ = (1 / Mtr : ℝ) * |ψT t| := by
          exact congrArg (fun u : ℝ => u * |ψT t|) habs_const
    have h' : (1 / Mtr : ℝ) * |ψT t| ≤ (1 / Mtr : ℝ) * Mtr :=
      mul_le_mul_of_nonneg_left ht hconst_nonneg
    have h'' : (1 / Mtr : ℝ) * |ψT t| ≤ (1 : ℝ) := by
      have hMtr_ne : (Mtr : ℝ) ≠ 0 := ne_of_gt hMtr
      calc
        (1 / Mtr : ℝ) * |ψT t| ≤ (1 / Mtr : ℝ) * Mtr := h'
        _ = (1 : ℝ) := by field_simp [hMtr_ne]
    simpa [habs] using h''

  -- Smooth invariance for `ψsm` via `ψsmN`.
  have hψsmN_cd : ContDiff ℝ 3 ψsmN := by
    have hloc : MeasureTheory.LocallyIntegrable ψTn (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      simpa using (hψTn_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
    have hcd : ContDiff ℝ (⊤ : ℕ∞) ψsmN := by
      simpa [ψsmN] using (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψTn) hloc)
    have h3 : ((3 : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
      (WithTop.coe_le_coe).2 (show (3 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
    exact hcd.of_le h3
  have hMψ :
      ∀ z,
        |iteratedDeriv 3 ψsmN z| ≤
          mollifierI3 k := by
    intro z
    simpa [ψsmN] using
      (abs_iteratedDeriv_three_mollify_le (k := k) (f := ψTn) hψTn_cont hψTn_bdd z)
  have hA0 : ∀ t, |ψsmN t| ≤ (1 : ℝ) := by
    intro t
    simpa [ψsmN] using abs_mollify_le_one_of_abs_le_one k hψTn_cont hψTn_bdd t
  have hA1 : ∀ t, |deriv ψsmN t| ≤ mollifierI1 k := by
    intro t
    simpa [ψsmN] using abs_deriv_mollify_le (k := k) (f := ψTn) hψTn_cont hψTn_bdd t
  have hA2 :
      ∀ t,
        |iteratedDeriv 2 ψsmN t| ≤ mollifierI2 k := by
    intro t
    simpa [ψsmN] using abs_iteratedDeriv_two_mollify_le (k := k) (f := ψTn) hψTn_cont hψTn_bdd t
  have hsmoothN :
      |cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))|
        ≤
        (mollifierI3 k / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) *
          (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T) := by
    simpa [one_mul, mul_assoc, mul_left_comm, mul_comm] using
      (abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_sumInfluence
        (n := n) (r := r) (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (τcube := τcube) (h_infl_le := h_infl_le)
        (T := T) (hSumInfl := hSumInfl)
        (ψ := ψsmN) (hψ := hψsmN_cd)
        (M := mollifierI3 k)
        (hM := hMψ)
        (A0 := (1 : ℝ))
        (A1 := mollifierI1 k)
        (A2 := mollifierI2 k)
        (hψ_bdd := hA0) (hderiv_bdd := hA1) (hderiv2_bdd := hA2))
  have hsmooth :
      |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))|
        ≤
        (Mtr * (mollifierI3 k / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T)) := by
    have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
    have hscale_cube :
        cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) =
          Mtr * cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) := by
      unfold cubeMeanP ψsm
      simp [Finset.mul_sum, mul_assoc]
    have hscale_gauss :
        gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) =
          Mtr * gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z)) := by
      unfold gaussianMeanP Gaussian.gaussianMean ψsm
      simpa using
        (MeasureTheory.integral_const_mul (μ :=
            MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          Mtr
          (fun x : Fin n → ℝ =>
            ψsmN
              (harmonicExtension (n := n) (r := r) f
                (fun i => p + Real.sqrt (p * (1 - p)) * x i))))
    have :
        |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))|
          =
        Mtr *
          |cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))| := by
      have hfac :
          Mtr * cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
              Mtr * gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z)) =
            Mtr *
              (cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
                gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))) := by
        ring_nf
      simp [hscale_cube, hscale_gauss, hfac, abs_mul, abs_of_nonneg hMtr_nonneg]
    rw [this]
    have := mul_le_mul_of_nonneg_left hsmoothN (le_of_lt hMtr)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

  -- Truncation errors.
  have htr_cube :
      |cubeMeanP n p (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            LipschitzTruncation.truncate Mtr ψ0
              (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ ((C : ℝ) ^ 2 / Mtr) *
            cubeMeanP n p (fun x : Fin n → Bool =>
              (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    simpa [ψ0] using
      (abs_cubeMeanP_centeredAtZero_sub_cubeMeanP_truncate_le
        (n := n) (r := r) (p := p) hp_pos hp_lt_one (f := f)
        (hψ := hψ) (M := Mtr) hMtr)
  have htr_gauss :
      |gaussianMeanP n p (fun z =>
            ψ0 (harmonicExtension (n := n) (r := r) f z)) -
          gaussianMeanP n p (fun z =>
            LipschitzTruncation.truncate Mtr ψ0
              (harmonicExtension (n := n) (r := r) f z))|
        ≤ ((C : ℝ) ^ 2 / Mtr) *
            gaussianMeanP n p (fun z =>
              (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := by
    simpa [ψ0] using
      (abs_gaussianMeanP_centeredAtZero_sub_gaussianMeanP_truncate_le
        (n := n) (r := r) (f := f) (p := p) (hψ := hψ) (M := Mtr) hMtr)

  -- Mollification error `|ψsm - ψT| ≤ C * rOut`.
  have hmol_point :
      ∀ t : ℝ, |ψsm t - ψT t| ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    intro t
    have hMtr_ne : (Mtr : ℝ) ≠ 0 := ne_of_gt hMtr
    have hψTn_lip :
        LipschitzWith (⟨(C : ℝ) / Mtr, by positivity⟩ : NNReal) ψTn := by
      refine LipschitzWith.of_dist_le_mul ?_
      intro x y
      have hbase := hψT_lip.dist_le_mul x y
      have hbase' : |ψT x - ψT y| ≤ (C : ℝ) * |x - y| := by
        simpa [Real.dist_eq] using hbase
      have hdiv :
          |ψT x - ψT y| / Mtr ≤ (C : ℝ) * |x - y| / Mtr :=
        div_le_div_of_nonneg_right hbase' (le_of_lt hMtr)
      have hdiv' : |ψT x - ψT y| / Mtr ≤ ((C : ℝ) / Mtr) * |x - y| := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
      have hdist_left : dist (ψTn x) (ψTn y) = |ψT x - ψT y| / Mtr := by
        have hdiv_nonneg : 0 ≤ (1 / Mtr : ℝ) := one_div_nonneg.2 (le_of_lt hMtr)
        calc
          dist (ψTn x) (ψTn y) = |ψTn x - ψTn y| := by
            simp [Real.dist_eq]
          _ = |(1 / Mtr : ℝ) * ψT x - (1 / Mtr : ℝ) * ψT y| := by
            simp [ψTn]
          _ = |(1 / Mtr : ℝ) * (ψT x - ψT y)| := by
            simp [mul_sub]
          _ = |(1 / Mtr : ℝ)| * |ψT x - ψT y| := by
            simp only [one_div, abs_mul, abs_inv]
          _ = (1 / Mtr : ℝ) * |ψT x - ψT y| := by
            rw [abs_of_nonneg hdiv_nonneg]
          _ = |ψT x - ψT y| / Mtr := by
            simp only [div_eq_mul_inv, mul_comm, mul_one]
      have hdist_right : ((C : ℝ) / Mtr) * |x - y| = ((C : ℝ) / Mtr) * dist x y := by
        simp [Real.dist_eq]
      have : dist (ψTn x) (ψTn y) ≤ ((C : ℝ) / Mtr) * dist x y := by
        simpa [hdist_left, hdist_right, Real.dist_eq] using hdiv'
      exact this
    have herr :=
      LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith (f := ψTn) (C := ⟨(C : ℝ) / Mtr, by positivity⟩)
        hψTn_lip k t
    -- scale by `Mtr`
    have habs_scale : |ψsm t - ψT t| = Mtr * |ψsmN t - ψTn t| := by
      have hψT_mul : ψT t = Mtr * ψTn t := by
        have : ψT t = Mtr * (ψT t / Mtr) := (mul_div_cancel₀ (a := ψT t) (b := Mtr) hMtr_ne).symm
        simp [ψTn, one_div, hMtr_ne]
      have hψsm_mul : ψsm t = Mtr * ψsmN t := by simp [ψsm]
      have hfac : Mtr * ψsmN t - Mtr * ψTn t = Mtr * (ψsmN t - ψTn t) := by
        simpa using (mul_sub Mtr (ψsmN t) (ψTn t)).symm
      calc
        |ψsm t - ψT t| = |Mtr * ψsmN t - Mtr * ψTn t| := by simp [hψsm_mul, hψT_mul]
        _ = |Mtr * (ψsmN t - ψTn t)| := by simp [hfac]
        _ = Mtr * |ψsmN t - ψTn t| := by simp [abs_mul, abs_of_pos hMtr]
    have herr' :
        |ψsmN t - ψTn t| ≤ (C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
      -- `|mollify - id|` bound
      have : |ψsmN t - ψTn t| = |LipschitzSmoothApprox1D.mollify k ψTn t - ψTn t| := by
        simp [ψsmN]
      have : |LipschitzSmoothApprox1D.mollify k ψTn t - ψTn t| ≤ (C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
        exact herr
      simpa [ψsmN] using this
    have herr_mul :
        Mtr * |ψsmN t - ψTn t| ≤ Mtr * ((C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut) :=
      mul_le_mul_of_nonneg_left herr' (le_of_lt hMtr)
    have hscale :
        Mtr * ((C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut) =
          (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
      field_simp [hMtr_ne, mul_assoc, mul_left_comm, mul_comm]
    calc
      |ψsm t - ψT t| = Mtr * |ψsmN t - ψTn t| := habs_scale
      _ ≤ Mtr * ((C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut) := herr_mul
      _ = (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := hscale

  have hmol_cube :
      |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    refine CutoffMassCubeLowerBound.abs_cubeMeanP_sub_le_of_pointwise_sub_le
      (n := n) (p := p) hp_pos hp_lt_one
      (F := fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))
      (G := fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))
      (δ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) ?_
    intro x
    simpa [abs_sub_comm] using hmol_point (harmonicExtensionBool (n := n) (r := r) f x)

  have hψsm_bdd : ∀ t, |ψsm t| ≤ Mtr := by
    intro t
    have h1 : |ψsmN t| ≤ 1 := by simpa [ψsmN] using hA0 t
    have hmul : Mtr * |ψsmN t| ≤ Mtr * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hMtr)
    calc
      |ψsm t| = Mtr * |ψsmN t| := by simp [ψsm, abs_mul, abs_of_pos hMtr]
      _ ≤ Mtr * 1 := hmul
      _ = Mtr := by simp
  have hψT_bdd : ∀ t, |ψT t| ≤ Mtr := by
    intro t
    simpa [ψT] using LipschitzTruncation.abs_truncate_le Mtr (le_of_lt hMtr) ψ0 t

  have hmol_gauss :
      |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
          gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))|
        ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    -- integrability from boundedness
    have h_int_ψsm :
        MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              ψsm
                (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
            (Gaussian.gaussianPi n) := by
      have hmeas :
          Measurable fun x : Fin n → ℝ =>
            ψsm
              (harmonicExtension (n := n) (r := r) f
                (fun i => p + Real.sqrt (p * (1 - p)) * x i)) := by
        have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
          MultilinearPoly.harmonicExtension_continuous f
        have hcontAff :
            Continuous (fun x : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * x i) := by
          refine continuous_pi ?_
          intro i
          exact continuous_const.add (continuous_const.mul (continuous_apply i))
        have hψsm_cont : Continuous ψsm := by
          have hloc :
              MeasureTheory.LocallyIntegrable ψTn (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
            simpa using (hψTn_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
          have hcd : ContDiff ℝ (⊤ : ℕ∞) ψsmN :=
            LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψTn) hloc
          have : Continuous ψsmN := hcd.continuous
          simpa [Pi.mul_def, ψsm] using (continuous_const.mul this)
        exact (hψsm_cont.comp (hcontHE.comp hcontAff)).measurable
      have hbound :
          (∀ᵐ x ∂(Gaussian.gaussianPi n),
              ‖ψsm
                (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * x i))‖ ≤ Mtr) := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have := hψsm_bdd (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
        simpa [Real.norm_eq_abs] using this
      exact MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (c := (Mtr : ℝ)))
        (hmeas.aestronglyMeasurable) hbound
    have h_int_ψT :
        MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              ψT
                (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
            (Gaussian.gaussianPi n) := by
      have hmeas :
          Measurable fun x : Fin n → ℝ =>
            ψT
              (harmonicExtension (n := n) (r := r) f
                (fun i => p + Real.sqrt (p * (1 - p)) * x i)) := by
        have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
          MultilinearPoly.harmonicExtension_continuous f
        have hcontAff :
            Continuous (fun x : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * x i) := by
          refine continuous_pi ?_
          intro i
          exact continuous_const.add (continuous_const.mul (continuous_apply i))
        have hψT_cont : Continuous ψT := hψT_lip.continuous
        exact (hψT_cont.comp (hcontHE.comp hcontAff)).measurable
      have hbound :
          (∀ᵐ x ∂(Gaussian.gaussianPi n),
              ‖ψT
                (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * x i))‖ ≤ Mtr) := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have := hψT_bdd (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
        simpa [Real.norm_eq_abs] using this
      exact MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (c := (Mtr : ℝ)))
        (hmeas.aestronglyMeasurable) hbound
    let F : (Fin n → ℝ) → ℝ := fun z => ψsm (harmonicExtension (n := n) (r := r) f z)
    let G : (Fin n → ℝ) → ℝ := fun z => ψT (harmonicExtension (n := n) (r := r) f z)
    have hpoint' :
        ∀ z : Fin n → ℝ, |F z - G z| ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
      intro z
      simpa [F, G, abs_sub_comm] using hmol_point (harmonicExtension (n := n) (r := r) f z)
    simpa [F, G] using
      (abs_gaussianMeanP_sub_le_of_pointwise_sub_le (n := n) (p := p)
        (f := F) (g := G)
        (δ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
        (hf := by simpa [F, Gaussian.gaussianPi] using h_int_ψsm)
        (hg := by simpa [G, Gaussian.gaussianPi] using h_int_ψT)
        (hfg := hpoint'))

  -- Combine the truncation errors, the mollification error and the smooth bound by the triangle
  -- inequality.
  let A : ℝ :=
    cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x))
  let B : ℝ :=
    cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))
  let D : ℝ :=
    cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))
  let E : ℝ :=
    gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))
  let F : ℝ :=
    gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))
  let G : ℝ :=
    gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))
  let rOut : ℝ := (LipschitzSmoothApprox1D.mollifierBump k).rOut

  have hchain :
      |A - G| ≤ |A - B| + |B - D| + |D - E| + |E - F| + |F - G| := by
    have h1 : |A - G| ≤ |A - B| + |B - G| := abs_sub_le A B G
    have h2 : |B - G| ≤ |B - D| + |D - G| := abs_sub_le B D G
    have h3 : |D - G| ≤ |D - E| + |E - G| := abs_sub_le D E G
    have h4 : |E - G| ≤ |E - F| + |F - G| := abs_sub_le E F G
    linarith

  have hAB :
      |A - B| ≤ ((C : ℝ) ^ 2 / Mtr) *
        cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    simpa [A, B] using htr_cube
  have hBD : |B - D| ≤ (C : ℝ) * rOut := by
    simpa [B, D, rOut, abs_sub_comm] using hmol_cube
  have hDE :
      |D - E| ≤
        (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T)) := by
    simpa [D, E] using hsmooth
  have hEF : |E - F| ≤ (C : ℝ) * rOut := by
    simpa [E, F, rOut] using hmol_gauss
  have hFG :
      |F - G| ≤ ((C : ℝ) ^ 2 / Mtr) *
        gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := by
    have hGF :
        |G - F| ≤ ((C : ℝ) ^ 2 / Mtr) *
          gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := by
      simpa [F, G] using htr_gauss
    calc
      |F - G| = |G - F| := by simp [abs_sub_comm]
      _ ≤ ((C : ℝ) ^ 2 / Mtr) *
          gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := hGF

  have hsum :
      |A - G| ≤
        (((C : ℝ) ^ 2 / Mtr) *
            cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2)) +
          ((C : ℝ) * rOut) +
            (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T)) +
              ((C : ℝ) * rOut) +
              (((C : ℝ) ^ 2 / Mtr) *
                gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ))) := by
    refine le_trans hchain ?_
    have hleft := add_le_add hAB hBD
    have hright := add_le_add hDE (add_le_add hEF hFG)
    simpa only [add_assoc, add_left_comm, add_comm] using add_le_add hleft hright

  have hrewrite :
      (((C : ℝ) ^ 2 / Mtr) *
            cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2)) +
          ((C : ℝ) * rOut) +
            (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T)) +
              ((C : ℝ) * rOut) +
              (((C : ℝ) ^ 2 / Mtr) *
                gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)))
        =
      (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T))
        +
        (2 * (C : ℝ) * rOut)
        +
        (((C : ℝ) ^ 2 / Mtr) *
          (cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)))) := by
    ring_nf

  have hsum_grouped := (hrewrite ▸ hsum)
  simpa [A, G, rOut] using hsum_grouped

end

end

end

end Invariance.FKMW
