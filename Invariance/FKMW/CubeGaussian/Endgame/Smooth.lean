import Invariance.FKMW.CubeGaussian.Integrability
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.Lipschitz.Mollify

/-!
# Smooth cube → Gaussian comparison

For a `C³` test function `ψ` with bounded derivatives and a low-degree slice function whose
harmonic extension `F` has cube influences at most `τcube`, the Lindeberg replacement argument
bounds `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` by `n` times a per-coordinate third-moment bound
(`abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_uniformInfluence`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean

open CubeGaussian
open LipschitzSmoothApprox1D

/-! ### Smooth cube → Gaussian bound from a uniform cube-influence bound -/
/-- Smooth cube-versus-Gaussian bound from uniform cube influences. Let `f` have degree at most
`d` and let its harmonic extension `F` have all cube influences at most `τcube`. For `ψ` of class
`C³` with `|ψ'''| ≤ M` and `ψ`, `ψ'`, `ψ''` bounded,
`|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)| ≤ (M/6) (1/√(p(1-p)) + 3) · n √(K(p)^{2d} τcube³)`, where
`K(p) = replaceOnK p`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_uniformInfluence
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
        ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) := by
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
  -- Uniformly bound `polySplitBThirdMomentSup` from cube influence.
  have hB :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)) := by
    intro k
    simpa using
      (CubeGaussian.lowDegree_lowInfluence_implies_polySplitBThirdMomentSup
        (n := n) (r := r) (f := f) (p := p) hp_pos hp_lt_one
        (d := d) (τ := τcube) hd hdeg h_infl_le k)
  have hsum :
      (∑ k : Fin n, CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k)
        ≤ (n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)) :=
    CubeGaussian.sum_polySplitBThirdMomentSup_le_of_uniform_bound
      (n := n) (r := r) (f := f) (p := p)
      (B := Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) hB
  have hconst_nonneg : 0 ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
    have hM6 : 0 ≤ (M / 6 : ℝ) := by
      exact div_nonneg hM_nonneg (by norm_num)
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
    have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := by
      apply Real.sqrt_pos.2
      exact mul_pos hp_pos hp1_pos
    have hconst : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := le_of_lt (one_div_pos.mpr hsqrt_pos)
      positivity
    exact mul_nonneg hM6 hconst
  have hpoly' :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
            (∑ k : Fin n, CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k) := by
    -- `hpoly` is `≤ ∑ k (M/6) * (const * Ck)`; factor out the constants.
    set Ck : Fin n → ℝ := fun k =>
      CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
    have hrewrite :
        (∑ k : Fin n, (M / 6) * (((1 / Real.sqrt (p * (1 - p))) + 3) * Ck k))
          =
        (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * (∑ k : Fin n, Ck k) := by
      classical
      set const : ℝ := (1 / Real.sqrt (p * (1 - p))) + 3
      have hfac :
          (∑ k : Fin n, (M / 6) * (const * Ck k)) = (M / 6) * const * (∑ k : Fin n, Ck k) := by
        calc
          (∑ k : Fin n, (M / 6) * (const * Ck k))
              =
            (M / 6) * (∑ k : Fin n, const * Ck k) := by
              simp [Finset.mul_sum]
          _ =
            (M / 6) * (const * (∑ k : Fin n, Ck k)) := by
              congr 1
              simp [Finset.mul_sum]
          _ = (M / 6) * const * (∑ k : Fin n, Ck k) := by
              simp [mul_assoc]
      simpa [const, mul_assoc] using hfac
    have hpolyC :
        |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
          ≤ ∑ k : Fin n, (M / 6) * (((1 / Real.sqrt (p * (1 - p))) + 3) * Ck k) := by
      simpa [Ck, mul_assoc, mul_left_comm, mul_comm] using hpoly
    have hpolyC' :=
      le_trans hpolyC (le_of_eq hrewrite)
    simpa [Ck, mul_assoc, mul_left_comm, mul_comm] using hpolyC'
  refine le_trans hpoly' ?_
  -- Apply the uniform sum bound.
  have := mul_le_mul_of_nonneg_left hsum hconst_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this


end

end

end

end Invariance.FKMW
