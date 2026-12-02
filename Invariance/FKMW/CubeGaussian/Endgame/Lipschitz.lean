import Invariance.FKMW.CubeGaussian.Endgame.Truncation
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Regime.TauCube
import Invariance.FKMW.Influence.RemoveCubeSliceNoMean

/-!
# Lipschitz cube → Gaussian comparison from slice influences

The truncate-and-mollify bound on `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|`
(`abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence`), restated
with slice influences in place of cube influences: a slice-influence bound `τslice` gives the cube
influence bound `τcubeCCC2016 n p d τslice` through the derivative-norm comparison
(`abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_sliceInfluence`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Probability

open CubeGaussian
open LipschitzSmoothApprox1D

/-! ### Version with slice-influence hypotheses -/

/-- The cube-versus-Gaussian error `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` for the harmonic extension `F`
of `f` and a test function `ψ`. -/
noncomputable def cubeGaussianLipschitzError
    (n r : ℕ) (p : ℝ) (ψ : ℝ → ℝ) (f : Slice n r → ℝ) : ℝ :=
  |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
      gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|

/-- The right-hand side of the truncate-and-mollify bound with the cube influence bound
`τcube = τcubeCCC2016 n p d τslice`:
`M (I₃(k)/6) (1/√(p(1-p)) + 3) · n √(K(p)^{2d} τcube³) + 2C r_k + (C²/M)(E_{μ_p} F² + E_{𝒢_p} F²)`,
with `M` the truncation height, `I₃(k)` the `L¹` norm of the third derivative of the mollifier
kernel, `r_k` the mollifier radius and `K(p) = replaceOnK p`. -/
noncomputable def cubeGaussianLipschitzRHS
    (n r d k : ℕ) (p τslice C Mtr : ℝ) (f : Slice n r → ℝ) : ℝ :=
  let τcube : ℝ := τcubeCCC2016 n p d τslice
  Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
      ((1 / Real.sqrt (p * (1 - p))) + 3) *
      ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * (τcube ^ (3 : ℕ)))) +
    (2 * C * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
      (C ^ 2 / Mtr) *
        (cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
          gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)))

/-- Truncate-and-mollify cube-versus-Gaussian bound from slice influences. Let `p = r/n ≤ 1/2`,
let `f` have degree at most `d` with `0 < d`, slice variance at most `1` and slice influences at
most `τslice`, and let `n ≥ d² / (p(1-p))`. Then for a `C`-Lipschitz `ψ`, every mollifier index
`k` and truncation height `M > 0`, the error `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` is at most
`cubeGaussianLipschitzRHS n r d k p τslice C M f`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_sliceInfluence
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (Cnn : NNReal) (hψ_lip : LipschitzWith Cnn ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (k : ℕ) (Mtr : ℝ) (hMtr : 0 < Mtr) :
    cubeGaussianLipschitzError n r p ψ f
      ≤ cubeGaussianLipschitzRHS n r d k p τslice (Cnn : ℝ) Mtr f := by
  classical
  -- Normalize `DecidableEq` to match the influence-transfer lemma.
  let : DecidableEq (Fin n) := instDecidableEqFin n
  -- Derive `2*d ≤ n` from `hn_large`.
  have hd_small : 2 * d ≤ n := by
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
    have hp_mul_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have hp_mul_le_quarter : p * (1 - p) ≤ (1 / 4 : ℝ) := by
      have hrepr : p * (1 - p) = (1 / 4 : ℝ) - (p - (1 / 2 : ℝ)) ^ 2 := by
        ring
      calc
        p * (1 - p) = (1 / 4 : ℝ) - (p - (1 / 2 : ℝ)) ^ 2 := hrepr
        _ ≤ (1 / 4 : ℝ) := sub_le_self _ (sq_nonneg (p - (1 / 2 : ℝ)))
    have hinv : (4 : ℝ) ≤ (p * (1 - p))⁻¹ := by
      have h := one_div_le_one_div_of_le hp_mul_pos hp_mul_le_quarter
      simpa [one_div] using h
    have hn_large' : ((d ^ 2 : ℕ) : ℝ) * (p * (1 - p))⁻¹ ≤ (n : ℝ) := by
      simpa [div_eq_mul_inv] using hn_large
    have h4d2 : ((d ^ 2 : ℕ) : ℝ) * (4 : ℝ) ≤ (n : ℝ) := by
      have : ((d ^ 2 : ℕ) : ℝ) * (4 : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) * (p * (1 - p))⁻¹ := by
        gcongr
      exact le_trans this hn_large'
    exact two_mul_d_le_of_n_large hp_pos hp_lt_one hn_large
  -- The uniform cube-influence bound `a τslice + b` from the derivative-norm comparison.
  let a : ℝ :=
    ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)))
  let b : ℝ :=
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
      ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
  let τcube : ℝ := a * τslice + b
  have h_infl_cube :
      ∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) i ≤ τcube := by
    intro i
    have hmain :
        MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) i ≤
          a * sliceInfluence (n := n) (r := r) f i + b := by
      simpa [a, b] using
        cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree_noMean
          (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
          (f := f) (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
          (p := p) (hp := by
            simp [hp])
          (hp_pos := hp_pos) (hp_le_half := hp_le_half)
          (hn_large := hn_large)
          (hVar := hVar) i
    have ha : 0 ≤ a := by
      -- Nonnegative since `0 < p < 1` and `d < n` (from `hd_small`).
      have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
      have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have hnd_pos : 0 < (n - d : ℝ) := by
        have hd_lt_n : d < n := by
          by_cases hd0 : d = 0
          · subst hd0
            simpa using hn_pos
          ·
            have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
            have hd_lt_2d : d < 2 * d := by
              simpa [one_mul] using
                (Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) hdpos)
            exact lt_of_lt_of_le hd_lt_2d hd_small
        have hd_lt_nR : (d : ℝ) < (n : ℝ) := by exact_mod_cast hd_lt_n
        exact sub_pos.mpr hd_lt_nR
      have hA : 0 ≤ (2 * (n : ℝ) / (p * (1 - p) * (n - d))) := by
        have : 0 < (p * (1 - p) * (n - d : ℝ)) := by
          have : 0 < (n - d : ℝ) := hnd_pos
          positivity
        exact div_nonneg (by positivity) (le_of_lt this)
      have hB : 0 ≤ (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
        have : 0 ≤ (4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by positivity
        exact add_nonneg (by norm_num) this
      exact mul_nonneg hA hB
    have hτ_nonneg : 0 ≤ τslice := by
      -- Slice influences are nonnegative.
      classical
      let i0 : Fin n := ⟨0, hn_pos⟩
      have hinf_nonneg : 0 ≤ sliceInfluence (n := n) (r := r) f i0 := by
        have : Nonempty (Slice n r) :=
          Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
        have hpair_nonneg :
            ∀ j : Fin n, 0 ≤ pairwiseSliceInfluence (n := n) (r := r) f i0 j := by
          intro j
          unfold pairwiseSliceInfluence
          refine avg_nonneg ?_
          intro S
          by_cases h : i0 ∈ S.val ∧ j ∉ S.val
          ·
            have : 0 ≤ (f S - f (Slice.swap S i0 h.1 j h.2)) ^ 2 := by
              exact sq_nonneg _
            simpa [h] using this
          ·
            by_cases h' : j ∈ S.val ∧ i0 ∉ S.val
            ·
              have : 0 ≤ (f S - f (Slice.swap S j h'.1 i0 h'.2)) ^ 2 := by
                exact sq_nonneg _
              simpa [h, h'] using this
            · simp [h, h']
        unfold sliceInfluence
        have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hfac_nonneg : 0 ≤ (1 / (n : ℝ) : ℝ) := (one_div_pos.mpr hn_posR).le
        have hsum_nonneg :
            0 ≤ ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i0 j := by
          refine Finset.sum_nonneg ?_
          intro j _hj
          exact hpair_nonneg j
        exact mul_nonneg hfac_nonneg hsum_nonneg
      exact le_trans hinf_nonneg (h_low_influence i0)
    have hstep : a * sliceInfluence (n := n) (r := r) f i + b ≤ a * τslice + b := by
      have := mul_le_mul_of_nonneg_left (h_low_influence i) ha
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right this b
    have hfinal :=
      le_trans hmain hstep
    simpa [τcube] using hfinal
  -- Apply the cube-influence version of the truncate-and-mollify bound.
  have hcore :=
    abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence
      (n := n) (r := r) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τcube := τcube) (h_infl_le := h_infl_cube)
      (ψ := ψ) (C := Cnn) (hψ := hψ_lip)
      (k := k) (Mtr := Mtr) (hMtr := hMtr)
  have hτcube_eq : τcube = τcubeCCC2016 n p d τslice := by
    rfl
  unfold cubeGaussianLipschitzError cubeGaussianLipschitzRHS
  dsimp
  rw [← hτcube_eq]
  exact hcore

end

end

end

end Invariance.FKMW
