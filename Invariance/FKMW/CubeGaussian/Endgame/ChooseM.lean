import Invariance.FKMW.CubeGaussian.Endgame.ChooseMData
import Invariance.FKMW.ParameterChoice.ChooseMBudget
open Finset

/-!
# Cube ↔ Gaussian comparison with the truncation height chosen

This file proves a bound on `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|`, for the harmonic extension `F` of a
low-degree slice function with small slice influences and a `C`-Lipschitz test function `ψ`, that is
linear in `C`. It is obtained from the truncated and mollified comparison by choosing the truncation
height `M` to balance the two terms `M·A + C² E₂ / M` (`chooseM_scaled_budget`). The constants are
explicit and not optimized.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CubeGaussian
open LipschitzSmoothApprox1D

/-! ### A cube ↔ Gaussian bound linear in `C` -/

/-- Cube-versus-Gaussian comparison for `C`-Lipschitz `ψ`, linear in `C`. Let `p = r/n ≤ 1/2`,
let `f` have degree at most `d` with `0 < d`, slice variance at most `1` and slice influences at
most `τslice`, and let `n ≥ d² / (p(1-p))`. Then for every mollifier index `k`,
`|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)| ≤ 2C r_k + C A + 2C √(A E₂)` (`data.rhs C`), where `F` is the
harmonic extension of `f`, `A` is the coefficient of the truncation height and `E₂` the
second-moment term of `cubeGaussianUniformChooseMData p f d τslice k`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_chooseM_of_lowDegree_of_sliceInfluence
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
    (hd_pos : 0 < d)
    (k : ℕ) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ (cubeGaussianUniformChooseMData (n := n) (r := r) p f d τslice k).rhs C := by
  classical
  let data : CubeGaussianUniformChooseMData n r :=
    cubeGaussianUniformChooseMData p f d τslice k
  change cubeGaussianLipschitzError n r p ψ f ≤ data.rhs C

  -- `2d ≤ n`, hence `d < n`; this makes the coefficient `A` of the truncation height positive.
  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  have hd_lt_n : (d : ℝ) < (n : ℝ) := by
    exact d_lt_n_of_two_mul_d_le hd_pos hd_small
  have hnmd_pos : 0 < (n : ℝ) - (d : ℝ) := sub_pos.mpr hd_lt_n

  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  have hA_pos : 0 < data.a := by
    exact data.a_pos hn_pos hd_pos hp_pos hp_lt_one hnmd_pos hτ_nonneg
  have hE2_nonneg : 0 ≤ data.secondMoment := by
    simpa [data, cubeGaussianUniformChooseMData, CubeGaussianUniformChooseMData.secondMoment] using
      (cubeGaussianSecondMomentBudget_nonneg (n := n) (r := r) (p := p) f hp_pos hp_lt_one)

  refine chooseM_scaled_budget (hscale_pos := hC_pos) (ha := hA_pos) (hb := hE2_nonneg) ?_
  intro Mtr hMtr_pos
  have hbase :=
    Invariance.FKMW.abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_sliceInfluence
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (Cnn := ⟨C, le_of_lt hC_pos⟩) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (k := k) (Mtr := Mtr) (hMtr := hMtr_pos)
  have hsmooth_inflate :
      Mtr * data.rawA ≤ Mtr * data.a :=
    data.mul_rawA_le_mul_a (le_of_lt hMtr_pos) hp_pos hp_lt_one
  have hmain :
      cubeGaussianLipschitzError n r p ψ f
        ≤ cubeGaussianChooseMOffset C data.k +
            (Mtr * data.a + (C ^ 2 / Mtr) * data.secondMoment) := by
    have hbase' :
        cubeGaussianLipschitzError n r p ψ f
          ≤
          Mtr * data.rawA + cubeGaussianChooseMOffset C data.k +
            (C ^ 2 / Mtr) * data.secondMoment := by
      -- `simpa` does not identify `((⟨C, _⟩ : NNReal) : ℝ)` with `C` when closing, so the goal
      -- and the hypothesis are simplified separately and closed with `exact`.
      simp only [cubeGaussianLipschitzRHS, data, cubeGaussianUniformChooseMData,
        CubeGaussianUniformChooseMData.rawA, CubeGaussianUniformChooseMData.secondMoment,
        CubeGaussianUniformChooseMData.tauCube, cubeGaussianSecondMomentBudget,
        cubeGaussianChooseMOffset, cubeGaussianKernelFactor,  mul_assoc] at hbase ⊢
      exact hbase
    calc
      cubeGaussianLipschitzError n r p ψ f
          ≤ Mtr * data.rawA + cubeGaussianChooseMOffset C data.k +
              (C ^ 2 / Mtr) * data.secondMoment := hbase'
      _ ≤ Mtr * data.a + cubeGaussianChooseMOffset C data.k +
              (C ^ 2 / Mtr) * data.secondMoment := by
            gcongr
      _ = cubeGaussianChooseMOffset C data.k +
              (Mtr * data.a + (C ^ 2 / Mtr) * data.secondMoment) := by ring
  simpa [CubeGaussianUniformChooseMData.rhs, cubeGaussianChooseMRhs,
    cubeGaussianChooseMOffset, add_assoc, add_left_comm, add_comm] using hmain

end

end

end

end Invariance.FKMW
