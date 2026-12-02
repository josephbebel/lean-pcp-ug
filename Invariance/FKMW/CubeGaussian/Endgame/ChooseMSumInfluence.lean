import Invariance.FKMW.CubeGaussian.Endgame.LipschitzSumInfluence
import Invariance.FKMW.CubeGaussian.Endgame.ChooseMData
import Invariance.FKMW.ParameterChoice.ChooseMBudget
open Finset

/-!
# Choose-`M` cube ↔ Gaussian comparison, sum-influence form

A bound on `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|`, linear in the Lipschitz constant `C` of `ψ`, for the
harmonic extension `F` of a low-degree slice function whose cube influences are each at most `τcube`
and sum to at most `T`. The truncation height `M` is chosen to balance `M·A + C² E₂ / M`. This is
the sum-influence analogue of
`abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_chooseM_of_lowDegree_of_sliceInfluence`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean

open CubeGaussian

/-- Cube-versus-Gaussian comparison for `C`-Lipschitz `ψ`, linear in `C`, from cube influences:
if `f` has degree at most `d` and the harmonic extension `F` has cube influences at most `τcube > 0`
with sum at most `T > 0`, then for every mollifier index `k`,
`|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)| ≤ 2C r_k + C A + 2C √(A E₂)` (`data.rhs C`, for
`data = cubeGaussianSumChooseMData p f d τcube T k`). -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_chooseM_of_lowDegree_of_cubeInfluence_sumInfluence
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τcube : ℝ) (hτcube_pos : 0 < τcube)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube)
    (T : ℝ) (hT_pos : 0 < T)
    (hSumInfl :
      (∑ k : Fin n,
          MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ≤ T)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (k : ℕ) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ (cubeGaussianSumChooseMData (n := n) (r := r) p f d τcube T k).rhs C := by
  classical
  let data : CubeGaussianSumChooseMData n r :=
    cubeGaussianSumChooseMData p f d τcube T k
  change cubeGaussianLipschitzError n r p ψ f ≤ data.rhs C
  have hA_pos : 0 < data.a :=
    data.a_pos hp_pos hp_lt_one hτcube_pos hT_pos
  have hE2_nonneg : 0 ≤ data.secondMoment := by
    simpa [data, cubeGaussianSumChooseMData, CubeGaussianSumChooseMData.secondMoment] using
      (cubeGaussianSecondMomentBudget_nonneg (n := n) (r := r) (p := p) f hp_pos hp_lt_one)
  refine chooseM_scaled_budget (hscale_pos := hC_pos) (ha := hA_pos) (hb := hE2_nonneg) ?_
  intro Mtr hMtr_pos
  have hbase :=
    Invariance.FKMW.abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence_sumInfluence
      (n := n) (r := r)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τcube := τcube) (h_infl_le := h_infl_le)
      (T := T) (hSumInfl := hSumInfl)
      (ψ := ψ) (C := ⟨C, le_of_lt hC_pos⟩) (hψ := hψ)
      (k := k) (Mtr := Mtr) hMtr_pos
  have hsmooth_le :
      Mtr * data.rawA ≤ Mtr * data.a :=
    data.mul_rawA_le_mul_a (le_of_lt hMtr_pos) hp_pos hp_lt_one (le_of_lt hT_pos)
  have hmain :
      cubeGaussianLipschitzError n r p ψ f
        ≤ cubeGaussianChooseMOffset C data.k +
            (Mtr * data.a + ((C : ℝ) ^ 2 / Mtr) * data.secondMoment) := by
    have hbase' :
        cubeGaussianLipschitzError n r p ψ f
        ≤
        Mtr * data.rawA + cubeGaussianChooseMOffset C data.k +
          ((C : ℝ) ^ 2 / Mtr) * data.secondMoment := by
      -- `simpa` does not identify `((⟨C, _⟩ : NNReal) : ℝ)` with `C` when closing, so the goal
      -- and the hypothesis are simplified separately and closed with `exact`.
      simp only [data, cubeGaussianSumChooseMData, CubeGaussianSumChooseMData.rawA,
        CubeGaussianSumChooseMData.secondMoment, cubeGaussianSecondMomentBudget,
        cubeGaussianLipschitzError,
        cubeGaussianChooseMOffset, cubeGaussianKernelFactor,  mul_assoc] at hbase ⊢
      exact hbase
    calc
      cubeGaussianLipschitzError n r p ψ f
          ≤ Mtr * data.rawA + cubeGaussianChooseMOffset C data.k +
              ((C : ℝ) ^ 2 / Mtr) * data.secondMoment := hbase'
      _ ≤ Mtr * data.a + cubeGaussianChooseMOffset C data.k +
              ((C : ℝ) ^ 2 / Mtr) * data.secondMoment := by
            gcongr
      _ = cubeGaussianChooseMOffset C data.k +
              (Mtr * data.a + ((C : ℝ) ^ 2 / Mtr) * data.secondMoment) := by ring
  simpa [CubeGaussianSumChooseMData.rhs, cubeGaussianChooseMRhs,
    cubeGaussianChooseMOffset, add_assoc, add_left_comm, add_comm] using hmain

end

end

end
