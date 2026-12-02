import Invariance.FKMW.CubeGaussian.Endgame.ChooseMSumInfluence
import Invariance.FKMW.Influence.CubeSumBound
import Invariance.FKMW.Influence.RemoveCubeSliceNoMean
import Invariance.FKMW.CubeGaussian.Endgame.ChooseM
import Invariance.FKMW.Regime.TauCube
import Invariance.FKMW.Helpers.LinearArith
open Finset

/-!
# Cube ↔ Gaussian comparison from slice influences and the sum of cube influences

A cube-versus-Gaussian bound, for the harmonic extension of a low-degree slice function with small
slice influences, in the setting of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on
the slice*. It combines:

* the slice-to-cube influence comparison, which turns `Inf^s_i ≤ τslice` into the uniform cube
  influence bound `τcubeCCC2016 n p d τslice`;
* the bound `∑ᵢ Inf_i ≤ 10d/(p(1-p))` on the total cube influence
  (`sum_cubeInfluenceBool_harmonicExtensionBool_le`); and
* the sum-influence form of the truncate-and-mollify bound, with the truncation height chosen
  optimally.

The resulting bound is left in explicit form (`CubeGaussianSumChooseMData.rhs`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CubeGaussian

/-- Cube-versus-Gaussian bound from slice influences, via the total cube influence. Let
`p = r/n ≤ 1/2`, let `f` have degree at most `d` with `0 < d`, slice variance at most `1` and slice
influences at most `τslice`, and let `n ≥ d²/(p(1-p))`. Then for a `C`-Lipschitz `ψ` (`C > 0`) and
every mollifier index `k`, `|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` is at most
`(cubeGaussianSumChooseMData p f d τcube T k).rhs C` with `τcube = τcubeCCC2016 n p d τslice` and
`T = 10d/(p(1-p))`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_chooseM_sumInfluence_of_lowDegree_of_sliceInfluence
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (k : ℕ) (hd_pos : 0 < d) :
    let τcube : ℝ := τcubeCCC2016 n p d τslice
    let T : ℝ := (d : ℝ) / (p * (1 - p)) * (10 : ℝ)
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤ (cubeGaussianSumChooseMData (n := n) (r := r) p f d τcube T k).rhs C := by
  classical
  intro τcube T
  -- Normalize `DecidableEq` to match influence-transfer lemmas.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  have hτslice_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence

  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large

  have h_infl_le :
      ∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i ≤ τcube := by
    intro i
    have h_aff :=
      cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree_noMean
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (hd_small := hd_small)
        (p := p) (hp := by simpa using hp)
        (hp_pos := hp_pos) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar) i
    -- Insert `sliceInfluence ≤ τslice` into the affine bound.
    have hA_nonneg :
        0 ≤
          ((2 * (n : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
              (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) := by
      have hd_lt_n : (d : ℝ) < (n : ℝ) := by
        exact d_lt_n_of_two_mul_d_le hd_pos hd_small
      have hnmd_pos : 0 < (n : ℝ) - (d : ℝ) := sub_pos.mpr hd_lt_n
      exact tauCubeCCC2016_sliceCoeff_nonneg hn_pos hp_pos hp_lt_one hnmd_pos
    have hsi : sliceInfluence (n := n) (r := r) f i ≤ τslice := h_low_influence i
    have hmul :
        ((2 * (n : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
              (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) *
            sliceInfluence (n := n) (r := r) f i
          ≤
        ((2 * (n : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
              (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice :=
      mul_le_mul_of_nonneg_left hsi hA_nonneg
    have hadd :=
        add_le_add_right hmul
          ((2 * (d : ℝ) / (p * (1 - p) * ((n : ℝ) - (d : ℝ)))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
    refine le_trans h_aff ?_
    simpa [τcube, τcubeCCC2016, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm]
      using hadd

  have hSumInfl :
      (∑ i : Fin n,
          MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) i) ≤ T := by
    simpa [T] using
      (sum_cubeInfluenceBool_harmonicExtensionBool_le
        (n := n) (r := r) (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (hn_large := hn_large) (hVar := hVar))

  have hτcube_pos : 0 < τcube := by
    have hd_lt_n : (d : ℝ) < (n : ℝ) := by
      exact d_lt_n_of_two_mul_d_le hd_pos hd_small
    have hnmd_pos : 0 < (n : ℝ) - (d : ℝ) := sub_pos.mpr hd_lt_n
    simpa [τcube] using
      (tauCubeCCC2016_pos_of_tauSlice_nonneg (n := n) (d := d) (p := p)
        hn_pos hd_pos hp_pos hp_lt_one hnmd_pos hτslice_nonneg)

  have hT_pos : 0 < T := by
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have : 0 < (d : ℝ) / (p * (1 - p)) := div_pos (by exact_mod_cast hd_pos) hp1p_pos
    positivity

  -- Apply the sum-influence bound with the truncation height chosen.
  exact
    abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_chooseM_of_lowDegree_of_cubeInfluence_sumInfluence
      (n := n) (r := r)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (τcube := τcube) (hτcube_pos := hτcube_pos) (h_infl_le := h_infl_le)
      (T := T) (hT_pos := hT_pos) (hSumInfl := hSumInfl)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (hψ := hψ) (k := k)

end

end

end
