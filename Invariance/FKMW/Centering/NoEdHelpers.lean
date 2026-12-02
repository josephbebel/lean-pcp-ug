import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Sigma.Expressions

/-!
# Centering preserves the hypotheses of the invariance bound

Helper lemmas for `Invariance.FKMW.Centering.Endgame`: replacing `f` by its centered version and
`ψ` by its translate preserves the Lipschitz, variance, influence and degree hypotheses
(`centered_noEd_prereqs`, `degreeProj_vanish_of_centered_probRatio`), and a bound for the centered
pair gives the bound for `f` and `ψ` (`centered_noEd_rewrite`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Probability Slice

lemma centeredSlice_nonempty
    {n r : ℕ} (hrn : r ≤ n) : Nonempty (Slice n r) := by
  classical
  refine ⟨⟨Finset.image (Fin.castLE hrn) (Finset.univ : Finset (Fin r)), ?_⟩⟩
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn)]
  simp

lemma centered_noEd_prereqs
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ)
    (p : ℝ) (hn_pos : 0 < n) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ)
    (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    let f0 : Slice n r → ℝ := CenteredSlice.centered f
    let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
    LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψμ ∧
      avg (fun S : Slice n r => (f0 S) ^ 2) - (avg f0) ^ 2 ≤ 1 ∧
      (∀ i : Fin n, sliceInfluence (n := n) (r := r) f0 i ≤ τslice) ∧
      0 < r ∧
      r < n := by
  classical
  dsimp
  constructor
  · simpa [CenteredSlice.translateByAvg] using
      (CenteredSlice.translate_lipschitzWith (f := f) hψ_lip)
  constructor
  · simpa [CenteredSlice.centered] using
      (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
  constructor
  · simpa [CenteredSlice.centered] using
      (CenteredSlice.sliceInfluence_le_of_centered (f := f) (τ := τslice) h_low_influence)
  constructor
  · exact Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
  · exact Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r)
      hn_pos
      hp hp_lt_one

lemma degreeProj_vanish_of_centered_probRatio
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hn_pos : 0 < n) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∀ s : ℕ, d < s → degreeProj s (CenteredSlice.centered f) = 0 := by
  have hr_pos : 0 < r :=
    Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
  have hr_lt_n : r < n :=
    Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
  simpa [CenteredSlice.centered] using
    (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
      (hr := hr_pos) (hrn := hr_lt_n) hdeg)

lemma centered_noEd_rewrite
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (hrn : r ≤ n)
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ : ℝ → ℝ)
    (C : ℝ)
    (σ : ℝ)
    (d : ℕ)
    (En : ℝ)
    (hbound :
      |gaussianMeanP n p (fun x =>
          CenteredSlice.translateByAvg f ψ
            (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x)) -
          sliceAvgBool n r (fun x =>
            CenteredSlice.translateByAvg f ψ
              (harmonicExtensionBool (n := n) (r := r) (CenteredSlice.centered f) x))| ≤
        sigmaFirstTerm n p d σ C +
          (En / (σ / 32)) +
          C * Real.sqrt (gaussianMeanP n p (fun x =>
            (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x) ^ (2 : ℕ)))) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      sigmaFirstTerm n p d σ C +
        (En / (σ / 32)) +
        sigmaCenteredMomentTerm n r p f C := by
  classical
  let μ : ℝ := avg f
  have hL_gauss :
      gaussianMeanP n p (fun x =>
        CenteredSlice.translateByAvg f ψ
          (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x)) =
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) := by
    simpa [CenteredSlice.centered, CenteredSlice.translateByAvg, μ] using
      (CenteredSlice.gaussianMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))
  have hL_slice :
      sliceAvgBool n r (fun x =>
        CenteredSlice.translateByAvg f ψ
          (harmonicExtensionBool (n := n) (r := r) (CenteredSlice.centered f) x)) =
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
    simpa [CenteredSlice.centered, CenteredSlice.translateByAvg, μ] using
      (CenteredSlice.sliceAvgBool_translate_centered_eq (hrn := hrn) (f := f) (ψ := ψ))
  have hmoment :
      gaussianMeanP n p (fun x =>
          (harmonicExtension (n := n) (r := r) (CenteredSlice.centered f) x) ^ (2 : ℕ)) =
        gaussianMeanP n p (fun x =>
          (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
    simpa [CenteredSlice.centered] using
      (CenteredSlice.gaussianCenteredSecondMoment_eq (hrn := hrn) (p := p) (f := f))
  simpa [sigmaCenteredMomentTerm, gaussianCenteredSecondMoment, hL_gauss, hL_slice, hmoment, μ]
    using hbound

end

end

end

end Invariance.FKMW
