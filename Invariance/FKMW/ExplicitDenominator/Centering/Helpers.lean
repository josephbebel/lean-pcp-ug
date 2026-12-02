import Invariance.FKMW.Centering.NoEdHelpers
import Invariance.FKMW.ExplicitDenominator.ChooseM
import Invariance.FKMW.ExplicitDenominator.ChooseMCutoffPow4

/-!
# Explicit-`Ed` invariance bound: centering lemmas

Side conditions for the centered function `f - avg f` and the translated test function
(`centered_explicit_prereqs`: Lipschitz constant, variance, slice influences and degree are
preserved), and rewrites of the numerator error term under centering for the two cutoff
mollification choices.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Centering preserves the hypotheses of the invariance bound: the translated test function
`translateByAvg f ψ` is `C`-Lipschitz, and the centered function `f - avg f` has variance at most
`1`, slice influences at most `τslice`, and no components of degree above `d`. -/
lemma centered_explicit_prereqs
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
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
      (∀ s : ℕ, d < s → degreeProj s f0 = 0) := by
  classical
  have hsetup :=
    centered_noEd_prereqs (f := f) (p := p) (hn_pos := hn_pos)
      (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar) (τslice := τslice) (h_low_influence := h_low_influence)
  dsimp at hsetup ⊢
  rcases hsetup with ⟨hψμ_lip, hVar0, h_low_influence0, _hr_pos, _hr_lt_n⟩
  refine ⟨hψμ_lip, hVar0, h_low_influence0, ?_⟩
  exact degreeProj_vanish_of_centered_probRatio
    (f := f) (d := d) (hdeg := hdeg) (p := p)
    (hn_pos := hn_pos) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)

/-- Rewrites `EnBound_prod_triBump_chooseM` of `CenteredSlice.centered f` as that of
`fun S => f S - avg f`. -/
lemma centered_En_chooseM_rewrite
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ)
    (p : ℝ)
    (d : ℕ)
    (τslice σ C : ℝ)
    (hC_pos : 0 < C)
    (En : ℝ)
    (hEn :
      En =
        EnBound_prod_triBump_chooseM n r p (CenteredSlice.centered f) d τslice σ
          ⟨C, le_of_lt hC_pos⟩) :
    En = EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice σ
      ⟨C, le_of_lt hC_pos⟩ := by
  simpa [CenteredSlice.centered_def] using hEn

/-- Rewrites `EnBound_prod_triBump_chooseM_cutoffPow4` of `CenteredSlice.centered f` as that of
`fun S => f S - avg f`. -/
lemma centered_En_chooseM_rewrite_cutoffPow4
    {n r : ℕ}
    [Nonempty (Slice n r)]
    (f : Slice n r → ℝ)
    (p : ℝ)
    (d : ℕ)
    (τslice σ C : ℝ)
    (hC_pos : 0 < C)
    (En : ℝ)
    (hEn :
      En =
        EnBound_prod_triBump_chooseM_cutoffPow4 n r p (CenteredSlice.centered f) d τslice σ
          ⟨C, le_of_lt hC_pos⟩) :
    En = EnBound_prod_triBump_chooseM_cutoffPow4 n r p (fun S => f S - avg f) d τslice σ
      ⟨C, le_of_lt hC_pos⟩ := by
  simpa [CenteredSlice.centered_def] using hEn

end

end

end

end Invariance.FKMW
