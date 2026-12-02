import Invariance.FKMW.SmoothError.Main.Split
import Invariance.FKMW.Sigma.Expressions
import Mathlib.Tactic
open Finset

/-!
# The unfolded `EnSmooth` main term

Relates the unfolded `main` term `enSmoothCutoffPow4MainBound` of the cutoffPow4 `EnSmooth` bound
to the named definition `enSmoothMainTerm`, so that `Real.sqrt main / σ` can be rewritten into
`Real.sqrt (enSmoothMainTerm ...) / σ` and bounded by `sqrt_enSmoothMainTerm_over_sigma_le_sum`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian LipschitzSmoothApprox1D

/-- The main term `enSmoothCutoffPow4MainBound` of the cutoffPow4 `EnSmooth` bound, in unfolded
form. -/
noncomputable def enSmoothMainUnfoldedTerm (n : ℕ) (p τ σ : ℝ) (d : ℕ) : ℝ :=
  enSmoothCutoffPow4MainBound n p τ σ d

lemma unfoldedMain_eq_enSmoothMainTerm (n : ℕ) (p τ σ : ℝ) (d : ℕ) :
    enSmoothMainUnfoldedTerm n p τ σ d = enSmoothMainTerm n p τ σ d := by
  dsimp [enSmoothMainUnfoldedTerm, enSmoothCutoffPow4MainBound, enSmoothMainTerm,
    enSmoothMainPref, enSmoothMainT1, enSmoothMainT2, enSmoothMainT3, enSmoothMainT4,
    pLikeKernelConst]
  ac_rfl

lemma sqrt_unfoldedMain_over_sigma_le_sum
    {n : ℕ} {p τ σ : ℝ} {d : ℕ}
    (hσ_pos : 0 < σ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    Real.sqrt (enSmoothMainUnfoldedTerm n p τ σ d) / σ
      ≤
    Real.sqrt (enSmoothMainPref p) *
      (Real.sqrt (enSmoothMainT1 p τ σ d) / σ +
        Real.sqrt (enSmoothMainT2 n p σ d) / σ +
        Real.sqrt (enSmoothMainT3 n p σ d) / σ +
        Real.sqrt (enSmoothMainT4 n σ) / σ) := by
  have h :=
    sqrt_enSmoothMainTerm_over_sigma_le_sum (n := n) (p := p) (τ := τ) (σ := σ) (d := d)
      hσ_pos hp_pos hp_lt_one
  have hEq := unfoldedMain_eq_enSmoothMainTerm (n := n) (p := p) (τ := τ) (σ := σ) (d := d)
  rw [hEq.symm] at h
  exact h

end

end

end

end Invariance.FKMW
