import UniqueGames.InfluenceList.Product.Basic

/-!
# Parameter arithmetic for influence-list soundness

This file does not prove the near-one asymptotics of the Borell function.  It collects the
surrounding finite arithmetic: the parametrization `ρ = 1 - α`, the dictator completeness loss,
and the conversion of a Borell benchmark margin plus a small outer list value into a
`1 - γ/2` NO bound.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The noise parameter `ρ = 1 - α`, close to one for small `α`. -/
def longCodeRhoOfAlpha (α : ℝ) : ℝ :=
  1 - α

/-- `rho = 1 - alpha` lies in `[0,1]` for `alpha ∈ [0,1]`. -/
theorem longCodeRhoOfAlpha_unitInterval {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) :
    0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 := by
  unfold longCodeRhoOfAlpha
  constructor <;> linarith

/-- Dictator completeness at `rho = 1 - alpha`. -/
theorem longCodeDictatorCompleteness_rhoOfAlpha_eq
    (q : ℕ) [NeZero q] (α : ℝ) :
    longCodeDictatorCompleteness q (longCodeRhoOfAlpha α)
      =
    1 - α * (1 - 1 / q) := by
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  unfold longCodeDictatorCompleteness longCodeRhoOfAlpha
  field_simp [hq]
  ring

/-- Dictator completeness loss at `rho = 1 - alpha`. -/
theorem longCodeDictatorCompletenessLoss_rhoOfAlpha_eq
    (q : ℕ) [NeZero q] (α : ℝ) :
    longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α)
      =
    α * (1 - 1 / q) := by
  unfold longCodeDictatorCompletenessLoss longCodeRhoOfAlpha
  ring

/--
If the Borell benchmark is at most `1 - gamma` and the outer list value is at
most `gamma / 2`, then the composed NO bound is at most `1 - gamma / 2`.
-/
theorem borellBenchmark_listSound_margin
    {B ν γ : ℝ}
    (hB_nonneg : 0 ≤ B)
    (hB_gap : B ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    B + (1 - B) * ν ≤ 1 - γ / 2 := by
  have hγ_nonneg : 0 ≤ γ := by nlinarith
  have hB_le_one : B ≤ 1 := by nlinarith
  have hone_sub_B_nonneg : 0 ≤ 1 - B := sub_nonneg.mpr hB_le_one
  have hone_sub_B_le_one : 1 - B ≤ 1 := by linarith
  have hmul_le : (1 - B) * ν ≤ ν := by
    exact mul_le_of_le_one_left hν_nonneg hone_sub_B_le_one
  nlinarith

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Explicit-margin YES/NO theorem with the Borell benchmark at `ρ = 1 - α`.

The analytic input is the hypothesis `hBenchGap`: for the chosen `α`, the q-ary Borell benchmark
plus local error is at most `1 - γ`.
-/
theorem gapBounds_of_twoFunction_borellBenchmark_margin
    {q : ℕ} [NeZero q]
    {α epsLocal θ ν epsOut epsFinal γ : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q (longCodeRhoOfAlpha α)
        (longCodeBorellFiberBenchmark q (longCodeRhoOfAlpha α) epsLocal) Ldeg θ)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal)
    (hBenchGap :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    (∃ F : G.FoldedProofFamily q,
        1 - epsFinal ≤ G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
      (∀ F : G.FoldedProofFamily q,
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F ≤ 1 - γ / 2) := by
  have hρ := longCodeRhoOfAlpha_unitInterval hα
  have hBench_le_one :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal ≤ 1 := by
    have hγ_nonneg : 0 ≤ γ := by
      nlinarith [hBenchNonneg, hBenchGap]
    nlinarith
  rcases G.gapBounds_of_twoFunction_borellBenchmark_listSound
      (q := q) (ρ := longCodeRhoOfAlpha α) (epsLocal := epsLocal)
      (θ := θ) (ν := ν) (epsOut := epsOut) (Ldeg := Ldeg) (N := N)
      hanalytic hρ hListSound hOuterComplete hepsOut hθ hN hBench_le_one with
    ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨F, ?_⟩
    have hloss :
        longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α)
          =
        α * (1 - 1 / q) :=
      longCodeDictatorCompletenessLoss_rhoOfAlpha_eq q α
    rw [hloss] at hF
    have htarget : 1 - epsFinal ≤ 1 - epsOut - α * (1 - 1 / q) := by
      linarith
    exact le_trans htarget hF
  · intro F
    have hF := hno F
    have hmargin :
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal +
            (1 - longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal) * ν
          ≤
        1 - γ / 2 :=
      borellBenchmark_listSound_margin hBenchNonneg hBenchGap hν_nonneg hν
    exact le_trans hF hmargin

/--
Product-overlap analogue of the explicit margin theorem.

Here `hProductGap` is the local product theorem's benchmark margin.
-/
theorem gapBounds_of_productInfluence_margin
    {q : ℕ} [NeZero q]
    {α σ Λ θ τ ν epsOut epsFinal γ : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q (longCodeRhoOfAlpha α) σ Λ Ldeg)
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ :
      longCodeProductThresholdBenchmark q Ldeg σ Λ θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_nonneg : 0 ≤ τ)
    (hProductGap : τ ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    (∃ F : G.FoldedProofFamily q,
        1 - epsFinal ≤ G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
      (∀ F : G.FoldedProofFamily q,
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F ≤ 1 - γ / 2) := by
  have hρ := longCodeRhoOfAlpha_unitInterval hα
  have hτ_le_one : τ ≤ 1 := by
    have hγ_nonneg : 0 ≤ γ := by nlinarith [hτ_nonneg, hProductGap]
    nlinarith
  constructor
  · rcases hOuterComplete with ⟨lab, houter⟩
    refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    have hdict :=
      G.dictator_foldedInnerValue_ge_one_sub_losses
        (q := q) hρ hepsOut lab houter
    have hloss :
        longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α)
          =
        α * (1 - 1 / q) :=
      longCodeDictatorCompletenessLoss_rhoOfAlpha_eq q α
    rw [hloss] at hdict
    have htarget : 1 - epsFinal ≤ 1 - epsOut - α * (1 - 1 / q) := by
      linarith
    exact le_trans htarget hdict
  · intro F
    have hF :
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F ≤ τ + (1 - τ) * ν :=
      G.foldedInnerValue_le_of_productInfluence_listSound
        (q := q) (ρ := longCodeRhoOfAlpha α) (σ := σ) (Λ := Λ)
        (θ := θ) (τ := τ) (ν := ν) (Ldeg := Ldeg) (N := N)
        hprod hρ hθ hΛ_nonneg hτ hListSound F hN hτ_le_one
    have hmargin : τ + (1 - τ) * ν ≤ 1 - γ / 2 :=
      borellBenchmark_listSound_margin hτ_nonneg hProductGap hν_nonneg hν
    exact le_trans hF hmargin

end PermutationOuter

end

end
end UniqueGames
