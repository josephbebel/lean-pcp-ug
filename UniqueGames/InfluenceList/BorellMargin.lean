import UniqueGames.InfluenceList.Parameters
import Gaussian.Borell.J.BaselineBound

/-!
# Borell margin for influence-list soundness

This file connects the Gaussian Borell bound to the parameter arithmetic of
`UniqueGames.InfluenceList.Parameters`.  It isolates the strict inequality
`q * Γ_ρ(1/q) < 1` (for `2 ≤ q`, `0 < ρ < 1`) and records the resulting positive margin after a
small local error is added.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/-- The remaining gap below one after the q-ary Borell benchmark and local error. -/
def longCodeBorellPartitionMargin
    (q : ℕ) [NeZero q] (ρ ε : ℝ) : ℝ :=
  1 - longCodeBorellPartitionBenchmark q ρ ε

/-- The benchmark is exactly `1 - margin`. -/
theorem longCodeBorellPartitionBenchmark_eq_one_sub_margin
    (q : ℕ) [NeZero q] (ρ ε : ℝ) :
    longCodeBorellPartitionBenchmark q ρ ε =
      1 - longCodeBorellPartitionMargin q ρ ε := by
  unfold longCodeBorellPartitionMargin
  ring

/--
For `2 ≤ q` and `0 < rho < 1`, the q-ary Borell benchmark is strictly below
one whenever the local error is smaller than the baseline gap.
-/
theorem longCodeBorellPartitionBenchmark_lt_one_of_error_lt_base_gap
    (q : ℕ) [NeZero q] {ρ ε : ℝ}
    (hq : 2 ≤ q) (hρ : 0 < ρ ∧ ρ < 1)
    (hε : ε < 1 - (q : ℝ) * borelGamma ρ (1 / q)) :
    longCodeBorellPartitionBenchmark q ρ ε < 1 := by
  have hbase := Gaussian.q_mul_borelGamma_one_div_q_lt_one q hq hρ
  unfold longCodeBorellPartitionBenchmark
  linarith

/-- Positivity of the named Borell margin. -/
theorem longCodeBorellPartitionMargin_pos_of_error_lt_base_gap
    (q : ℕ) [NeZero q] {ρ ε : ℝ}
    (hq : 2 ≤ q) (hρ : 0 < ρ ∧ ρ < 1)
    (hε : ε < 1 - (q : ℝ) * borelGamma ρ (1 / q)) :
    0 < longCodeBorellPartitionMargin q ρ ε := by
  unfold longCodeBorellPartitionMargin
  exact sub_pos.mpr
    (longCodeBorellPartitionBenchmark_lt_one_of_error_lt_base_gap
      q hq hρ hε)

/-- Nonnegativity of the partition Borell benchmark `q * Γ_ρ(1/q) + ε` for nonnegative local
error. -/
theorem longCodeBorellPartitionBenchmark_nonneg
    (q : ℕ) [NeZero q] {ρ ε : ℝ}
    (hq : 1 ≤ q) (hρ : 0 < ρ ∧ ρ < 1) (hε : 0 ≤ ε) :
    0 ≤ longCodeBorellPartitionBenchmark q ρ ε := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_nonneg : (0 : ℝ) ≤ q := le_of_lt hq_pos
  have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
  have hinv_le_one : (1 : ℝ) / q ≤ 1 := by
    have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq
    field_simp [ne_of_gt hq_pos]
    exact hq_real
  have hgamma_nonneg : 0 ≤ borelGamma ρ (1 / q) := by
    have hJ :=
      borellJ_range (1 / q) (1 / q) ρ
        ⟨hinv_nonneg, hinv_le_one⟩
        ⟨hinv_nonneg, hinv_le_one⟩ hρ
    simpa [borelGamma] using hJ.1
  unfold longCodeBorellPartitionBenchmark
  exact add_nonneg (mul_nonneg hq_nonneg hgamma_nonneg) hε

/-- `rho = 1 - alpha` is strictly between zero and one for `0 < alpha < 1`. -/
theorem longCodeRhoOfAlpha_pos_lt_one {α : ℝ}
    (hα : 0 < α ∧ α < 1) :
    0 < longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α < 1 := by
  unfold longCodeRhoOfAlpha
  constructor <;> linarith

/-- Positive Borell margin in the `rho = 1 - alpha` parametrization. -/
theorem longCodeBorellPartitionMargin_rhoOfAlpha_pos
    (q : ℕ) [NeZero q] {α ε : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1)
    (hε :
      ε < 1 - (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q)) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) ε := by
  exact longCodeBorellPartitionMargin_pos_of_error_lt_base_gap
    q hq (longCodeRhoOfAlpha_pos_lt_one hα) hε

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
YES/NO gap theorem with `gamma` chosen to be the Borell partition margin
`m = 1 - (q * Γ_ρ(1/q) + epsLocal)` at `ρ = 1 - α`: the margin is positive, some folded proof
family has inner value at least `1 - epsFinal`, and every folded proof family has inner value at
most `1 - m / 2`, provided `ν ≤ m / 2`.
-/
theorem gapBounds_of_twoFunction_borellBenchmark_actualMargin
    {q : ℕ} [NeZero q]
    {α epsLocal θ ν epsOut epsFinal : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q (longCodeRhoOfAlpha α)
        (longCodeBorellFiberBenchmark q (longCodeRhoOfAlpha α) epsLocal) Ldeg θ)
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hepsLocal_nonneg : 0 ≤ epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      (∃ F : G.FoldedProofFamily q,
          1 - epsFinal ≤ G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
        (∀ F : G.FoldedProofFamily q,
          G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
            ≤
          1 - longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 2) := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionBenchmark_nonneg q
      (le_trans (by norm_num : 1 ≤ 2) hq)
      (longCodeRhoOfAlpha_pos_lt_one hα)
      hepsLocal_nonneg
  exact ⟨hmargin_pos,
    G.gapBounds_of_twoFunction_borellBenchmark_margin
      (q := q) (α := α) (epsLocal := epsLocal) (θ := θ)
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (γ := longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal)
      (Ldeg := Ldeg) (N := N)
      hanalytic hα_unit hListSound hOuterComplete hepsOut hCompleteBudget
      hθ hN hBenchNonneg
      (by
        rw [longCodeBorellPartitionBenchmark_eq_one_sub_margin])
      hν_nonneg hν⟩

end PermutationOuter

end

end
end UniqueGames
