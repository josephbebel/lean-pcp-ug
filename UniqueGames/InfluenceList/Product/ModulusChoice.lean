import UniqueGames.InfluenceList.Product.ModulusMargin

/-!
# Threshold choice for a product-overlap error modulus

The local theorem may have an arbitrary error modulus `Phi(t)` with `Phi(t) → 0` as the
compatible product score `t` tends to zero.  This file proves the finite threshold-choice
arithmetic needed to use such a modulus with the influence-score budget.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Smallness of an error modulus at zero from the right: for every `ε > 0` there is `δ > 0` with
`Phi t ≤ ε` for all `0 ≤ t ≤ δ`. -/
def InfluenceScoreErrorModulusSmallAtZero (Phi : ℝ → ℝ) : Prop :=
  ∀ {eps : ℝ}, 0 < eps →
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ δ → Phi t ≤ eps

/-- Nonnegativity condition for an error modulus on the nonnegative range. -/
def InfluenceScoreErrorModulusNonnegative (Phi : ℝ → ℝ) : Prop :=
  ∀ {t : ℝ}, 0 ≤ t → 0 ≤ Phi t

/-- Nonnegative linear maps are nonnegative on the nonnegative range. -/
theorem influenceScoreErrorModulusNonnegative_linear
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    InfluenceScoreErrorModulusNonnegative (fun t : ℝ => Λ * t) := by
  intro t ht
  exact mul_nonneg hΛ ht

/-- Nonnegative linear maps are small at zero. -/
theorem influenceScoreErrorModulusSmallAtZero_linear
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    InfluenceScoreErrorModulusSmallAtZero (fun t : ℝ => Λ * t) := by
  intro eps heps
  refine ⟨eps / (Λ + 1), ?_, ?_⟩
  · positivity
  · intro t ht ht_le
    have hden_pos : 0 < Λ + 1 := by linarith
    have hmul : Λ * t ≤ Λ * (eps / (Λ + 1)) :=
      mul_le_mul_of_nonneg_left ht_le hΛ
    have hfrac_le : Λ * (eps / (Λ + 1)) ≤ eps := by
      field_simp [ne_of_gt hden_pos]
      nlinarith
    exact le_trans hmul hfrac_le

/-- The balanced q-ary influence-score budget is nonnegative. -/
theorem longCodeInfluenceScoreBudget_nonneg
    (q : ℕ) [NeZero q] (L : ℕ) :
    0 ≤ longCodeInfluenceScoreBudget q L := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ge_one : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_neZero q))
  have hinv_le_one : (1 : ℝ) / q ≤ 1 := by
    field_simp [ne_of_gt hq_pos]
    exact hq_ge_one
  unfold longCodeInfluenceScoreBudget
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hinv_le_one)

/--
For every nonnegative budget and positive tolerance, some positive threshold
makes `θ * B + θ * B` at most that tolerance.
-/
theorem exists_pos_threshold_two_mul_budget_le
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ * B + θ * B ≤ δ := by
  let θ : ℝ := δ / (4 * (B + 1))
  have hden_pos : 0 < 4 * (B + 1) := by nlinarith
  refine ⟨θ, ?_, ?_⟩
  · positivity
  · have hden_ne : 4 * (B + 1) ≠ 0 := ne_of_gt hden_pos
    have hrewrite :
        θ * B + θ * B
          =
        δ * B / (2 * (B + 1)) := by
      unfold θ
      field_simp [hden_ne]
      ring
    rw [hrewrite]
    have hden2_pos : 0 < 2 * (B + 1) := by nlinarith
    rw [div_le_iff₀ hden2_pos]
    nlinarith

/--
If the product-modulus error is small at zero and the base benchmark has margin
`gamma`, then a positive score threshold makes the thresholded benchmark fit
inside half that margin.
-/
theorem exists_threshold_productModulusBenchmark_le_half_margin
    (q : ℕ) [NeZero q] (L : ℕ) {σ γ : ℝ} {Phi : ℝ → ℝ}
    (hPhi_small : InfluenceScoreErrorModulusSmallAtZero Phi)
    (hσ_gap : σ ≤ 1 - γ)
    (hγ : 0 < γ) :
    ∃ θ : ℝ,
      0 < θ ∧
        longCodeProductModulusThresholdBenchmark q L σ Phi θ
          ≤ 1 - γ / 2 := by
  rcases hPhi_small (show 0 < γ / 2 by linarith) with ⟨δ, hδ_pos, hPhiδ⟩
  rcases exists_pos_threshold_two_mul_budget_le
      (B := longCodeInfluenceScoreBudget q L) (δ := δ)
      (longCodeInfluenceScoreBudget_nonneg q L) hδ_pos with
    ⟨θ, hθ_pos, hθδ⟩
  refine ⟨θ, hθ_pos, ?_⟩
  have harg_nonneg :
      0 ≤ θ * longCodeInfluenceScoreBudget q L +
        θ * longCodeInfluenceScoreBudget q L := by
    have hθ_nonneg : 0 ≤ θ := le_of_lt hθ_pos
    have hB_nonneg := longCodeInfluenceScoreBudget_nonneg q L
    nlinarith [mul_nonneg hθ_nonneg hB_nonneg]
  have hPhi :
      Phi (θ * longCodeInfluenceScoreBudget q L +
        θ * longCodeInfluenceScoreBudget q L) ≤ γ / 2 :=
    hPhiδ harg_nonneg hθδ
  unfold longCodeProductModulusThresholdBenchmark
  linarith

end

end
end UniqueGames
