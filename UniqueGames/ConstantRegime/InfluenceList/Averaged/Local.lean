import UniqueGames.ConstantRegime.InfluenceList.Averaged.Overlap

/-!
# Averaged product-overlap from a fixed local theorem

This file isolates the parameter absorption step in the averaged
product-overlap route.

Given a fixed local theorem with a linear compatible product-overlap penalty,
it chooses a decoded-list threshold and an admissible outer list-value budget
so that the averaged verifier value is at most the local benchmark plus the
requested error.
-/

namespace Invariance
section

open UniqueGames

noncomputable section

section
open UniqueGames.ConstantRegime.PermutationOuter

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/--
A fixed linear product-overlap local theorem yields averaged folded soundness.

This is the core averaging step: the threshold term and the averaged outer
list value are both made small by choosing `θ` and `ν0`, while the
deterministic product-overlap/list bound supplies the only outer-instance
input.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_finalError_of_productInfluenceLocalBound
    {q : ℕ} [NeZero q] {ρ σ η Λ : ℝ} {Ldeg : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (hΛ : 0 ≤ Λ)
    (hη : 0 < η) :
    ∃ θ : ℝ, ∃ ν0 : ℝ,
      0 < θ ∧
        0 < ν0 ∧
          ∀ {ν : ℝ} {N : ℕ},
            0 ≤ ν →
            ν ≤ ν0 →
            G.ListSound N ν →
            (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
            ∀ F : G.FoldedProofFamily q,
              G.foldedInnerValue (q := q) ρ F ≤ σ + η := by
  let B : ℝ := longCodeInfluenceScoreBudget q Ldeg
  have hB : 0 ≤ B := by
    exact longCodeInfluenceScoreBudget_nonneg q Ldeg
  have hΛ_one_pos : 0 < Λ + 1 := by
    linarith
  have htarget_pos : 0 < (η / 2) / (Λ + 1) := by
    positivity
  rcases exists_pos_threshold_two_mul_budget_le hB htarget_pos with
    ⟨θ, hθ, hθ_budget⟩
  let ν0 : ℝ := (η / 2) / ((Λ + 1) * (B ^ (2 : ℕ) + 1))
  have hBsq_nonneg : 0 ≤ B ^ (2 : ℕ) := sq_nonneg B
  have hBsq_one_pos : 0 < B ^ (2 : ℕ) + 1 := by
    nlinarith
  have hν0_den_pos : 0 < (Λ + 1) * (B ^ (2 : ℕ) + 1) :=
    mul_pos hΛ_one_pos hBsq_one_pos
  have hν0_pos : 0 < ν0 := by
    unfold ν0
    positivity
  refine ⟨θ, ν0, hθ, hν0_pos, ?_⟩
  intro ν N hν_nonneg hν_le hListSound hN F
  have hbase :=
    foldedInnerValue_le_of_productInfluence_averageListSound (G := G)
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (ν := ν) (Ldeg := Ldeg) (N := N)
      hprod hΛ hListSound F hθ hN
  have hsmallThreshold :
      Λ * ((1 + 1) * B * θ) ≤ η / 2 := by
    have hrewrite : (1 + 1) * B * θ = θ * B + θ * B := by
      ring
    have hsum_nonneg : 0 ≤ θ * B + θ * B :=
      add_nonneg
        (mul_nonneg (le_of_lt hθ) hB)
        (mul_nonneg (le_of_lt hθ) hB)
    have hmul :
        Λ * (θ * B + θ * B) ≤ (Λ + 1) * ((η / 2) / (Λ + 1)) := by
      have hleft :
          Λ * (θ * B + θ * B)
            ≤ (Λ + 1) * (θ * B + θ * B) :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
      have hright :
          (Λ + 1) * (θ * B + θ * B)
            ≤ (Λ + 1) * ((η / 2) / (Λ + 1)) :=
        mul_le_mul_of_nonneg_left hθ_budget (le_of_lt hΛ_one_pos)
      exact hleft.trans hright
    have hcancel :
        (Λ + 1) * ((η / 2) / (Λ + 1)) = η / 2 := by
      field_simp [ne_of_gt hΛ_one_pos]
    rw [hrewrite]
    simpa [hcancel] using hmul
  have hsmallList :
      Λ * (B ^ (2 : ℕ) * ν) ≤ η / 2 := by
    have hν0_cancel :
        ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν0 = η / 2 := by
      unfold ν0
      field_simp [ne_of_gt hν0_den_pos]
    have hν_scaled :
        ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν ≤ η / 2 := by
      have hmul :=
        mul_le_mul_of_nonneg_left hν_le (le_of_lt hν0_den_pos)
      rw [hν0_cancel] at hmul
      exact hmul
    have hleft_le :
        Λ * (B ^ (2 : ℕ) * ν)
          ≤ ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν := by
      nlinarith [hΛ, hν_nonneg, hBsq_nonneg]
    exact hleft_le.trans hν_scaled
  calc
    G.foldedInnerValue (q := q) ρ F
        ≤ σ +
            Λ *
              ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
                (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := hbase
    _ =
        σ + (Λ * ((1 + 1) * B * θ) + Λ * (B ^ (2 : ℕ) * ν)) := by
          simp [B]
          ring
    _ ≤ σ + η := by
        linarith

end

end

end
end Invariance
