import Codes.ListDecoding.EventList

/-!
# Plotkin-style event-list bounds

This module proves a Plotkin/Johnson-style counting lemma for finite event lists:
if every listed event is heavy and pairwise intersections are small enough, then the
list is short. The Hadamard and Reed–Muller files specialize it to their candidate families.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {Ω ι : Type*}

/--
Plotkin-style heavy-list bound.  If `τ > 0`, each listed event has probability at least
`τ`, and every pair of distinct listed events intersects with probability at
most `μ ≤ τ²/4`, then the list has size at most `2/τ`.
-/
theorem heavy_event_list_card_le_two_div_tau_of_pairwise
    [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) {τ μ : ℝ}
    (hτ_pos : 0 < τ)
    (hμ_tau : μ ≤ τ ^ (2 : ℕ) / 4)
    (hheavy : ∀ i : ι, i ∈ s → τ ≤ eventProb (P i))
    (hpair : ∀ i j : ι, i ∈ s → j ∈ s → i ≠ j →
      eventProb (fun ω : Ω => P i ω ∧ P j ω) ≤ μ) :
    (s.card : ℝ) ≤ 2 / τ := by
  classical
  by_contra hnot
  have hcard_gt : 2 / τ < (s.card : ℝ) := not_le.mp hnot
  let M : ℝ := s.card
  let S : ℝ := ∑ i ∈ s, eventProb (P i)
  let Pair : ℝ :=
    ∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)
  have hτ_nonneg : 0 ≤ τ := le_of_lt hτ_pos
  have hτsq_pos : 0 < τ ^ (2 : ℕ) := sq_pos_of_pos hτ_pos
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact_mod_cast Nat.zero_le s.card
  have hMτ_gt_two : 2 < M * τ := by
    dsimp [M] at hcard_gt ⊢
    rw [div_lt_iff₀ hτ_pos] at hcard_gt
    simpa [mul_comm] using hcard_gt
  have hM_pos : 0 < M := by nlinarith [hτ_pos]
  have hmass_lower : M * τ ≤ S := by
    dsimp [M, S]
    calc
      (s.card : ℝ) * τ = ∑ _i ∈ s, τ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, eventProb (P i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hheavy i hi
  have hS_gt_two : 2 < S := by nlinarith
  have hS_nonneg : 0 ≤ S := le_trans (by nlinarith [hMτ_gt_two]) hmass_lower
  have hpair_lower_from_second :
      S ^ (2 : ℕ) - S ≤ Pair := by
    have hsecond :=
      sum_eventProb_sq_le_single_add_pair_sum (s := s) (P := P)
    dsimp [S, Pair]
    nlinarith
  have hpair_lower : (M * τ) ^ (2 : ℕ) / 2 ≤ Pair := by
    have hSsq_lower : (M * τ) ^ (2 : ℕ) ≤ S ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ (mul_nonneg hM_nonneg hτ_nonneg) hmass_lower 2
    have hSsq_half : S ^ (2 : ℕ) / 2 ≤ S ^ (2 : ℕ) - S := by
      nlinarith [hS_gt_two, hS_nonneg]
    nlinarith
  have hpair_sum :
      Pair ≤ (s.offDiag.card : ℝ) * μ := by
    dsimp [Pair]
    calc
      (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω))
          ≤ ∑ _p ∈ s.offDiag, μ := by
            apply Finset.sum_le_sum
            intro p hp
            have hp' := Finset.mem_offDiag.1 hp
            exact hpair p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
      _ = (s.offDiag.card : ℝ) * μ := by simp [nsmul_eq_mul]
  have hoff :
      (s.offDiag.card : ℝ) = M * (M - 1) := by
    dsimp [M]
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · rw [Nat.cast_mul]
      ring
    · exact Nat.le_mul_self s.card
  have hpair_upper : Pair ≤ M * (M - 1) * (τ ^ (2 : ℕ) / 4) := by
    have hoff_nonneg : 0 ≤ (s.offDiag.card : ℝ) := by positivity
    have hmul :
        (s.offDiag.card : ℝ) * μ ≤
          (s.offDiag.card : ℝ) * (τ ^ (2 : ℕ) / 4) :=
      mul_le_mul_of_nonneg_left hμ_tau hoff_nonneg
    calc
      Pair ≤ (s.offDiag.card : ℝ) * μ := hpair_sum
      _ ≤ (s.offDiag.card : ℝ) * (τ ^ (2 : ℕ) / 4) := hmul
      _ = M * (M - 1) * (τ ^ (2 : ℕ) / 4) := by rw [hoff]
  have hcontra :
      M ^ (2 : ℕ) * τ ^ (2 : ℕ) / 2 ≤
        M * (M - 1) * (τ ^ (2 : ℕ) / 4) := by
    have hrewrite : (M * τ) ^ (2 : ℕ) / 2 =
        M ^ (2 : ℕ) * τ ^ (2 : ℕ) / 2 := by ring
    rw [hrewrite] at hpair_lower
    exact hpair_lower.trans hpair_upper
  nlinarith [hM_pos, hτsq_pos]

end HadLintest

end

end Codes
