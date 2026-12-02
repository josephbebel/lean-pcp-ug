import Probability.Events.Basic

/-!
# Truncated Bonferroni bound for finite uniform probability

The second-order inclusion–exclusion lower bound
`Pr[⋃_c A c] ≥ Σ_c Pr[A c] − ½ Σ_{c ≠ c'} Pr[A c ∧ A c']` for events under the uniform
distribution on a finite type (`eventProb_exists_ge_sum_sub_offDiag`). It is proved pointwise
(`pointwise_bonferroni`) and then averaged.
-/

namespace Probability

open scoped BigOperators

noncomputable section

/-! ## A truncated Bonferroni lower bound -/

/--
Auxiliary nonnegativity: `(n - 1)(n - 2) ≥ 0` for every natural number.
-/
lemma nat_quadratic_nonneg (n : ℕ) :
    0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rcases n with _ | _ | m
  · norm_num
  · norm_num
  · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith

/--
Pointwise truncated Bonferroni for a natural number `n`:
`n − n(n−1)/2 ≤ [n ≥ 1]`.

Algebraically `n − n(n−1)/2 = n(3 − n)/2`, and `n(3 − n) ≤ 2` is
equivalent to `(n − 1)(n − 2) ≥ 0`, which holds for every natural.
-/
lemma pos_indicator_ge_card_sub_pair (n : ℕ) :
    (n : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 2
      ≤ (if 0 < n then (1 : ℝ) else 0) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [ite_eq_left hpos]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
    have h2 := nat_quadratic_nonneg n
    nlinarith [h1n, h2]

/--
`offDiag` cardinality in `ℝ`: `|S.offDiag| = |S| · (|S| − 1)`.
-/
lemma offDiag_card_real {β : Type*} (S : Finset β) :
    (S.offDiag.card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  have hle : S.card ≤ S.card * S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_left _ h
  rw [Finset.offDiag_card]
  push_cast [Nat.cast_sub hle]
  ring

/--
Filtering `S.offDiag` by `P ∘ fst ∧ P ∘ snd` is the same as taking
`(S.filter P).offDiag`.
-/
lemma offDiag_filter_eq {β : Type*} [DecidableEq β]
    (S : Finset β) (P : β → Prop) [DecidablePred P] :
    S.offDiag.filter (fun p => P p.1 ∧ P p.2) = (S.filter P).offDiag := by
  ext ⟨a, b⟩
  simp [Finset.mem_offDiag, Finset.mem_filter]
  tauto

/--
`E f − E g / 2 = E[f − g/2]`, used to lift the pointwise Bonferroni inequality to averages.
-/
lemma avg_sub_div2_eq {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    Probability.avg f - Probability.avg g / 2 = Probability.avg (fun ω => f ω - g ω / 2) := by
  rw [Probability.avg_sub]
  have hscale : Probability.avg (fun ω => g ω / 2) = Probability.avg g / 2 := by
    simpa only [div_eq_mul_inv, mul_comm] using Probability.avg_mul_left (2 : ℝ)⁻¹ g
  rw [hscale]

variable {Ω β : Type*}

/--
Pointwise truncated Bonferroni:
`Σ_{c ∈ S} [P c] − ½ Σ_{(a,b) ∈ S.offDiag} [P a ∧ P b] ≤ [∃ c ∈ S, P c]`.
-/
lemma pointwise_bonferroni {β : Type*} [DecidableEq β]
    (S : Finset β) (P : β → Prop) [DecidablePred P] :
    (∑ c ∈ S, (if P c then (1 : ℝ) else 0)) -
        (∑ p ∈ S.offDiag, (if P p.1 ∧ P p.2 then (1 : ℝ) else 0)) / 2
      ≤ (if ∃ c ∈ S, P c then (1 : ℝ) else 0) := by
  classical
  set N := S.filter P with hN
  have h_first :
      (∑ c ∈ S, (if P c then (1 : ℝ) else 0)) = (N.card : ℝ) := by
    rw [hN]
    have h := Finset.card_filter P S
    exact_mod_cast h.symm
  have h_offDiag_card_eq :
      (∑ p ∈ S.offDiag, (if P p.1 ∧ P p.2 then (1 : ℝ) else 0)) =
        (N.offDiag.card : ℝ) := by
    rw [hN]
    rw [← Finset.sum_filter, offDiag_filter_eq, Finset.sum_const,
        Nat.smul_one_eq_cast]
  have h_offDiag_real :
      (N.offDiag.card : ℝ) = (N.card : ℝ) * ((N.card : ℝ) - 1) :=
    offDiag_card_real N
  have h_exist_iff_nonempty : (∃ c ∈ S, P c) ↔ N.Nonempty := by
    rw [hN]
    refine ⟨fun ⟨c, hcS, hcP⟩ => ⟨c, Finset.mem_filter.mpr ⟨hcS, hcP⟩⟩, ?_⟩
    rintro ⟨c, hcN⟩
    rcases Finset.mem_filter.mp hcN with ⟨hcS, hcP⟩
    exact ⟨c, hcS, hcP⟩
  have h_indicator_eq :
      (if ∃ c ∈ S, P c then (1 : ℝ) else 0) =
        (if 0 < N.card then (1 : ℝ) else 0) := by
    simp only [h_exist_iff_nonempty, Finset.card_pos]
  rw [h_first, h_offDiag_card_eq, h_offDiag_real, h_indicator_eq]
  exact pos_indicator_ge_card_sub_pair N.card

/--
Truncated Bonferroni / lower-bound inclusion–exclusion. For any finite
collection of events `A c` (`c ∈ S`),
`Pr[⋃_c A c] ≥ Σ_c Pr[A c] − ½ Σ_{(c,c') ∈ S.offDiag} Pr[A c ∧ A c']`.
-/
theorem eventProb_exists_ge_sum_sub_offDiag [Fintype Ω] [DecidableEq β]
    (S : Finset β) (A : β → Ω → Prop) :
    (∑ c ∈ S, Probability.eventProb (A c)) -
        (∑ p ∈ S.offDiag, Probability.eventProb (fun ω => A p.1 ω ∧ A p.2 ω)) / 2
      ≤ Probability.eventProb (fun ω : Ω => ∃ c ∈ S, A c ω) := by
  classical
  -- Express each per-term `eventProb` as a sum-of-indicators inside `Probability.avg`.
  have h_total :
      (∑ c ∈ S, Probability.eventProb (A c)) =
        Probability.avg (fun ω : Ω => ∑ c ∈ S, (if A c ω then (1 : ℝ) else 0)) := by
    simp only [Probability.eventProb, Probability.avg]
    rw [← Finset.sum_div, Finset.sum_comm]
  have h_pairs :
      (∑ p ∈ S.offDiag, Probability.eventProb (fun ω => A p.1 ω ∧ A p.2 ω)) =
        Probability.avg (fun ω : Ω =>
          ∑ p ∈ S.offDiag, (if A p.1 ω ∧ A p.2 ω then (1 : ℝ) else 0)) := by
    simp only [Probability.eventProb, Probability.avg]
    rw [← Finset.sum_div, Finset.sum_comm]
    -- Decidability for `A p.1 ω ∧ A p.2 ω` differs between the unfolded
    -- `eventProb` (which uses `Classical.propDecidable`) and the inferred
    -- `instDecidableAnd` on the right; case-split to align.
    refine congr_arg (· / _) ?_
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases h : A p.1 ω ∧ A p.2 ω
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [h_total, h_pairs, avg_sub_div2_eq]
  -- Average a pointwise Bonferroni inequality.
  unfold Probability.eventProb
  apply Probability.avg_le_avg
  intro ω
  have hb := pointwise_bonferroni S (fun c => A c ω)
  -- Reconcile any decidability mismatch on the `∃ c ∈ S, …` indicator.
  by_cases hex : ∃ c ∈ S, A c ω
  · rw [ite_eq_left hex]
    rw [ite_eq_left hex] at hb
    exact hb
  · rw [ite_eq_right hex]
    rw [ite_eq_right hex] at hb
    exact hb


end

end Probability
