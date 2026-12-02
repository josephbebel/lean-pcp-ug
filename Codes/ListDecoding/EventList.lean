import Mathlib.Algebra.Order.Chebyshev
import Codes.ListDecoding.LocalDecoding
import Probability.Events.FiniteField

/-!
# Second-moment bounds for finite event lists

This module proves finite second-moment estimates for a list of events in a uniform probability
space, used by heavy-list and list-decoding arguments. The main result,
`heavy_event_list_card_le_two_div_tau_sq_of_pairwise`, bounds the number of events of mass at
least `τ` with pairwise intersections at most `μ ≤ τ²/2` by `2/τ²`.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {Ω ι : Type*}

/-- Multiplicity of active events from a finite candidate set. -/
def eventMultiplicity [DecidableEq ι] (s : Finset ι) (P : ι → Ω → Prop) (ω : Ω) : ℝ :=
  ∑ i ∈ s, Agreement.propIndicator (P i ω)

/--
Pointwise identity for the square of the number of active candidates:
`N^2 = N +` the ordered off-diagonal collision count.
-/
theorem eventMultiplicity_sq_eq_single_add_offDiag [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) (ω : Ω) :
    eventMultiplicity s P ω ^ (2 : ℕ) =
      (∑ i ∈ s, Agreement.propIndicator (P i ω)) +
        (∑ p ∈ s.offDiag, Agreement.propIndicator (P p.1 ω ∧ P p.2 ω)) := by
  classical
  let A : Finset ι := s.filter fun i => P i ω
  have hsingle :
      (∑ i ∈ s, Agreement.propIndicator (P i ω)) = (A.card : ℝ) := by
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases h : P i ω <;> simp [Agreement.propIndicator, h]
  have hfilter :
      s.offDiag.filter (fun p : ι × ι => P p.1 ω ∧ P p.2 ω) = A.offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    simp [A]
    tauto
  have hpair :
      (∑ p ∈ s.offDiag, Agreement.propIndicator (P p.1 ω ∧ P p.2 ω)) =
        (A.offDiag.card : ℝ) := by
    rw [← hfilter]
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases h : P p.1 ω ∧ P p.2 ω <;> simp [Agreement.propIndicator, h]
  have hoff :
      (A.offDiag.card : ℝ) = (A.card : ℝ) ^ (2 : ℕ) - (A.card : ℝ) := by
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · rw [Nat.cast_mul]
      ring
    · exact Nat.le_mul_self A.card
  simp only [eventMultiplicity]
  rw [hsingle, hpair, hoff]
  ring

/-- Finite Cauchy–Schwarz (Jensen) for the uniform average: `(avg f)² ≤ avg (f²)`. -/
theorem avg_sq_le_avg_square [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    Probability.avg f ^ (2 : ℕ) ≤ Probability.avg (fun ω : Ω => f ω ^ (2 : ℕ)) := by
  classical
  unfold Probability.avg
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Ω)) (f := f)
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hcard_pos
  calc
    ((∑ x : Ω, f x) / (Fintype.card Ω : ℝ)) ^ (2 : ℕ)
        = (∑ x : Ω, f x) ^ (2 : ℕ) / (Fintype.card Ω : ℝ) ^ (2 : ℕ) := by
          ring
    _ ≤ ((Fintype.card Ω : ℝ) * ∑ x : Ω, f x ^ (2 : ℕ)) /
          (Fintype.card Ω : ℝ) ^ (2 : ℕ) := by
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = (∑ x : Ω, f x ^ (2 : ℕ)) / (Fintype.card Ω : ℝ) := by
          field_simp [hcard_ne]

/-- Pull a finite sum through the uniform average. -/
theorem sum_eventProb_eq_avg_sum [Fintype Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) :
    (∑ i ∈ s, eventProb (P i)) =
      Probability.avg (fun ω : Ω => ∑ i ∈ s, Agreement.propIndicator (P i ω)) := by
  classical
  change (∑ i ∈ s, Probability.avg (fun ω : Ω => Agreement.propIndicator (P i ω))) =
    Probability.avg (fun ω : Ω => ∑ i ∈ s, Agreement.propIndicator (P i ω))
  unfold Probability.avg
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]

/-- Pull an ordered off-diagonal finite sum through the uniform average. -/
theorem sum_offDiag_eventProb_eq_avg_sum [Fintype Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) :
    (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) =
      Probability.avg
        (fun ω : Ω =>
          ∑ p ∈ s.offDiag, Agreement.propIndicator (P p.1 ω ∧ P p.2 ω)) := by
  classical
  change
    (∑ p ∈ s.offDiag,
      Probability.avg (fun ω : Ω => Agreement.propIndicator (P p.1 ω ∧ P p.2 ω))) =
      Probability.avg
        (fun ω : Ω =>
          ∑ p ∈ s.offDiag, Agreement.propIndicator (P p.1 ω ∧ P p.2 ω))
  unfold Probability.avg
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]

/--
Second-moment upper bound for the total mass of a heavy event list.  The right
side is the single-event contribution plus ordered off-diagonal collisions.
-/
theorem sum_eventProb_sq_le_single_add_pair_sum
    [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) :
    (∑ i ∈ s, eventProb (P i)) ^ (2 : ℕ) ≤
      (∑ i ∈ s, eventProb (P i)) +
        (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) := by
  classical
  let N : Ω → ℝ := eventMultiplicity s P
  have hsum : (∑ i ∈ s, eventProb (P i)) = Probability.avg N := by
    rw [sum_eventProb_eq_avg_sum (s := s) (P := P)]
    rfl
  have hsquare :
      Probability.avg (fun ω : Ω => N ω ^ (2 : ℕ)) =
        (∑ i ∈ s, eventProb (P i)) +
          (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) := by
    calc
      Probability.avg (fun ω : Ω => N ω ^ (2 : ℕ))
          =
        Probability.avg
          (fun ω : Ω =>
            (∑ i ∈ s, Agreement.propIndicator (P i ω)) +
              (∑ p ∈ s.offDiag,
                Agreement.propIndicator (P p.1 ω ∧ P p.2 ω))) := by
            apply Probability.avg_eq_of_const
            intro ω
            rw [eventMultiplicity_sq_eq_single_add_offDiag]
      _ =
        Probability.avg (fun ω : Ω => ∑ i ∈ s, Agreement.propIndicator (P i ω)) +
          Probability.avg
            (fun ω : Ω =>
              ∑ p ∈ s.offDiag, Agreement.propIndicator (P p.1 ω ∧ P p.2 ω)) := by
            unfold Probability.avg
            rw [Finset.sum_add_distrib]
            ring
      _ =
        (∑ i ∈ s, eventProb (P i)) +
          (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) := by
            rw [← sum_eventProb_eq_avg_sum (s := s) (P := P)]
            rw [← sum_offDiag_eventProb_eq_avg_sum (s := s) (P := P)]
  have hcs := avg_sq_le_avg_square N
  calc
    (∑ i ∈ s, eventProb (P i)) ^ (2 : ℕ)
        = Probability.avg N ^ (2 : ℕ) := by rw [hsum]
    _ ≤ Probability.avg (fun ω : Ω => N ω ^ (2 : ℕ)) := hcs
    _ =
        (∑ i ∈ s, eventProb (P i)) +
          (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) := hsquare

/--
Heavy-list cardinality from the second-moment argument.  If `τ > 0`, every listed event
has mass at least `τ`, and distinct events intersect with probability at most
`μ ≤ τ²/2`, then the list has size at most `2/τ²`.
-/
theorem heavy_event_list_card_le_two_div_tau_sq_of_pairwise
    [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) {τ μ : ℝ}
    (hτ_pos : 0 < τ)
    (hμ_tau : μ ≤ τ ^ (2 : ℕ) / 2)
    (hheavy : ∀ i : ι, i ∈ s → τ ≤ eventProb (P i))
    (hpair : ∀ i j : ι, i ∈ s → j ∈ s → i ≠ j →
      eventProb (fun ω : Ω => P i ω ∧ P j ω) ≤ μ) :
    (s.card : ℝ) ≤ 2 / τ ^ (2 : ℕ) := by
  classical
  by_cases hs0 : s.card = 0
  · have hnonneg : 0 ≤ (2 : ℝ) / τ ^ (2 : ℕ) :=
      div_nonneg (by norm_num) (sq_nonneg τ)
    simpa [hs0] using hnonneg
  · have hcard_pos_nat : 0 < s.card := Nat.pos_of_ne_zero hs0
    have hcard_pos : 0 < (s.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hcard_nonneg : 0 ≤ (s.card : ℝ) := le_of_lt hcard_pos
    have hτ_nonneg : 0 ≤ τ := le_of_lt hτ_pos
    have hτsq_pos : 0 < τ ^ (2 : ℕ) := sq_pos_of_pos hτ_pos
    have hmass_lower :
        (s.card : ℝ) * τ ≤ ∑ i ∈ s, eventProb (P i) := by
      calc
        (s.card : ℝ) * τ = ∑ _i ∈ s, τ := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, eventProb (P i) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hheavy i hi
    have hmass_sq :
        ((s.card : ℝ) * τ) ^ (2 : ℕ) ≤
          (∑ i ∈ s, eventProb (P i)) ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ (mul_nonneg hcard_nonneg hτ_nonneg) hmass_lower 2
    have hsecond :=
      sum_eventProb_sq_le_single_add_pair_sum (s := s) (P := P)
    have hsingle :
        (∑ i ∈ s, eventProb (P i)) ≤ (s.card : ℝ) := by
      calc
        (∑ i ∈ s, eventProb (P i)) ≤ ∑ _i ∈ s, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _hi
          exact eventProb_le_one (P i)
        _ = (s.card : ℝ) := by simp
    have hpair_sum :
        (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω))
          ≤ (s.offDiag.card : ℝ) * μ := by
      calc
        (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω))
            ≤ ∑ _p ∈ s.offDiag, μ := by
              apply Finset.sum_le_sum
              intro p hp
              have hp' := Finset.mem_offDiag.1 hp
              exact hpair p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
        _ = (s.offDiag.card : ℝ) * μ := by simp [nsmul_eq_mul]
    have hoff :
        (s.offDiag.card : ℝ) = (s.card : ℝ) * ((s.card : ℝ) - 1) := by
      rw [Finset.offDiag_card]
      rw [Nat.cast_sub]
      · rw [Nat.cast_mul]
        ring
      · exact Nat.le_mul_self s.card
    have hmain :
        ((s.card : ℝ) * τ) ^ (2 : ℕ) ≤
          (s.card : ℝ) + (s.card : ℝ) * ((s.card : ℝ) - 1) * μ := by
      calc
        ((s.card : ℝ) * τ) ^ (2 : ℕ)
            ≤ (∑ i ∈ s, eventProb (P i)) ^ (2 : ℕ) := hmass_sq
        _ ≤
            (∑ i ∈ s, eventProb (P i)) +
              (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) :=
              hsecond
        _ ≤ (s.card : ℝ) + (s.offDiag.card : ℝ) * μ := by
              nlinarith
        _ = (s.card : ℝ) + (s.card : ℝ) * ((s.card : ℝ) - 1) * μ := by
              rw [hoff]
    have hmain_tau :
        ((s.card : ℝ) * τ) ^ (2 : ℕ) ≤
          (s.card : ℝ) +
            (s.card : ℝ) * ((s.card : ℝ) - 1) * (τ ^ (2 : ℕ) / 2) := by
      have hcoef_nonneg : 0 ≤ (s.card : ℝ) * ((s.card : ℝ) - 1) := by
        have hge1 : 1 ≤ (s.card : ℝ) := by exact_mod_cast hcard_pos_nat
        nlinarith
      have hmul :
          (s.card : ℝ) * ((s.card : ℝ) - 1) * μ ≤
            (s.card : ℝ) * ((s.card : ℝ) - 1) * (τ ^ (2 : ℕ) / 2) := by
        exact mul_le_mul_of_nonneg_left hμ_tau hcoef_nonneg
      nlinarith
    have hbound : (s.card : ℝ) * τ ^ (2 : ℕ) / 2 ≤ 1 := by
      have hrewrite :
          ((s.card : ℝ) * τ) ^ (2 : ℕ) =
            (s.card : ℝ) ^ (2 : ℕ) * τ ^ (2 : ℕ) := by ring
      rw [hrewrite] at hmain_tau
      nlinarith
    rw [le_div_iff₀ hτsq_pos]
    nlinarith

end HadLintest

end

end Codes
