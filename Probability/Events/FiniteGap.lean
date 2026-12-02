import Probability.Events.Bounds
import Probability.Events.Card

/-!
# The gap below probability one

For the uniform measure on a finite carrier, multiplying the failure
probability by the carrier size gives the exact number of failed points.
The bound with `max 1 |Ω|` also applies to the empty-carrier convention.
-/

namespace Probability

theorem card_mul_one_sub_eventProb_eq_card_filter_not {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) [DecidablePred E] :
    (Fintype.card Ω : ℝ) * (1 - eventProb E) =
      ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hcount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) E
  have hcount' : (((Finset.univ : Finset Ω).filter E).card : ℝ) +
      (((Finset.univ : Finset Ω).filter (fun ω => ¬ E ω)).card : ℝ) =
      Fintype.card Ω := by
    exact_mod_cast (hcount.trans Finset.card_univ)
  rw [eventProb_eq_filterCard_div, mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
  linarith only [hcount']

/-- A uniform finite event either holds with probability one or has
failure probability at least the reciprocal of the carrier size. -/
theorem one_le_max_card_mul_one_sub_eventProb_of_ne_one {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) (hE : eventProb E ≠ 1) :
    1 ≤ ((max 1 (Fintype.card Ω) : ℕ) : ℝ) * (1 - eventProb E) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · let : IsEmpty Ω := hΩ
    simp [eventProb, avg]
  · let : Nonempty Ω := hΩ
    have hcard : 1 ≤ Fintype.card Ω := Fintype.card_pos
    rw [max_eq_right hcard, card_mul_one_sub_eventProb_eq_card_filter_not E]
    have hfailed : ((Finset.univ : Finset Ω).filter (fun ω => ¬ E ω)).card ≠ 0 := by
      intro hz
      apply hE
      have hzero := card_mul_one_sub_eventProb_eq_card_filter_not E
      rw [hz, Nat.cast_zero] at hzero
      have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
      linarith only [(mul_eq_zero.mp hzero).resolve_left hpos.ne']
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hfailed

end Probability
