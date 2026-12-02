import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Probability.Average.Fubini

/-!
# Elementary density lemmas on finite groups

The average of an indicator is the density of its event; an event of average below `1/2` has a
complement of density above `1/2`; and a subset `A` of a finite additive group with
`|G| < 2|A|` satisfies `A + A = G`.
-/

namespace Probability

/-- The average of an indicator is the normalized cardinality of its finite event. -/
theorem avg_indicator_eq_card_filter_div_card {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    avg (fun a => if p a then 1 else 0) =
      ((Finset.univ.filter p).card : ℝ) / Fintype.card α := by
  classical
  unfold avg
  rw [Finset.sum_boole]

/-- If the indicator of `p` averages below `1/2`, then `|α| < 2 · |{a | ¬p a}|`. -/
theorem card_lt_two_mul_card_filter_not_of_avg_indicator_lt_half
    {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p]
    (havg : avg (fun a => if p a then 1 else 0) < (1 / 2 : ℝ)) :
    Fintype.card α < 2 * (Finset.univ.filter fun a => ¬p a).card := by
  classical
  rw [avg_indicator_eq_card_filter_div_card] at havg
  have hcardPos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hbadCast : 2 * ((Finset.univ.filter p).card : ℝ) < Fintype.card α := by
    have hmul := (div_lt_iff₀ hcardPos).mp havg
    nlinarith
  have hbad : 2 * (Finset.univ.filter p).card < Fintype.card α := by
    exact_mod_cast hbadCast
  have hpartition := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [Finset.card_univ] at hpartition
  omega

/-- A subset `A` of a finite additive group with `|G| < 2|A|` satisfies `A + A = G`: every
`x` is `a + b` with `a, b ∈ A`. -/
theorem exists_add_of_card_lt_two_mul_card {G : Type*} [Fintype G] [AddGroup G]
    (A : Finset G) (hlarge : Fintype.card G < 2 * A.card) :
    ∀ x : G, ∃ a ∈ A, ∃ b ∈ A, a + b = x := by
  classical
  intro x
  let reflected : Finset G := A.image (fun b => x - b)
  have hreflectedCard : reflected.card = A.card := by
    unfold reflected
    apply Finset.card_image_of_injective
    intro a b hab
    apply neg_injective
    have hcancel := congrArg (fun z => -x + z) hab
    simpa [sub_eq_add_neg, add_assoc] using hcancel
  have hinter : (A ∩ reflected).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hcardIdentity := Finset.card_union_add_card_inter A reflected
    rw [hempty] at hcardIdentity
    simp only [Finset.card_empty, Nat.add_zero] at hcardIdentity
    rw [hreflectedCard] at hcardIdentity
    have hunionLe : (A ∪ reflected).card ≤ Fintype.card G := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  obtain ⟨a, haInter⟩ := hinter
  obtain ⟨haA, haReflected⟩ := Finset.mem_inter.mp haInter
  obtain ⟨b, hbA, hab⟩ := Finset.mem_image.mp haReflected
  refine ⟨a, haA, b, hbA, ?_⟩
  rw [← hab]
  exact sub_add_cancel x b

end Probability
