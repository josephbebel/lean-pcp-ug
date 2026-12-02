import Probability.Events.Card

/-!
# Fiber-averaging bounds for finite event probabilities

Partition the finite sample space `Ω` by a map `f : Ω → β`.

* `eventProb_le_of_fiber_bound`: if on every fiber the event `E` occupies at most a `δ`
  fraction of the fiber, then `eventProb E ≤ δ`. The per-fiber hypothesis is stated with
  `Finset.univ.filter` cardinalities.
* `eventProb_le_of_fiber_card_bound`: the same bound with the per-fiber hypothesis stated with
  subtype cardinalities `Fintype.card {ω // f ω = b ∧ E ω}`, the form in which edge counts of
  bipartite graphs (`Fintype.card {e // G.right e = b}`) usually appear.
* `eventProb_comp_le_of_fiber_card_const` and `eventProb_comp_eq_of_fiber_card_const_pos`: if
  all fibers have the same cardinality, an event on `β` pulled back along `f` has at most
  (for positive fiber size, exactly) its probability over `β`.
* `eventProb_le_zero_of_fiber_empty`: an event meeting no fiber has probability `0`.

The proofs sum the per-fiber counts with `Finset.card_eq_sum_card_fiberwise` and divide by
`|Ω|`; the case `|Ω| = 0` gives `eventProb = 0`.
-/

namespace Probability

open scoped BigOperators

noncomputable section


/-- If every fiber `{ω | f ω = b}` contains at most a `δ` fraction of `E`-outcomes, with
`0 ≤ δ`, then `eventProb E ≤ δ`. -/
theorem eventProb_le_of_fiber_bound {Ω β : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq β]
    (f : Ω → β) (E : Ω → Prop) [DecidablePred E] {δ : ℝ} (hδ : 0 ≤ δ)
    (hfiber : ∀ b : β,
      ((Finset.univ.filter (fun ω : Ω => f ω = b ∧ E ω)).card : ℝ) ≤
        δ * ((Finset.univ.filter (fun ω : Ω => f ω = b)).card : ℝ)) :
    eventProb E ≤ δ := by
  classical
  rw [eventProb_eq_filterCard_div]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hcard | hcard
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hcard
    simp [hδ]
  · have hcardR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
    rw [div_le_iff₀ hcardR]
    -- card{E} = ∑_b card{f=b ∧ E}
    have hE : (Finset.univ.filter E).card =
        ∑ b : β, (Finset.univ.filter (fun ω : Ω => f ω = b ∧ E ω)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := f) (t := Finset.univ)
        (H := fun ω _ => Finset.mem_univ (f ω))]
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      ext ω
      simp [Finset.mem_filter, and_comm]
    -- card Ω = ∑_b card{f=b}
    have hΩ : (Fintype.card Ω) =
        ∑ b : β, (Finset.univ.filter (fun ω : Ω => f ω = b)).card := by
      rw [← Finset.card_univ]
      rw [Finset.card_eq_sum_card_fiberwise
        (f := f) (t := Finset.univ)
        (H := fun ω _ => Finset.mem_univ (f ω))]
    rw [hE, hΩ]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hfiber b

/-- Subtype-cardinality phrasing of `eventProb_le_of_fiber_bound`: the per-fiber hypothesis is
`|{ω // f ω = b ∧ E ω}| ≤ δ · |{ω // f ω = b}|`. -/
theorem eventProb_le_of_fiber_card_bound {Ω β : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq β]
    (f : Ω → β) (E : Ω → Prop) [DecidablePred E] {δ : ℝ} (hδ : 0 ≤ δ)
    (hfiber : ∀ b : β,
      (Fintype.card {ω : Ω // f ω = b ∧ E ω} : ℝ) ≤
        δ * (Fintype.card {ω : Ω // f ω = b} : ℝ)) :
    eventProb E ≤ δ := by
  classical
  refine eventProb_le_of_fiber_bound f E hδ (fun b => ?_)
  have h1 : Fintype.card {ω : Ω // f ω = b ∧ E ω} =
      (Finset.univ.filter (fun ω : Ω => f ω = b ∧ E ω)).card :=
    Fintype.card_subtype _
  have h2 : Fintype.card {ω : Ω // f ω = b} =
      (Finset.univ.filter (fun ω : Ω => f ω = b)).card :=
    Fintype.card_subtype _
  rw [← h1, ← h2]
  exact hfiber b

/-- **Regular pushforward bound.**  If every fiber of `f : Ω → β` has the same
cardinality `d`, then an event on `β` pulled back along `f` satisfies
`eventProb (P ∘ f) ≤ eventProb P`. When `d = 0` the domain `Ω` is empty and the left side is
`0`; for `d > 0` equality holds (`eventProb_comp_eq_of_fiber_card_const_pos`). -/
theorem eventProb_comp_le_of_fiber_card_const {Ω β : Type*} [Fintype Ω]
    [Fintype β] [DecidableEq β]
    (f : Ω → β) (P : β → Prop) [DecidablePred P] {d : ℕ}
    (hreg : ∀ b : β, Fintype.card {ω : Ω // f ω = b} = d) :
    eventProb (fun ω => P (f ω)) ≤ eventProb P := by
  classical
  have hfilt : ∀ b : β,
      (Finset.univ.filter (fun ω : Ω => f ω = b)).card = d := by
    intro b; rw [← Fintype.card_subtype]; exact hreg b
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have hΩ : Fintype.card Ω = 0 := by
      rw [← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
          (H := fun ω _ => Finset.mem_univ (f ω))]
      simp [hfilt, hd]
    have hzero : eventProb (fun ω => P (f ω)) = 0 := by
      rw [eventProb_eq_filterCard_div, hΩ]; simp
    rw [hzero]; exact eventProb_nonneg P
  · rw [eventProb_eq_filterCard_div, eventProb_eq_filterCard_div]
    have hnum : (Finset.univ.filter (fun ω : Ω => P (f ω))).card
        = (Finset.univ.filter P).card * d := by
      rw [Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter (fun ω : Ω => P (f ω)))
            (f := f) (t := Finset.univ) (H := fun ω _ => Finset.mem_univ (f ω))]
      have hterm : ∀ b : β,
          ((Finset.univ.filter (fun ω : Ω => P (f ω))).filter
            (fun ω : Ω => f ω = b)).card = if P b then d else 0 := by
        intro b
        by_cases hPb : P b
        · rw [ite_eq_left hPb,
            show (Finset.univ.filter (fun ω : Ω => P (f ω))).filter
                (fun ω : Ω => f ω = b)
              = Finset.univ.filter (fun ω : Ω => f ω = b) from ?_, hfilt b]
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hPb, h⟩⟩
        · rw [ite_eq_right hPb, Finset.filter_filter, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro ω _
          rintro ⟨hP, hf⟩; rw [hf] at hP; exact hPb hP
      rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul]
    have hΩ : (Fintype.card Ω) = (Fintype.card β) * d := by
      rw [← Finset.card_univ (α := Ω),
        Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
          (H := fun ω _ => Finset.mem_univ (f ω)),
        Finset.sum_congr rfl (fun b _ => hfilt b), Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    rw [hnum, hΩ]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (ne_of_gt hdR)]

/-- If every fiber of `f` has the same positive cardinality, uniform sampling
over `Ω` and then applying `f` is exactly uniform sampling over `β`. -/
theorem eventProb_comp_eq_of_fiber_card_const_pos {Ω β : Type*} [Fintype Ω]
    [Fintype β] [DecidableEq β]
    (f : Ω → β) (P : β → Prop) [DecidablePred P] {d : ℕ}
    (hd : 0 < d)
    (hreg : ∀ b : β, Fintype.card {ω : Ω // f ω = b} = d) :
    eventProb (fun ω => P (f ω)) = eventProb P := by
  classical
  have hfilt : ∀ b : β,
      (Finset.univ.filter (fun ω : Ω => f ω = b)).card = d := by
    intro b
    rw [← Fintype.card_subtype]
    exact hreg b
  rw [eventProb_eq_filterCard_div, eventProb_eq_filterCard_div]
  have hnum : (Finset.univ.filter (fun ω : Ω => P (f ω))).card
      = (Finset.univ.filter P).card * d := by
    rw [Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun ω : Ω => P (f ω)))
          (f := f) (t := Finset.univ) (H := fun ω _ => Finset.mem_univ (f ω))]
    have hterm : ∀ b : β,
        ((Finset.univ.filter (fun ω : Ω => P (f ω))).filter
          (fun ω : Ω => f ω = b)).card = if P b then d else 0 := by
      intro b
      by_cases hPb : P b
      · rw [ite_eq_left hPb,
          show (Finset.univ.filter (fun ω : Ω => P (f ω))).filter
              (fun ω : Ω => f ω = b)
            = Finset.univ.filter (fun ω : Ω => f ω = b) from ?_, hfilt b]
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hPb, h⟩⟩
      · rw [ite_eq_right hPb, Finset.filter_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro ω _
        rintro ⟨hP, hf⟩
        rw [hf] at hP
        exact hPb hP
    rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul]
  have hΩ : (Fintype.card Ω) = (Fintype.card β) * d := by
    rw [← Finset.card_univ (α := Ω),
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (H := fun ω _ => Finset.mem_univ (f ω)),
      Finset.sum_congr rfl (fun b _ => hfilt b), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  rw [hnum, hΩ]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (ne_of_gt hdR)]

/-- If no fiber of `f` contains an `E`-outcome, then `eventProb E ≤ 0` (hence `= 0` by
`eventProb_nonneg`). -/
theorem eventProb_le_zero_of_fiber_empty {Ω β : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq β]
    (f : Ω → β) (E : Ω → Prop) [DecidablePred E]
    (hfiber : ∀ b : β, Fintype.card {ω : Ω // f ω = b ∧ E ω} = 0) :
    eventProb E ≤ 0 := by
  refine eventProb_le_of_fiber_card_bound f E le_rfl (fun b => ?_)
  rw [hfiber b]
  simp

end

end Probability
