import Probability.Events.Product
import Probability.Events.Card
import Probability.Events.Logic

/-!
# Finite product conditioning

For a uniform sample `(a, b)` from a finite product `A × B`, where `A` has a zero, this file
compares event probabilities with those obtained by conditioning on `a ≠ 0`. The event
`a = 0` has probability `1/|A|`; every event splits into its parts with `a ≠ 0` and `a = 0`;
and hence the probability of an event changes by at most `1/|A|` when its `a = 0` part is
dropped, or when the sample is drawn uniformly from the subtype `{(a, b) // a ≠ 0}` instead
(in both directions). Samplers that must avoid a zero coordinate use these bounds.
-/

namespace Probability

noncomputable section

section ZeroCoordinateLoss

variable {A B : Type*} [Fintype A] [Zero A]

omit [Zero A] in
/-- A singleton in a finite uniform sample space has probability `1 / |A|`. -/
theorem eventProb_singleton_eq_inv_card (a₀ : A) :
    eventProb (fun a : A => a = a₀) = 1 / (Fintype.card A : ℝ) := by
  classical
  simpa using (eventProb_mem_finset ({a₀} : Finset A))

/--
Under the uniform product distribution, the first coordinate is zero with probability exactly
`1 / |A|`.
-/
theorem eventProb_prod_first_eq_zero [Fintype B] [Nonempty B] :
    eventProb (fun sample : A × B => sample.1 = 0) =
      1 / (Fintype.card A : ℝ) := by
  rw [eventProb_prod_eq_avg_left]
  change Probability.avg (fun _ : B => eventProb (fun a : A => a = 0)) = _
  rw [Probability.avg_const, eventProb_singleton_eq_inv_card]

/-- Partition a product event by whether the first coordinate is zero. -/
theorem eventProb_prod_event_eq_nonzero_first_event_add_zero_first_event
    [Fintype B]
    (E : A × B → Prop) :
    eventProb E =
      eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0) +
        eventProb (fun sample : A × B => E sample ∧ sample.1 = 0) := by
  classical
  unfold eventProb
  rw [← Probability.avg_add]
  congr 1
  funext sample
  by_cases hE : E sample
  · by_cases hzero : sample.1 = 0
    · simp [hE, hzero]
    · simp [hE, hzero]
  · by_cases hzero : sample.1 = 0 <;> simp [hE, hzero]

/-- Any event intersected with `{sample.1 = 0}` has probability at most `1 / |A|`. -/
theorem eventProb_prod_event_and_first_zero_le_inv_card
    [Fintype B] [Nonempty B]
    (E : A × B → Prop) :
    eventProb (fun sample : A × B => E sample ∧ sample.1 = 0) ≤
      1 / (Fintype.card A : ℝ) := by
  have hmono :
      eventProb (fun sample : A × B => E sample ∧ sample.1 = 0) ≤
        eventProb (fun sample : A × B => sample.1 = 0) :=
    eventProb_mono (fun _sample hsample => hsample.2)
  exact hmono.trans_eq (eventProb_prod_first_eq_zero (A := A) (B := B))

/--
The part of `E` with nonzero first coordinate, measured in `A × B`, has probability at most that
of `E` under the uniform distribution on the subtype `{sample // sample.1 ≠ 0}`.
-/
theorem eventProb_prod_event_and_first_nonzero_le_nonzero_subtype_event
    [DecidableEq A] [Fintype B]
    (E : A × B → Prop) :
    eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0) ≤
      eventProb (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1) := by
  classical
  by_cases hnonempty : Nonempty {sample : A × B // sample.1 ≠ 0}
  · let e :
        {sample : A × B // E sample ∧ sample.1 ≠ 0} ≃
          {sample : {sample : A × B // sample.1 ≠ 0} // E sample.1} :=
      { toFun := fun sample => ⟨⟨sample.1, sample.2.2⟩, sample.2.1⟩
        invFun := fun sample => ⟨sample.1.1, ⟨sample.2, sample.1.2⟩⟩
        left_inv := by
          intro sample
          cases sample
          rfl
        right_inv := by
          intro sample
          cases sample
          rfl }
    have hnum :
        (@Finset.filter (A × B)
            (fun sample : A × B => E sample ∧ sample.1 ≠ 0)
            (Classical.decPred _) Finset.univ).card =
          (@Finset.filter {sample : A × B // sample.1 ≠ 0}
            (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1)
            (Classical.decPred _) Finset.univ).card := by
      have hleft :
          (@Finset.filter (A × B)
              (fun sample : A × B => E sample ∧ sample.1 ≠ 0)
              (Classical.decPred _) Finset.univ).card =
            Fintype.card {sample : A × B // E sample ∧ sample.1 ≠ 0} := by
        rw [@Fintype.card_subtype (A × B) _
          (fun sample : A × B => E sample ∧ sample.1 ≠ 0)
          _ (Classical.decPred _)]
      have hright :
          (@Finset.filter {sample : A × B // sample.1 ≠ 0}
              (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1)
              (Classical.decPred _) Finset.univ).card =
            Fintype.card {sample : {sample : A × B // sample.1 ≠ 0} // E sample.1} := by
        rw [@Fintype.card_subtype {sample : A × B // sample.1 ≠ 0} _
          (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1)
          _ (Classical.decPred _)]
      rw [hleft, hright]
      exact Fintype.card_congr e
    let nzEmbedding : {sample : A × B // sample.1 ≠ 0} ↪ A × B :=
      { toFun := fun sample => sample.1
        inj' := fun _sample _sample' hsample => Subtype.ext hsample }
    have hden_nat :
        Fintype.card {sample : A × B // sample.1 ≠ 0} ≤ Fintype.card (A × B) :=
      Fintype.card_le_of_embedding nzEmbedding
    have hden :
        (Fintype.card {sample : A × B // sample.1 ≠ 0} : ℝ) ≤
          (Fintype.card (A × B) : ℝ) := by
      exact_mod_cast hden_nat
    have hnz_pos : 0 < (Fintype.card {sample : A × B // sample.1 ≠ 0} : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr hnonempty :
        0 < Fintype.card {sample : A × B // sample.1 ≠ 0})
    have hnum_real :
        ((@Finset.filter (A × B)
            (fun sample : A × B => E sample ∧ sample.1 ≠ 0)
            (Classical.decPred _) Finset.univ).card : ℝ) =
          ((@Finset.filter {sample : A × B // sample.1 ≠ 0}
            (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1)
            (Classical.decPred _) Finset.univ).card : ℝ) := by
      exact_mod_cast hnum
    rw [eventProb_eq_filter_card_div, eventProb_eq_filter_card_div]
    have hle :=
      div_le_div_of_nonneg_left
        (show 0 ≤ ((@Finset.filter (A × B)
          (fun sample : A × B => E sample ∧ sample.1 ≠ 0)
          (Classical.decPred _) Finset.univ).card : ℝ) by
          positivity)
        hnz_pos hden
    convert hle.trans_eq (congrArg
      (fun x : ℝ => x / (Fintype.card {sample : A × B // sample.1 ≠ 0} : ℝ))
      hnum_real) using 1
  · have hfalse :
        (fun sample : A × B => E sample ∧ sample.1 ≠ 0) =
          fun _sample : A × B => False := by
      funext sample
      apply propext
      constructor
      · intro hsample
        exact False.elim (hnonempty ⟨sample, hsample.2⟩)
      · intro hsample
        cases hsample
    rw [hfalse, eventProb_false]
    exact eventProb_nonneg _

/--
Conditioning on a nonzero first coordinate, one direction: `Pr[E]` is at most the probability of
`E` under the uniform distribution on `{sample // sample.1 ≠ 0}` plus `1 / |A|`.
-/
theorem eventProb_prod_event_le_nonzero_subtype_event_add_inv_card
    [DecidableEq A] [Fintype B] [Nonempty B]
    (E : A × B → Prop) :
    eventProb E ≤
      eventProb (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1) +
        1 / (Fintype.card A : ℝ) := by
  have hbranch :=
    eventProb_prod_event_and_first_nonzero_le_nonzero_subtype_event
      (A := A) (B := B) E
  have hpartition :=
    eventProb_prod_event_eq_nonzero_first_event_add_zero_first_event
      (A := A) (B := B) E
  have hzero := eventProb_prod_event_and_first_zero_le_inv_card
    (A := A) (B := B) E
  linarith

/--
Conditioning on a nonzero first coordinate, the reverse direction: the probability of `E` under
the uniform distribution on `{sample // sample.1 ≠ 0}` is at most `Pr[E] + 1 / |A|`. Together
with `eventProb_prod_event_le_nonzero_subtype_event_add_inv_card`, the two distributions are
within total variation distance `1 / |A|`.
-/
theorem eventProb_nonzero_subtype_event_le_prod_event_add_inv_card
    [DecidableEq A] [Fintype B] [Nonempty B]
    (E : A × B → Prop) :
    eventProb (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1) ≤
      eventProb E + 1 / (Fintype.card A : ℝ) := by
  classical
  by_cases hnz : Nonempty {sample : A × B // sample.1 ≠ 0}
  · have hcomp :=
      eventProb_prod_event_le_nonzero_subtype_event_add_inv_card
        (A := A) (B := B) (fun sample : A × B => ¬ E sample)
    have hprod :=
      eventProb_not_eq_one_sub
        (Ω := A × B) (fun sample : A × B => E sample)
    have hsub :=
      eventProb_not_eq_one_sub
        (Ω := {sample : A × B // sample.1 ≠ 0})
        (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1)
    rw [hprod, hsub] at hcomp
    linarith
  · let : IsEmpty {sample : A × B // sample.1 ≠ 0} := not_nonempty_iff.mp hnz
    have hzero :
        eventProb (fun sample : {sample : A × B // sample.1 ≠ 0} => E sample.1) = 0 := by
      simp [eventProb, Probability.avg]
    rw [hzero]
    have hprob_nonneg : 0 ≤ eventProb E := eventProb_nonneg E
    have hinv_nonneg : 0 ≤ 1 / (Fintype.card A : ℝ) := by positivity
    linarith

/-- Dropping the part of `E` with zero first coordinate lowers `Pr[E]` by exactly the probability
of that part. -/
theorem eventProb_prod_event_sub_nonzero_first_event_eq_zero_first_event
    [Fintype B]
    (E : A × B → Prop) :
    eventProb E -
        eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0) =
      eventProb (fun sample : A × B => E sample ∧ sample.1 = 0) := by
  have hpartition :=
    eventProb_prod_event_eq_nonzero_first_event_add_zero_first_event
      (A := A) (B := B) E
  linarith

/--
Dropping the part of `E` with zero first coordinate lowers `Pr[E]` by at most `1 / |A|`.
-/
theorem eventProb_prod_event_sub_nonzero_first_event_le_inv_card
    [Fintype B] [Nonempty B]
    (E : A × B → Prop) :
    eventProb E -
        eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0) ≤
      1 / (Fintype.card A : ℝ) := by
  rw [eventProb_prod_event_sub_nonzero_first_event_eq_zero_first_event
    (A := A) (B := B) E]
  exact eventProb_prod_event_and_first_zero_le_inv_card (A := A) (B := B) E

/-- Absolute-value version of `eventProb_prod_event_sub_nonzero_first_event_le_inv_card`. -/
theorem abs_eventProb_prod_event_sub_nonzero_first_event_le_inv_card
    [Fintype B] [Nonempty B]
    (E : A × B → Prop) :
    |eventProb E -
        eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0)| ≤
      1 / (Fintype.card A : ℝ) := by
  rw [eventProb_prod_event_sub_nonzero_first_event_eq_zero_first_event
    (A := A) (B := B) E]
  rw [abs_of_nonneg (eventProb_nonneg _)]
  exact eventProb_prod_event_and_first_zero_le_inv_card (A := A) (B := B) E

/-- `Pr[E] ≤ Pr[E ∧ sample.1 ≠ 0] + 1 / |A|`. -/
theorem eventProb_prod_event_le_nonzero_first_event_add_inv_card
    [Fintype B] [Nonempty B]
    (E : A × B → Prop) :
    eventProb E ≤
      eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0) +
        1 / (Fintype.card A : ℝ) := by
  exact sub_le_iff_le_add'.mp
    (eventProb_prod_event_sub_nonzero_first_event_le_inv_card (A := A) (B := B) E)

/-- If `Pr[E ∧ sample.1 ≠ 0] ≤ C δ` and `1 / |A| ≤ δ`, then `Pr[E] ≤ (C + 1) δ`. -/
theorem eventProb_prod_event_le_linear_budget_of_nonzero_first_bound
    [Fintype B] [Nonempty B]
    (E : A × B → Prop) {C δ : ℝ}
    (hnonzero :
      eventProb (fun sample : A × B => E sample ∧ sample.1 ≠ 0) ≤ C * δ)
    (hzero : 1 / (Fintype.card A : ℝ) ≤ δ) :
    eventProb E ≤ (C + 1) * δ := by
  have hbase := eventProb_prod_event_le_nonzero_first_event_add_inv_card
    (A := A) (B := B) E
  nlinarith

end ZeroCoordinateLoss

end

end Probability
