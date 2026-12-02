import PCP.MRLowDegree.Theorem21.Figure8

/-!
# Fiber averaging for the representation-randomization step

The representation-randomization step of Appendix B of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error", is a finite conditional averaging argument: on each fiber of samples with
the same sampled subspace, the accepting mass of the representation-dependent oracle is compared
with the average accepting mass of the deterministic oracles; summing over fibers and choosing
one deterministic oracle that is at least the average gives the result.  This file proves these
generic finite statements (`eventProb_le_avg_eventProb_add_of_fiberwise_mass`,
`exists_choice_eventProb_ge_of_fiberwise_mass`) and the marginal of a uniform dependent product
choice (`avg_dependent_choice_apply` and its variants).
-/

namespace PCP.MRLowDegree
section



noncomputable section

open scoped BigOperators
open Probability

variable {Sample Fiber Choice : Type*}

/-- The number of samples `x` with `key x = fiber` at which the event `E` holds, as a real. -/
def fiberEventMass [Fintype Sample] [DecidableEq Fiber]
    (key : Sample → Fiber) (E : Sample → Prop) (fiber : Fiber) : ℝ :=
  by
    classical
    exact ∑ sample : Sample,
      if key sample = fiber ∧ E sample then (1 : ℝ) else 0

/-- Fiber mass is fiber cardinality times the conditional event probability. -/
theorem fiberEventMass_eq_card_mul_eventProb
    [Fintype Sample] [DecidableEq Fiber]
    (key : Sample → Fiber) (E : Sample → Prop) (fiber : Fiber) :
    fiberEventMass key E fiber =
      (Fintype.card {sample : Sample // key sample = fiber} : ℝ) *
        eventProb (fun sample : {sample : Sample // key sample = fiber} => E sample.1) := by
  classical
  unfold fiberEventMass eventProb Probability.avg
  have hsum :
      (∑ sample : Sample, if key sample = fiber ∧ E sample then (1 : ℝ) else 0) =
        ∑ sample : {sample : Sample // key sample = fiber},
          if E sample.1 then (1 : ℝ) else 0 := by
    let e : {sample : Sample // key sample = fiber ∧ E sample} ≃
        {sample : {sample : Sample // key sample = fiber} // E sample.1} :=
      {
      toFun sample := ⟨⟨sample.1, sample.2.1⟩, sample.2.2⟩
      invFun sample := ⟨sample.1.1, sample.1.2, sample.2⟩
      left_inv := by
        intro sample
        rfl
      right_inv := by
        intro sample
        rfl }
    have hleft :
        (∑ sample : Sample, if key sample = fiber ∧ E sample then (1 : ℝ) else 0) =
          (Fintype.card {sample : Sample // key sample = fiber ∧ E sample} : ℝ) := by
      rw [show Fintype.card {sample : Sample // key sample = fiber ∧ E sample} =
          ((Finset.univ : Finset Sample).filter
            (fun sample => key sample = fiber ∧ E sample)).card by
            exact Fintype.card_subtype
              (fun sample : Sample => key sample = fiber ∧ E sample)]
      simp
    have hright :
        (∑ sample : {sample : Sample // key sample = fiber},
          if E sample.1 then (1 : ℝ) else 0) =
          (Fintype.card
            {sample : {sample : Sample // key sample = fiber} // E sample.1} : ℝ) := by
      rw [show Fintype.card
          {sample : {sample : Sample // key sample = fiber} // E sample.1} =
          ((Finset.univ : Finset {sample : Sample // key sample = fiber}).filter
            (fun sample => E sample.1)).card by
            exact Fintype.card_subtype
              (fun sample : {sample : Sample // key sample = fiber} => E sample.1)]
      simp
    rw [hleft, hright]
    norm_num
    exact_mod_cast Fintype.card_congr e
  rw [hsum]
  by_cases hcard : (Fintype.card {sample : Sample // key sample = fiber} : ℝ) = 0
  · have hzero : IsEmpty {sample : Sample // key sample = fiber} := by
      rw [← Fintype.card_eq_zero_iff]
      exact_mod_cast hcard
    have := hzero
    simp
  · field_simp [hcard]

/-- The unnormalized mass of the true event on a fiber is the fiber cardinality. -/
theorem fiberEventMass_true_eq_card
    [Fintype Sample] [DecidableEq Fiber]
    (key : Sample → Fiber) (fiber : Fiber) :
    fiberEventMass key (fun _sample : Sample => True) fiber =
      (Fintype.card {sample : Sample // key sample = fiber} : ℝ) := by
  classical
  unfold fiberEventMass
  rw [show Fintype.card {sample : Sample // key sample = fiber} =
      ((Finset.univ : Finset Sample).filter
        (fun sample => key sample = fiber)).card by
        exact Fintype.card_subtype (fun sample : Sample => key sample = fiber)]
  simp

/-- The probability of `E` is the sum over fibers of the fiber masses, divided by the number of
samples. -/
theorem eventProb_eq_sum_fiberEventMass_div
    [Fintype Sample] [Fintype Fiber] [DecidableEq Fiber]
    (key : Sample → Fiber) (E : Sample → Prop) :
    eventProb E =
      (∑ fiber : Fiber, fiberEventMass key E fiber) /
        (Fintype.card Sample : ℝ) := by
  classical
  unfold eventProb Probability.avg fiberEventMass
  rw [Finset.sum_comm]
  apply congrArg (fun x : ℝ => x / (Fintype.card Sample : ℝ))
  apply Finset.sum_congr rfl
  intro sample _hsample
  by_cases hE : E sample
  · have hsingle :
        (∑ fiber : Fiber,
          if key sample = fiber ∧ E sample then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (key sample)]
      · simp [hE]
      · intro fiber _hfiber hfiber_ne
        have hne : key sample ≠ fiber := fun h => hfiber_ne h.symm
        simp [hne, hE]
      · intro hnot
        exact (hnot (Finset.mem_univ (key sample))).elim
    rw [ite_eq_left hE]
    exact hsingle.symm
  · have hzero :
        (∑ fiber : Fiber,
          if key sample = fiber ∧ E sample then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro fiber _hfiber
      simp [hE]
    rw [ite_eq_right hE]
    exact hzero.symm

/--
The average over choices of the probability of `det choice` is the sum over fibers of the
averaged fiber masses, divided by the number of samples.
-/
theorem avg_eventProb_eq_sum_avg_fiberEventMass_div
    [Fintype Sample] [Fintype Fiber] [DecidableEq Fiber]
    [Nonempty Sample] [Fintype Choice] [Nonempty Choice]
    (key : Sample → Fiber) (det : Choice → Sample → Prop) :
    Probability.avg (fun choice : Choice => eventProb (det choice)) =
      (∑ fiber : Fiber,
          Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) /
        (Fintype.card Sample : ℝ) := by
  classical
  unfold Probability.avg
  simp_rw [eventProb_eq_sum_fiberEventMass_div key]
  have hleft :
      (∑ choice : Choice,
          (∑ fiber : Fiber, fiberEventMass key (det choice) fiber) /
            (Fintype.card Sample : ℝ)) =
        (∑ choice : Choice, ∑ fiber : Fiber,
          fiberEventMass key (det choice) fiber) /
            (Fintype.card Sample : ℝ) := by
    rw [Finset.sum_div]
  have hright :
      (∑ fiber : Fiber,
          (∑ choice : Choice, fiberEventMass key (det choice) fiber) /
            (Fintype.card Choice : ℝ)) =
        (∑ fiber : Fiber, ∑ choice : Choice,
          fiberEventMass key (det choice) fiber) /
            (Fintype.card Choice : ℝ) := by
    rw [Finset.sum_div]
  rw [hleft, hright, Finset.sum_comm]
  ring

/--
If on every fiber the mass of `figure` is at most the average over choices of the mass of
`det choice`, then the probability of `figure` is at most the average over choices of the
probability of `det choice`.
-/
theorem eventProb_le_avg_eventProb_of_fiberwise_mass
    [Fintype Sample] [Fintype Fiber] [DecidableEq Fiber]
    [Nonempty Sample] [Fintype Choice] [Nonempty Choice]
    (key : Sample → Fiber) (figure : Sample → Prop)
    (det : Choice → Sample → Prop)
    (hfiber :
      ∀ fiber : Fiber,
        fiberEventMass key figure fiber ≤
          Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) :
    eventProb figure ≤ Probability.avg (fun choice : Choice => eventProb (det choice)) := by
  rw [eventProb_eq_sum_fiberEventMass_div key figure]
  rw [avg_eventProb_eq_sum_avg_fiberEventMass_div key det]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun fiber _hfiber => hfiber fiber)
    (Nat.cast_nonneg _)

/--
The version of `eventProb_le_avg_eventProb_of_fiberwise_mass` with an additive error.

This is the finite Fubini step of Appendix B: if every fiber mass of the
representation-dependent event is at most the averaged deterministic fiber mass plus a local
error, and the normalized sum of the local errors is at most `ε`, then the probability of the
representation-dependent event is at most the averaged deterministic probability plus `ε`.
-/
theorem eventProb_le_avg_eventProb_add_of_fiberwise_mass
    [Fintype Sample] [Fintype Fiber] [DecidableEq Fiber]
    [Nonempty Sample] [Fintype Choice] [Nonempty Choice]
    (key : Sample → Fiber) (figure : Sample → Prop)
    (det : Choice → Sample → Prop)
    (err : Fiber → ℝ) {ε : ℝ}
    (hfiber :
      ∀ fiber : Fiber,
        fiberEventMass key figure fiber ≤
          Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber) +
            err fiber)
    (herr : (∑ fiber : Fiber, err fiber) / (Fintype.card Sample : ℝ) ≤ ε) :
    eventProb figure ≤ Probability.avg (fun choice : Choice => eventProb (det choice)) + ε := by
  rw [eventProb_eq_sum_fiberEventMass_div key figure]
  rw [avg_eventProb_eq_sum_avg_fiberEventMass_div key det]
  have hsum :
      (∑ fiber : Fiber, fiberEventMass key figure fiber) ≤
        (∑ fiber : Fiber,
            Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) +
          ∑ fiber : Fiber, err fiber := by
    calc
      (∑ fiber : Fiber, fiberEventMass key figure fiber)
          ≤ ∑ fiber : Fiber,
              (Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber) +
                err fiber) := by
            exact Finset.sum_le_sum fun fiber _hfiber => hfiber fiber
      _ = (∑ fiber : Fiber,
              Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) +
            ∑ fiber : Fiber, err fiber := by
            rw [Finset.sum_add_distrib]
  calc
    (∑ fiber : Fiber, fiberEventMass key figure fiber) /
          (Fintype.card Sample : ℝ)
        ≤ ((∑ fiber : Fiber,
              Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) +
            ∑ fiber : Fiber, err fiber) / (Fintype.card Sample : ℝ) := by
          exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ =
        (∑ fiber : Fiber,
            Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) /
            (Fintype.card Sample : ℝ) +
          (∑ fiber : Fiber, err fiber) / (Fintype.card Sample : ℝ) := by
          ring
    _ ≤
        (∑ fiber : Fiber,
            Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) /
            (Fintype.card Sample : ℝ) + ε := by
          exact add_le_add_right herr _

/-- Fiber masses are monotone under implication on the specified fiber. -/
theorem fiberEventMass_mono_of_imp_on_fiber
    [Fintype Sample] [DecidableEq Fiber]
    (key : Sample → Fiber) (E E' : Sample → Prop) (fiber : Fiber)
    (h : ∀ sample : Sample, key sample = fiber → E sample → E' sample) :
    fiberEventMass key E fiber ≤ fiberEventMass key E' fiber := by
  classical
  unfold fiberEventMass
  apply Finset.sum_le_sum
  intro sample _hsample
  by_cases hkey : key sample = fiber
  · by_cases hE : E sample
    · have hE' : E' sample := h sample hkey hE
      simp [hkey, hE, hE']
    · by_cases hE' : E' sample <;> simp [hkey, hE, hE']
  · simp [hkey]

/-- If an event is bounded by an average of deterministic scores, one choice attains the bound. -/
theorem exists_choice_eventProb_le_of_le_avg_eventProb
    [Fintype Choice] [Nonempty Choice]
    (score : Choice → ℝ) {target : ℝ}
    (havg : target ≤ Probability.avg score) :
    ∃ choice : Choice, target ≤ score choice :=
  exists_le_score_of_le_avg score havg

/--
Under the fiberwise domination hypothesis of `eventProb_le_avg_eventProb_of_fiberwise_mass`,
some deterministic choice has event probability at least that of the representation-dependent
event.
-/
theorem exists_choice_eventProb_ge_of_fiberwise_mass
    [Fintype Sample] [Fintype Fiber] [DecidableEq Fiber]
    [Nonempty Sample] [Fintype Choice] [Nonempty Choice]
    (key : Sample → Fiber) (figure : Sample → Prop)
    (det : Choice → Sample → Prop)
    (hfiber :
      ∀ fiber : Fiber,
        fiberEventMass key figure fiber ≤
          Probability.avg (fun choice : Choice => fiberEventMass key (det choice) fiber)) :
    ∃ choice : Choice, eventProb figure ≤ eventProb (det choice) := by
  exact exists_choice_eventProb_le_of_le_avg_eventProb
    (fun choice : Choice => eventProb (det choice))
    (eventProb_le_avg_eventProb_of_fiberwise_mass key figure det hfiber)

/--
Marginal of a uniform dependent product choice.

If one chooses a full dependent tuple `choice : (i : ι) → C i` uniformly, then
the marginal distribution of one coordinate `choice i0` is the uniform
distribution on `C i0`.
-/
theorem avg_dependent_choice_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ι → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (i0 : ι) (Z : C i0 → ℝ) :
    Probability.avg (fun choice : (i : ι) → C i => Z (choice i0)) =
      Probability.avg Z := by
  classical
  let Rest := (j : {j // j ≠ i0}) → C j
  let e : ((i : ι) → C i) ≃ C i0 × Rest := Equiv.piSplitAt i0 C
  have hsum :
      (∑ choice : (i : ι) → C i, Z (choice i0)) =
        ∑ p : C i0 × Rest, Z p.1 := by
    simpa [e, Rest] using
      (Equiv.sum_comp (e := e) (g := fun p : C i0 × Rest => Z p.1))
  have hprod_sum :
      (∑ p : C i0 × Rest, Z p.1) =
        (Fintype.card Rest : ℝ) * ∑ c : C i0, Z c := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    calc
      (∑ x ∈ Finset.univ, ∑ _y ∈ Finset.univ, Z x) =
          ∑ x : C i0, (Fintype.card Rest : ℝ) * Z x := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card Rest : ℝ) * ∑ c : C i0, Z c := by
            rw [Finset.mul_sum]
  have hcard :
      (Fintype.card ((i : ι) → C i) : ℝ) =
        (Fintype.card (C i0) : ℝ) * (Fintype.card Rest : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    norm_num
  have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Rest ≠ 0)
  have hCi_ne : (Fintype.card (C i0) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (C i0) ≠ 0)
  unfold Probability.avg
  rw [hsum, hprod_sum, hcard]
  field_simp [hRest_ne, hCi_ne]

/--
Marginal of a uniform dependent product choice, for event probabilities.

In Appendix B this is applied after fixing one sampled subspace, keeping only the chart chosen
for that subspace among the independently chosen charts.
-/
theorem avg_dependent_choice_eventProb_apply
    [Fintype Sample]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ι → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (i0 : ι) (E : C i0 → Sample → Prop) :
    Probability.avg (fun choice : (i : ι) → C i => eventProb (E (choice i0))) =
      Probability.avg (fun c : C i0 => eventProb (E c)) := by
  exact avg_dependent_choice_apply i0 (fun c => eventProb (E c))

/--
Marginal of a uniform dependent product choice, for unnormalized fiber masses.

In the conditional chart randomization of Appendix B, averaging a fiber count over the full
choice of charts depends only on the distribution of the chart chosen for that fiber.
-/
theorem avg_dependent_choice_fiberEventMass_apply
    [Fintype Sample] [DecidableEq Fiber]
    (key : Sample → Fiber) (fiber : Fiber)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ι → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (i0 : ι) (E : C i0 → Sample → Prop) :
    Probability.avg (fun choice : (i : ι) → C i =>
        fiberEventMass key (E (choice i0)) fiber) =
      Probability.avg (fun c : C i0 => fiberEventMass key (E c) fiber) := by
  exact avg_dependent_choice_apply i0
    (fun c => fiberEventMass key (E c) fiber)

end

end
end PCP.MRLowDegree
