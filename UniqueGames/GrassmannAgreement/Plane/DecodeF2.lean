import UniqueGames.GrassmannAgreement.Plane.BLRF2

/-!
# Planar decoding bookkeeping over `F₂`

This file formalizes the finite probability bookkeeping from the planar base
case.

For abstract line and plane samplers, the two probabilistic steps are:

* three line checks imply a BLR acceptance lower bound by a union bound;
* two line-incidence checks plus two BLR-close point checks imply an explained-plane mass lower
  bound by a union bound.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open Boolean

section Avg

lemma finiteAvg_one_sub {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Probability.avg (fun a => 1 - f a) = 1 - Probability.avg f := by
  calc
    Probability.avg (fun a => 1 - f a)
        =
      Probability.avg (fun a => (-1 : ℝ) * f a + 1) := by
        apply Probability.avg_eq_of_const
        intro a
        ring
    _ = (-1 : ℝ) * Probability.avg f + 1 := finiteAvg_affine (-1) 1 f
    _ = 1 - Probability.avg f := by ring

lemma nestedAvg_one_sub {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → ℝ) :
    Probability.avg (fun a => Probability.avg (fun b => 1 - f a b)) =
      1 - Probability.avg (fun a => Probability.avg (fun b => f a b)) := by
  calc
    Probability.avg (fun a => Probability.avg (fun b => 1 - f a b))
        =
      Probability.avg (fun a => 1 - Probability.avg (fun b => f a b)) := by
        apply Probability.avg_eq_of_const
        intro a
        exact finiteAvg_one_sub (f a)
    _ = 1 - Probability.avg (fun a => Probability.avg (fun b => f a b)) :=
        finiteAvg_one_sub (fun a => Probability.avg (fun b => f a b))

lemma nestedAvg_sum {ι α β : Type*}
    [Fintype ι] [Fintype α] [Fintype β]
    (f : ι → α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => ∑ i : ι, f i a b)) =
      ∑ i : ι, Probability.avg (fun a : α => Probability.avg (fun b : β => f i a b)) := by
  calc
    Probability.avg (fun a : α => Probability.avg (fun b : β => ∑ i : ι, f i a b))
        =
      Probability.avg (fun a : α => ∑ i : ι, Probability.avg (fun b : β => f i a b)) := by
        apply Probability.avg_eq_of_const
        intro a
        exact avg_sum (g := fun b i => f i a b)
    _ = ∑ i : ι, Probability.avg (fun a : α => Probability.avg (fun b : β => f i a b)) :=
        avg_sum (g := fun a i => Probability.avg (fun b : β => f i a b))

end Avg

section UnionBounds

/-- The number of checks `i : ι` that the point `a` fails, i.e. the count of `i` with
`¬ Good i a`, as a real number. -/
def failureCount {ι α : Type*} [Fintype ι]
    (Good : ι → α → Prop) [∀ i, DecidablePred (Good i)] (a : α) : ℝ :=
  ∑ i : ι, if Good i a then (0 : ℝ) else 1

lemma one_sub_failureCount_le_indicator_of_all_good_imp
    {ι α : Type*} [Fintype ι]
    (Good : ι → α → Prop) [∀ i, DecidablePred (Good i)]
    (Target : α → Prop) [DecidablePred Target]
    (hpoint : ∀ a, (∀ i, Good i a) → Target a)
    (a : α) :
    1 - failureCount Good a ≤ if Target a then (1 : ℝ) else 0 := by
  classical
  by_cases hall : ∀ i, Good i a
  · have htarget : Target a := hpoint a hall
    simp [failureCount, hall, htarget]
  · push Not at hall
    rcases hall with ⟨i, hi⟩
    have hnonneg :
        ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (if Good j a then (0 : ℝ) else 1) := by
      intro j _hj
      by_cases hj : Good j a <;> simp [hj]
    have hterm : (if Good i a then (0 : ℝ) else 1) = 1 := by
      simp [hi]
    have hsum_ge : 1 ≤ failureCount Good a := by
      calc
        (1 : ℝ) = (if Good i a then (0 : ℝ) else 1) := hterm.symm
        _ ≤ ∑ j : ι, if Good j a then (0 : ℝ) else 1 :=
          Finset.single_le_sum hnonneg (Finset.mem_univ i)
    have htarget_nonneg : 0 ≤ if Target a then (1 : ℝ) else 0 := by
      by_cases ht : Target a <;> simp [ht]
    nlinarith

/-- Union bound: if passing every check forces `Target`, then the mass of `Target` is at least one
minus the average number of failed checks. -/
theorem targetMass_ge_one_sub_failureCountMass
    {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    (Good : ι → α → Prop) [∀ i, DecidablePred (Good i)]
    (Target : α → Prop) [DecidablePred Target]
    (hpoint : ∀ a, (∀ i, Good i a) → Target a) :
    1 - Probability.avg (fun a => failureCount Good a) ≤
      Probability.avg (fun a => if Target a then (1 : ℝ) else 0) := by
  have hle :
      Probability.avg (fun a => 1 - failureCount Good a) ≤
        Probability.avg (fun a => if Target a then (1 : ℝ) else 0) :=
    finiteAvg_le_of_forall_le
      (one_sub_failureCount_le_indicator_of_all_good_imp Good Target hpoint)
  rw [finiteAvg_one_sub] at hle
  exact hle

theorem nestedTargetMass_ge_one_sub_failureCountMass
    {ι α β : Type*} [Fintype ι] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (Good : ι → α → β → Prop) [∀ i a b, Decidable (Good i a b)]
    (Target : α → β → Prop) [∀ a b, Decidable (Target a b)]
    (hpoint : ∀ a b, (∀ i, Good i a b) → Target a b) :
    1 - Probability.avg (fun a => Probability.avg (fun b => failureCount (fun i p => Good i a p) b)) ≤
      Probability.avg (fun a => Probability.avg (fun b => if Target a b then (1 : ℝ) else 0)) := by
  have hle :
      Probability.avg (fun a =>
        Probability.avg (fun b => 1 - failureCount (fun i p => Good i a p) b)) ≤
          Probability.avg (fun a => Probability.avg (fun b => if Target a b then (1 : ℝ) else 0)) := by
    apply finiteAvg_le_of_forall_le
    intro a
    apply finiteAvg_le_of_forall_le
    intro b
    exact one_sub_failureCount_le_indicator_of_all_good_imp
      (fun i p => Good i a p) (Target a) (fun p hp => hpoint a p hp) b
  rw [nestedAvg_one_sub] at hle
  exact hle

end UnionBounds

/--
If three line checks certify BLR additivity whenever all pass, and their total failure mass is at
most `δ`, then BLR acceptance is at least `1 - δ`.
-/
theorem blrAcceptance_ge_one_sub_of_lineCheckFailureMass
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]
    (A : X → F2)
    (LineCheck : Fin 3 → X → X → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    {δ : ℝ}
    (hpoint :
      ∀ x y, (∀ i, LineCheck i x y) → A x + A y = A (x + y))
    (hfail :
      Probability.avg (fun x => Probability.avg (fun y =>
        failureCount (fun i p => LineCheck i x p) y)) ≤ δ) :
    1 - δ ≤ blrAcceptanceF2 A := by
  have hmass :=
    nestedTargetMass_ge_one_sub_failureCountMass
      LineCheck (fun x y => A x + A y = A (x + y)) hpoint
  unfold blrAcceptanceF2
  nlinarith

/--
Three-line-check BLR bound: if each of the three line checks fails with mass at most `ε`, then
BLR acceptance is at least `1 - 3ε`.
-/
theorem blrAcceptance_ge_one_sub_three_mul_of_three_line_checks
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]
    (A : X → F2)
    (LineCheck : Fin 3 → X → X → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    {ε : ℝ}
    (hpoint :
      ∀ x y, (∀ i, LineCheck i x y) → A x + A y = A (x + y))
    (hfail :
      ∀ i : Fin 3,
        Probability.avg (fun x => Probability.avg (fun y =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε) :
    1 - 3 * ε ≤ blrAcceptanceF2 A := by
  have hsum :
      Probability.avg (fun x => Probability.avg (fun y =>
        failureCount (fun i p => LineCheck i x p) y)) ≤ 3 * ε := by
    unfold failureCount
    calc
      Probability.avg (fun x => Probability.avg (fun y =>
        ∑ i : Fin 3, if LineCheck i x y then (0 : ℝ) else 1))
          =
        ∑ i : Fin 3, Probability.avg (fun x => Probability.avg (fun y =>
          if LineCheck i x y then (0 : ℝ) else 1)) := by
          exact nestedAvg_sum
            (fun i x y => if LineCheck i x y then (0 : ℝ) else 1)
      _ ≤ ∑ _i : Fin 3, ε := by
          exact Finset.sum_le_sum (fun i _hi => hfail i)
      _ = 3 * ε := by
          norm_num [Fin.sum_univ_three]
  exact blrAcceptance_ge_one_sub_of_lineCheckFailureMass
    A LineCheck hpoint hsum

section PlaneMass

/--
If four checks certify that a plane is explained and their total failure mass is at most `δ`,
then the explained-plane mass is at least `1 - δ`.
-/
theorem planeExplainedMass_ge_one_sub_of_failureMass
    {Plane : Type*} [Fintype Plane] [Nonempty Plane]
    (Explained Line₁ Line₂ Close₁ Close₂ : Plane → Prop)
    [DecidablePred Explained] [DecidablePred Line₁] [DecidablePred Line₂]
    [DecidablePred Close₁] [DecidablePred Close₂]
    {δ : ℝ}
    (hpoint :
      ∀ P, Line₁ P → Line₂ P → Close₁ P → Close₂ P → Explained P)
    (hfail :
      Probability.avg (fun P =>
        (if Line₁ P then (0 : ℝ) else 1) +
          (if Line₂ P then (0 : ℝ) else 1) +
          (if Close₁ P then (0 : ℝ) else 1) +
          (if Close₂ P then (0 : ℝ) else 1)) ≤ δ) :
    1 - δ ≤ Probability.avg (fun P => if Explained P then (1 : ℝ) else 0) := by
  have hpointwise :
      ∀ P,
        1 -
          ((if Line₁ P then (0 : ℝ) else 1) +
            (if Line₂ P then (0 : ℝ) else 1) +
            (if Close₁ P then (0 : ℝ) else 1) +
            (if Close₂ P then (0 : ℝ) else 1)) ≤
          if Explained P then (1 : ℝ) else 0 := by
    intro P
    by_cases hL₁ : Line₁ P <;>
      by_cases hL₂ : Line₂ P <;>
      by_cases hC₁ : Close₁ P <;>
      by_cases hC₂ : Close₂ P
    · have hE : Explained P := hpoint P hL₁ hL₂ hC₁ hC₂
      simp [hL₁, hL₂, hC₁, hC₂, hE]
    all_goals
      have hE_nonneg : 0 ≤ if Explained P then (1 : ℝ) else 0 := by
        by_cases hE : Explained P <;> simp [hE]
      simp [hL₁, hL₂, hC₁, hC₂]
      linarith
  have hmass :
      1 -
        Probability.avg (fun P =>
          (if Line₁ P then (0 : ℝ) else 1) +
            (if Line₂ P then (0 : ℝ) else 1) +
            (if Close₁ P then (0 : ℝ) else 1) +
            (if Close₂ P then (0 : ℝ) else 1)) ≤
        Probability.avg (fun P => if Explained P then (1 : ℝ) else 0) := by
    have hle :
        Probability.avg (fun P =>
          1 -
            ((if Line₁ P then (0 : ℝ) else 1) +
              (if Line₂ P then (0 : ℝ) else 1) +
              (if Close₁ P then (0 : ℝ) else 1) +
              (if Close₂ P then (0 : ℝ) else 1))) ≤
          Probability.avg (fun P => if Explained P then (1 : ℝ) else 0) :=
      finiteAvg_le_of_forall_le hpointwise
    rw [finiteAvg_one_sub] at hle
    exact hle
  nlinarith

/--
The union bound of the planar base case: two line-incidence failures of mass at most `ε` and two
BLR-closeness failures of mass at most `δ` imply explained mass at least `1 - (2ε + 2δ)`.
-/
theorem planeExplainedMass_ge_one_sub_two_line_two_close
    {Plane : Type*} [Fintype Plane] [Nonempty Plane]
    (Explained Line₁ Line₂ Close₁ Close₂ : Plane → Prop)
    [DecidablePred Explained] [DecidablePred Line₁] [DecidablePred Line₂]
    [DecidablePred Close₁] [DecidablePred Close₂]
    {ε δ : ℝ}
    (hpoint :
      ∀ P, Line₁ P → Line₂ P → Close₁ P → Close₂ P → Explained P)
    (hLine₁ :
      Probability.avg (fun P => if Line₁ P then (0 : ℝ) else 1) ≤ ε)
    (hLine₂ :
      Probability.avg (fun P => if Line₂ P then (0 : ℝ) else 1) ≤ ε)
    (hClose₁ :
      Probability.avg (fun P => if Close₁ P then (0 : ℝ) else 1) ≤ δ)
    (hClose₂ :
      Probability.avg (fun P => if Close₂ P then (0 : ℝ) else 1) ≤ δ) :
    1 - (2 * ε + 2 * δ) ≤
      Probability.avg (fun P => if Explained P then (1 : ℝ) else 0) := by
  have hfail :
      Probability.avg (fun P =>
        (if Line₁ P then (0 : ℝ) else 1) +
          (if Line₂ P then (0 : ℝ) else 1) +
          (if Close₁ P then (0 : ℝ) else 1) +
          (if Close₂ P then (0 : ℝ) else 1)) ≤
        2 * ε + 2 * δ := by
    rw [finiteAvg_add, finiteAvg_add, finiteAvg_add]
    nlinarith
  exact planeExplainedMass_ge_one_sub_of_failureMass
    Explained Line₁ Line₂ Close₁ Close₂ hpoint hfail

/-- Specialization of `planeExplainedMass_ge_one_sub_two_line_two_close` with BLR closeness error
`3ε`, giving `1 - 8ε`. -/
theorem planeExplainedMass_ge_one_sub_eight_mul
    {Plane : Type*} [Fintype Plane] [Nonempty Plane]
    (Explained Line₁ Line₂ Close₁ Close₂ : Plane → Prop)
    [DecidablePred Explained] [DecidablePred Line₁] [DecidablePred Line₂]
    [DecidablePred Close₁] [DecidablePred Close₂]
    {ε : ℝ}
    (hpoint :
      ∀ P, Line₁ P → Line₂ P → Close₁ P → Close₂ P → Explained P)
    (hLine₁ :
      Probability.avg (fun P => if Line₁ P then (0 : ℝ) else 1) ≤ ε)
    (hLine₂ :
      Probability.avg (fun P => if Line₂ P then (0 : ℝ) else 1) ≤ ε)
    (hClose₁ :
      Probability.avg (fun P => if Close₁ P then (0 : ℝ) else 1) ≤ 3 * ε)
    (hClose₂ :
      Probability.avg (fun P => if Close₂ P then (0 : ℝ) else 1) ≤ 3 * ε) :
    1 - 8 * ε ≤ Probability.avg (fun P => if Explained P then (1 : ℝ) else 0) := by
  have h :=
    planeExplainedMass_ge_one_sub_two_line_two_close
      Explained Line₁ Line₂ Close₁ Close₂ hpoint hLine₁ hLine₂ hClose₁ hClose₂
  nlinarith

end PlaneMass

end GrassmannAgreement

end

end
end UniqueGames
