import PCP.DHK.SubspaceAgreement.LinearFunctionalCount

/-!
# Random fillers for the Hadamard linearity test: the union bound

Proposition C.1 of Moshkovitz–Raz (MR), used by Dinur–Harsha–Kindler (DHK) in the analysis of
the Hadamard linearity test, chooses a random filler word and uses a Chernoff bound plus a union
bound over all linear functions. This file proves the probabilistic-method and union-bound
part: a uniformly random word agrees with each fixed word with expected probability `1 / |F|`,
and if the per-candidate tail probabilities sum to less than one then a filler word with
agreement at most `θ` with every linear function exists. The per-candidate tail estimate is a
hypothesis here; it is proved in `PCP.DHK.Filler.Exponential` and `PCP.DHK.Filler.HoeffdingMGF`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {Sample ι : Type*}

@[simp]
theorem eventProb_true {Sample : Type*} [Fintype Sample] [Nonempty Sample] :
    eventProb (fun _ : Sample => True) = 1 := by
  classical
  unfold eventProb Probability.avg
  have hcard : (Fintype.card Sample : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/--
Finite probabilistic method: if the sum of the bad-event probabilities is
less than one, then some sample avoids every bad event.
-/
theorem exists_forall_not_bad_of_sum_eventProb_lt_one
    [Fintype Sample] [Nonempty Sample] [Fintype ι]
    (Bad : ι → Sample → Prop)
    (hbad : (∑ i : ι, eventProb (Bad i)) < 1) :
    ∃ sample : Sample, ∀ i : ι, ¬ Bad i sample := by
  classical
  by_contra hnone
  have hcover : ∀ sample : Sample, ∃ i : ι, Bad i sample := by
    intro sample
    by_contra hsample
    exact hnone ⟨sample, fun i hbad_i => hsample ⟨i, hbad_i⟩⟩
  have heq :
      (fun sample : Sample => ∃ i : ι, Bad i sample) =
        (fun _sample : Sample => True) := by
    funext sample
    apply propext
    constructor
    · intro _h
      trivial
    · intro _h
      exact hcover sample
  have hprob :
      eventProb (fun sample : Sample => ∃ i : ι, Bad i sample) = 1 := by
    rw [heq, eventProb_true]
  have hunion :
      eventProb (fun sample : Sample => ∃ i : ι, Bad i sample) ≤
        ∑ i : ι, eventProb (Bad i) :=
    eventProb_exists_le_sum Bad
  linarith

/-- A filler word for the Hadamard ambient space. -/
abbrev HadamardFillerWord (F : Type*) (m : ℕ) := HadAmbient F m → F

section RandomFunctionMarginals

variable {V F : Type*}

/--
The equivalence `(V → F) ≃ F × ({y // y ≠ x} → F)` splitting a function into its value at `x`
and its restriction to the complement of `x`.
-/
def functionEvalEquiv [DecidableEq V] (x : V) :
    (V → F) ≃ F × ({y : V // y ≠ x} → F) where
  toFun f := (f x, fun y => f y.1)
  invFun p y := if h : y = x then p.1 else p.2 ⟨y, h⟩
  left_inv f := by
    funext y
    by_cases hy : y = x
    · simp [hy]
    · simp [hy]
  right_inv p := by
    cases p with
    | mk a rest =>
      apply Prod.ext
      · simp
      · funext y
        simp [y.2]

/-- The first-coordinate marginal of a finite product is uniform. -/
theorem eventProb_prod_first_eq_value
    [Fintype F] [DecidableEq F] [Fintype V] [Nonempty V] (a₀ : F) :
    eventProb (fun sample : F × V => sample.1 = a₀) =
      1 / (Fintype.card F : ℝ) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  have hfiber :
      Probability.avg (fun a : F => eventProb (fun _v : V => a = a₀)) =
        eventProb (fun a : F => a = a₀) := by
    unfold eventProb
    apply Probability.avg_eq_of_const
    intro a
    by_cases ha : a = a₀
    · unfold Probability.avg
      have hcard : (Fintype.card V : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      simp [ha, Finset.sum_const, nsmul_eq_mul, hcard]
    · simp [ha, Probability.avg]
  rw [hfiber]
  exact eventProb_singleton_eq_inv_card a₀

/--
For a uniformly random function `f : V → F`, the value `f x` is uniform on `F`: it equals `a₀`
with probability `1 / |F|`.
-/
theorem randomFunction_eval_eventProb
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Nonempty F]
    (x : V) (a₀ : F) :
    eventProb (fun f : V → F => f x = a₀) =
      1 / (Fintype.card F : ℝ) := by
  classical
  have : Nonempty ({y : V // y ≠ x} → F) := inferInstance
  refine (eventProb_equiv (functionEvalEquiv (V := V) (F := F) x)
    (fun f : V → F => f x = a₀)
    (fun p : F × ({y : V // y ≠ x} → F) => p.1 = a₀) ?_).trans ?_
  · intro f
    rfl
  · exact eventProb_prod_first_eq_value
      (F := F) (V := {y : V // y ≠ x} → F) a₀

/--
The expected agreement of a uniformly random word with any fixed target word
is exactly `1 / |F|`.
-/
theorem randomFunction_agreement_avg_eq_inv_card
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype F] [DecidableEq F] [Nonempty F]
    (target : V → F) :
    Probability.avg (fun filler : V → F =>
      eventProb (fun x : V => filler x = target x)) =
        1 / (Fintype.card F : ℝ) := by
  classical
  let E : (V → F) × V → Prop := fun sample => sample.1 sample.2 = target sample.2
  have hright :
      eventProb E =
        Probability.avg (fun filler : V → F =>
          eventProb (fun x : V => filler x = target x)) := by
    simpa [E] using eventProb_prod_eq_avg_right (A := V → F) (B := V) E
  have hleft :
      eventProb E =
        Probability.avg (fun x : V =>
          eventProb (fun filler : V → F => filler x = target x)) := by
    simpa [E] using eventProb_prod_eq_avg_left (A := V → F) (B := V) E
  calc
    Probability.avg (fun filler : V → F =>
        eventProb (fun x : V => filler x = target x))
        = eventProb E := hright.symm
    _ = Probability.avg (fun x : V =>
          eventProb (fun filler : V → F => filler x = target x)) := hleft
    _ = 1 / (Fintype.card F : ℝ) := by
          have hconst :
              Probability.avg (fun x : V =>
                eventProb (fun filler : V → F => filler x = target x)) =
                  Probability.avg (fun _x : V => 1 / (Fintype.card F : ℝ)) := by
            apply Probability.avg_eq_of_const
            intro x
            exact randomFunction_eval_eventProb x (target x)
          rw [hconst]
          unfold Probability.avg
          have hcard : (Fintype.card V : ℝ) ≠ 0 := by
            exact_mod_cast Fintype.card_ne_zero
          simp [Finset.sum_const, nsmul_eq_mul, hcard]

/--
For a uniformly random Hadamard filler word, the expected agreement with a
fixed global linear candidate is exactly `1 / |F|`.
-/
theorem randomFiller_linearAgreement_avg_eq_inv_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (L : HadAmbient F m →ₗ[F] F) :
    Probability.avg (fun filler : HadamardFillerWord F m =>
      linearAgreementProb filler L) =
        1 / (Fintype.card F : ℝ) := by
  exact randomFunction_agreement_avg_eq_inv_card
    (V := HadAmbient F m) (F := F) (fun x => L x)

end RandomFunctionMarginals

/--
If the probabilities, over a uniformly random filler word, that its agreement with a linear
function `L` exceeds `θ` sum over all `L` to less than one, then there is a filler word with
agreement at most `θ` with every linear function.
-/
theorem exists_hadamardFillerData_of_bad_sum_lt_one
    {F : Type*} [Field F] [Fintype F] {m : ℕ}
    [Fintype (HadamardFillerWord F m)] [Nonempty (HadamardFillerWord F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    {θ : ℝ}
    (hbad :
      (∑ L : HadAmbient F m →ₗ[F] F,
        eventProb (fun filler : HadamardFillerWord F m =>
          θ < linearAgreementProb filler L)) < 1) :
    ∃ Fill : HadamardFillerData F m, Fill.agreementBound = θ := by
  classical
  rcases exists_forall_not_bad_of_sum_eventProb_lt_one
      (Sample := HadamardFillerWord F m)
      (ι := HadAmbient F m →ₗ[F] F)
      (fun L filler => θ < linearAgreementProb filler L)
      hbad with ⟨filler, hfiller⟩
  refine ⟨{ filler := filler
            agreementBound := θ
            agreement_le := ?_ }, rfl⟩
  intro L
  exact not_lt.mp (hfiller L)

/--
If for every linear function the probability that a random filler word agrees with it on more
than a `θ` fraction is at most `η`, and (number of linear functions) `· η < 1`, then there is a
filler word with agreement at most `θ` with every linear function.
-/
theorem exists_hadamardFillerData_of_uniform_bad_bound
    {F : Type*} [Field F] [Fintype F] {m : ℕ}
    [Fintype (HadamardFillerWord F m)] [Nonempty (HadamardFillerWord F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    {θ η : ℝ}
    (hbad :
      ∀ L : HadAmbient F m →ₗ[F] F,
        eventProb (fun filler : HadamardFillerWord F m =>
          θ < linearAgreementProb filler L) ≤ η)
    (hbudget : (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) * η < 1) :
    ∃ Fill : HadamardFillerData F m, Fill.agreementBound = θ := by
  classical
  refine exists_hadamardFillerData_of_bad_sum_lt_one (F := F) (m := m) ?_
  have hsum :
      (∑ L : HadAmbient F m →ₗ[F] F,
        eventProb (fun filler : HadamardFillerWord F m =>
          θ < linearAgreementProb filler L)) ≤
        ∑ _L : HadAmbient F m →ₗ[F] F, η := by
    exact Finset.sum_le_sum fun L _hL => hbad L
  have hconst :
      (∑ _L : HadAmbient F m →ₗ[F] F, η) =
        (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) * η := by
    simp [Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans_lt (by simpa [hconst] using hbudget)

/--
`exists_hadamardFillerData_of_uniform_bad_bound` with the number of linear functions written as
`|F|^m`.
-/
theorem exists_hadamardFillerData_of_uniform_bad_bound_field_pow
    {F : Type*} [Field F] [Fintype F] {m : ℕ}
    [Fintype (HadamardFillerWord F m)] [Nonempty (HadamardFillerWord F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    {θ η : ℝ}
    (hbad :
      ∀ L : HadAmbient F m →ₗ[F] F,
        eventProb (fun filler : HadamardFillerWord F m =>
          θ < linearAgreementProb filler L) ≤ η)
    (hbudget : ((Fintype.card F ^ m : ℕ) : ℝ) * η < 1) :
    ∃ Fill : HadamardFillerData F m, Fill.agreementBound = θ := by
  refine exists_hadamardFillerData_of_uniform_bad_bound
    (F := F) (m := m) hbad ?_
  rw [card_linearFunctional_eq_field_pow (F := F) (m := m)]
  exact hbudget

end HadLintest

end

end PCP.DHK
