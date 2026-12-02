import UniqueGames.GrassmannAgreement.Plane.DecodeF2

/-!
# BLR failure mass and line-check slack bounds

This file records the one-sided BLR sampler transfer: BLR failure is bounded by
the sum of three line-check failure
masses, and hence by any explicit slack comparison of those three masses to an incidence miss.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section BLRFailure

/-- BLR rejection/failure mass for a finite `F₂`-valued function. -/
def blrFailureMass {X : Type*} [AddCommGroup X] [Fintype X] (A : X → F2) : ℝ :=
  Probability.avg (fun x : X =>
    Probability.avg (fun y : X =>
      if A x + A y = A (x + y) then (0 : ℝ) else 1))

/-- Failure mass of one binary line check over the ordered BLR-pair sampler. -/
def lineCheckFailureMass {X : Type*} [Fintype X]
    (LineCheck : X → X → Prop) [∀ x y, Decidable (LineCheck x y)] : ℝ :=
  Probability.avg (fun x : X =>
    Probability.avg (fun y : X =>
      if LineCheck x y then (0 : ℝ) else 1))

/-- BLR failure is one minus BLR acceptance. -/
theorem blrFailureMass_eq_one_sub_acceptance
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X] (A : X → F2) :
    blrFailureMass A = 1 - blrAcceptanceF2 A := by
  classical
  unfold blrFailureMass blrAcceptanceF2
  calc
    Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          if A x + A y = A (x + y) then (0 : ℝ) else 1))
        =
      Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          1 - if A x + A y = A (x + y) then (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro x
        apply Probability.avg_eq_of_const
        intro y
        by_cases hxy : A x + A y = A (x + y) <;> simp [hxy]
    _ =
      1 -
        Probability.avg (fun x : X =>
          Probability.avg (fun y : X =>
            if A x + A y = A (x + y) then (1 : ℝ) else 0)) :=
        nestedAvg_one_sub _

/--
If three line checks certify BLR additivity whenever all pass, then BLR failure is bounded by
the sum of the three individual line-check failure masses.
-/
theorem blrFailure_le_threeLineCheckFailures
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]
    (A : X → F2)
    (LineCheck : Fin 3 → X → X → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    (hpoint :
      ∀ x y, (∀ i, LineCheck i x y) → A x + A y = A (x + y)) :
    blrFailureMass A ≤
      ∑ i : Fin 3, lineCheckFailureMass (LineCheck i) := by
  classical
  let δ : ℝ :=
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        failureCount (fun i p => LineCheck i x p) y))
  have haccept :
      1 - δ ≤ blrAcceptanceF2 A :=
    blrAcceptance_ge_one_sub_of_lineCheckFailureMass
      A LineCheck hpoint (by rfl)
  have hfailure : blrFailureMass A = 1 - blrAcceptanceF2 A :=
    blrFailureMass_eq_one_sub_acceptance A
  have hδ :
      δ = ∑ i : Fin 3, lineCheckFailureMass (LineCheck i) := by
    unfold δ lineCheckFailureMass failureCount
    exact nestedAvg_sum (fun i x y => if LineCheck i x y then (0 : ℝ) else 1)
  rw [hfailure]
  linarith

/--
Slack form of the BLR line-check transfer.  If each of the three line-check failure masses is
bounded by `Cᵢ * inc`, then BLR failure is bounded by `(C₁ + C₂ + C₃) * inc`.
-/
theorem blrFailure_le_lineIncidenceMiss_with_slack
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]
    (A : X → F2)
    (LineCheck : Fin 3 → X → X → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    {inc C₁ C₂ C₃ : ℝ}
    (hpoint :
      ∀ x y, (∀ i, LineCheck i x y) → A x + A y = A (x + y))
    (h₁ : lineCheckFailureMass (LineCheck 0) ≤ C₁ * inc)
    (h₂ : lineCheckFailureMass (LineCheck 1) ≤ C₂ * inc)
    (h₃ : lineCheckFailureMass (LineCheck 2) ≤ C₃ * inc) :
    blrFailureMass A ≤ (C₁ + C₂ + C₃) * inc := by
  classical
  have hmain := blrFailure_le_threeLineCheckFailures A LineCheck hpoint
  have hsum :
      ∑ i : Fin 3, lineCheckFailureMass (LineCheck i) ≤
        C₁ * inc + C₂ * inc + C₃ * inc := by
    rw [Fin.sum_univ_three]
    nlinarith
  nlinarith

end BLRFailure

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
