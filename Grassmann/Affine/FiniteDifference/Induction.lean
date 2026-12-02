import Grassmann.Affine.FiniteDifference.Derivative
import Grassmann.Affine.Plurality.Basic
import PCP.Composition.Soundness

/-!
# Splitting the last direction of a finite-difference sample

The sampling identity behind the induction step of the robust Reed–Muller theorem. A
`(d + 2)`-fold derivative sample for `f` splits into a direction `h` and a `(d + 1)`-fold sample for
the additive derivative `D_h f`, and the two tests reject together. Hence the `(d + 2)`-fold
rejection probability of `f` is the average over `h` of the `(d + 1)`-fold rejection probability of
`D_h f` (`derivativeReject_eventProb_eq_avg_additiveDerivative`), and by Markov's inequality few
directions `h` have a badly rejected derivative
(`derivativeDirection_bad_eventProb_le_of_derivativeReject`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- A sample of the `(d + 1)`-fold test for a fixed derivative `D_h f`: a base point and `d + 1`
directions. -/
abbrev DerivativeFiberSample (V : Type*) (d : ℕ) :=
  V × (Fin (d + 1) → V)

/-- A sample of the `(d + 2)`-fold test, written as a `(d + 1)`-fold sample and a last direction
`h`. -/
abbrev DerivativeInductionSample (V : Type*) (d : ℕ) :=
  DerivativeFiberSample V d × V

/-- Base point of a derivative fiber sample. -/
def derivativeFiberBase (sample : DerivativeFiberSample V d) : V :=
  sample.1

/-- Directions of a derivative fiber sample. -/
def derivativeFiberDirs (sample : DerivativeFiberSample V d) : Fin (d + 1) → V :=
  sample.2

/-- Base point of the corresponding full `(d+2)`-fold derivative sample. -/
def derivativeInductionBase (sample : DerivativeInductionSample V d) : V :=
  sample.1.1

/-- Directions of the corresponding full `(d+2)`-fold derivative sample. -/
def derivativeInductionDirs (sample : DerivativeInductionSample V d) :
    Fin ((d + 1) + 1) → V :=
  Fin.snoc (α := fun _ => V) sample.1.2 sample.2

/-- The `(d + 1)`-fold finite-difference test rejects the derivative `D_h f` on `sample`. -/
def derivativeFiberReject [AddCommMonoid V] [Ring K]
    (f : V → K) (h : V) (sample : DerivativeFiberSample V d) : Prop :=
  SampleDerivativeReject
    (V := V) (K := K) (Sample := DerivativeFiberSample V d) (r := d + 1)
    (additiveDerivative f h)
    (derivativeFiberBase (d := d))
    (derivativeFiberDirs (d := d))
    sample

/-- The `(d + 2)`-fold finite-difference test rejects `f` on the cube whose last direction is the
split-off direction `h`. -/
def derivativeInductionReject [AddCommMonoid V] [Ring K]
    (f : V → K) (sample : DerivativeInductionSample V d) : Prop :=
  SampleDerivativeReject
    (V := V) (K := K) (Sample := DerivativeInductionSample V d) (r := (d + 1) + 1)
    f
    (derivativeInductionBase (d := d))
    (derivativeInductionDirs (d := d))
    sample

/--
The `(d + 1)`-fold test rejects `D_h f` on a sample exactly when the `(d + 2)`-fold test rejects `f`
on the same sample with `h` appended as the last direction.
-/
theorem sampleDerivativeReject_additiveDerivative_iff
    [AddCommMonoid V] [Ring K]
    (f : V → K) (h : V) (sample : DerivativeFiberSample V d) :
    derivativeFiberReject (d := d) f h sample ↔
      derivativeInductionReject (d := d) f (sample, h) := by
  unfold derivativeFiberReject derivativeInductionReject SampleDerivativeReject
    derivativeFiberBase derivativeFiberDirs derivativeInductionBase derivativeInductionDirs
  rw [← alternatingCubeSum_snoc_eq_additiveDerivative (f := f) (h := h)]

/--
For a fixed last direction `h`, the `(d + 2)`-fold test for `f` with that direction appended rejects
with the same probability as the `(d + 1)`-fold test for `D_h f`.
-/
theorem eventProb_fixedDirection_snocReject_eq_additiveDerivative
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (h : V) :
    Probability.eventProb
        (fun sample : DerivativeFiberSample V d =>
          derivativeInductionReject (d := d) f (sample, h)) =
      Probability.eventProb
        (derivativeFiberReject (d := d) f h) := by
  classical
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext sample
  have hiff := sampleDerivativeReject_additiveDerivative_iff
    (d := d) (f := f) (h := h) sample
  by_cases hre : derivativeFiberReject (d := d) f h sample
  · have hfull : derivativeInductionReject (d := d) f (sample, h) := hiff.1 hre
    simp [hre, hfull]
  · have hfull : ¬ derivativeInductionReject (d := d) f (sample, h) := by
      intro hbad
      exact hre (hiff.2 hbad)
    simp [hre, hfull]

/--
The `(d + 2)`-fold rejection probability for `f` is the average, over the last direction `h`, of the
`(d + 1)`-fold rejection probability for `D_h f`.
-/
theorem derivativeReject_eventProb_eq_avg_additiveDerivative
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) :
    Probability.eventProb (derivativeInductionReject (d := d) f) =
      Probability.avg
        (fun h : V =>
          Probability.eventProb (derivativeFiberReject (d := d) f h)) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_left]
  apply congrArg Probability.avg
  funext h
  exact eventProb_fixedDirection_snocReject_eq_additiveDerivative
    (d := d) (f := f) h

/--
Markov's inequality for the averaging identity: if the `(d + 2)`-fold test rejects `f` with
probability at most `δ` and `τ > 0`, then the directions `h` for which the `(d + 1)`-fold test
rejects `D_h f` with probability at least `τ` have density at most `δ / τ`.
-/
theorem derivativeDirection_bad_eventProb_le_of_derivativeReject
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    (f : V → K) {δ τ : ℝ} (hτ : 0 < τ)
    (hfull : Probability.eventProb (derivativeInductionReject (d := d) f) ≤ δ) :
    Probability.eventProb
        (fun h : V =>
          τ ≤ Probability.eventProb (derivativeFiberReject (d := d) f h)) ≤
      δ / τ := by
  apply Exactification.badView_eventProb_le_of_average_error
    (View := V) (Point := DerivativeFiberSample V d)
    (Bad := fun h : V =>
      τ ≤ Probability.eventProb (derivativeFiberReject (d := d) f h))
    (Err := fun h sample => derivativeFiberReject (d := d) f h sample)
    (threshold := τ) (ε := δ)
  · exact hτ
  · intro h hbad
    exact hbad
  · rw [← derivativeReject_eventProb_eq_avg_additiveDerivative (d := d) f]
    exact hfull

end FiniteDifference

end

end Grassmann.Affine
