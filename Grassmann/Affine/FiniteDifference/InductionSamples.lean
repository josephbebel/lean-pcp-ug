import Grassmann.Affine.FiniteDifference.FullTest
import Grassmann.Affine.FiniteDifference.Induction

/-!
# Induction samples as full finite-difference samples

Appending the last direction identifies the induction samples of
`Grassmann.Affine.FiniteDifference.Induction` with samples of the full `(d + 2)`-cube test, and
the rejection events agree. Consequences: the induction test rejects with the same probability as
the full `(d + 2)`-cube test, and if it never rejects then every additive derivative `D_h f` has
finite-difference degree `≤ d` (`additiveDerivative_degreeLE_of_inductionReject_eventProb_eq_zero`).
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/--
The identification of induction samples `((x, dirs), h)` with full `(d + 2)`-cube samples
`(x, Fin.snoc dirs h)`.
-/
def derivativeInductionFullSampleEquiv :
    DerivativeInductionSample V d ≃ FullDerivativeSample V (d + 1) where
  toFun sample := (sample.1.1, Fin.snoc (α := fun _ => V) sample.1.2 sample.2)
  invFun sample := ((sample.1, Fin.init sample.2), sample.2 (Fin.last (d + 1)))
  left_inv sample := by
    rcases sample with ⟨⟨x, dirs⟩, h⟩
    ext
    · rfl
    · simp
    · simp
  right_inv sample := by
    rcases sample with ⟨x, dirs⟩
    simp

/--
The induction test rejects `f` on a sample exactly when the full `(d + 2)`-cube test rejects `f` on
the corresponding full sample.
-/
theorem derivativeInductionReject_iff_fullDerivativeReject
    [AddCommMonoid V] [Ring K]
    (f : V → K) (sample : DerivativeInductionSample V d) :
    derivativeInductionReject (d := d) f sample ↔
      fullDerivativeReject (d := d + 1) f
        (derivativeInductionFullSampleEquiv sample) := by
  rfl

/--
The induction test and the full `(d + 2)`-cube test reject `f` with the same probability.
-/
theorem derivativeInductionReject_eventProb_eq_fullDerivativeReject_succ
    [Fintype V] [AddCommMonoid V] [Ring K] (f : V → K) :
    Probability.eventProb (derivativeInductionReject (d := d) f) =
      Probability.eventProb (fullDerivativeReject (d := d + 1) f) := by
  exact Probability.eventProb_equiv
    (derivativeInductionFullSampleEquiv (V := V) (d := d))
    (derivativeInductionReject (d := d) f)
    (fullDerivativeReject (d := d + 1) f)
    (derivativeInductionReject_iff_fullDerivativeReject (d := d) f)

/--
The induction test rejects `f` with probability zero exactly when `f` has finite-difference degree
`≤ d + 1`.
-/
theorem derivativeInductionReject_eventProb_eq_zero_iff_degreeLE_succ
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    {f : V → K} :
    Probability.eventProb (derivativeInductionReject (d := d) f) = 0 ↔
      DegreeLE (d + 1) f := by
  rw [derivativeInductionReject_eventProb_eq_fullDerivativeReject_succ
    (d := d) f]
  exact fullDerivativeReject_eventProb_eq_zero_iff_degreeLE
    (d := d + 1) (f := f)

/--
The `(d + 1)`-fold test for `D_h f` on the fiber sample is the full `(d + 1)`-cube test for
`D_h f`.
-/
theorem derivativeFiberReject_iff_fullDerivativeReject_additiveDerivative
    [AddCommMonoid V] [Ring K]
    (f : V → K) (h : V) (sample : DerivativeFiberSample V d) :
    derivativeFiberReject (d := d) f h sample ↔
      fullDerivativeReject (d := d) (additiveDerivative f h) sample := by
  rfl

/--
The full `(d + 1)`-cube test for `D_h f` and the fiber test for `D_h f` reject with the same
probability.
-/
theorem fullDerivativeReject_additiveDerivative_eventProb_eq_derivativeFiberReject
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (h : V) :
    Probability.eventProb (fullDerivativeReject (d := d) (additiveDerivative f h)) =
      Probability.eventProb (derivativeFiberReject (d := d) f h) := by
  apply le_antisymm
  · apply Probability.eventProb_mono
    intro sample hs
    exact (derivativeFiberReject_iff_fullDerivativeReject_additiveDerivative
      (d := d) f h sample).2 hs
  · apply Probability.eventProb_mono
    intro sample hs
    exact (derivativeFiberReject_iff_fullDerivativeReject_additiveDerivative
      (d := d) f h sample).1 hs

/--
If the induction test rejects `f` with probability zero, then for every direction `h` the fiber test
for `D_h f` rejects with probability zero.
-/
theorem derivativeFiberReject_eventProb_eq_zero_of_inductionReject_eventProb_eq_zero
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    {f : V → K}
    (hzero : Probability.eventProb (derivativeInductionReject (d := d) f) = 0)
    (h : V) :
    Probability.eventProb (derivativeFiberReject (d := d) f h) = 0 := by
  rw [(Probability.eventProb_eq_zero_iff_forall_not
    (derivativeFiberReject (d := d) f h)).2]
  intro sample hreject
  have hnot :
      ¬ derivativeInductionReject (d := d) f (sample, h) :=
    (Probability.eventProb_eq_zero_iff_forall_not
      (derivativeInductionReject (d := d) f)).1 hzero (sample, h)
  exact hnot ((sampleDerivativeReject_additiveDerivative_iff
    (d := d) f h sample).1 hreject)

/--
If the induction test rejects `f` with probability zero, then every additive derivative `D_h f` has
finite-difference degree `≤ d`.
-/
theorem additiveDerivative_degreeLE_of_inductionReject_eventProb_eq_zero
    [Fintype V] [Nonempty V] [AddCommMonoid V] [Ring K]
    {f : V → K}
    (hzero : Probability.eventProb (derivativeInductionReject (d := d) f) = 0)
    (h : V) :
    DegreeLE d (additiveDerivative f h) := by
  have hfiber :
      Probability.eventProb (derivativeFiberReject (d := d) f h) = 0 :=
    derivativeFiberReject_eventProb_eq_zero_of_inductionReject_eventProb_eq_zero
      (d := d) hzero h
  have hfull :
      Probability.eventProb
          (fullDerivativeReject (d := d) (additiveDerivative f h)) = 0 := by
    rw [(Probability.eventProb_eq_zero_iff_forall_not
      (fullDerivativeReject (d := d) (additiveDerivative f h))).2]
    intro sample hreject
    have hnot :
        ¬ derivativeFiberReject (d := d) f h sample :=
      (Probability.eventProb_eq_zero_iff_forall_not
        (derivativeFiberReject (d := d) f h)).1 hfiber sample
    exact hnot ((derivativeFiberReject_iff_fullDerivativeReject_additiveDerivative
      (d := d) f h sample).2 hreject)
  exact degreeLE_of_fullDerivativeReject_eventProb_eq_zero hfull

end FiniteDifference

end

end Grassmann.Affine
