import Grassmann.Affine.FiniteDifference.FullTest
import Grassmann.Affine.RobustSoundness.BaseCase

/-!
# Robust base case for the full finite-difference sampler

`Grassmann.Affine.RobustSoundness.BaseCase` proves the degree-zero robust base case for the pair
sampler `(x, y)`. This file identifies that sampler with the full derivative sampler at `d = 0`
(a base point and one direction), so the base case is stated for the same sampler as the
higher-degree finite-difference test.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

/-- A one-direction full derivative sample is equivalently an ordered pair of endpoints. -/
def fullDerivativeZeroPairEquiv [AddCommGroup V] :
    FullDerivativeSample V 0 ≃ V × V where
  toFun sample := (sample.1, sample.1 + sample.2 0)
  invFun pair := (pair.1, fun _ : Fin 1 => pair.2 - pair.1)
  left_inv sample := by
    rcases sample with ⟨x, dirs⟩
    ext i
    · rfl
    · fin_cases i
      simp
  right_inv pair := by
    ext <;> simp

/--
Pointwise equivalence between the full one-direction rejection event and the pair-sampler first
derivative rejection event.
-/
theorem fullDerivativeReject_zero_iff_pairReject
    [AddCommGroup V] [Ring K]
    (f : V → K) (sample : FullDerivativeSample V 0) :
    fullDerivativeReject (d := 0) f sample ↔
      SampleDerivativeReject f pairBase pairDirection (fullDerivativeZeroPairEquiv sample) := by
  rw [fullDerivativeReject_iff, alternatingCubeSum_fin_one_ne_zero_iff]
  rw [sampleDerivativeReject_pair_iff]
  rfl

/--
The full `d = 0` finite-difference rejection probability equals the pair-sampler first derivative
rejection probability.
-/
theorem fullDerivativeReject_zero_eventProb_eq_pairReject
    [Fintype V] [AddCommGroup V] [Ring K] (f : V → K) :
    Probability.eventProb (fullDerivativeReject (d := 0) f) =
      Probability.eventProb (SampleDerivativeReject f pairBase pairDirection) := by
  exact Probability.eventProb_equiv
    (fullDerivativeZeroPairEquiv (V := V))
    (fullDerivativeReject (d := 0) f)
    (SampleDerivativeReject f pairBase pairDirection)
    (fullDerivativeReject_zero_iff_pairReject f)

/--
Degree-zero robust finite-difference theorem for the full sampler: if the one-direction full test
rejects `f` with probability at most `ε`, then `f` is `ε`-close to a function of finite-difference
degree zero.
-/
theorem exists_degreeLE_zero_close_of_fullDerivativeReject_zero_le
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) {ε : ℝ}
    (hderiv : Probability.eventProb (fullDerivativeReject (d := 0) f) ≤ ε) :
    ∃ g : V → K,
      DegreeLE 0 g ∧ Probability.eventProb (fun x : V => f x ≠ g x) ≤ ε := by
  apply exists_degreeLE_zero_close_of_firstDerivativeReject_le f
  rw [← fullDerivativeReject_zero_eventProb_eq_pairReject f]
  exact hderiv

end FiniteDifference

end

end Grassmann.Affine
