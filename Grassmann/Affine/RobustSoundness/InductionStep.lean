import Grassmann.Affine.FiniteDifference.DegreeCode
import Grassmann.Affine.FiniteDifference.InductionSamples
import Grassmann.Affine.RobustSoundness.Interface

/-!
# Robust finite-difference induction step

The induction step of the robust finite-difference theorem, from degree `≤ d` to degree `≤ d + 1`.
If the `(d + 2)`-fold derivative test rejects `f` with probability at most `δ`, then by Markov's
inequality most directions `h` have additive derivative `D_h f` passing the `(d + 1)`-fold test
with rejection probability below `τ`; robust soundness at degree `d` approximates each such
`D_h f` by a degree-`≤ d` function. The resulting approximate derivative cocycle is made exact by
the degree-code distance theorem (`DegreeLECodeDistance`) and integrated to a degree-`≤ d + 1`
function close to `f`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

open scoped BigOperators

variable {V K : Type*} {d : ℕ}

/-- The direction `h` is bad: the `(d + 1)`-fold derivative test rejects the additive derivative
`D_h f` with probability at least `τ`. -/
def robustInductionBadDirection
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (τ : ℝ) (h : V) : Prop :=
  τ ≤ Probability.eventProb (fullDerivativeReject (d := d) (additiveDerivative f h))

/--
The robust-induction bad-direction event can be stated using the derivative
fiber sampler instead of the full sampler for the additive derivative.
-/
theorem robustInductionBadDirection_eventProb_eq_derivativeFiberReject
    [Fintype V] [AddCommMonoid V] [Ring K]
    (f : V → K) (τ : ℝ) :
    Probability.eventProb (robustInductionBadDirection (d := d) f τ) =
      Probability.eventProb (fun h : V =>
        τ ≤ Probability.eventProb (derivativeFiberReject (d := d) f h)) := by
  have hprob : ∀ h : V,
      Probability.eventProb (fullDerivativeReject (d := d) (additiveDerivative f h)) =
        Probability.eventProb (derivativeFiberReject (d := d) f h) := by
    intro h
    exact fullDerivativeReject_additiveDerivative_eventProb_eq_derivativeFiberReject
      (d := d) f h
  apply le_antisymm
  · apply Probability.eventProb_mono
    intro h hh
    unfold robustInductionBadDirection at hh
    rwa [hprob h] at hh
  · apply Probability.eventProb_mono
    intro h hh
    unfold robustInductionBadDirection
    rwa [hprob h]

/--
The degree-`≤ d` approximation of the additive derivative `D_h f` used in the induction: the
function supplied by `R` when the direction `h` is good, and `0` when it is bad.
-/
def robustInductionDerivativeCandidate
    [Fintype V] [AddCommGroup V] [Ring K]
    (R : RobustSoundness V K d) (f : V → K) (τ : ℝ) (h : V) : V → K :=
  by
    classical
    exact
      if hbad : robustInductionBadDirection (d := d) f τ h then
        fun _x : V => 0
      else
        Classical.choose
          (R.close_of_reject_le (additiveDerivative f h) τ
            (le_of_lt (lt_of_not_ge hbad)))

/-- For every direction `h`, the derivative candidate has degree `≤ d`. -/
theorem robustInductionDerivativeCandidate_degreeLE
    [Fintype V] [AddCommGroup V] [Ring K]
    (R : RobustSoundness V K d) (f : V → K) (τ : ℝ) :
    ∀ h : V, DegreeLE d (robustInductionDerivativeCandidate R f τ h) := by
  classical
  intro h
  unfold robustInductionDerivativeCandidate
  by_cases hbad : robustInductionBadDirection (d := d) f τ h
  · simp [hbad, degreeLE_zero]
  · have hspec := Classical.choose_spec
      (R.close_of_reject_le (additiveDerivative f h) τ
        (le_of_lt (lt_of_not_ge hbad)))
    simpa [hbad] using hspec.1

/-- Markov's inequality for the bad directions: if the `(d + 2)`-fold test rejects `f` with
probability at most `δ`, the bad directions have probability at most `δ / τ`. -/
theorem robustInductionBadDirection_eventProb_le
    [Fintype V] [Nonempty V] [AddCommGroup V] [Ring K]
    (f : V → K) {δ τ : ℝ} (hτ : 0 < τ)
    (hfull : Probability.eventProb (fullDerivativeReject (d := d + 1) f) ≤ δ) :
    Probability.eventProb (robustInductionBadDirection (d := d) f τ) ≤ δ / τ := by
  have hinduction :
      Probability.eventProb (derivativeInductionReject (d := d) f) ≤ δ := by
    rw [derivativeInductionReject_eventProb_eq_fullDerivativeReject_succ
      (d := d) f]
    exact hfull
  have hmarkov :=
    derivativeDirection_bad_eventProb_le_of_derivativeReject
      (d := d) f hτ hinduction
  rw [robustInductionBadDirection_eventProb_eq_derivativeFiberReject (d := d) f τ]
  exact hmarkov

/--
The derivative candidates approximate the additive derivatives: for a uniformly random pair
`(h, x)`, the candidate for `h` differs from `D_h f` at `x` with probability at most
`R.errorBound τ + δ / τ`.
-/
theorem robustInductionDerivativeCandidate_approx
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (R : RobustSoundness V K d) (f : V → K) {δ τ : ℝ}
    (hτ : 0 < τ) (hRτ : 0 ≤ R.errorBound τ)
    (hfull : Probability.eventProb (fullDerivativeReject (d := d + 1) f) ≤ δ) :
    Probability.eventProb
        (derivativeApproxSampleError f
          (robustInductionDerivativeCandidate R f τ)) ≤
      R.errorBound τ + δ / τ := by
  classical
  let Bad : V → Prop := robustInductionBadDirection (d := d) f τ
  let Q : V → V → K := robustInductionDerivativeCandidate R f τ
  have hbadProb : Probability.eventProb Bad ≤ δ / τ := by
    exact robustInductionBadDirection_eventProb_le (d := d) f hτ hfull
  have hfiber :
      ∀ h : V,
        Probability.eventProb (fun x : V => derivativeApproxSampleError f Q (h, x)) ≤
          R.errorBound τ + if Bad h then (1 : ℝ) else 0 := by
    intro h
    unfold Q robustInductionDerivativeCandidate
    by_cases hbad : Bad h
    · have hone :
          Probability.eventProb
              (fun x : V =>
                derivativeApproxSampleError f
                  (fun h =>
                    if hbad' : Bad h then
                      fun _x : V => 0
                    else
                      Classical.choose
                        (R.close_of_reject_le (additiveDerivative f h) τ
                          (le_of_lt (lt_of_not_ge hbad')))) (h, x)) ≤ 1 :=
        Probability.eventProb_le_one _
      have htarget : (1 : ℝ) ≤ R.errorBound τ + 1 := by
        nlinarith
      simpa [Bad, hbad] using hone.trans htarget
    · have hspec := Classical.choose_spec
        (R.close_of_reject_le (additiveDerivative f h) τ
          (le_of_lt (lt_of_not_ge hbad)))
      have hclose :
          Probability.eventProb
              (fun x : V =>
                additiveDerivative f h x ≠
                  Classical.choose
                    (R.close_of_reject_le (additiveDerivative f h) τ
                      (le_of_lt (lt_of_not_ge hbad))) x) ≤
            R.errorBound τ :=
        hspec.2
      have hfiber_close :
          Probability.eventProb
              (fun x : V =>
                derivativeApproxSampleError f
                  (fun h =>
                    if hbad' : Bad h then
                      fun _x : V => 0
                    else
                      Classical.choose
                        (R.close_of_reject_le (additiveDerivative f h) τ
                          (le_of_lt (lt_of_not_ge hbad')))) (h, x)) ≤
            R.errorBound τ := by
        simpa [Bad, hbad, derivativeApproxSampleError, derivativeApproxError,
          ne_comm] using hclose
      simpa [Bad, hbad] using hfiber_close
  have havg :
      Probability.eventProb (derivativeApproxSampleError f Q) =
        Probability.avg
          (fun h : V =>
            Probability.eventProb (fun x : V => derivativeApproxSampleError f Q (h, x))) := by
    rw [Probability.eventProb_prod_eq_avg_right]
  rw [havg]
  calc
    Probability.avg
        (fun h : V =>
          Probability.eventProb (fun x : V => derivativeApproxSampleError f Q (h, x)))
        ≤ Probability.avg (fun h : V => R.errorBound τ + if Bad h then (1 : ℝ) else 0) :=
          Probability.avg_le_avg' hfiber
    _ = R.errorBound τ + Probability.eventProb Bad := by
          have hcomm :
              (fun h : V => R.errorBound τ + if Bad h then (1 : ℝ) else 0) =
                (fun h : V => (if Bad h then (1 : ℝ) else 0) + R.errorBound τ) := by
            funext h
            ring
          rw [hcomm, Probability.avg_add_const]
          unfold Probability.eventProb
          ring
    _ ≤ R.errorBound τ + δ / τ := by
          nlinarith

/--
The induction step: let `τ > 0` with `R.errorBound τ ≥ 0`. If the `(d + 2)`-fold derivative test
rejects `f` with probability at most `δ`, then `f` is close to a function of degree `≤ d + 1`,
with error
`ε' + D.cocycleErrorBound (3ε')` where `ε' = R.errorBound τ + δ / τ`.
-/
theorem exists_degreeLE_succ_close_of_fullDerivativeReject_succ_le
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (R : RobustSoundness V K d) (D : DegreeLECodeDistance V K d)
    (f : V → K) {δ τ : ℝ}
    (hτ : 0 < τ) (hRτ : 0 ≤ R.errorBound τ)
    (hfull : Probability.eventProb (fullDerivativeReject (d := d + 1) f) ≤ δ) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤
          (R.errorBound τ + δ / τ) +
            DegreeLECodeDistance.cocycleErrorBound D
              (3 * (R.errorBound τ + δ / τ)) := by
  let Q : V → V → K := robustInductionDerivativeCandidate R f τ
  have hdeg : ∀ h : V, DegreeLE d (Q h) :=
    robustInductionDerivativeCandidate_degreeLE R f τ
  have happrox :
      Probability.eventProb (derivativeApproxSampleError f Q) ≤
        R.errorBound τ + δ / τ :=
    robustInductionDerivativeCandidate_approx R f hτ hRτ hfull
  exact DegreeLECodeDistance.exists_degreeLE_succ_close_of_derivativeApprox
    D f hdeg happrox

end FiniteDifference

end

end Grassmann.Affine
