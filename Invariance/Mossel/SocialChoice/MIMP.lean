import Invariance.Mossel.GaussianThreshold.Predictability
import Invariance.Mossel.Regularization.Finite
import Invariance.Mossel.CorrelatedSpaces.MarkovOperator

/-!
# Majority Is Most Predictable from a two-function Gaussian bound

This file derives the "Majority Is Most Predictable" (MIMP) estimate of Section 7 of Mossel,
"Gaussian bounds for noise correlation of functions", from a two-function Majority Is Stablest
(MIST) type bound. A sign observable `F ∈ [-1,1]` corresponds to the `[0,1]`-valued indicator
`(1 + F)/2`, and `E[F G]` is an affine function of `E[((1+F)/2)((1+G)/2)]`. If that product
expectation is at most the Gaussian threshold value
`stabThrMax₂ (√ρ) μ ν = P[X ≤ Φ⁻¹(μ), Y ≤ Φ⁻¹(ν)]` (for `√ρ`-correlated standard Gaussians `X`,
`Y`) plus `ε/4`, then Sheppard's formula gives `E[F G] ≤ (2/π) arcsin √ρ + ε`.

## Main results

* `avg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound`: the balanced case.
* `hardSignMarkovPredictability_le_two_div_pi_arcsin_sqrt_of_indicator_bound`: for a correlated
  pair `(X, Y)` with Markov operator `T`, the bound `E|T f| ≤ (2/π) arcsin √ρ + ε`.
* `hardSignMarkovPredictability_le_of_pairIndicatorBound`: the same conclusion from the
  two-function Gaussian bound for all `[0,1]`-valued pairs.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*}

/-- The `[0,1]` indicator normalization `(1 + f)/2` of a `[-1,1]`-valued observable. -/
def signIndicator (f : Ω → ℝ) : Ω → ℝ :=
  fun ω : Ω => (1 + f ω) / 2

/-- The sign function with `sgn 0 = 1`, used in the paper's predictor `sgn(T f)`. -/
def hardSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

theorem hardSign_mem_Icc (t : ℝ) :
    -1 ≤ hardSign t ∧ hardSign t ≤ 1 := by
  unfold hardSign
  split <;> norm_num

theorem hardSign_mul_self_eq_abs (t : ℝ) :
    hardSign t * t = |t| := by
  unfold hardSign
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    rw [abs_of_nonneg ht]
    ring
  · rw [ite_eq_right ht]
    rw [abs_of_neg (lt_of_not_ge ht)]
    ring

/-- If `f ∈ [-1,1]`, then `(1+f)/2 ∈ [0,1]`. -/
theorem signIndicator_mem_Icc
    {f : Ω → ℝ} (hf : ∀ ω : Ω, -1 ≤ f ω ∧ f ω ≤ 1) :
    ∀ ω : Ω, 0 ≤ signIndicator f ω ∧ signIndicator f ω ≤ 1 := by
  intro ω
  constructor <;> unfold signIndicator <;> nlinarith [(hf ω).1, (hf ω).2]

variable [Fintype Ω]

/-- A balanced sign observable has indicator mean `1/2`. -/
theorem avg_signIndicator_eq_half_of_avg_eq_zero
    (p : FiniteProbabilityMass Ω) {f : Ω → ℝ}
    (hf : p.avg f = 0) :
    p.avg (signIndicator f) = 1 / 2 := by
  unfold signIndicator
  calc
    p.avg (fun ω : Ω => (1 + f ω) / 2)
        =
      (1 / 2 : ℝ) * p.avg (fun ω : Ω => 1 + f ω) := by
        have hpoint :
            (fun ω : Ω => (1 + f ω) / 2)
              =
            fun ω : Ω => (1 / 2 : ℝ) * (1 + f ω) := by
          funext ω
          ring
        rw [hpoint]
        rw [avg_const_mul]
    _ = (1 / 2 : ℝ) * (1 + p.avg f) := by
        rw [Probability.FiniteProbabilityMass.avg_add]
        rw [Probability.FiniteProbabilityMass.avg_const]
    _ = 1 / 2 := by
        rw [hf]
        ring

/-- Indicator normalization has mean `(1 + E[f]) / 2`. -/
theorem avg_signIndicator_eq_half_add_half_avg
    (p : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    p.avg (signIndicator f) = (1 + p.avg f) / 2 := by
  unfold signIndicator
  calc
    p.avg (fun ω : Ω => (1 + f ω) / 2)
        =
      (1 / 2 : ℝ) * p.avg (fun ω : Ω => 1 + f ω) := by
        have hpoint :
            (fun ω : Ω => (1 + f ω) / 2)
              =
            fun ω : Ω => (1 / 2 : ℝ) * (1 + f ω) := by
          funext ω
          ring
        rw [hpoint]
        rw [avg_const_mul]
    _ = (1 / 2 : ℝ) * (1 + p.avg f) := by
        rw [Probability.FiniteProbabilityMass.avg_add]
        rw [Probability.FiniteProbabilityMass.avg_const]
    _ = (1 + p.avg f) / 2 := by
        ring

/--
Balanced sign-product algebra:
`E[F G] = 4 E[((1+F)/2)((1+G)/2)] - 1`.
-/
theorem avg_mul_eq_four_avg_signIndicator_mul_sub_one
    (p : FiniteProbabilityMass Ω) {f g : Ω → ℝ}
    (hf : p.avg f = 0) (hg : p.avg g = 0) :
    p.avg (fun ω : Ω => f ω * g ω) =
      4 * p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω) - 1 := by
  have hpoint :
      (fun ω : Ω => signIndicator f ω * signIndicator g ω)
        =
      fun ω : Ω => (1 + f ω + g ω + f ω * g ω) / 4 := by
    funext ω
    unfold signIndicator
    ring
  rw [hpoint]
  calc
    p.avg (fun ω : Ω => f ω * g ω)
        =
      4 * ((1 / 4 : ℝ) *
        p.avg (fun ω : Ω => 1 + f ω + g ω + f ω * g ω)) - 1 := by
        rw [Probability.FiniteProbabilityMass.avg_add]
        rw [Probability.FiniteProbabilityMass.avg_add]
        rw [Probability.FiniteProbabilityMass.avg_add]
        rw [Probability.FiniteProbabilityMass.avg_const]
        rw [hf, hg]
        ring
    _ =
      4 * p.avg (fun ω : Ω => (1 + f ω + g ω + f ω * g ω) / 4) - 1 := by
        have hpoint' :
            (fun ω : Ω => (1 + f ω + g ω + f ω * g ω) / 4)
              =
            fun ω : Ω => (1 / 4 : ℝ) * (1 + f ω + g ω + f ω * g ω) := by
          funext ω
          ring
        rw [hpoint']
        rw [avg_const_mul]

/--
One-sided balanced sign-product algebra:
`E[F G] = 4 E[((1+F)/2)((1+G)/2)] - 2 E[(1+G)/2]` when `E[F]=0`.
-/
theorem avg_mul_eq_four_avg_signIndicator_mul_sub_two_avg_signIndicator_right
    (p : FiniteProbabilityMass Ω) {f g : Ω → ℝ}
    (hf : p.avg f = 0) :
    p.avg (fun ω : Ω => f ω * g ω) =
      4 * p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω) -
        2 * p.avg (signIndicator g) := by
  have hprod_point :
      (fun ω : Ω => signIndicator f ω * signIndicator g ω)
        =
      fun ω : Ω => (1 + f ω + g ω + f ω * g ω) / 4 := by
    funext ω
    unfold signIndicator
    ring
  have hprod_avg :
      p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω)
        =
      (1 / 4 : ℝ) * (1 + p.avg f + p.avg g +
        p.avg (fun ω : Ω => f ω * g ω)) := by
    rw [hprod_point]
    calc
      p.avg (fun ω : Ω => (1 + f ω + g ω + f ω * g ω) / 4)
          =
        (1 / 4 : ℝ) *
          p.avg (fun ω : Ω => 1 + f ω + g ω + f ω * g ω) := by
          have hpoint :
              (fun ω : Ω => (1 + f ω + g ω + f ω * g ω) / 4)
                =
              fun ω : Ω =>
                (1 / 4 : ℝ) * (1 + f ω + g ω + f ω * g ω) := by
            funext ω
            ring
          rw [hpoint]
          rw [avg_const_mul]
      _ = (1 / 4 : ℝ) * (1 + p.avg f + p.avg g +
          p.avg (fun ω : Ω => f ω * g ω)) := by
          rw [Probability.FiniteProbabilityMass.avg_add]
          rw [Probability.FiniteProbabilityMass.avg_add]
          rw [Probability.FiniteProbabilityMass.avg_add]
          rw [Probability.FiniteProbabilityMass.avg_const]
  have hg_indicator := avg_signIndicator_eq_half_add_half_avg p g
  rw [hprod_avg, hg_indicator, hf]
  ring

/--
MIMP from the indicator bound, balanced case: if `E f = E g = 0` and
`E[(1+f)/2 · (1+g)/2] ≤ stabThrMax₂ (√ρ) (1/2) (1/2) + ε/4` with `0 ≤ ρ < 1`, then
`E[f g] ≤ (2/π) arcsin √ρ + ε`.
-/
theorem avg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound
    (p : FiniteProbabilityMass Ω) {f g : Ω → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : p.avg f = 0) (hg : p.avg g = 0)
    (hbound :
      p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω)
        ≤ stabThrMax₂ (Real.sqrt ρ) (1 / 2) (1 / 2) + ε / 4) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  have hsqrt_lt_one : Real.sqrt ρ < 1 := by
    have hsq : Real.sqrt ρ ^ (2 : ℕ) = ρ := Real.sq_sqrt hρ0
    have hsqrt_nonneg : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
    nlinarith
  have hsqrt_range : -1 < Real.sqrt ρ ∧ Real.sqrt ρ < 1 := by
    exact ⟨by nlinarith [Real.sqrt_nonneg ρ], hsqrt_lt_one⟩
  have hcorr :=
    avg_mul_eq_four_avg_signIndicator_mul_sub_one p hf hg
  rw [hcorr]
  have hsheppard :=
    stabThrMax₂_half_half_eq_quarter_add_arcsin
      (ρ := Real.sqrt ρ) hsqrt_range
  calc
    4 * p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω) - 1
        ≤ 4 *
            (stabThrMax₂ (Real.sqrt ρ) (1 / 2) (1 / 2) + ε / 4) - 1 := by
          nlinarith
    _ = (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
          rw [hsheppard]
          have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hπ]
          ring

/--
MIMP from the indicator bound when only `f` is balanced: if `E f = 0`, `g ∈ [-1,1]` and
`E[(1+f)/2 · (1+g)/2] ≤ stabThrMax₂ (√ρ) (1/2) (E[(1+g)/2]) + ε/4`, then
`E[f g] ≤ (2/π) arcsin √ρ + ε`. This is the form needed for the predictor `sgn(T f)`, whose mean
is not fixed.
-/
theorem avg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound_unbalanced
    (p : FiniteProbabilityMass Ω) {f g : Ω → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : p.avg f = 0)
    (hgIcc : ∀ ω : Ω, -1 ≤ g ω ∧ g ω ≤ 1)
    (hbound :
      p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω)
        ≤ stabThrMax₂ (Real.sqrt ρ) (1 / 2) (p.avg (signIndicator g)) + ε / 4) :
    p.avg (fun ω : Ω => f ω * g ω)
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  have hsqrt_lt_one : Real.sqrt ρ < 1 := by
    have hsq : Real.sqrt ρ ^ (2 : ℕ) = ρ := Real.sq_sqrt hρ0
    have hsqrt_nonneg : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
    nlinarith
  have hg_indicator_Icc :
      ∀ ω : Ω, 0 ≤ signIndicator g ω ∧ signIndicator g ω ≤ 1 :=
    signIndicator_mem_Icc hgIcc
  have hν_nonneg : 0 ≤ p.avg (signIndicator g) :=
    Probability.FiniteProbabilityMass.avg_nonneg p
      (fun ω : Ω => (hg_indicator_Icc ω).1)
  have hν_le_one : p.avg (signIndicator g) ≤ 1 :=
    avg_le_const_of_pointwise p (fun ω : Ω => (hg_indicator_Icc ω).2)
  have hprofile :
      balancedPredictabilityProfile (Real.sqrt ρ) (p.avg (signIndicator g))
        ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) :=
    balancedPredictabilityProfile_le_arcsin
      (hρ0 := Real.sqrt_nonneg ρ) (hρ1 := hsqrt_lt_one)
      ⟨hν_nonneg, hν_le_one⟩
  rw [avg_mul_eq_four_avg_signIndicator_mul_sub_two_avg_signIndicator_right p hf]
  calc
    4 * p.avg (fun ω : Ω => signIndicator f ω * signIndicator g ω) -
        2 * p.avg (signIndicator g)
        ≤ 4 * (stabThrMax₂ (Real.sqrt ρ) (1 / 2) (p.avg (signIndicator g)) +
            ε / 4) - 2 * p.avg (signIndicator g) := by
          nlinarith
    _ = balancedPredictabilityProfile (Real.sqrt ρ) (p.avg (signIndicator g)) + ε := by
          rw [balancedPredictabilityProfile]
          ring
    _ ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
          linarith

section CorrelatedPair

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The observable `(x, y) ↦ g x` on `X × Y` induced by `g : X → ℝ`. -/
def pairLeftObservable (g : X → ℝ) : X × Y → ℝ :=
  fun p : X × Y => g p.1

/-- The observable `(x, y) ↦ f y` on `X × Y` induced by `f : Y → ℝ`. -/
def pairRightObservable (f : Y → ℝ) : X × Y → ℝ :=
  fun p : X × Y => f p.2

/--
MIMP on a correlated pair `(X, Y)`: if `E f(Y) = 0`, `g ∈ [-1,1]`, and the indicators of
`f(Y)` and `g(X)` satisfy the Gaussian threshold bound, then
`E[g(X) f(Y)] ≤ (2/π) arcsin √ρ + ε`.
-/
theorem pairAvg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound_unbalanced
    (p : FiniteProbabilityMass (X × Y)) {f : Y → ℝ} {g : X → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : (marginalRight p).avg f = 0)
    (hgIcc : ∀ x : X, -1 ≤ g x ∧ g x ≤ 1)
    (hbound :
      p.avg (fun xy : X × Y =>
          signIndicator (pairRightObservable f) xy *
            signIndicator (pairLeftObservable g) xy)
        ≤ stabThrMax₂ (Real.sqrt ρ) (1 / 2)
            (p.avg (signIndicator (pairLeftObservable g))) + ε / 4) :
    pairAvg p g f
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  have hf_lift : p.avg (pairRightObservable f) = 0 := by
    calc
      p.avg (pairRightObservable f)
          = (marginalRight p).avg f := by
          exact (marginalRight_avg p f).symm
      _ = 0 := hf
  have hg_lift :
      ∀ xy : X × Y,
        -1 ≤ pairLeftObservable g xy ∧ pairLeftObservable g xy ≤ 1 := by
    intro xy
    exact hgIcc xy.1
  have hmain :=
    avg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound_unbalanced
      p hρ0 hρ1 hf_lift hg_lift hbound
  have hcomm :
      p.avg (fun xy : X × Y =>
          pairRightObservable f xy * pairLeftObservable g xy)
        =
      pairAvg p g f := by
    unfold pairAvg
    refine congrArg (p.avg) ?_
    funext xy
    simp [pairLeftObservable, pairRightObservable]
    ring
  rw [hcomm] at hmain
  exact hmain

/--
Markov-operator form: under the hypotheses of
`pairAvg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound_unbalanced` (and every point of
`X` having positive mass), `E[g(X) · T f(X)] ≤ (2/π) arcsin √ρ + ε`, where `T` is the Markov
operator from `Y` to `X`.
-/
theorem markovPredictability_le_two_div_pi_arcsin_sqrt_of_indicator_bound
    (p : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft p).weight x ≠ 0)
    {f : Y → ℝ} {g : X → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : (marginalRight p).avg f = 0)
    (hgIcc : ∀ x : X, -1 ≤ g x ∧ g x ≤ 1)
    (hbound :
      p.avg (fun xy : X × Y =>
          signIndicator (pairRightObservable f) xy *
            signIndicator (pairLeftObservable g) xy)
        ≤ stabThrMax₂ (Real.sqrt ρ) (1 / 2)
            (p.avg (signIndicator (pairLeftObservable g))) + ε / 4) :
    (marginalLeft p).avg
        (fun x : X => g x * markovRightToLeft p f x)
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  rw [marginalLeft_avg_mul_markovRightToLeft p hleft g f]
  exact pairAvg_sign_mul_le_two_div_pi_arcsin_sqrt_of_indicator_bound_unbalanced
    p hρ0 hρ1 hf hgIcc hbound

/--
MIMP for the predictor `sgn(T f)`: since `E[|T f|] = E[sgn(T f) · T f]`, the indicator bound for
`f` and `sgn(T f)` gives `E[|T f|] ≤ (2/π) arcsin √ρ + ε`.
-/
theorem hardSignMarkovPredictability_le_two_div_pi_arcsin_sqrt_of_indicator_bound
    (p : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft p).weight x ≠ 0)
    {f : Y → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : (marginalRight p).avg f = 0)
    (hbound :
      p.avg (fun xy : X × Y =>
          signIndicator (pairRightObservable f) xy *
            signIndicator
              (pairLeftObservable
                (fun x : X => hardSign (markovRightToLeft p f x))) xy)
        ≤ stabThrMax₂ (Real.sqrt ρ) (1 / 2)
            (p.avg
              (signIndicator
                (pairLeftObservable
                  (fun x : X => hardSign (markovRightToLeft p f x))))) +
              ε / 4) :
    (marginalLeft p).avg (fun x : X => |markovRightToLeft p f x|)
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  have hpredIcc :
      ∀ x : X,
        -1 ≤ hardSign (markovRightToLeft p f x) ∧
          hardSign (markovRightToLeft p f x) ≤ 1 := by
    intro x
    exact hardSign_mem_Icc _
  have hmarkov :=
    markovPredictability_le_two_div_pi_arcsin_sqrt_of_indicator_bound
      p hleft hρ0 hρ1 hf hpredIcc hbound
  have habs :
      (marginalLeft p).avg
          (fun x : X =>
            hardSign (markovRightToLeft p f x) * markovRightToLeft p f x)
        =
      (marginalLeft p).avg (fun x : X => |markovRightToLeft p f x|) := by
    refine congrArg ((marginalLeft p).avg) ?_
    funext x
    exact hardSign_mul_self_eq_abs _
  rw [habs] at hmarkov
  exact hmarkov

/--
MIMP from the two-function MIST bound, on a finite correlated pair `(X, Y)` in which every point
of `X` has positive mass, with `0 ≤ ρ < 1`: suppose every pair of `[0,1]`-valued functions `u` on
`Y` and `v` on `X` satisfies `E[v(X) u(Y)] ≤ stabThrMax₂ (√ρ) (E u) (E v) + ε/4`. Then every
`f : Y → [-1,1]` with `E f = 0` satisfies `E[|T f|] ≤ (2/π) arcsin √ρ + ε`.
-/
theorem hardSignMarkovPredictability_le_of_pairIndicatorBound
    (p : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft p).weight x ≠ 0)
    {f : Y → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf_center : (marginalRight p).avg f = 0)
    (hfIcc : ∀ y : Y, -1 ≤ f y ∧ f y ≤ 1)
    (hTwo :
      ∀ (u : Y → ℝ) (v : X → ℝ),
        (∀ y : Y, 0 ≤ u y ∧ u y ≤ 1) →
        (∀ x : X, 0 ≤ v x ∧ v x ≤ 1) →
        pairAvg p v u
          ≤ stabThrMax₂ (Real.sqrt ρ)
              ((marginalRight p).avg u) ((marginalLeft p).avg v) + ε / 4) :
    (marginalLeft p).avg (fun x : X => |markovRightToLeft p f x|)
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  let pred : X → ℝ := fun x : X => hardSign (markovRightToLeft p f x)
  have hf_indicator_Icc :
      ∀ y : Y, 0 ≤ signIndicator f y ∧ signIndicator f y ≤ 1 :=
    signIndicator_mem_Icc hfIcc
  have hpred_sign_Icc : ∀ x : X, -1 ≤ pred x ∧ pred x ≤ 1 := by
    intro x
    exact hardSign_mem_Icc _
  have hpred_indicator_Icc :
      ∀ x : X, 0 ≤ signIndicator pred x ∧ signIndicator pred x ≤ 1 :=
    signIndicator_mem_Icc hpred_sign_Icc
  have hf_indicator_mean :
      (marginalRight p).avg (signIndicator f) = 1 / 2 :=
    avg_signIndicator_eq_half_of_avg_eq_zero (marginalRight p) hf_center
  have hpred_lift_mean :
      (marginalLeft p).avg (signIndicator pred)
        =
      p.avg (signIndicator (pairLeftObservable pred)) := by
    calc
      (marginalLeft p).avg (signIndicator pred)
          = p.avg (fun xy : X × Y => signIndicator pred xy.1) := by
          exact marginalLeft_avg p (signIndicator pred)
      _ = p.avg (signIndicator (pairLeftObservable pred)) := by
          refine congrArg (p.avg) ?_
          funext xy
          simp [pairLeftObservable, signIndicator]
  have hproduct_lift :
      p.avg (fun xy : X × Y =>
          signIndicator (pairRightObservable f) xy *
            signIndicator (pairLeftObservable pred) xy)
        =
      pairAvg p (signIndicator pred) (signIndicator f) := by
    unfold pairAvg
    refine congrArg (p.avg) ?_
    funext xy
    simp [pairLeftObservable, pairRightObservable, signIndicator]
    ring
  have hpair :=
    hTwo (signIndicator f) (signIndicator pred)
      hf_indicator_Icc hpred_indicator_Icc
  have hbound :
      p.avg (fun xy : X × Y =>
          signIndicator (pairRightObservable f) xy *
            signIndicator (pairLeftObservable pred) xy)
        ≤ stabThrMax₂ (Real.sqrt ρ) (1 / 2)
            (p.avg (signIndicator (pairLeftObservable pred))) + ε / 4 := by
    calc
      p.avg (fun xy : X × Y =>
          signIndicator (pairRightObservable f) xy *
            signIndicator (pairLeftObservable pred) xy)
          = pairAvg p (signIndicator pred) (signIndicator f) := hproduct_lift
      _ ≤ stabThrMax₂ (Real.sqrt ρ)
            ((marginalRight p).avg (signIndicator f))
            ((marginalLeft p).avg (signIndicator pred)) + ε / 4 := hpair
      _ = stabThrMax₂ (Real.sqrt ρ) (1 / 2)
            (p.avg (signIndicator (pairLeftObservable pred))) + ε / 4 := by
          rw [hf_indicator_mean, hpred_lift_mean]
  exact hardSignMarkovPredictability_le_two_div_pi_arcsin_sqrt_of_indicator_bound
    p hleft hρ0 hρ1 hf_center hbound

end CorrelatedPair

end FiniteProbabilityMass

end

end Invariance.Mossel
