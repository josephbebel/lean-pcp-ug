import Probability.Average.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Probability.Events.ExponentialTail
import Probability.Events.Logic
import Probability.Average.Product
import Probability.Average.Integral
import Mathlib.Probability.Moments.SubGaussian

/-!
# The multiplicative Chernoff bound in the finite-average model

`Probability.Events.ExponentialTail` proves the exponential Markov step and the optimization
behind the *additive* (Hoeffding) bound, whose exponent `exp(-2a²N)` is quadratic in the
deviation.  Several arguments (among them Lemma 4.3 of Goldreich–Sudan, *Locally testable codes
and PCPs of almost-linear length*, ECCC TR02-050) need instead the *multiplicative* form, whose
exponent is linear in `μ·N`: for `[0,1]`-valued i.i.d. coordinates of mean at most `μ`,

```
Pr[ ∑_{j < N} X_j > (3/2)·μ·N ] ≤ exp(-(1/10)·μ·N).
```

The additive bound would only give `exp(-ε²N/2)` for the same event, costing an extra factor
`1/ε` in the sample size.

The bounds are stated with `Probability.eventProb` / `Probability.avg` on finite types. The proof
of Hoeffding's lemma passes through the uniform measure `uniformOn univ`. Independence of the `N`
coordinates is the factorization lemma `Probability.avg_randomFunction_prod_eq_prod_avg` for a
uniformly random element of the function type `Fin N → Q`.

## Main results

* `Probability.Chernoff.exp_mul_le_one_add_mul`: the chord bound `exp(λx) ≤ 1 + (e^λ − 1)x` on
  `[0,1]` (convexity of `exp`).
* `Probability.Chernoff.avg_exp_mul_le_exp`: the one-coordinate MGF bound
  `E[exp(λX)] ≤ exp((e^λ − 1)·E[X])`.
* `Probability.Chernoff.avg_exp_mul_sum_le`: the tensorized MGF bound over `Fin N → Q`.
* `Probability.Chernoff.eventProb_sum_gt_le_exp`: the general-`λ` upper tail for the sum.
* `Probability.Chernoff.eventProb_sum_gt_one_add_le`, `…_sum_lt_one_sub_le`,
  `…_sampledAvg_abs_sub_gt_le_relative`, `…_avg_gt_rel_le`, `…_avg_lt_rel_le`: relative-deviation
  tails for `0 < δ ≤ 1`: one-sided `exp(−δ²μN/4)`, two-sided `2 exp(−δ²μN/4)`.
* `Probability.Chernoff.eventProb_sum_gt_three_halves_le`: the multiplicative bound at
  deviation factor `3/2`, with the explicit constant `c = 1/10`.
* `Probability.Chernoff.eventProb_avg_gt_three_halves_le`: the same statement written for the
  sample average rather than the sample sum.
* `Probability.Chernoff.avg_exp_centered_le_exp_sq_div_eight`: Hoeffding's lemma for one
  `[0,1]`-valued coordinate, `E[exp(λ(X − E X))] ≤ exp(λ²/8)`; proved by transporting mathlib's
  `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` to `uniformOn univ`.
* `Probability.Chernoff.eventProb_sampledAvg_gt_le_exp`, `…_lt_le_exp`,
  `Probability.Chernoff.eventProb_sampledAvg_abs_gt_le`: the additive (Hoeffding) tails of the
  sample average, one-sided `exp(−2a²N)` and two-sided `2 exp(−2a²N)`.

## The constant

The optimal exponent at deviation factor `1 + δ = 3/2` is `μN·((3/2)·log(3/2) − 1/2) ≈ 0.108·μN`.
Choosing the rational `λ = 2/5` in place of the optimal `λ = log(3/2) ≈ 0.405` and using the
elementary bound `exp(2/5) ≤ 3/2` (`Probability.Chernoff.exp_two_fifths_le`) gives the constant
`c = 1/10`, which is within 8% of optimal.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace Chernoff

/-! ### The chord bound for `exp` on `[0,1]` -/

/-- **Chord bound.**  On `[0,1]` the convex function `x ↦ exp(λx)` lies below the chord joining
its endpoint values `exp 0 = 1` and `exp λ`.

This is the only analytic input to the multiplicative Chernoff bound. -/
theorem exp_mul_le_one_add_mul (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (lam * x) ≤ 1 + (Real.exp lam - 1) * x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hconv :=
    convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
      (show (0 : ℝ) ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  calc Real.exp (lam * x) = Real.exp (x * lam) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp lam := hconv
    _ = 1 + (Real.exp lam - 1) * x := by ring

/-! ### The one-coordinate exponential moment -/

variable {Q : Type*} [Fintype Q] [Nonempty Q]

/-- The average of a `[0,1]`-valued observable is itself in `[0,1]`. -/
theorem avg_mem_Icc (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :
    Probability.avg f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Probability.avg_nonneg fun y => (hf y).1, ?_⟩
  calc Probability.avg f ≤ Probability.avg (fun _ : Q => (1 : ℝ)) :=
        Probability.avg_le_avg fun y => (hf y).2
    _ = 1 := Probability.avg_const 1

/-- **One-coordinate MGF bound, chord form.**  Averaging the chord bound turns the exponential
moment into an affine function of the mean. -/
theorem avg_exp_mul_le_one_add_mul_avg (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    Probability.avg (fun y : Q => Real.exp (lam * f y))
      ≤ 1 + (Real.exp lam - 1) * Probability.avg f := by
  calc Probability.avg (fun y : Q => Real.exp (lam * f y))
      ≤ Probability.avg (fun y : Q => 1 + (Real.exp lam - 1) * f y) :=
        Probability.avg_le_avg fun y => exp_mul_le_one_add_mul lam (hf y)
    _ = 1 + (Real.exp lam - 1) * Probability.avg f := by
        rw [Probability.avg_const_add, Probability.avg_mul_left]

/-- **The per-coordinate multiplicative MGF bound**: `E[exp(λX)] ≤ exp((e^λ − 1)·E[X])` for a
`[0,1]`-valued `X`. -/
theorem avg_exp_mul_le_exp (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) :
    Probability.avg (fun y : Q => Real.exp (lam * f y))
      ≤ Real.exp ((Real.exp lam - 1) * Probability.avg f) :=
  (avg_exp_mul_le_one_add_mul_avg f hf lam).trans
    (by simpa [add_comm] using Real.add_one_le_exp ((Real.exp lam - 1) * Probability.avg f))

/-! ### Hoeffding's lemma for one `[0,1]`-valued coordinate

The multiplicative bound above is one-sided and has an exponent linear in `μ`.  The additive
(Hoeffding) bound needs instead the centered MGF bound `E[exp(λ(X − E X))] ≤ exp(λ²/8)`.
That is a second-order statement (the exponent is `λ²`, not `λ`), so the chord bound
alone does not give it; we obtain it by transporting mathlib's sub-Gaussian lemma
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` along
`Probability.uniformOn_univ_integral_eq_avg` between `∫ · ∂uniformOn univ` and
`Probability.avg`. -/

/-- Centering an observable makes its average zero. -/
theorem avg_centered_eq_zero (f : Q → ℝ) : Probability.avg (fun y : Q => f y - Probability.avg f) = 0 := by
  rw [Probability.avg_sub, Probability.avg_const]
  ring

/-- The sub-Gaussian variance proxy of a variable of range width `1` is `1/4`, so mathlib's
exponent `((b−a)/2)²·λ²/2` is exactly `λ²/8`. -/
theorem width_one_variance_proxy (lam : ℝ) :
    (((‖(1 : ℝ)‖₊ / 2) ^ (2 : ℕ) : NNReal) : ℝ) * lam ^ (2 : ℕ) / 2 = lam ^ (2 : ℕ) / 8 := by
  have h : (((‖(1 : ℝ)‖₊ / 2) ^ (2 : ℕ) : NNReal) : ℝ) = 1 / 4 := by
    norm_num
  rw [h]
  ring

open MeasureTheory ProbabilityTheory in
/-- **Hoeffding's lemma, one `[0,1]`-valued coordinate.**  For `f : Q → ℝ` with values in `[0,1]`
on a finite nonempty `Q` with the uniform average `Probability.avg`,

```
E[exp(λ (f − E f))] ≤ exp(λ² / 8).
```

This is the centered MGF bound behind the additive Hoeffding tails below.  It is proved by
transporting mathlib's sub-Gaussian lemma for `Icc`-valued mean-zero variables to
`ProbabilityTheory.uniformOn (Set.univ : Set Q)`. -/
theorem avg_exp_centered_le_exp_sq_div_eight (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    Probability.avg (fun y : Q => Real.exp (lam * (f y - Probability.avg f))) ≤ Real.exp (lam ^ (2 : ℕ) / 8) := by
  classical
  let _mQ : MeasurableSpace Q := ⊤
  set μ : Measure Q := ProbabilityTheory.uniformOn (Set.univ : Set Q) with hμ
  set X : Q → ℝ := fun y => f y - Probability.avg f with hXdef
  have hmeas : AEMeasurable X μ := (measurable_of_countable X).aemeasurable
  have hmem : ∀ᵐ y ∂μ, X y ∈ Set.Icc (0 - Probability.avg f) (1 - Probability.avg f) :=
    Filter.Eventually.of_forall fun y =>
      ⟨sub_le_sub_right (hf y).1 _, sub_le_sub_right (hf y).2 _⟩
  have hmean : μ[X] = 0 := by
    rw [hμ, Probability.uniformOn_univ_integral_eq_avg]
    exact avg_centered_eq_zero f
  have hsub :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (X := X) (μ := μ) (a := 0 - Probability.avg f) (b := 1 - Probability.avg f) hmeas hmem hmean
  have hmgf := hsub.mgf_le lam
  have havg : Probability.avg (fun y : Q => Real.exp (lam * X y)) = ProbabilityTheory.mgf X μ lam := by
    rw [ProbabilityTheory.mgf, hμ, Probability.uniformOn_univ_integral_eq_avg]
  have hwidth : (1 - Probability.avg f) - (0 - Probability.avg f) = (1 : ℝ) := by ring
  rw [hwidth] at hmgf
  calc Probability.avg (fun y : Q => Real.exp (lam * (f y - Probability.avg f)))
      = ProbabilityTheory.mgf X μ lam := havg
    _ ≤ Real.exp ((((‖(1 : ℝ)‖₊ / 2) ^ (2 : ℕ) : NNReal) : ℝ) * lam ^ (2 : ℕ) / 2) := hmgf
    _ = Real.exp (lam ^ (2 : ℕ) / 8) := by rw [width_one_variance_proxy]

/-! ### Tensorization over `N` independent coordinates -/

/-- Exponentials of sums along a uniformly random sample `S : Fin N → Q` factor into a product of
one-coordinate exponential moments.  This is
`Probability.avg_randomFunction_prod_eq_prod_avg` specialized to exponentials. -/
theorem avg_exp_mul_sum_eq_prod {N : ℕ} (g : Q → ℝ) (lam : ℝ) :
    Probability.avg (fun S : Fin N → Q => Real.exp (lam * ∑ i : Fin N, g (S i)))
      = ∏ _i : Fin N, Probability.avg (fun y : Q => Real.exp (lam * g y)) := by
  classical
  have hpoint : ∀ S : Fin N → Q,
      Real.exp (lam * ∑ i : Fin N, g (S i)) = ∏ i : Fin N, Real.exp (lam * g (S i)) := by
    intro S
    rw [Finset.mul_sum, Real.exp_sum]
  rw [funext hpoint]
  exact Probability.avg_randomFunction_prod_eq_prod_avg
    (V := Fin N) (F := Q) (fun _ y => Real.exp (lam * g y))

/-- **The tensorized multiplicative MGF bound.**  For `N` i.i.d. uniform samples of a
`[0,1]`-valued observable, `E[exp(λ ∑ⱼ Xⱼ)] ≤ exp((e^λ − 1)·E[X]·N)`. -/
theorem avg_exp_mul_sum_le {N : ℕ} (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) :
    Probability.avg (fun S : Fin N → Q => Real.exp (lam * ∑ i : Fin N, f (S i)))
      ≤ Real.exp ((Real.exp lam - 1) * Probability.avg f * (N : ℝ)) := by
  classical
  rw [avg_exp_mul_sum_eq_prod (g := f) (lam := lam)]
  calc ∏ _i : Fin N, Probability.avg (fun y : Q => Real.exp (lam * f y))
      ≤ ∏ _i : Fin N, Real.exp ((Real.exp lam - 1) * Probability.avg f) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · exact Probability.avg_nonneg fun y => Real.exp_nonneg _
        · exact avg_exp_mul_le_exp f hf lam
    _ = Real.exp ((Real.exp lam - 1) * Probability.avg f * (N : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring

/-! ### The tail bound -/

/-- **The multiplicative Chernoff tail, general `λ`.**  Markov's exponential inequality applied to
the tensorized MGF bound. -/
theorem eventProb_sum_gt_le_exp {N : ℕ} (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    {lam t : ℝ} (hlam : 0 < lam) :
    Probability.eventProb (fun S : Fin N → Q => t < ∑ i : Fin N, f (S i))
      ≤ Real.exp (-lam * t + (Real.exp lam - 1) * Probability.avg f * (N : ℝ)) :=
  Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
    (Ω := Fin N → Q) (fun S : Fin N → Q => ∑ i : Fin N, f (S i)) hlam
    (avg_exp_mul_sum_le f hf lam)

/-! ### Two-sided relative-deviation bounds -/

/-- A quadratic upper bound for the exponential remainder on `[-1,1]`. -/
theorem exp_sub_one_le_self_add_sq {x : ℝ} (habs : |x| ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ (2 : ℕ) := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := x) (by simpa [Real.norm_eq_abs] using habs)
  have h' : |Real.exp x - 1 - x| ≤ x ^ (2 : ℕ) := by
    simpa [Real.norm_eq_abs, sq_abs] using h
  linarith [le_abs_self (Real.exp x - 1 - x)]

/-- The exponent arithmetic for the upper relative-deviation tail at `λ = δ/2`. -/
theorem upper_relative_exponent_le {δ μ n E : ℝ}
    (hμ : 0 ≤ μ) (hn : 0 ≤ n) (hE : E - 1 ≤ δ / 2 + (δ / 2) ^ (2 : ℕ)) :
    -(δ / 2) * ((1 + δ) * μ * n) + (E - 1) * μ * n
      ≤ -(δ ^ (2 : ℕ) * μ * n / 4) := by
  have hμn : 0 ≤ μ * n := mul_nonneg hμ hn
  have hmul : (E - 1) * μ * n ≤ (δ / 2 + (δ / 2) ^ (2 : ℕ)) * μ * n := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hE hμn
  calc
    -(δ / 2) * ((1 + δ) * μ * n) + (E - 1) * μ * n
        ≤ -(δ / 2) * ((1 + δ) * μ * n)
            + (δ / 2 + (δ / 2) ^ (2 : ℕ)) * μ * n := by
          linarith
    _ = -(δ ^ (2 : ℕ) * μ * n / 4) := by ring

/-- The exponent arithmetic for the lower relative-deviation tail at `λ = δ/2`. -/
theorem lower_relative_exponent_le {δ μ n E : ℝ}
    (hμ : 0 ≤ μ) (hn : 0 ≤ n) (hE : E - 1 ≤ -(δ / 2) + (δ / 2) ^ (2 : ℕ)) :
    -(δ / 2) * (-((1 - δ) * μ * n)) + (E - 1) * μ * n
      ≤ -(δ ^ (2 : ℕ) * μ * n / 4) := by
  have hμn : 0 ≤ μ * n := mul_nonneg hμ hn
  have hmul : (E - 1) * μ * n ≤ (-(δ / 2) + (δ / 2) ^ (2 : ℕ)) * μ * n := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hE hμn
  calc
    -(δ / 2) * (-((1 - δ) * μ * n)) + (E - 1) * μ * n
        ≤ -(δ / 2) * (-((1 - δ) * μ * n))
            + (-(δ / 2) + (δ / 2) ^ (2 : ℕ)) * μ * n := by
          linarith
    _ = -(δ ^ (2 : ℕ) * μ * n / 4) := by ring

/-- **Upper relative-deviation Chernoff bound.** For `0 < δ ≤ 1`, a `[0,1]`-valued sample
sum exceeds `(1+δ)` times its expectation with probability at most
`exp (-δ² μ N / 4)`. -/
theorem eventProb_sum_gt_one_add_le {N : ℕ} (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {δ μ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmean : Probability.avg f = μ) :
    Probability.eventProb (fun S : Fin N → Q =>
        (1 + δ) * μ * (N : ℝ) < ∑ i : Fin N, f (S i))
      ≤ Real.exp (-(δ ^ (2 : ℕ) * μ * (N : ℝ) / 4)) := by
  have hμ : 0 ≤ μ := by rw [← hmean]; exact (avg_mem_Icc f hf).1
  have hn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hlam : 0 < δ / 2 := by positivity
  have hrem : Real.exp (δ / 2) - 1 ≤ δ / 2 + (δ / 2) ^ (2 : ℕ) := by
    apply exp_sub_one_le_self_add_sq
    rw [abs_of_pos hlam]
    linarith
  refine (eventProb_sum_gt_le_exp (N := N) f hf (lam := δ / 2)
    (t := (1 + δ) * μ * (N : ℝ)) hlam).trans ?_
  apply Real.exp_le_exp.mpr
  rw [hmean]
  exact upper_relative_exponent_le hμ hn hrem

/-- **Lower relative-deviation Chernoff bound.** For `0 < δ ≤ 1`, a `[0,1]`-valued sample
sum falls below `(1-δ)` times its expectation with probability at most
`exp (-δ² μ N / 4)`. -/
theorem eventProb_sum_lt_one_sub_le {N : ℕ} (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {δ μ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmean : Probability.avg f = μ) :
    Probability.eventProb (fun S : Fin N → Q =>
        (∑ i : Fin N, f (S i)) < (1 - δ) * μ * (N : ℝ))
      ≤ Real.exp (-(δ ^ (2 : ℕ) * μ * (N : ℝ) / 4)) := by
  classical
  have hμ : 0 ≤ μ := by rw [← hmean]; exact (avg_mem_Icc f hf).1
  have hn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hlam : 0 < δ / 2 := by positivity
  have hrem : Real.exp (-(δ / 2)) - 1 ≤ -(δ / 2) + (δ / 2) ^ (2 : ℕ) := by
    have habs : |-(δ / 2)| ≤ 1 := by
      rw [abs_neg, abs_of_pos hlam]
      linarith
    simpa only [neg_sq] using exp_sub_one_le_self_add_sq habs
  set sumFn : (Fin N → Q) → ℝ := fun S => ∑ i : Fin N, f (S i) with hsumFn
  have hmgf :
      Probability.avg (fun S : Fin N → Q => Real.exp ((δ / 2) * (-sumFn S)))
        ≤ Real.exp ((Real.exp (-(δ / 2)) - 1) * Probability.avg f * (N : ℝ)) := by
    calc
      Probability.avg (fun S : Fin N → Q => Real.exp ((δ / 2) * (-sumFn S)))
          = Probability.avg (fun S : Fin N → Q =>
              Real.exp ((-(δ / 2)) * ∑ i : Fin N, f (S i))) := by
                congr 1
                funext S
                rw [hsumFn]
                congr 1
                ring
      _ ≤ Real.exp ((Real.exp (-(δ / 2)) - 1) * Probability.avg f * (N : ℝ)) :=
        avg_exp_mul_sum_le f hf (-(δ / 2))
  have htail := Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
    (Ω := Fin N → Q) (fun S => -sumFn S) (lam := δ / 2)
    (t := -((1 - δ) * μ * (N : ℝ))) hlam hmgf
  refine le_trans (Probability.eventProb_mono ?_) (htail.trans ?_)
  · intro S hS
    rw [hsumFn]
    linarith
  · apply Real.exp_le_exp.mpr
    rw [hmean]
    exact lower_relative_exponent_le hμ hn hrem

/-- **Two-sided relative-deviation Chernoff bound.** With `N > 0` and `0 < δ ≤ 1`, the sampled
average of a `[0,1]`-valued observable of mean `μ` differs from `μ` by more than `δ μ` with
probability at most `2 exp (-δ² μ N / 4)`. -/
theorem eventProb_sampledAvg_abs_sub_gt_le_relative {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {δ μ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmean : Probability.avg f = μ) :
    Probability.eventProb (fun S : Fin N → Q =>
        δ * μ < |Probability.avg (fun i : Fin N => f (S i)) - μ|)
      ≤ 2 * Real.exp (-(δ ^ (2 : ℕ) * μ * (N : ℝ) / 4)) := by
  classical
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsplit : ∀ S : Fin N → Q,
      δ * μ < |Probability.avg (fun i : Fin N => f (S i)) - μ| →
        ((1 + δ) * μ * (N : ℝ) < ∑ i : Fin N, f (S i)) ∨
          ((∑ i : Fin N, f (S i)) < (1 - δ) * μ * (N : ℝ)) := by
    intro S hS
    rcases lt_abs.mp hS with hupper | hlower
    · left
      rw [Probability.avg_fin_eq_sum_div] at hupper
      have hmul := (lt_div_iff₀ hNR).mp (show (1 + δ) * μ <
          (∑ i : Fin N, f (S i)) / (N : ℝ) by linarith)
      exact hmul
    · right
      rw [Probability.avg_fin_eq_sum_div] at hlower
      have hmul := (div_lt_iff₀ hNR).mp (show
          (∑ i : Fin N, f (S i)) / (N : ℝ) < (1 - δ) * μ by linarith)
      exact hmul
  refine le_trans (Probability.eventProb_mono hsplit) ?_
  refine le_trans (Probability.eventProb_or_le _ _) ?_
  have hupper := eventProb_sum_gt_one_add_le (N := N) f hf hδ hδ1 hmean
  have hlower := eventProb_sum_lt_one_sub_le (N := N) f hf hδ hδ1 hmean
  linarith

/-! ### The explicit constant at deviation factor `3/2` -/

/-- `exp(-2/5) ≥ 2/3`, by iterating the elementary bound `1 + x ≤ exp x` forty times at
`x = -1/100`.  (Numerically `exp(-2/5) = 0.6703…` and `(99/100)^40 = 0.6690…`.) -/
theorem two_thirds_le_exp_neg_two_fifths : (2 / 3 : ℝ) ≤ Real.exp (-(2 / 5)) := by
  have hstep : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100)) := by
    have h := Real.add_one_le_exp (-(1 / 100) : ℝ)
    linarith
  have hpow : ((99 / 100 : ℝ)) ^ (40 : ℕ) ≤ (Real.exp (-(1 / 100))) ^ (40 : ℕ) := by
    exact pow_le_pow_left₀ (by norm_num) hstep 40
  have hexp : (Real.exp (-(1 / 100 : ℝ))) ^ (40 : ℕ) = Real.exp (-(2 / 5)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (2 / 3 : ℝ) ≤ ((99 / 100 : ℝ)) ^ (40 : ℕ) := by norm_num
  calc (2 / 3 : ℝ) ≤ ((99 / 100 : ℝ)) ^ (40 : ℕ) := hnum
    _ ≤ (Real.exp (-(1 / 100))) ^ (40 : ℕ) := hpow
    _ = Real.exp (-(2 / 5)) := hexp

/-- `exp(2/5) ≤ 3/2`.  (Numerically `exp(2/5) = 1.4918…`.) -/
theorem exp_two_fifths_le : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have hpos : (0 : ℝ) < Real.exp (-(2 / 5)) := Real.exp_pos _
  have hlow := two_thirds_le_exp_neg_two_fifths
  have hinv : Real.exp (2 / 5 : ℝ) = (Real.exp (-(2 / 5)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv, inv_le_comm₀ hpos (by norm_num)]
  calc (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
    _ ≤ Real.exp (-(2 / 5)) := hlow

/-- The arithmetic of the exponent at `λ = 2/5` and threshold `(3/2)·μ·n`: the multiplicative
Chernoff exponent is at most `-(1/10)·μ·n`. -/
theorem exponent_le {E m μ n : ℝ} (hE : E ≤ 3 / 2) (hm0 : 0 ≤ m) (hmμ : m ≤ μ) (hn : 0 ≤ n) :
    -(2 / 5 : ℝ) * ((3 / 2) * μ * n) + (E - 1) * m * n ≤ -((1 / 10) * μ * n) := by
  have h1 : 0 ≤ m * n := mul_nonneg hm0 hn
  have h2 : m * n ≤ μ * n := mul_le_mul_of_nonneg_right hmμ hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) h1]

/-- **The multiplicative Chernoff bound.**  If `f : Q → ℝ` takes values in `[0,1]` and has mean at
most `μ`, then for `N` i.i.d. uniform samples `S : Fin N → Q`,

```
Pr_S[ ∑_{j < N} f (S j) > (3/2)·μ·N ] ≤ exp(-(1/10)·μ·N).
```

The exponent is linear in `μ·N`, which the additive (Hoeffding) bound cannot provide. -/
theorem eventProb_sum_gt_three_halves_le {N : ℕ} (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : Probability.avg f ≤ μ) :
    Probability.eventProb (fun S : Fin N → Q => (3 / 2) * μ * (N : ℝ) < ∑ i : Fin N, f (S i))
      ≤ Real.exp (-((1 / 10) * μ * (N : ℝ))) := by
  have hm0 : 0 ≤ Probability.avg f := (avg_mem_Icc f hf).1
  have hn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  refine (eventProb_sum_gt_le_exp (N := N) f hf (lam := 2 / 5)
    (t := (3 / 2) * μ * (N : ℝ)) (by norm_num)).trans ?_
  exact Real.exp_le_exp.mpr (exponent_le exp_two_fifths_le hm0 hμ hn)

/-- The multiplicative Chernoff bound written for the sample *average* rather than the sample
sum: with `N > 0`, the sample average exceeds `(3/2)·μ` only with probability
`exp(-(1/10)·μ·N)`. -/
theorem eventProb_avg_gt_three_halves_le {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : Probability.avg f ≤ μ) :
    Probability.eventProb (fun S : Fin N → Q => (3 / 2) * μ < Probability.avg fun i : Fin N => f (S i))
      ≤ Real.exp (-((1 / 10) * μ * (N : ℝ))) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine le_trans (Probability.eventProb_mono (F := fun S : Fin N → Q =>
    (3 / 2) * μ * (N : ℝ) < ∑ i : Fin N, f (S i)) ?_)
    (eventProb_sum_gt_three_halves_le (N := N) f hf hμ)
  intro S hS
  rw [Probability.avg_fin_eq_sum_div, lt_div_iff₀ hNR] at hS
  exact hS

/-! ### Relative upper and lower tails -/

/-- The quadratic remainder bound used for relative Chernoff tails at parameter `δ / 2`. -/
theorem exp_half_sub_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (δ / 2) - 1 ≤ δ / 2 + δ ^ (2 : ℕ) / 4 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := δ / 2) (by
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have hpoly : (δ / 2) ^ (2 : ℕ) = δ ^ (2 : ℕ) / 4 := by ring
  rw [hpoly] at h
  have hle : Real.exp (δ / 2) - 1 - δ / 2 ≤ δ ^ (2 : ℕ) / 4 :=
    (le_abs_self _).trans h
  linarith

/-- The corresponding quadratic remainder bound for the lower-tail MGF. -/
theorem exp_neg_half_sub_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-(δ / 2)) - 1 ≤ -(δ / 2) + δ ^ (2 : ℕ) / 4 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -(δ / 2)) (by
    rw [abs_neg, abs_of_nonneg (by linarith)]
    linarith)
  have h' : |Real.exp (-(δ / 2)) - 1 + δ / 2| ≤ δ ^ (2 : ℕ) / 4 := by
    calc
      |Real.exp (-(δ / 2)) - 1 + δ / 2| ≤ (-(δ / 2)) ^ (2 : ℕ) := by
        simpa only [sub_neg_eq_add] using h
      _ = δ ^ (2 : ℕ) / 4 := by ring
  have hle : Real.exp (-(δ / 2)) - 1 + δ / 2 ≤ δ ^ (2 : ℕ) / 4 :=
    (le_abs_self _).trans h'
  linarith

/-- Relative upper tail for the sample average: if `f` is `[0,1]`-valued with mean at most
`μ`, `0 ≤ μ`, `0 < δ ≤ 1` and `N > 0`, then the sample average exceeds `(1+δ)μ` with
probability at most `exp(−(δ²/4)μN)`. -/
theorem eventProb_avg_gt_rel_le {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ} (hμ : Probability.avg f ≤ μ)
    (hμ0 : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Probability.eventProb (fun S : Fin N → Q =>
      (1 + δ) * μ < Probability.avg fun i : Fin N => f (S i))
      ≤ Real.exp (-((δ ^ (2 : ℕ) / 4) * μ * (N : ℝ))) := by
  have hNreal : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have htail := eventProb_sum_gt_le_exp (N := N) f hf
    (lam := δ / 2) (t := (1 + δ) * μ * (N : ℝ)) (by linarith)
  have hexp := exp_half_sub_one_le hδ0.le hδ1
  have hcoeff : 0 ≤ Real.exp (δ / 2) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hmul : Probability.avg f * (N : ℝ) ≤ μ * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hμ hNreal
  have hcoeffmul :
      (Real.exp (δ / 2) - 1) * (Probability.avg f * (N : ℝ))
        ≤ (Real.exp (δ / 2) - 1) * (μ * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hmul hcoeff
  have hscaled : (Real.exp (δ / 2) - 1) * (μ * (N : ℝ))
      ≤ (δ / 2 + δ ^ (2 : ℕ) / 4) * (μ * (N : ℝ)) :=
    mul_le_mul_of_nonneg_right hexp (mul_nonneg hμ0 hNreal)
  have hexponent :
      -(δ / 2) * ((1 + δ) * μ * (N : ℝ)) +
          (Real.exp (δ / 2) - 1) * Probability.avg f * (N : ℝ)
        ≤ -((δ ^ (2 : ℕ) / 4) * μ * (N : ℝ)) := by
    nlinarith [hcoeffmul, hscaled]
  have htail' : Probability.eventProb (fun S : Fin N → Q =>
      (1 + δ) * μ * (N : ℝ) < ∑ i : Fin N, f (S i))
      ≤ Real.exp (-((δ ^ (2 : ℕ) / 4) * μ * (N : ℝ))) :=
    htail.trans (Real.exp_le_exp.mpr hexponent)
  refine le_trans ?_ htail'
  apply Probability.eventProb_mono
  intro S hS
  rw [Probability.avg_fin_eq_sum_div, lt_div_iff₀ (by exact_mod_cast hN)] at hS
  exact hS

/-- Relative lower tail for the sample average: if `f` is `[0,1]`-valued with mean `μ`,
`0 < δ ≤ 1` and `N > 0`, then the sample average falls below `(1−δ)μ` with probability at most
`exp(−(δ²/4)μN)`. -/
theorem eventProb_avg_lt_rel_le {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ} (hμ : Probability.avg f = μ)
    (hμ0 : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Probability.eventProb (fun S : Fin N → Q =>
      Probability.avg (fun i : Fin N => f (S i)) < (1 - δ) * μ)
      ≤ Real.exp (-((δ ^ (2 : ℕ) / 4) * μ * (N : ℝ))) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htail := Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
    (Ω := Fin N → Q) (fun S : Fin N → Q => -∑ i : Fin N, f (S i))
    (lam := δ / 2) (t := -((1 - δ) * μ * (N : ℝ))) (by linarith)
      (by
        have hmgf := avg_exp_mul_sum_le (N := N) f hf (-(δ / 2))
        calc
          Probability.avg (fun S : Fin N → Q =>
              Real.exp ((δ / 2) * (-∑ i : Fin N, f (S i)))) =
              Probability.avg (fun S : Fin N → Q =>
                Real.exp (-(δ / 2) * ∑ i : Fin N, f (S i))) := by
            congr 1
            funext S
            congr 1
            ring
          _ ≤ Real.exp ((Real.exp (-(δ / 2)) - 1) * Probability.avg f * (N : ℝ)) := hmgf
          _ = Real.exp ((Real.exp (-(δ / 2)) - 1) * μ * (N : ℝ)) := by rw [hμ])
  have hexp := exp_neg_half_sub_one_le hδ0.le hδ1
  have hscaled : (Real.exp (-(δ / 2)) - 1) * (μ * (N : ℝ))
      ≤ (-(δ / 2) + δ ^ (2 : ℕ) / 4) * (μ * (N : ℝ)) :=
    mul_le_mul_of_nonneg_right hexp (mul_nonneg hμ0 hNreal.le)
  have hexponent :
      -(δ / 2) * (-((1 - δ) * μ * (N : ℝ))) +
          (Real.exp (-(δ / 2)) - 1) * μ * (N : ℝ)
        ≤ -((δ ^ (2 : ℕ) / 4) * μ * (N : ℝ)) := by
    nlinarith [hscaled]
  have htail' := htail.trans (Real.exp_le_exp.mpr hexponent)
  refine le_trans ?_ htail'
  apply Probability.eventProb_mono
  intro S hS
  rw [Probability.avg_fin_eq_sum_div] at hS
  rw [div_lt_iff₀ hNreal] at hS
  have hneg := neg_lt_neg hS
  exact hneg

/-! ### The additive (Hoeffding) tail for a sampled average

With Hoeffding's lemma in hand the *additive* two-sided estimate
`Pr[|X̄ − μ| > a] ≤ 2 exp(−2a²N)` — the estimate the probabilistic method of Goldreich–Sudan
Proposition 5.8 needs — follows by tensorizing, applying the
exponential Markov step at the optimal `λ = 4a`, and union-bounding the two tails.  The lower tail
is the upper tail for the complementary observable `1 − f`. -/

/-- The product-MGF bound for the centered sum of `N` i.i.d. uniform samples. -/
theorem avg_exp_centeredSum_le {N : ℕ} (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    Probability.avg (fun S : Fin N → Q => Real.exp (lam * ∑ i : Fin N, (f (S i) - Probability.avg f)))
      ≤ Real.exp (lam ^ (2 : ℕ) * (N : ℝ) / 8) := by
  classical
  rw [avg_exp_mul_sum_eq_prod (g := fun y => f y - Probability.avg f) (lam := lam)]
  calc ∏ _i : Fin N, Probability.avg (fun y : Q => Real.exp (lam * (f y - Probability.avg f)))
      ≤ ∏ _i : Fin N, Real.exp (lam ^ (2 : ℕ) / 8) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · exact Probability.avg_nonneg fun y => Real.exp_nonneg _
        · exact avg_exp_centered_le_exp_sq_div_eight f hf lam
    _ = Real.exp (lam ^ (2 : ℕ) * (N : ℝ) / 8) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring

/-- **The one-sided additive Hoeffding tail**: the sample average of a `[0,1]`-valued observable
exceeds its mean by `a` with probability at most `exp(−2a²N)`. -/
theorem eventProb_sampledAvg_gt_le_exp {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun S : Fin N → Q => Probability.avg f + a < Probability.avg (fun i : Fin N => f (S i)))
      ≤ Real.exp (-(2 * a ^ (2 : ℕ) * (N : ℝ))) := by
  classical
  set Sfn : (Fin N → Q) → ℝ := fun S => ∑ i : Fin N, (f (S i) - Probability.avg f) with hSfn
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have himp : ∀ S : Fin N → Q,
      Probability.avg f + a < Probability.avg (fun i : Fin N => f (S i)) → a * (N : ℝ) < Sfn S := by
    intro S hS
    rw [Probability.avg_fin_eq_sum_div] at hS
    have h1 : (Probability.avg f + a) * (N : ℝ) < ∑ i : Fin N, f (S i) := by
      rw [lt_div_iff₀ hNR] at hS
      linarith
    have h2 : Sfn S = (∑ i : Fin N, f (S i)) - (N : ℝ) * Probability.avg f := by
      simp [hSfn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2]
    nlinarith
  refine le_trans (Probability.eventProb_mono himp) ?_
  refine Probability.HadLintest.eventProb_centeredSum_gt_le_exp_neg_two_mul_sq Sfn ha ?_
  exact avg_exp_centeredSum_le (N := N) f hf (4 * a)

omit [Fintype Q] [Nonempty Q] in
/-- The complementary observable of a `[0,1]`-valued one is `[0,1]`-valued. -/
theorem one_sub_mem_Icc {f : Q → ℝ} (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (y : Q) :
    1 - f y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [(hf y).2], by linarith [(hf y).1]⟩

/-- The average of the complementary observable. -/
theorem avg_one_sub {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Probability.avg (fun y : α => 1 - f y) = 1 - Probability.avg f := by
  rw [Probability.avg_sub, Probability.avg_const]

/-- **The one-sided additive Hoeffding tail, lower half**: the sample average falls below its
mean by `a` with probability at most `exp(−2a²N)`.  This is the upper tail for `1 − f`. -/
theorem eventProb_sampledAvg_lt_le_exp {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun S : Fin N → Q => Probability.avg (fun i : Fin N => f (S i)) + a < Probability.avg f)
      ≤ Real.exp (-(2 * a ^ (2 : ℕ) * (N : ℝ))) := by
  classical
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h := eventProb_sampledAvg_gt_le_exp (N := N) hN (fun y : Q => 1 - f y)
    (one_sub_mem_Icc hf) ha
  refine le_trans (Probability.eventProb_mono ?_) h
  intro S hS
  have hl : Probability.avg (fun y : Q => 1 - f y) = 1 - Probability.avg f := avg_one_sub f
  have hr : Probability.avg (fun i : Fin N => 1 - f (S i))
      = 1 - Probability.avg (fun i : Fin N => f (S i)) := avg_one_sub (fun i : Fin N => f (S i))
  rw [hl, hr]
  linarith

/-- **The two-sided additive Hoeffding estimate** (Goldreich–Sudan Proposition 5.8): for `N`
i.i.d. uniform samples the sample average of a `[0,1]`-valued observable deviates from its mean
by more than `a` with probability at most `2 exp(−2a²N)`. -/
theorem eventProb_sampledAvg_abs_gt_le {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun S : Fin N → Q => a < |Probability.avg (fun i : Fin N => f (S i)) - Probability.avg f|)
      ≤ 2 * Real.exp (-(2 * a ^ (2 : ℕ) * (N : ℝ))) := by
  classical
  have hsplit : ∀ S : Fin N → Q,
      a < |Probability.avg (fun i : Fin N => f (S i)) - Probability.avg f| →
        (Probability.avg f + a < Probability.avg (fun i : Fin N => f (S i)))
          ∨ (Probability.avg (fun i : Fin N => f (S i)) + a < Probability.avg f) := by
    intro S hS
    rcases lt_abs.mp hS with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine le_trans (Probability.eventProb_mono hsplit) ?_
  refine le_trans (Probability.eventProb_or_le _ _) ?_
  have h1 := eventProb_sampledAvg_gt_le_exp (N := N) hN f hf ha
  have h2 := eventProb_sampledAvg_lt_le_exp (N := N) hN f hf ha
  linarith

end Chernoff

end

end Probability
