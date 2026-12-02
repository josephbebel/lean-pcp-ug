import Grassmann.Affine.FiniteDifference.Induction
import Codes.Hadamard.Basic

/-!
# Approximate additive cocycles for finite differences

The error bookkeeping for the induction step of the finite-difference low-degree test. If
candidate derivatives `Q h` are close to the true additive derivatives `D_h f`, then the exact
cocycle identity for `D_h f` forces `Q` to satisfy the additive cocycle identity except where
one of three derivative-approximation errors occurs.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

/-- Average of a constant over a nonempty finite type. -/
theorem avg_const_of_nonempty {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    Probability.avg (fun _ : Ω => c) = c := by
  unfold Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Averaging a function depending only on the second coordinate of a product. -/
theorem avg_prod_snd {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (F : B → ℝ) :
    Probability.avg (fun p : A × B => F p.2) = Probability.avg F := by
  unfold Probability.avg
  by_cases hB : Fintype.card B = 0
  · have _hEmpty : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
    simp
  · have hA : (Fintype.card A : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hB' : (Fintype.card B : ℝ) ≠ 0 := by
      exact_mod_cast hB
    rw [Fintype.card_prod, Nat.cast_mul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    field_simp [hA, hB']

/-- Translation by a fixed additive offset is a finite equivalence. -/
def addRightEquiv [AddCommGroup V] (k : V) : V ≃ V where
  toFun x := x + k
  invFun x := x - k
  left_inv x := by
    exact add_sub_cancel_right x k
  right_inv x := by
    exact sub_add_cancel x k

/-- Uniform event probability is invariant under translating the sample. -/
theorem eventProb_add_right_eq [Fintype V] [AddCommGroup V]
    (E : V → Prop) (k : V) :
    Probability.eventProb (fun x : V => E (x + k)) = Probability.eventProb E := by
  exact Probability.eventProb_equiv (addRightEquiv k)
    (fun x : V => E (x + k)) E (fun _ => Iff.rfl)

/-- Error event: the candidate derivative `Q h x` differs from the true additive derivative
`f (x + h) - f x`. -/
def derivativeApproxError [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) (h x : V) : Prop :=
  Q h x ≠ additiveDerivative f h x

/-- Pair sample `(h,x)` for derivative approximation errors. -/
abbrev DerivativeApproxSample (V : Type*) :=
  V × V

/-- Derivative-approximation error on the pair sample `(h,x)`. -/
def derivativeApproxSampleError [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) (sample : DerivativeApproxSample V) : Prop :=
  derivativeApproxError f Q sample.1 sample.2

/-- Cocycle failure for an additive-derivative candidate family:
`Q (h + k) x ≠ Q h (x + k) + Q k x`. The true derivatives `D_h f` satisfy this identity with
equality. -/
def derivativeCocycleFailure [Add V] [Add K]
    (Q : V → V → K) (h k x : V) : Prop :=
  Q (h + k) x ≠ Q h (x + k) + Q k x

/--
If a candidate derivative family is exact at the three points appearing in the
cocycle identity, then it cannot fail the additive cocycle identity there.
-/
theorem not_derivativeCocycleFailure_of_no_approx_errors
    [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) (h k x : V)
    (hHK : ¬ derivativeApproxError f Q (h + k) x)
    (hH : ¬ derivativeApproxError f Q h (x + k))
    (hK : ¬ derivativeApproxError f Q k x) :
    ¬ derivativeCocycleFailure Q h k x := by
  intro hfail
  have eHK : Q (h + k) x = additiveDerivative f (h + k) x := by
    simpa [derivativeApproxError] using hHK
  have eH : Q h (x + k) = additiveDerivative f h (x + k) := by
    simpa [derivativeApproxError] using hH
  have eK : Q k x = additiveDerivative f k x := by
    simpa [derivativeApproxError] using hK
  exact hfail (by
    rw [eHK, eH, eK]
    exact additiveDerivative_cocycle f h k x)

/--
Every cocycle failure is caused by one of the three approximation errors in
the exact derivative cocycle identity.
-/
theorem derivativeCocycleFailure_imp_approx_error
    [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) (h k x : V)
    (hfail : derivativeCocycleFailure Q h k x) :
    derivativeApproxError f Q (h + k) x ∨
      derivativeApproxError f Q h (x + k) ∨
        derivativeApproxError f Q k x := by
  classical
  by_cases hHK : derivativeApproxError f Q (h + k) x
  · exact Or.inl hHK
  · by_cases hH : derivativeApproxError f Q h (x + k)
    · exact Or.inr (Or.inl hH)
    · by_cases hK : derivativeApproxError f Q k x
      · exact Or.inr (Or.inr hK)
      · exfalso
        exact not_derivativeCocycleFailure_of_no_approx_errors
          f Q h k x hHK hH hK hfail

/-- Triple sample `(h,k,x)` used for the additive cocycle test. -/
abbrev DerivativeCocycleSample (V : Type*) :=
  V × V × V

/-- The first direction `h` of a triple sample `(h,k,x)`. -/
def derivativeCocycleSampleH (sample : DerivativeCocycleSample V) : V :=
  sample.1

/-- The second direction `k` of a triple sample `(h,k,x)`. -/
def derivativeCocycleSampleK (sample : DerivativeCocycleSample V) : V :=
  sample.2.1

/-- The point `x` of a triple sample `(h,k,x)`. -/
def derivativeCocycleSampleX (sample : DerivativeCocycleSample V) : V :=
  sample.2.2

/-- Cocycle failure event on a triple sample. -/
def derivativeCocycleSampleFailure [Add V] [Add K]
    (Q : V → V → K) (sample : DerivativeCocycleSample V) : Prop :=
  derivativeCocycleFailure Q
    (derivativeCocycleSampleH sample)
    (derivativeCocycleSampleK sample)
    (derivativeCocycleSampleX sample)

/-- Approximation error for the combined direction `h+k`. -/
def derivativeCocycleSampleErrorHK [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) (sample : DerivativeCocycleSample V) : Prop :=
  derivativeApproxError f Q
    (derivativeCocycleSampleH sample + derivativeCocycleSampleK sample)
    (derivativeCocycleSampleX sample)

/-- Approximation error for the first direction, evaluated at the translated point `x+k`. -/
def derivativeCocycleSampleErrorH [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) (sample : DerivativeCocycleSample V) : Prop :=
  derivativeApproxError f Q
    (derivativeCocycleSampleH sample)
    (derivativeCocycleSampleX sample + derivativeCocycleSampleK sample)

/-- Approximation error for the second direction. -/
def derivativeCocycleSampleErrorK [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) (sample : DerivativeCocycleSample V) : Prop :=
  derivativeApproxError f Q
    (derivativeCocycleSampleK sample)
    (derivativeCocycleSampleX sample)

/-- Approximation error for the first direction at the untranslated point. -/
def derivativeCocycleSampleErrorHX [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) (sample : DerivativeCocycleSample V) : Prop :=
  derivativeApproxError f Q
    (derivativeCocycleSampleH sample)
    (derivativeCocycleSampleX sample)

/-- Pair derivative-approximation error decomposed as an average over directions. -/
theorem derivativeApproxSampleError_eventProb_eq_avg_direction
    [Fintype V] [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeApproxSampleError f Q) =
      Probability.avg
        (fun h : V =>
          Probability.eventProb (fun x : V => derivativeApproxError f Q h x)) := by
  rw [Probability.eventProb_prod_eq_avg_right]
  rfl

/-- Pair derivative-approximation error decomposed as an average over points. -/
theorem derivativeApproxSampleError_eventProb_eq_avg_point
    [Fintype V] [Add V] [Sub K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeApproxSampleError f Q) =
      Probability.avg
        (fun x : V =>
          Probability.eventProb (fun h : V => derivativeApproxError f Q h x)) := by
  rw [Probability.eventProb_prod_eq_avg_left]
  rfl

/-- Translation of the point variable preserves derivative-approximation error mass. -/
theorem derivativeApproxError_translatedPoint_eventProb_eq
    [Fintype V] [AddCommGroup V] [Sub K]
    (f : V → K) (Q : V → V → K) (h k : V) :
    Probability.eventProb (fun x : V => derivativeApproxError f Q h (x + k)) =
      Probability.eventProb (fun x : V => derivativeApproxError f Q h x) :=
  eventProb_add_right_eq (fun x : V => derivativeApproxError f Q h x) k

/-- Translation of the direction variable preserves derivative-approximation error mass. -/
theorem derivativeApproxError_translatedDirection_eventProb_eq
    [Fintype V] [AddCommGroup V] [Sub K]
    (f : V → K) (Q : V → V → K) (k x : V) :
    Probability.eventProb (fun h : V => derivativeApproxError f Q (h + k) x) =
      Probability.eventProb (fun h : V => derivativeApproxError f Q h x) :=
  eventProb_add_right_eq (fun h : V => derivativeApproxError f Q h x) k

/-- For fixed `h`, the `H` cocycle error has the ordinary point-error mass. -/
theorem derivativeCocycleSampleErrorH_fiber_eventProb_eq_point
    [Fintype V] [Nonempty V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) (h : V) :
    Probability.eventProb
        (fun sample : V × V => derivativeCocycleSampleErrorH f Q (h, sample)) =
      Probability.eventProb (fun x : V => derivativeApproxError f Q h x) := by
  rw [Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg
        (fun k : V =>
          Probability.eventProb
            (fun x : V => derivativeCocycleSampleErrorH f Q (h, (k, x)))) =
      Probability.avg
        (fun _k : V =>
          Probability.eventProb (fun x : V => derivativeApproxError f Q h x)) := by
        apply Probability.avg_eq_of_const
        intro k
        change
          Probability.eventProb (fun x : V => derivativeApproxError f Q h (x + k)) =
            Probability.eventProb (fun x : V => derivativeApproxError f Q h x)
        exact derivativeApproxError_translatedPoint_eventProb_eq f Q h k
    _ = Probability.eventProb (fun x : V => derivativeApproxError f Q h x) :=
        avg_const_of_nonempty _

/-- The `K` cocycle error has exactly the ordinary pair-error mass. -/
theorem derivativeCocycleSampleErrorK_eventProb_eq_pair
    [Fintype V] [Nonempty V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeCocycleSampleErrorK f Q) =
      Probability.eventProb (derivativeApproxSampleError f Q) := by
  rw [Probability.eventProb_prod_eq_avg_right]
  change Probability.avg
      (fun _h : V => Probability.eventProb (derivativeApproxSampleError f Q)) =
    Probability.eventProb (derivativeApproxSampleError f Q)
  exact avg_const_of_nonempty _

/-- The `H` cocycle error has exactly the ordinary pair-error mass. -/
theorem derivativeCocycleSampleErrorH_eventProb_eq_pair
    [Fintype V] [Nonempty V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeCocycleSampleErrorH f Q) =
      Probability.eventProb (derivativeApproxSampleError f Q) := by
  rw [Probability.eventProb_prod_eq_avg_right]
  rw [derivativeApproxSampleError_eventProb_eq_avg_direction f Q]
  apply Probability.avg_eq_of_const
  intro h
  exact derivativeCocycleSampleErrorH_fiber_eventProb_eq_point f Q h

/-- For fixed `(k,x)`, the `HK` cocycle error has the ordinary direction-error mass. -/
theorem derivativeCocycleSampleErrorHK_fiber_eventProb_eq_direction
    [Fintype V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) (k x : V) :
    Probability.eventProb
        (fun h : V => derivativeCocycleSampleErrorHK f Q (h, (k, x))) =
      Probability.eventProb (fun h : V => derivativeApproxError f Q h x) := by
  change
    Probability.eventProb (fun h : V => derivativeApproxError f Q (h + k) x) =
      Probability.eventProb (fun h : V => derivativeApproxError f Q h x)
  exact derivativeApproxError_translatedDirection_eventProb_eq f Q k x

/-- The `HK` cocycle error has exactly the ordinary pair-error mass. -/
theorem derivativeCocycleSampleErrorHK_eventProb_eq_pair
    [Fintype V] [Nonempty V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeCocycleSampleErrorHK f Q) =
      Probability.eventProb (derivativeApproxSampleError f Q) := by
  rw [Probability.eventProb_prod_eq_avg_left]
  rw [derivativeApproxSampleError_eventProb_eq_avg_point f Q]
  calc
    Probability.avg
        (fun sample : V × V =>
          Probability.eventProb
            (fun h : V => derivativeCocycleSampleErrorHK f Q (h, sample))) =
      Probability.avg
        (fun sample : V × V =>
          Probability.eventProb
            (fun h : V => derivativeApproxError f Q h sample.2)) := by
        apply Probability.avg_eq_of_const
        intro sample
        exact derivativeCocycleSampleErrorHK_fiber_eventProb_eq_direction
          f Q sample.1 sample.2
    _ =
      Probability.avg
        (fun x : V =>
          Probability.eventProb (fun h : V => derivativeApproxError f Q h x)) :=
        avg_prod_snd
          (A := V) (B := V)
          (F := fun x : V =>
            Probability.eventProb (fun h : V => derivativeApproxError f Q h x))

/--
Sampled cocycle failures are contained in the union of the three sampled
derivative-approximation errors.
-/
theorem derivativeCocycleSampleFailure_imp_errors
    [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) (sample : DerivativeCocycleSample V)
    (hfail : derivativeCocycleSampleFailure Q sample) :
    derivativeCocycleSampleErrorHK f Q sample ∨
      derivativeCocycleSampleErrorH f Q sample ∨
        derivativeCocycleSampleErrorK f Q sample := by
  exact derivativeCocycleFailure_imp_approx_error
    f Q
    (derivativeCocycleSampleH sample)
    (derivativeCocycleSampleK sample)
    (derivativeCocycleSampleX sample)
    hfail

/--
Probability form of the approximate-cocycle bookkeeping: the cocycle failure
probability is at most the sum of the three derivative-approximation error
probabilities.
-/
theorem derivativeCocycleFailure_eventProb_le_error_sum
    [Fintype V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeCocycleSampleFailure Q) ≤
      Probability.eventProb (derivativeCocycleSampleErrorHK f Q) +
        Probability.eventProb (derivativeCocycleSampleErrorH f Q) +
          Probability.eventProb (derivativeCocycleSampleErrorK f Q) := by
  exact Probability.eventProb_union3_le
    (Bad := derivativeCocycleSampleFailure Q)
    (A := derivativeCocycleSampleErrorHK f Q)
    (B := derivativeCocycleSampleErrorH f Q)
    (C := derivativeCocycleSampleErrorK f Q)
    (derivativeCocycleSampleFailure_imp_errors f Q)

/--
Uniform averaged form of the approximate-cocycle step: if `Q` is close to the
true additive derivative on a random pair `(h,x)`, then the cocycle defect of
`Q` on a random triple `(h,k,x)` is bounded by three times that pair error.
-/
theorem derivativeCocycleFailure_eventProb_le_three_pair_error
    [Fintype V] [Nonempty V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) :
    Probability.eventProb (derivativeCocycleSampleFailure Q) ≤
      3 * Probability.eventProb (derivativeApproxSampleError f Q) := by
  have hsum := derivativeCocycleFailure_eventProb_le_error_sum f Q
  rw [derivativeCocycleSampleErrorHK_eventProb_eq_pair f Q,
    derivativeCocycleSampleErrorH_eventProb_eq_pair f Q,
    derivativeCocycleSampleErrorK_eventProb_eq_pair f Q] at hsum
  linarith

/--
Bounded-error form of `derivativeCocycleFailure_eventProb_le_error_sum`.
-/
theorem derivativeCocycleFailure_eventProb_le_of_error_bounds
    [Fintype V] [AddCommGroup V] [AddCommGroup K]
    (f : V → K) (Q : V → V → K) {εHK εH εK : ℝ}
    (hHK : Probability.eventProb (derivativeCocycleSampleErrorHK f Q) ≤ εHK)
    (hH : Probability.eventProb (derivativeCocycleSampleErrorH f Q) ≤ εH)
    (hK : Probability.eventProb (derivativeCocycleSampleErrorK f Q) ≤ εK) :
    Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ εHK + εH + εK := by
  have hsum := derivativeCocycleFailure_eventProb_le_error_sum f Q
  linarith

end FiniteDifference

end

end Grassmann.Affine
