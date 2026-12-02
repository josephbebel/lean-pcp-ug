import Slice.LowDegreeTest.Section8.LocalExpectation

/-!
# Algorithm 2: restricting to a random `2k`-subset (TR26-152, Section 8)

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). Algorithm 2 tests a function `f` on the slice `Slice n k` by choosing a uniformly
random set `U` of `2k` coordinates (an element of `claim82Carrier n (2 * k)`), restricting `f` to
the weight-`k` sets inside `U`, and running a balanced-slice tester on `Slice (2 * k) k` after
renumbering `U` in increasing order. This file defines that test (`algorithm2CarrierLift`), shows
that its rejection probability is the average over `U` of the balanced tester's rejection
probability on the restriction, and that it accepts every degree-`d` function with probability one
when the balanced tester does.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The order-preserving identification of `Fin (2 * k)` with the coordinates of a
`2k`-element subset `U` of `Fin n`. -/
noncomputable def claim81CarrierCardEquiv
    {n k : ℕ} (U : claim82Carrier n (2 * k)) :
    Fin (2 * k) ≃ Fin U.1.card :=
  (Fin.castOrderIso (Finset.mem_powersetCard.mp U.2).2.symm).toEquiv

/-- The weight-`k` subset of `Fin n` corresponding to a point of `Slice (2 * k) k` under the
order-preserving identification of `Fin (2 * k)` with `U`. -/
noncomputable def claim81NormalizedCarrierLift
    {n k : ℕ} (U : claim82Carrier n (2 * k))
    (x : Slice (2 * k) k) : Slice n k :=
  carrierLiftSlice U.1 rfl
    (claim81SliceEquiv (claim81CarrierCardEquiv U) x)

/-- The paper's restriction `f^(U)`, written on the balanced slice `Slice (2 * k) k`. -/
noncomputable def claim81NormalizedRestrictedFunction
    {n k : ℕ} {G : Type*}
    (f : Slice n k → G) (U : claim82Carrier n (2 * k)) :
    Slice (2 * k) k → G :=
  fun x => f (claim81NormalizedCarrierLift U x)

/-- Renumbering the coordinates of `U` does not change the degree-`d` distance of the
restriction `f^(U)` that appears in Lemma 8.1. -/
lemma claim81NormalizedRestrictedFunction_distance
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) (U : claim82Carrier n (2 * k)) :
    claim81SliceDegreeDistance (d := d)
        (claim81NormalizedRestrictedFunction f U) =
      claim81SliceDegreeDistance (d := d)
        (claim81RestrictedFunction f U) := by
  change claim81SliceDegreeDistance (d := d)
      (fun x => claim81RestrictedFunction f U
        (claim81SliceEquiv (claim81CarrierCardEquiv U) x)) = _
  exact claim81SliceDegreeDistance_equiv
    (d := d) (claim81CarrierCardEquiv U)
    (claim81RestrictedFunction f U)

/-- If `f` has degree at most `d`, so does each restriction `f^(U)` written on
`Slice (2 * k) k`. This is the completeness step of Algorithm 2. -/
theorem isPolynomialOfDegreeAtMost_normalizedRestrictedFunction
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hk : 0 < k) (f : Slice n k → G)
    (hf : GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate d f)
    (U : claim82Carrier n (2 * k)) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate d
      (claim81NormalizedRestrictedFunction f U) := by
  rcases hf with ⟨p, hp, hrepr⟩
  let e : Fin (2 * k) ≃ Fin U.1.card := claim81CarrierCardEquiv U
  let pLocal : GroupPolynomial (Fin U.1.card) G :=
    carrierRestrictPolynomial U.1 rfl p
  let pCanonical : GroupPolynomial (Fin (2 * k)) G :=
    claim81MapPolynomial e.symm pLocal
  have hpLocal : pLocal.HasDegreeAtMost d := by
    exact claim81_carrierRestrictPolynomial_hasDegreeAtMost U.1 rfl p hp
  have hpCanonical : pCanonical.HasDegreeAtMost d := by
    exact claim81MapPolynomial_hasDegreeAtMost e.symm pLocal hpLocal
  refine ⟨pCanonical, hpCanonical, ?_⟩
  intro x
  have hmap := claim81MapPolynomial_eval e.symm pLocal
    (claim81SliceEquiv e x)
  have hcancel :
      claim81SliceEquiv e.symm (claim81SliceEquiv e x) = x := by
    exact (claim81SliceEquiv e).symm_apply_apply x
  rw [hcancel] at hmap
  have hmap' :
      GroupPolynomial.eval pCanonical sliceCoordinate x =
        GroupPolynomial.eval pLocal sliceCoordinate
          (claim81SliceEquiv e x) := by
    simpa [pCanonical] using hmap
  have hUcard : U.1.card = 2 * k :=
    (Finset.mem_powersetCard.mp U.2).2
  have hUpos : 0 < U.1.card := by omega
  calc
    GroupPolynomial.eval pCanonical sliceCoordinate x =
        GroupPolynomial.eval pLocal sliceCoordinate
          (claim81SliceEquiv e x) := hmap'
    _ = GroupPolynomial.eval p sliceCoordinate
        (carrierLiftSlice U.1 rfl (claim81SliceEquiv e x)) := by
      exact carrierRestrictPolynomial_eval_eq U.1 rfl
        hUpos p (claim81SliceEquiv e x)
    _ = f (carrierLiftSlice U.1 rfl (claim81SliceEquiv e x)) :=
      hrepr _
    _ = claim81NormalizedRestrictedFunction f U x := by
      rfl

/-- Algorithm 2: from a test `T` on `Slice (2 * k) k`, the test on `Slice n k` that draws a
uniformly random `2k`-subset `U` and a seed of `T`, and runs `T` on the restriction `f^(U)`. -/
noncomputable def algorithm2CarrierLift
    {n k q : ℕ} {G : Type*} (h2kn : 2 * k ≤ n)
    (T : FiniteQueryTest (Slice (2 * k) k) G q) :
    FiniteQueryTest (Slice n k) G q := by
  let _ : Fintype T.Seed := T.seedFintype
  exact
    { Seed := claim82Carrier n (2 * k) × T.Seed
      seedFintype := inferInstance
      seedNonempty := by
        have hCarrier : Nonempty (claim82Carrier n (2 * k)) := by
          rw [← Fintype.card_pos_iff, Fintype.card_coe]
          simp only [claim82Carrier, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
          exact Nat.choose_pos h2kn
        exact ⟨(Classical.choice hCarrier, Classical.choice T.seedNonempty)⟩
      query := fun r i =>
        claim81NormalizedCarrierLift r.1 (T.query r.2 i)
      accepts := fun r answers => T.accepts r.2 answers }

@[simp]
theorem algorithm2CarrierLift_acceptanceEvent
    {n k q : ℕ} {G : Type*} (h2kn : 2 * k ≤ n)
    (T : FiniteQueryTest (Slice (2 * k) k) G q)
    (f : Slice n k → G) (r : (algorithm2CarrierLift h2kn T).Seed) :
    (algorithm2CarrierLift h2kn T).acceptanceEvent f r =
      T.acceptanceEvent (claim81NormalizedRestrictedFunction f r.1) r.2 := by
  rfl

@[simp]
theorem algorithm2CarrierLift_rejectionEvent
    {n k q : ℕ} {G : Type*} (h2kn : 2 * k ≤ n)
    (T : FiniteQueryTest (Slice (2 * k) k) G q)
    (f : Slice n k → G) (r : (algorithm2CarrierLift h2kn T).Seed) :
    (algorithm2CarrierLift h2kn T).rejectionEvent f r =
      T.rejectionEvent (claim81NormalizedRestrictedFunction f r.1) r.2 := by
  rfl

/-- The rejection probability of `T` on the restriction `f^(U)`, for a fixed subset `U`. -/
noncomputable def algorithm2CarrierFiberRejectionProbability
    {n k q : ℕ} {G : Type*}
    (T : FiniteQueryTest (Slice (2 * k) k) G q)
    (f : Slice n k → G) (U : claim82Carrier n (2 * k)) : ℝ := by
  let _ : Fintype T.Seed := T.seedFintype
  exact Probability.eventProb (fun r : T.Seed =>
    T.rejectionEvent (claim81NormalizedRestrictedFunction f U) r)

/-- The rejection probability of Algorithm 2 is the average over `U` of the rejection
probability of `T` on `f^(U)` (Fubini for the product seed space). -/
theorem algorithm2CarrierLift_rejectionProbability_eq_avg_fiber
    {n k q : ℕ} {G : Type*} (h2kn : 2 * k ≤ n)
    (T : FiniteQueryTest (Slice (2 * k) k) G q)
    (f : Slice n k → G) :
    (algorithm2CarrierLift h2kn T).rejectionProbability f =
      Probability.avg (fun U : claim82Carrier n (2 * k) =>
        algorithm2CarrierFiberRejectionProbability T f U) := by
  let _ : Fintype T.Seed := T.seedFintype
  let _ : Nonempty T.Seed := T.seedNonempty
  let _ : Nonempty (claim82Carrier n (2 * k)) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp only [claim82Carrier, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos h2kn
  change
    Probability.avg (fun r : claim82Carrier n (2 * k) × T.Seed =>
      if T.rejectionEvent
          (claim81NormalizedRestrictedFunction f r.1) r.2 then
        (1 : ℝ) else 0) =
      Probability.avg (fun U : claim82Carrier n (2 * k) =>
        Probability.avg (fun r : T.Seed =>
          if T.rejectionEvent
              (claim81NormalizedRestrictedFunction f U) r then
            (1 : ℝ) else 0))
  exact Probability.avg_prod_eq_avg_avg (fun U r =>
    if T.rejectionEvent (claim81NormalizedRestrictedFunction f U) r then
      (1 : ℝ) else 0)

/-- If `T` accepts every degree-`d` function on `Slice (2 * k) k` with probability one, then so
does Algorithm 2 on `Slice n k`. -/
theorem algorithm2CarrierLift_perfectCompleteness
    {n k q d : ℕ} {G : Type*} [AddCommGroup G]
    (hk : 0 < k) (h2kn : 2 * k ≤ n)
    (T : FiniteQueryTest (Slice (2 * k) k) G q)
    (hT : T.PerfectCompleteness
      (fun g => GroupPolynomial.IsPolynomialOfDegreeAtMost
        sliceCoordinate d g)) :
    (algorithm2CarrierLift h2kn T).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        sliceCoordinate d f) := by
  intro f hf r
  have hlocal :=
    isPolynomialOfDegreeAtMost_normalizedRestrictedFunction hk f hf r.1
  simpa only [algorithm2CarrierLift_acceptanceEvent] using
    hT _ hlocal r.2

end

end Slice.LowDegreeTest
