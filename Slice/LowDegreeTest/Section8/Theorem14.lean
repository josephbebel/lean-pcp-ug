import Slice.LowDegreeTest.Section8.CarrierLift

/-!
# Theorem 1.4 of TR26-152: low-degree testing on imbalanced slices

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). This file proves Theorem 1.4 (`exists_imbalancedSliceLowDegreeTester`). For
`d ≥ 1` the tester is Algorithm 2 (`algorithm2CarrierLift`) applied to the balanced-slice tester
of Theorem 1.1, and its soundness follows from Lemma 8.1 in the form
`claim81_localDistance_avg_ge`. For `d = 0` it is the two-query test that checks `f` at two
independent uniform points for equality.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

/-! ### Degree zero: the two-query test on a nonempty slice -/

/-- The two-query test on `Slice n k` that picks two independent uniform points and accepts if
`f` takes the same value at both. -/
noncomputable def constantPairGeneralSliceTest
    {n k : ℕ} {G : Type*} (hkn : k ≤ n) :
    FiniteQueryTest (Slice n k) G 2 :=
  { Seed := Slice n k × Slice n k
    seedFintype := inferInstance
    seedNonempty := by
      rcases Fintype.card_pos_iff.mp
        (card_slice_pos (n := n) (m := k) hkn) with ⟨S⟩
      exact ⟨(S, S)⟩
    query := fun r i => if i = 0 then r.1 else r.2
    accepts := fun _ answers => answers 0 = answers 1 }

@[simp]
lemma constantPairGeneralSliceTest_rejectionEvent
    {n k : ℕ} {G : Type*} (hkn : k ≤ n) (f : Slice n k → G)
    (r : (constantPairGeneralSliceTest (G := G) hkn).Seed) :
    (constantPairGeneralSliceTest (G := G) hkn).rejectionEvent f r ↔
      f r.1 ≠ f r.2 := by
  simp [constantPairGeneralSliceTest, FiniteQueryTest.rejectionEvent,
    FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView]

/-- The two-query test accepts every constant function (degree `0`) with probability one. -/
theorem constantPairGeneralSliceTest_perfectCompleteness
    {n k : ℕ} {G : Type*} [AddCommGroup G] (hkn : k ≤ n) :
    (constantPairGeneralSliceTest (G := G) hkn).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        sliceCoordinate 0 f) := by
  intro f hf r
  rcases hf with ⟨p, hp, hrepr⟩
  change f r.1 = f r.2
  rw [← hrepr r.1, ← hrepr r.2]
  exact eval_groupPolynomial_degree_zero_eq p hp r.1 r.2

/-- On a nonempty slice, the rejection probability of the two-query test is at least the
distance of `f` to the constant functions. -/
theorem constantPairGeneralSliceTest_rejectionProbability_ge_degreeZeroDistance
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (f : Slice n k → G) :
    claim81SliceDegreeDistance (d := 0) f ≤
      (constantPairGeneralSliceTest (G := G) hkn).rejectionProbability f := by
  classical
  let _ : DecidableEq G := Classical.decEq G
  let _ : Nonempty (Slice n k) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := k) hkn)
  let c : G := PCP.ALMSS.pluralityValue f
  let p : GroupPolynomial (Fin n) G := ⟨[(c, ∅)]⟩
  have hp : p.HasDegreeAtMost 0 := by
    intro term hterm
    simp [p] at hterm
    subst term
    simp
  have heval : ∀ x : Slice n k,
      GroupPolynomial.eval p sliceCoordinate x = c := by
    intro x
    simp [p, GroupPolynomial.eval, GroupPolynomial.monomialEval]
  have hdistance :
      claim81SliceDegreeDistance (d := 0) f ≤
        Probability.eventProb (fun x : Slice n k => f x ≠ c) := by
    have hcandidate :=
      claim81SliceDegreeDistance_le_eventProb_of_degree f p hp
    calc
      claim81SliceDegreeDistance (d := 0) f ≤
          Probability.eventProb (fun x : Slice n k =>
            f x ≠ GroupPolynomial.eval p sliceCoordinate x) := hcandidate
      _ = Probability.eventProb (fun x : Slice n k => f x ≠ c) := by
        apply congrArg Probability.eventProb
        funext x
        rw [heval x]
  calc
    claim81SliceDegreeDistance (d := 0) f ≤
        Probability.eventProb (fun x : Slice n k => f x ≠ c) := hdistance
    _ ≤ Probability.eventProb
        (fun r : Slice n k × Slice n k => f r.1 ≠ f r.2) := by
      simpa [c] using eventProb_ne_pluralityValue_le_pair f
    _ = (constantPairGeneralSliceTest
        (G := G) hkn).rejectionProbability f := by
      unfold FiniteQueryTest.rejectionProbability
      apply congrArg Probability.eventProb
      funext r
      exact propext
        (constantPairGeneralSliceTest_rejectionEvent hkn f r).symm

/-! ### Theorem 1.4 -/

/-- Theorem 1.4 of TR26-152. There are `Cquery` and a positive `c : ℕ → ℝ` such that for every
abelian group `G` and all `d, n, k` with `0 < k`, `4d ≤ k` and `2k ≤ n`, there is a test on
`Slice n k` with at most `2^(Cquery * (d + 1))` queries that accepts every degree-`d` function with
probability one and rejects every `f` with probability at least `c d · δ_d(f)`. The query bound
`exp(O(d))` is stronger than the paper's `exp(d^{O(1)})`. -/
theorem exists_imbalancedSliceLowDegreeTester :
    ∃ Cquery : ℕ, ∃ c : ℕ → ℝ,
      (∀ d : ℕ, 0 < c d) ∧
      ∀ (G : Type u) [AddCommGroup G] (d n k : ℕ),
        0 < k → 4 * d ≤ k → 2 * k ≤ n →
        ∃ q : ℕ, ∃ T : FiniteQueryTest.{0, u, 0} (Slice n k) G q,
          q ≤ 2 ^ (Cquery * (d + 1)) ∧
          T.PerfectCompleteness
            (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
              sliceCoordinate d f) ∧
          ∀ f : Slice n k → G,
            c d * claim81SliceDegreeDistance (d := d) f ≤
              T.rejectionProbability f := by
  obtain ⟨Cbalanced, cBalanced, hcBalanced, hbalanced⟩ :=
    exists_balancedSliceLowDegreeTester.{u}
  obtain ⟨cLocal, hcLocal, hlocal⟩ := claim81_localDistance_avg_ge.{u}
  let Cquery := Cbalanced + 1
  let c : ℕ → ℝ := fun d =>
    if d = 0 then 1 else cBalanced d * cLocal d
  refine ⟨Cquery, c, ?_, ?_⟩
  · intro d
    by_cases hd0 : d = 0
    · simp [c, hd0]
    · rw [show c d = cBalanced d * cLocal d by simp [c, hd0]]
      exact mul_pos (hcBalanced d) (hcLocal d)
  · intro G instG d n k hk h4d h2kn
    have hkn : k ≤ n := by omega
    by_cases hd0 : d = 0
    · subst d
      refine ⟨2, constantPairGeneralSliceTest hkn, ?_,
        constantPairGeneralSliceTest_perfectCompleteness hkn, ?_⟩
      · dsimp [Cquery]
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ((Cbalanced + 1) * (0 + 1)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      · intro f
        simpa [c] using
          constantPairGeneralSliceTest_rejectionProbability_ge_degreeZeroDistance
            hkn f
    · have hd : 0 < d := Nat.zero_lt_of_ne_zero hd0
      obtain ⟨q, T, hq, hcomplete, hsound⟩ :=
        hbalanced G d k hk
      refine ⟨q, algorithm2CarrierLift h2kn T, ?_,
        algorithm2CarrierLift_perfectCompleteness hk h2kn T hcomplete, ?_⟩
      · calc
          q ≤ 2 ^ (Cbalanced * (d + 1)) := hq
          _ ≤ 2 ^ ((Cbalanced + 1) * (d + 1)) :=
            Nat.pow_le_pow_right (by decide) (by
              rw [Nat.add_mul]
              omega)
          _ = 2 ^ (Cquery * (d + 1)) := by rfl
      · intro f
        have hn : 0 < n := by omega
        have h8d : 8 * d ≤ 2 * k := by omega
        have hlocalAt := hlocal n k d G hn hk hd h2kn h8d f
        have hpoint : ∀ U : claim82Carrier n (2 * k),
            cBalanced d * claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction f U) ≤
              algorithm2CarrierFiberRejectionProbability T f U := by
          intro U
          have hsoundU := hsound (claim81NormalizedRestrictedFunction f U)
          rw [claim81NormalizedRestrictedFunction_distance f U] at hsoundU
          change cBalanced d * claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f U) ≤
            T.rejectionProbability (claim81NormalizedRestrictedFunction f U)
          exact hsoundU
        have havgSound :
            cBalanced d * Probability.avg
                (fun U : claim82Carrier n (2 * k) =>
                  claim81SliceDegreeDistance (d := d)
                    (claim81RestrictedFunction f U)) ≤
              (algorithm2CarrierLift h2kn T).rejectionProbability f := by
          calc
            cBalanced d * Probability.avg
                (fun U : claim82Carrier n (2 * k) =>
                  claim81SliceDegreeDistance (d := d)
                    (claim81RestrictedFunction f U)) =
                Probability.avg (fun U : claim82Carrier n (2 * k) =>
                  cBalanced d * claim81SliceDegreeDistance (d := d)
                    (claim81RestrictedFunction f U)) := by
              rw [Probability.avg_mul_left]
            _ ≤ Probability.avg (fun U : claim82Carrier n (2 * k) =>
                algorithm2CarrierFiberRejectionProbability T f U) :=
              Probability.avg_le_avg hpoint
            _ = (algorithm2CarrierLift h2kn T).rejectionProbability f :=
              (algorithm2CarrierLift_rejectionProbability_eq_avg_fiber
                h2kn T f).symm
        rw [show c d = cBalanced d * cLocal d by simp [c, hd0]]
        calc
          (cBalanced d * cLocal d) *
              claim81SliceDegreeDistance (d := d) f =
              cBalanced d *
                (cLocal d * claim81SliceDegreeDistance (d := d) f) := by
            ring
          _ ≤ cBalanced d * Probability.avg
              (fun U : claim82Carrier n (2 * k) =>
                claim81SliceDegreeDistance (d := d)
                  (claim81RestrictedFunction f U)) :=
            mul_le_mul_of_nonneg_left hlocalAt
              (le_of_lt (hcBalanced d))
          _ ≤ (algorithm2CarrierLift h2kn T).rejectionProbability f :=
            havgSound

end

end Slice.LowDegreeTest
