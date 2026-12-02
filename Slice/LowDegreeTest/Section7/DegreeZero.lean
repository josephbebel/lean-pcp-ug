import Slice.LowDegreeTest.Section7.SmallDimension

/-!
# Section 7: the degree-zero tester

The case `d = 0` of the balanced-slice tester of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*Low-Degree Testing Over Boolean Slices* (ECCC TR26-152), handled separately from `d ≥ 1`. Two
independent uniform slice points are queried, and the test rejects exactly when the two values
differ. It has perfect completeness, and its rejection probability is at least the distance of
`f` to the constants.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The two-query test for constant functions on the balanced slice `Slice (2 * n) n`: query two
independent uniform points and accept when the values agree. -/
noncomputable def constantPairSliceTest {n : ℕ} {G : Type*} :
    FiniteQueryTest (Slice (2 * n) n) G 2 :=
  { Seed := Slice (2 * n) n × Slice (2 * n) n
    seedFintype := inferInstance
    seedNonempty := by
      rcases Fintype.card_pos_iff.mp
        (card_slice_pos (n := 2 * n) (m := n) (by omega)) with ⟨S⟩
      exact ⟨(S, S)⟩
    query := fun r i => if i = 0 then r.1 else r.2
    accepts := fun _ answers => answers 0 = answers 1 }

@[simp]
lemma constantPairSliceTest_rejectionEvent
    {n : ℕ} {G : Type*} (f : Slice (2 * n) n → G)
    (r : (constantPairSliceTest (n := n) (G := G)).Seed) :
    (constantPairSliceTest (n := n) (G := G)).rejectionEvent f r ↔
      f r.1 ≠ f r.2 := by
  simp [constantPairSliceTest, FiniteQueryTest.rejectionEvent,
    FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView]

/-- Degree-zero slice polynomials are constant, so the pair test has perfect
completeness. -/
theorem constantPairSliceTest_perfectCompleteness
    {n : ℕ} {G : Type*} [AddCommGroup G] :
    (constantPairSliceTest (n := n) (G := G)).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        sliceCoordinate 0 f) := by
  intro f hf r
  rcases hf with ⟨p, hp, hrepr⟩
  change f r.1 = f r.2
  rw [← hrepr r.1, ← hrepr r.2]
  exact eval_groupPolynomial_degree_zero_eq p hp r.1 r.2

/-- The rejection probability of `constantPairSliceTest` on `f` is at least the normalized
distance of `f` to degree `0`. The proof compares `f` with the constant polynomial at its
plurality value. -/
theorem constantPairSliceTest_rejectionProbability_ge_degreeZeroDistance
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * n) n → G) :
    claim81SliceDegreeDistance (d := 0) f ≤
      (constantPairSliceTest (n := n) (G := G)).rejectionProbability f := by
  classical
  let _ : DecidableEq G := Classical.decEq G
  let _ : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp
      (card_slice_pos (n := 2 * n) (m := n) (by omega))
  let c : G := PCP.ALMSS.pluralityValue f
  let p : GroupPolynomial (Fin (2 * n)) G := ⟨[(c, ∅)]⟩
  have hp : p.HasDegreeAtMost 0 := by
    intro term hterm
    simp [p] at hterm
    subst term
    simp
  have heval : ∀ x : Slice (2 * n) n,
      GroupPolynomial.eval p sliceCoordinate x = c := by
    intro x
    simp [p, GroupPolynomial.eval, GroupPolynomial.monomialEval]
  have hcount :
      claim81SliceMismatchCount f p =
        (Finset.univ.filter
          (fun x : Slice (2 * n) n => ¬ f x = c)).card := by
    unfold claim81SliceMismatchCount
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heval x]
  have hcount_le :
      claim81SliceMismatchCount f p ≤
        Fintype.card (Slice (2 * n) n) := by
    simpa [claim81SliceMismatchCount] using
      (Finset.card_filter_le
        (s := (Finset.univ : Finset (Slice (2 * n) n)))
        (p := fun x =>
          f x ≠ GroupPolynomial.eval p sliceCoordinate x))
  have hmem :
      claim81SliceMismatchCount f p ∈ claim81SliceDistanceCounts 0 f := by
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · exact ⟨p, hp, rfl⟩
  have hmin :
      (claim81SliceDistanceCounts 0 f).min'
          (claim81SliceDistanceCounts_nonempty f) ≤
        claim81SliceMismatchCount f p :=
    Finset.min'_le _ _ hmem
  have hdistance :
      claim81SliceDegreeDistance (d := 0) f ≤
        Probability.eventProb (fun x : Slice (2 * n) n => f x ≠ c) := by
    unfold claim81SliceDegreeDistance
    dsimp
    rw [Probability.eventProb_eq_filter_card_div,
      Finset.filter_congr_decidable]
    apply (div_le_div_iff_of_pos_right (by positivity :
      (Fintype.card (Slice (2 * n) n) : ℝ) > 0)).2
    calc
      ((claim81SliceDistanceCounts 0 f).min'
          (claim81SliceDistanceCounts_nonempty f) : ℝ) ≤
          (claim81SliceMismatchCount f p : ℝ) := by
        exact_mod_cast hmin
      _ = ((Finset.univ.filter
          (fun x : Slice (2 * n) n => ¬ f x = c)).card : ℝ) := by
        exact_mod_cast hcount
  calc
    claim81SliceDegreeDistance (d := 0) f ≤
        Probability.eventProb (fun x : Slice (2 * n) n => f x ≠ c) := hdistance
    _ ≤ Probability.eventProb
        (fun r : Slice (2 * n) n × Slice (2 * n) n =>
          f r.1 ≠ f r.2) := by
      simpa [c] using eventProb_ne_pluralityValue_le_pair f
    _ = (constantPairSliceTest (n := n) (G := G)).rejectionProbability f := by
      unfold FiniteQueryTest.rejectionProbability
      apply congrArg Probability.eventProb
      funext r
      exact propext (constantPairSliceTest_rejectionEvent f r).symm

end

end Slice.LowDegreeTest
