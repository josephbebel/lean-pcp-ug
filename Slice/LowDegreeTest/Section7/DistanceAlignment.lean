import Slice.LowDegreeTest.Section7.ExpectationEndpoint

/-!
# Section 7: matching distance with no cube factor

For a function on the balanced slice, viewed on the mixed domain with no Boolean-cube factor
(`n₁ = 0`), the matching-restriction distance equals the cube-degree distance of the matching
restriction `b ↦ f (matchingCompletion M b)`
(`matchingRestrictionDistance_eq_cubeDegreeDistance_zero`). This identifies the distance in the
Section 7 analysis of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over
Boolean Slices* (ECCC TR26-152), with the cube distance tested in Algorithm 1.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The polynomial on `Fin n` obtained from a polynomial on `MatchingVariable 0 n` by removing
the empty `Fin 0` summand of its variables. -/
noncomputable def zeroSourceMatchingPolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MatchingVariable 0 n) G) :
    GroupPolynomial (Fin n) G :=
  groupPolynomialMap (Sum.elim Fin.elim0 id) p

/-- Removing the empty source-cube variable summand preserves the mismatch
count against a balanced-slice matching restriction. -/
lemma matchingErrorSet_card_eq_cubeMismatchCount_zeroSource
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (f : Slice (2 * n) n → G)
    (p : GroupPolynomial (MatchingVariable 0 n) G) :
    (matchingErrorSet M (fun (_ : BooleanCube 0) S => f S) p).card =
      cubeMismatchCount (fun b => f (matchingCompletion M b))
        (zeroSourceMatchingPolynomial p) := by
  classical
  have heval (z : BooleanCube 0 × BooleanCube n) :
      GroupPolynomial.eval (zeroSourceMatchingPolynomial p)
          (fun b i => b i) z.2 =
        GroupPolynomial.eval p matchingCoordinate z := by
    dsimp [zeroSourceMatchingPolynomial]
    rw [eval_groupPolynomialMap]
    apply eval_groupPolynomial_congr
    intro i
    rcases i with i | i
    · exact Fin.elim0 i
    · rfl
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_matchingErrorSet] at hz
    exact ne_comm.mp ((heval z).trans_ne hz)
  · intro z _ z' _ hzz'
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact hzz'
  · intro b hb
    let x0 : BooleanCube 0 := fun i => Fin.elim0 i
    refine ⟨(x0, b), ?_, rfl⟩
    rw [mem_matchingErrorSet]
    have hb' := (Finset.mem_filter.mp hb).2
    exact (heval (x0, b)).symm.trans_ne (ne_comm.mp hb')

/-- Mapping an ordinary cube polynomial into the right summand of the
zero-source matching variables preserves its mismatch count. -/
lemma matchingErrorSet_card_eq_cubeMismatchCount_map_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (f : Slice (2 * n) n → G)
    (q : GroupPolynomial (Fin n) G) :
    (matchingErrorSet M (fun (_ : BooleanCube 0) S => f S)
        (groupPolynomialMap
          (fun i : Fin n => (Sum.inr i : MatchingVariable 0 n)) q)).card =
      cubeMismatchCount (fun b => f (matchingCompletion M b)) q := by
  classical
  let p : GroupPolynomial (MatchingVariable 0 n) G :=
    groupPolynomialMap
      (fun i : Fin n => (Sum.inr i : MatchingVariable 0 n)) q
  have heval (z : BooleanCube 0 × BooleanCube n) :
      GroupPolynomial.eval p matchingCoordinate z =
        GroupPolynomial.eval q (fun b i => b i) z.2 := by
    dsimp [p]
    rw [eval_groupPolynomialMap]
    apply eval_groupPolynomial_congr
    intro i
    rfl
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_matchingErrorSet] at hz
    exact ne_comm.mp ((heval z).symm.trans_ne hz)
  · intro z _ z' _ hzz'
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact hzz'
  · intro b hb
    let x0 : BooleanCube 0 := fun i => Fin.elim0 i
    refine ⟨(x0, b), ?_, rfl⟩
    rw [mem_matchingErrorSet, heval]
    exact ne_comm.mp (Finset.mem_filter.mp hb).2

/-- The minimum matching-restriction error count with no source-cube
variables is the ordinary minimum cube mismatch count. -/
lemma matchingRestrictionErrorCard_eq_cubeDistanceCount_zero
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (f : Slice (2 * n) n → G) :
    matchingRestrictionErrorCard (d := d) M
        (fun (_ : BooleanCube 0) S => f S) =
      (cubeDistanceCounts d (fun b => f (matchingCompletion M b))).min'
        (cubeDistanceCounts_nonempty _) := by
  apply le_antisymm
  · obtain ⟨q, hq, hqcount⟩ :=
      cube_exists_closestPolynomial (d := d)
        (fun b => f (matchingCompletion M b))
    let p : GroupPolynomial (MatchingVariable 0 n) G :=
      groupPolynomialMap
        (fun i : Fin n => (Sum.inr i : MatchingVariable 0 n)) q
    have hp : p.HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (fun i : Fin n => (Sum.inr i : MatchingVariable 0 n)) q d hq
    calc
      matchingRestrictionErrorCard (d := d) M
          (fun (_ : BooleanCube 0) S => f S) ≤
          (matchingErrorSet M
            (fun (_ : BooleanCube 0) S => f S) p).card :=
        matchingRestrictionErrorCard_min M
          (fun (_ : BooleanCube 0) S => f S) hp
      _ = cubeMismatchCount (fun b => f (matchingCompletion M b)) q := by
        simpa [p] using
          matchingErrorSet_card_eq_cubeMismatchCount_map_zero M f q
      _ = (cubeDistanceCounts d
            (fun b => f (matchingCompletion M b))).min'
            (cubeDistanceCounts_nonempty _) := hqcount
  · rcases matchingRestrictionErrorCard_spec
        (d := d) M (fun (_ : BooleanCube 0) S => f S) with
      ⟨p, hp, hpcount⟩
    have hzero : (zeroSourceMatchingPolynomial p).HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (Sum.elim Fin.elim0 id) p d hp
    have hmem :
        cubeMismatchCount (fun b => f (matchingCompletion M b))
            (zeroSourceMatchingPolynomial p) ∈
          cubeDistanceCounts d (fun b => f (matchingCompletion M b)) := by
      apply Finset.mem_filter.mpr
      constructor
      · simpa [cubeMismatchCount] using
          (Finset.card_filter_le
            (s := (Finset.univ : Finset (BooleanCube n)))
            (p := fun b => f (matchingCompletion M b) ≠
              GroupPolynomial.eval (zeroSourceMatchingPolynomial p)
                (fun b i => b i) b))
      · exact ⟨zeroSourceMatchingPolynomial p, hzero, rfl⟩
    calc
      (cubeDistanceCounts d
          (fun b => f (matchingCompletion M b))).min'
          (cubeDistanceCounts_nonempty _) ≤
          cubeMismatchCount (fun b => f (matchingCompletion M b))
            (zeroSourceMatchingPolynomial p) :=
        Finset.min'_le _ _ hmem
      _ = (matchingErrorSet M
          (fun (_ : BooleanCube 0) S => f S) p).card :=
        (matchingErrorSet_card_eq_cubeMismatchCount_zeroSource M f p).symm
      _ = matchingRestrictionErrorCard (d := d) M
          (fun (_ : BooleanCube 0) S => f S) := hpcount

/-- For `f` on the balanced slice and a perfect matching `M`, the matching-restriction distance of
`f` (with no cube factor) to degree `d` equals the cube-degree distance of
`b ↦ f (matchingCompletion M b)`. -/
theorem matchingRestrictionDistance_eq_cubeDegreeDistance_zero
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n) (f : Slice (2 * n) n → G) :
    (matchingRestrictionDistance (d := d) M
        (fun (_ : BooleanCube 0) S => f S) : ℝ) =
      cubeDegreeDistance (d := d)
        (fun b => f (matchingCompletion M b)) := by
  rw [matchingRestrictionDistance, cubeDegreeDistance]
  rw [matchingRestrictionErrorCard_eq_cubeDistanceCount_zero M f]
  norm_num [BooleanCube, Fintype.card_fun]

end

end Slice.LowDegreeTest
