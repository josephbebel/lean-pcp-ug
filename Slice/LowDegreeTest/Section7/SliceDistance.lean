import Slice.LowDegreeTest.Section7.BalancedExpectation
import Slice.LowDegreeTest.Section8.Lemma81Distance

/-!
# Mixed distance with an empty cube factor (TR26-152, Section 7)

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152): when the Boolean-cube factor of the mixed domain
`BooleanCube n₁ × Slice (2 * n) n` has `n₁ = 0` coordinates, the mixed-function distance
`mixedFunctionDistance` of `fun _ S => f S` equals the balanced-slice degree distance
`claim81SliceDegreeDistance f` (`mixedFunctionDistance_eq_sliceDegreeDistance_zero`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- With an empty cube factor, the mismatch count of `fun _ S => f S` against a polynomial
`p` in the mixed-domain variables equals the slice mismatch count of `f` against
`zeroSourceMatchingPolynomial p`. -/
lemma globalErrorSet_card_eq_sliceMismatchCount_zeroSource
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * n) n → G)
    (p : GroupPolynomial (SourceVariable 0 n) G) :
    (globalErrorSet (fun (_ : BooleanCube 0) S => f S)
        (fun z => GroupPolynomial.eval p sourceCoordinate z)).card =
      claim81SliceMismatchCount f
        (zeroSourceMatchingPolynomial (n := 2 * n) p) := by
  classical
  have heval (z : BooleanCube 0 × Slice (2 * n) n) :
      GroupPolynomial.eval
          (zeroSourceMatchingPolynomial (n := 2 * n) p)
          sliceCoordinate z.2 =
        GroupPolynomial.eval p sourceCoordinate z := by
    dsimp [zeroSourceMatchingPolynomial]
    rw [eval_groupPolynomialMap]
    apply eval_groupPolynomial_congr
    intro i
    rcases i with i | i
    · exact Fin.elim0 i
    · rfl
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    change z.2 ∈ Finset.univ.filter (fun S =>
      f S ≠ GroupPolynomial.eval
        (zeroSourceMatchingPolynomial (n := 2 * n) p)
          sliceCoordinate S)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [globalErrorSet, Finset.mem_filter] at hz
    simpa only [heval z] using hz.2
  · intro z _ z' _ hzz'
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact hzz'
  · intro S hS
    let x0 : BooleanCube 0 := fun i => Fin.elim0 i
    change S ∈ Finset.univ.filter (fun S =>
      f S ≠ GroupPolynomial.eval
        (zeroSourceMatchingPolynomial (n := 2 * n) p)
          sliceCoordinate S) at hS
    refine ⟨(x0, S), ?_, rfl⟩
    rw [globalErrorSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← heval (x0, S)]
    exact (Finset.mem_filter.mp hS).2

/-- Conversely, a slice polynomial `q`, mapped into the slice variables of the mixed domain,
has the same mismatch count against `fun _ S => f S` as `q` has against `f`. -/
lemma globalErrorSet_card_eq_sliceMismatchCount_map_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * n) n → G)
    (q : GroupPolynomial (Fin (2 * n)) G) :
    (globalErrorSet (fun (_ : BooleanCube 0) S => f S)
        (fun z => GroupPolynomial.eval
          (groupPolynomialMap
            (fun i : Fin (2 * n) =>
              (Sum.inr i : SourceVariable 0 n)) q)
          sourceCoordinate z)).card =
      claim81SliceMismatchCount f q := by
  classical
  let p : GroupPolynomial (SourceVariable 0 n) G :=
    groupPolynomialMap
      (fun i : Fin (2 * n) => (Sum.inr i : SourceVariable 0 n)) q
  have heval (z : BooleanCube 0 × Slice (2 * n) n) :
      GroupPolynomial.eval p sourceCoordinate z =
        GroupPolynomial.eval q sliceCoordinate z.2 := by
    dsimp [p]
    rw [eval_groupPolynomialMap]
    apply eval_groupPolynomial_congr
    intro i
    rfl
  change
    (globalErrorSet (fun (_ : BooleanCube 0) S => f S)
      (fun z => GroupPolynomial.eval p sourceCoordinate z)).card = _
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    change z.2 ∈ Finset.univ.filter (fun S =>
      f S ≠ GroupPolynomial.eval q sliceCoordinate S)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [globalErrorSet, Finset.mem_filter] at hz
    simpa only [heval z] using hz.2
  · intro z _ z' _ hzz'
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact hzz'
  · intro S hS
    let x0 : BooleanCube 0 := fun i => Fin.elim0 i
    change S ∈ Finset.univ.filter (fun S =>
      f S ≠ GroupPolynomial.eval q sliceCoordinate S) at hS
    refine ⟨(x0, S), ?_, rfl⟩
    rw [globalErrorSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [heval]
    exact (Finset.mem_filter.mp hS).2

/-- The finite minimum mismatch count in the zero-source mixed domain is the
ordinary minimum balanced-slice mismatch count. -/
lemma mixedFunctionErrorCard_eq_sliceDistanceCount_zero
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * n) n → G) :
    mixedFunctionErrorCard (d := d)
        (fun (_ : BooleanCube 0) S => f S) =
      (claim81SliceDistanceCounts d f).min'
        (claim81SliceDistanceCounts_nonempty f) := by
  apply le_antisymm
  · obtain ⟨q, hq, hqcount⟩ :=
      claim81Slice_exists_closestPolynomial (d := d) f
    let p : GroupPolynomial (SourceVariable 0 n) G :=
      groupPolynomialMap
        (fun i : Fin (2 * n) => (Sum.inr i : SourceVariable 0 n)) q
    have hp : p.HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (fun i : Fin (2 * n) => (Sum.inr i : SourceVariable 0 n)) q d hq
    have hpoly :
        GroupPolynomial.IsPolynomialOfDegreeAtMost
          (sourceCoordinate :
            (BooleanCube 0 × Slice (2 * n) n) →
              SourceVariable 0 n → Bool) d
          (fun z : BooleanCube 0 × Slice (2 * n) n =>
            GroupPolynomial.eval p sourceCoordinate z) :=
      ⟨p, hp, fun _ => rfl⟩
    calc
      mixedFunctionErrorCard (d := d)
          (fun (_ : BooleanCube 0) S => f S) ≤
          (globalErrorSet (fun (_ : BooleanCube 0) S => f S)
            (fun z => GroupPolynomial.eval p sourceCoordinate z)).card :=
        mixedFunctionErrorCard_min _ hpoly
      _ = claim81SliceMismatchCount f q := by
        simpa [p] using globalErrorSet_card_eq_sliceMismatchCount_map_zero f q
      _ = (claim81SliceDistanceCounts d f).min'
          (claim81SliceDistanceCounts_nonempty f) := hqcount
  · rcases mixedFunctionErrorCard_spec (d := d)
        (fun (_ : BooleanCube 0) S => f S) with
      ⟨F, hF, hcard⟩
    rcases hF with ⟨p, hp, heval⟩
    let q : GroupPolynomial (Fin (2 * n)) G :=
      zeroSourceMatchingPolynomial (n := 2 * n) p
    have hq : q.HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (Sum.elim Fin.elim0 id) p d hp
    have hqmem : claim81SliceMismatchCount f q ∈
        claim81SliceDistanceCounts d f := by
      apply Finset.mem_filter.mpr
      constructor
      · have hcount : claim81SliceMismatchCount f q ≤
            Fintype.card (Slice (2 * n) n) := by
          simpa [claim81SliceMismatchCount] using
            (Finset.card_filter_le
              (s := (Finset.univ : Finset (Slice (2 * n) n)))
              (p := fun S => f S ≠
                GroupPolynomial.eval q sliceCoordinate S))
        exact Finset.mem_range.mpr (by omega)
      · exact ⟨q, hq, rfl⟩
    have hglobal :
        globalErrorSet (fun (_ : BooleanCube 0) S => f S)
            (fun z => GroupPolynomial.eval p sourceCoordinate z) =
          globalErrorSet (fun (_ : BooleanCube 0) S => f S) F := by
      ext z
      simp only [globalErrorSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heval z]
    calc
      (claim81SliceDistanceCounts d f).min'
          (claim81SliceDistanceCounts_nonempty f) ≤
          claim81SliceMismatchCount f q :=
        Finset.min'_le _ _ hqmem
      _ = (globalErrorSet (fun (_ : BooleanCube 0) S => f S)
          (fun z => GroupPolynomial.eval p sourceCoordinate z)).card := by
        exact (globalErrorSet_card_eq_sliceMismatchCount_zeroSource f p).symm
      _ = (globalErrorSet (fun (_ : BooleanCube 0) S => f S) F).card := by
        rw [hglobal]
      _ = mixedFunctionErrorCard (d := d)
          (fun (_ : BooleanCube 0) S => f S) := hcard

/-- With no source-cube variables, the Section 7 mixed distance is exactly the
paper's normalized balanced-slice degree distance `δ_d(f)`. -/
theorem mixedFunctionDistance_eq_sliceDegreeDistance_zero
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * n) n → G) :
    (mixedFunctionDistance (d := d)
        (fun (_ : BooleanCube 0) S => f S) : ℝ) =
      claim81SliceDegreeDistance (d := d) f := by
  unfold mixedFunctionDistance claim81SliceDegreeDistance
  rw [mixedFunctionErrorCard_eq_sliceDistanceCount_zero f]
  simp [BooleanCube, Fintype.card_prod]

end

end Slice.LowDegreeTest
