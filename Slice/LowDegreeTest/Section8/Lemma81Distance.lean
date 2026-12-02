import Slice.LowDegreeTest.ARS02Graded
import Mathlib.Data.Finset.Max

namespace Slice.LowDegreeTest

open Gaussian
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

/-!
# The slice distance in TR26-152 Lemma 8.1

The paper writes `δ_d(f)` for the normalized Hamming distance from a slice
function to the degree-`d` functions.  Since the coefficient group need not
be finite, we define the minimum through the finite set of attainable
mismatch counts rather than through a finite polynomial universe, and show that the minimum
is attained by some degree-`d` polynomial (`claim81Slice_exists_closestPolynomial`).

## References

* Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*,
  ECCC TR26-152.
-/

/-- The number of points `x` of the slice `Slice n k` at which `f x` differs from the
evaluation of the polynomial `p` at the coordinates of `x`. -/
def claim81SliceMismatchCount
    {n k : ℕ} {A : Type*} [AddCommGroup A]
    (f : Slice n k → A) (p : GroupPolynomial (Fin n) A) : ℕ :=
  (Finset.univ.filter (fun x =>
    f x ≠ GroupPolynomial.eval p sliceCoordinate x)).card

/-- The set of mismatch counts `claim81SliceMismatchCount f p` attained by polynomials `p` of
degree at most `d`; all of them lie in `[0, |Slice n k|]`. -/
noncomputable def claim81SliceDistanceCounts
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (d : ℕ) (f : Slice n k → G) : Finset ℕ :=
  (Finset.range (Fintype.card (Slice n k) + 1)).filter (fun q =>
    ∃ p : GroupPolynomial (Fin n) G,
      p.HasDegreeAtMost d ∧ claim81SliceMismatchCount f p = q)

lemma claim81SliceDistanceCounts_nonempty
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) :
    (claim81SliceDistanceCounts d f).Nonempty := by
  classical
  let p : GroupPolynomial (Fin n) G := ⟨[]⟩
  let q := claim81SliceMismatchCount f p
  have hqle : q ≤ Fintype.card (Slice n k) := by
    simpa [q, claim81SliceMismatchCount] using
      (Finset.card_filter_le
        (s := (Finset.univ : Finset (Slice n k)))
        (p := fun x => f x ≠ GroupPolynomial.eval p sliceCoordinate x))
  have hq : q < Fintype.card (Slice n k) + 1 := by omega
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩⟩
  exact ⟨p, by simp [p, GroupPolynomial.HasDegreeAtMost], rfl⟩

/-- The normalized form of the paper's `δ_d(f)`: the least mismatch count of a degree-`d`
polynomial with `f`, divided by the number of points of the slice. -/
noncomputable def claim81SliceDegreeDistance
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) : ℝ := by
  classical
  let C := claim81SliceDistanceCounts d f
  exact (C.min' (claim81SliceDistanceCounts_nonempty f) : ℝ) /
    (Fintype.card (Slice n k) : ℝ)

lemma claim81Slice_exists_closestPolynomial
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) :
    ∃ p : GroupPolynomial (Fin n) G,
      p.HasDegreeAtMost d ∧
      claim81SliceMismatchCount f p =
        (claim81SliceDistanceCounts d f).min'
          (claim81SliceDistanceCounts_nonempty f) := by
  classical
  have hmem := Finset.min'_mem
    (claim81SliceDistanceCounts d f)
    (claim81SliceDistanceCounts_nonempty f)
  rcases Finset.mem_filter.mp hmem with ⟨_, hp⟩
  exact hp

end
end Slice.LowDegreeTest
