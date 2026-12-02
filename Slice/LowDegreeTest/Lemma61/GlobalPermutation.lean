import Slice.LowDegreeTest.Lemma61.StarAssembly

/-!
# TR26-152 Lemma 6.1: undoing the coordinate permutation

In the proof of Lemma 6.1 the slice coordinates are permuted so that the selected star or
matching is in canonical position, and the global polynomial is built for the permuted
function. This file pulls that polynomial back to the original coordinates and shows that the
number of points where it disagrees with the original function is unchanged.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Relabel the slice part of the flattened ambient cube by the inverse
permutation, leaving the first Boolean-cube coordinates fixed. -/
def lemma61FullCoordinateMap {n₁ n : ℕ}
    (sigma : Equiv.Perm (Fin (2 * n))) :
    Fin (n₁ + 2 * n) → Fin (n₁ + 2 * n) :=
  fun i => finSumFinEquiv
    (Sum.map id sigma.symm (finSumFinEquiv.symm i))

/-- The flattened Boolean coordinates after inverse variable relabeling are
the coordinates of the permuted slice point. -/
lemma lemma61_flattenBooleanCube_fullCoordinateMap
    {n₁ n : ℕ} (sigma : Equiv.Perm (Fin (2 * n)))
    (z : BooleanCube n₁ × Slice (2 * n) n)
    (i : Fin (n₁ + 2 * n)) :
    flattenBooleanCube z.1
        (fun k => sourceCoordinate z (Sum.inr k))
        (lemma61FullCoordinateMap sigma i) =
      flattenBooleanCube z.1
        (fun k => sourceCoordinate
          (z.1, permOnSlice sigma z.2) (Sum.inr k)) i := by
  generalize hi :
      (finSumFinEquiv (m := n₁) (n := 2 * n)).symm i = j
  rcases j with j | j
  · have hi' : i = finSumFinEquiv (Sum.inl j) := by
      rw [← hi]
      simp
    subst i
    simp [lemma61FullCoordinateMap, flattenBooleanCube]
  · have hi' : i = finSumFinEquiv (Sum.inr j) := by
      rw [← hi]
      simp
    subst i
    simp [lemma61FullCoordinateMap, flattenBooleanCube, sourceCoordinate,
      permOnSlice_mem]

/-- If `p` is a degree-`d` polynomial on the flattened coordinates of the permuted function
`lemma61PermutedFunction sigma f`, there is a degree-`d` polynomial `q` in the original
coordinates whose error set against `f` has the same cardinality as that of `p` against the
permuted function. -/
theorem lemma61_exists_unpermutedGlobalPolynomial
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (sigma : Equiv.Perm (Fin (2 * n)))
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : GroupPolynomial (Fin (n₁ + 2 * n)) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ q : GroupPolynomial (SourceVariable n₁ n) G,
      q.HasDegreeAtMost d ∧
      (globalErrorSet (fun x S => f (x, S))
          (fun z => GroupPolynomial.eval q sourceCoordinate z)).card =
        (globalErrorSet
          (fun x S => lemma61PermutedFunction sigma f (x, S))
          (fun z =>
            GroupPolynomial.eval p (fun x k => x k)
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate z (Sum.inr k))))).card := by
  classical
  let p' := groupPolynomialMap (lemma61FullCoordinateMap sigma) p
  let q := groupPolynomialMap
    (finSumFinEquiv (m := n₁) (n := 2 * n)).symm p'
  let oldF : BooleanCube n₁ × Slice (2 * n) n → G := fun z =>
    GroupPolynomial.eval p (fun x k => x k)
      (flattenBooleanCube z.1
        (fun k => sourceCoordinate z (Sum.inr k)))
  let newF : BooleanCube n₁ × Slice (2 * n) n → G := fun z =>
    GroupPolynomial.eval q sourceCoordinate z
  have hq : q.HasDegreeAtMost d := by
    exact hasDegreeAtMost_groupPolynomialMap _ _ d
      (hasDegreeAtMost_groupPolynomialMap _ _ d hp)
  have hqeval : ∀ z, newF z = oldF (z.1, permOnSlice sigma z.2) := by
    intro z
    calc
      newF z =
          GroupPolynomial.eval p' (fun z i =>
            sourceCoordinate z
              ((finSumFinEquiv (m := n₁) (n := 2 * n)).symm i)) z := by
            exact eval_groupPolynomialMap sourceCoordinate
              (finSumFinEquiv (m := n₁) (n := 2 * n)).symm p' z
      _ = GroupPolynomial.eval p' (fun x k => x k)
          (flattenBooleanCube z.1
            (fun k => sourceCoordinate z (Sum.inr k))) := by
            exact eval_groupPolynomial_congr p'
              (fun z i => sourceCoordinate z
                ((finSumFinEquiv (m := n₁) (n := 2 * n)).symm i))
              (fun x k => x k) z
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate z (Sum.inr k))) (by
                intro i
                generalize hi :
                  (finSumFinEquiv (m := n₁) (n := 2 * n)).symm i = j
                rcases j with j | j
                · have hi' : i = finSumFinEquiv (Sum.inl j) := by
                    rw [← hi]
                    simp
                  subst i
                  simp [flattenBooleanCube, sourceCoordinate]
                · have hi' : i = finSumFinEquiv (Sum.inr j) := by
                    rw [← hi]
                    simp
                  subst i
                  simp [flattenBooleanCube])
      _ = GroupPolynomial.eval p (fun x i =>
            x (lemma61FullCoordinateMap sigma i))
          (flattenBooleanCube z.1
            (fun k => sourceCoordinate z (Sum.inr k))) := by
            exact eval_groupPolynomialMap (fun x k => x k)
              (lemma61FullCoordinateMap sigma) p
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate z (Sum.inr k)))
      _ = oldF (z.1, permOnSlice sigma z.2) := by
            exact eval_groupPolynomial_congr p
              (fun x i => x (lemma61FullCoordinateMap sigma i))
              (fun x k => x k)
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate z (Sum.inr k)))
              (flattenBooleanCube z.1
                (fun k => sourceCoordinate
                  (z.1, permOnSlice sigma z.2) (Sum.inr k)))
              (lemma61_flattenBooleanCube_fullCoordinateMap sigma z)
  let Enew := globalErrorSet (fun x S => f (x, S)) newF
  let Eold := globalErrorSet
    (fun x S => lemma61PermutedFunction sigma f (x, S)) oldF
  have hforward :
      ∀ z ∈ Enew, (z.1, permOnSlice sigma z.2) ∈ Eold := by
    intro z hz
    have hz' := hz
    simp only [Enew, globalErrorSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change f (z.1, permOnSlice sigma.symm
      (permOnSlice sigma z.2)) ≠ oldF (z.1, permOnSlice sigma z.2)
    have hinv :
        permOnSlice sigma.symm (permOnSlice sigma z.2) = z.2 := by
      have h := permOnSlice_inv sigma z.2
      exact h
    rw [hinv, ← hqeval z]
    exact hz'
  have hbackward :
      ∀ z ∈ Eold, (z.1, permOnSlice sigma.symm z.2) ∈ Enew := by
    intro z hz
    have hz' := hz
    simp only [Eold, globalErrorSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change f (z.1, permOnSlice sigma.symm z.2) ≠
      newF (z.1, permOnSlice sigma.symm z.2)
    rw [hqeval]
    have hinv :
        permOnSlice sigma (permOnSlice sigma.symm z.2) = z.2 := by
      have h := permOnSlice_inv' sigma z.2
      exact h
    rw [hinv]
    exact hz'
  have hleft :
      ∀ z ∈ Enew,
        ((z.1, permOnSlice sigma z.2).1,
          permOnSlice sigma.symm (z.1, permOnSlice sigma z.2).2) = z := by
    intro z hz
    simp only
    apply Prod.ext
    · rfl
    · have h := permOnSlice_inv sigma z.2
      exact h
  have hright :
      ∀ z ∈ Eold,
        ((z.1, permOnSlice sigma.symm z.2).1,
          permOnSlice sigma (z.1, permOnSlice sigma.symm z.2).2) = z := by
    intro z hz
    simp only
    apply Prod.ext
    · rfl
    · have h := permOnSlice_inv' sigma z.2
      exact h
  refine ⟨q, hq, ?_⟩
  change Enew.card = Eold.card
  exact Finset.card_bij'
    (fun z _ => (z.1, permOnSlice sigma z.2))
    (fun z _ => (z.1, permOnSlice sigma.symm z.2))
    hforward hbackward hleft hright

end

end Slice.LowDegreeTest
