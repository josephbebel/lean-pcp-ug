import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The real orthogonal group `O(n)` is compact

Mathlib defines `Matrix.orthogonalGroup n R` (as `Matrix.unitaryGroup` over a trivially-starred
commutative ring), gives the subtype its group and topological-group structures, and provides
closedness through `isClosed_unitary`. This module adds the compactness result for the real
orthogonal group.

Compactness makes
`(⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ))` available and hence
allows one to form the Haar probability measure on `O(n)` (`Matrix.orthogonalHaar`). This measure
is the law of a uniformly random rotation and, after selecting rows, of a uniformly random
orthonormal frame. It is the measure used for the uniformly random hyperplanes in §6 of
Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093).

The proof is the classical one: `O(n)` is a closed subset of the compact box `[-1,1]^{n×n}`.

## Main results

* `Matrix.abs_le_one_of_mem_orthogonalGroup`: entries of an orthogonal matrix lie in `[-1, 1]`
* `Matrix.isClosed_orthogonalGroup`
* `Matrix.isCompact_orthogonalGroup`
* `Matrix.instCompactSpaceOrthogonalGroup`: the `CompactSpace` instance on the subtype
-/

open scoped BigOperators
open Matrix

namespace Matrix

variable {n : ℕ}

/-! ## Entries of an orthogonal matrix are bounded by `1` -/

/-- For an orthogonal matrix, each row is a unit vector: `∑ k, (A i k)^2 = 1`. -/
theorem sum_sq_row_of_mem_orthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    ∑ k : Fin n, (A i k) ^ 2 = 1 := by
  have h : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hA
  have := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
  simpa [pow_two] using this

/-- Entries of a real orthogonal matrix lie in `[-1, 1]`. -/
theorem abs_le_one_of_mem_orthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ 1 := by
  have hsum : ∑ k : Fin n, (A i k) ^ 2 = 1 := sum_sq_row_of_mem_orthogonalGroup hA i
  have hle : (A i j) ^ 2 ≤ ∑ k : Fin n, (A i k) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin n => (A i k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hsum] at hle
  nlinarith [sq_abs (A i j), abs_nonneg (A i j), hle]

/-! ## `O(n)` is closed -/

/-- `O(n)` is the preimage of `{1}` under the continuous map `A ↦ A Aᵀ`, hence closed. -/
theorem isClosed_orthogonalGroup (n : ℕ) :
    IsClosed ((Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  have hset : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
      = (fun A : Matrix (Fin n) (Fin n) ℝ => A * Aᵀ) ⁻¹' {1} := by
    ext A
    simp [Matrix.mem_orthogonalGroup_iff (Fin n) ℝ]
  rw [hset]
  exact IsClosed.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose)
    isClosed_singleton

/-! ## The box `[-1,1]^{n×n}` is compact -/

/-- The set of matrices with all entries in `[-1, 1]` is compact — it is a product of compact
intervals for the product topology on `Matrix (Fin n) (Fin n) ℝ = Fin n → Fin n → ℝ`. -/
theorem isCompact_entryBox (n : ℕ) :
    IsCompact {A : Matrix (Fin n) (Fin n) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1} := by
  have hpi : {A : Matrix (Fin n) (Fin n) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1}
      = Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) := by
    ext A
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j)⟩
  rw [hpi]
  exact isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))

/-! ## `O(n)` is compact -/

/-- **The real orthogonal group is compact.**  Closed and bounded: it is a closed subset of the
compact box `[-1,1]^{n×n}`. -/
theorem isCompact_orthogonalGroup (n : ℕ) :
    IsCompact ((Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  refine IsCompact.of_isClosed_subset (isCompact_entryBox n) (isClosed_orthogonalGroup n) ?_
  intro A hA i j
  have h := abs_le_one_of_mem_orthogonalGroup (n := n) hA i j
  rw [abs_le] at h
  exact ⟨h.1, h.2⟩

/-- The `CompactSpace` instance on the orthogonal group, as a type. -/
instance instCompactSpaceOrthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)

end Matrix
