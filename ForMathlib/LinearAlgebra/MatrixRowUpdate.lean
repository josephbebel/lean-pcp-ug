import ForMathlib.LinearAlgebra.AffineFibers
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank of a single-row update

The rows that stay fixed span a submodule. The replacement row adds one
dimension precisely when it lies outside that submodule. Consequently the
parameters that lower a high rank past a threshold form an affine
preimage, or the exceptional set is empty.
-/

namespace Matrix

variable {K m n : Type*} [Field K]

/-- The span of all rows other than the selected row. -/
def otherRowSpan (M : Matrix m n K) (i : m) : Submodule K (n → K) :=
  Submodule.span K {v | ∃ j, j ≠ i ∧ M j = v}

/-- The updated row space is the fixed row space plus its new row. -/
theorem rowSpan_updateRow [DecidableEq m] (M : Matrix m n K) (i : m) (v : n → K) :
    Submodule.span K (Set.range (M.updateRow i v).row) =
      M.otherRowSpan i ⊔ Submodule.span K {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      simp only [Matrix.row_apply', Matrix.updateRow_self]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    · simp only [Matrix.row_apply', Matrix.updateRow_ne hj]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      apply Submodule.subset_span
      exact ⟨j, by simp [Matrix.row_apply', hj]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      apply Submodule.subset_span
      exact ⟨i, by simp [Matrix.row_apply']⟩

variable [Finite m] [Fintype n] [DecidableEq m]

/-- A new row contributes one to the rank precisely when it is outside the
span of the fixed rows. -/
theorem rank_updateRow_eq (M : Matrix m n K) (i : m) (v : n → K)
    [Decidable (v ∈ M.otherRowSpan i)] :
    (M.updateRow i v).rank =
      Module.finrank K (M.otherRowSpan i) + if v ∈ M.otherRowSpan i then 0 else 1 := by
  rw [rank_eq_finrank_span_row, rowSpan_updateRow]
  by_cases hv : v ∈ M.otherRowSpan i
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]
    simp [hv]
  · rw [Submodule.finrank_sup_span_singleton hv, ite_eq_right hv]

/-- If the original rank exceeds `d`, a single replacement lowers it to
`d` or below precisely when the fixed rows have rank `d` and span the
replacement row. -/
theorem rank_updateRow_le_iff_of_lt {M : Matrix m n K} {i : m} {d : ℕ}
    (hM : d < M.rank) (v : n → K) :
    (M.updateRow i v).rank ≤ d ↔
      Module.finrank K (M.otherRowSpan i) = d ∧ v ∈ M.otherRowSpan i := by
  classical
  have horig := M.rank_updateRow_eq i (M i)
  rw [Matrix.updateRow_eq_self] at horig
  have hfixed : d ≤ Module.finrank K (M.otherRowSpan i) := by
    split_ifs at horig <;> omega
  rw [M.rank_updateRow_eq i v]
  by_cases hv : v ∈ M.otherRowSpan i <;> simp [hv] <;> omega

variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A nonempty set of rank-lowering parameters is a translate of the
preimage of the fixed row span under the direction map. -/
def rankUpdateFiberEquiv (M : Matrix m n K) (i : m) {d : ℕ} (hM : d < M.rank)
    (a : n → K) (L : U →ₗ[K] (n → K)) (z₀ : U)
    (hz₀ : (M.updateRow i (a + L z₀)).rank ≤ d) :
    {z : U // (M.updateRow i (a + L z)).rank ≤ d} ≃ (M.otherRowSpan i).comap L := by
  obtain ⟨hfixed, hmem⟩ := (rank_updateRow_le_iff_of_lt (i := i) hM _).mp hz₀
  exact (Equiv.subtypeEquivRight (fun z =>
    (rank_updateRow_le_iff_of_lt (i := i) hM (a + L z)).trans
      (and_iff_right hfixed))).trans
    (ForMathlib.affinePreimageEquivComap (M.otherRowSpan i) L a z₀ hmem)

/-- Exact size of a nonempty rank-lowering fiber. The formula allows
noninjective direction maps. -/
theorem natCard_rankUpdateFiber [Module.Finite K U] (M : Matrix m n K) (i : m)
    {d : ℕ} (hM : d < M.rank) (a : n → K) (L : U →ₗ[K] (n → K)) (z₀ : U)
    (hz₀ : (M.updateRow i (a + L z₀)).rank ≤ d) :
    Nat.card {z : U // (M.updateRow i (a + L z)).rank ≤ d} =
      Nat.card K ^ Module.finrank K ((M.otherRowSpan i).comap L) := by
  rw [Nat.card_congr (M.rankUpdateFiberEquiv i hM a L z₀ hz₀)]
  exact Module.natCard_eq_pow_finrank (K := K)

/-- Over a finite field, at most `|K|^d` parameters of an injective affine
row update lower the rank from above `d` to at most `d`. -/
theorem natCard_rankUpdateFiber_le [Finite K] (M : Matrix m n K) (i : m)
    {d : ℕ} (hM : d < M.rank) (a : n → K) (L : U →ₗ[K] (n → K))
    (hL : Function.Injective L) :
    Nat.card {z : U // (M.updateRow i (a + L z)).rank ≤ d} ≤ Nat.card K ^ d := by
  by_cases hex : ∃ z, (M.updateRow i (a + L z)).rank ≤ d
  · obtain ⟨z₀, hz₀⟩ := hex
    have hfixed := ((rank_updateRow_le_iff_of_lt (i := i) hM _).mp hz₀).1
    let e : {z : U // (M.updateRow i (a + L z)).rank ≤ d} ≃
        {z : U // a + L z ∈ M.otherRowSpan i} :=
      Equiv.subtypeEquivRight (fun z =>
        (rank_updateRow_le_iff_of_lt (i := i) hM (a + L z)).trans (and_iff_right hfixed))
    rw [Nat.card_congr e, ← hfixed, ← Module.natCard_eq_pow_finrank (K := K)]
    exact ForMathlib.natCard_affinePreimage_le (M.otherRowSpan i) L a hL
  · let _ : IsEmpty {z : U // (M.updateRow i (a + L z)).rank ≤ d} :=
      ⟨fun z => hex ⟨z.val, z.property⟩⟩
    simp

end Matrix
