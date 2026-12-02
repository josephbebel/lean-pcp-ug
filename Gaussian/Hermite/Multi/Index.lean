import Mathlib.Algebra.Lie.OfAssociative
import Gaussian.Hermite.Multi

namespace Gaussian
open Polynomial

/-! # Multi-indices for multivariate Hermite polynomials

Multi-indices `α : Fin n → ℕ` with their degree `|α| = Σᵢ αᵢ`, the unit indices `eᵢ`, the
operations `α ± eᵢ`, and the 0/1 index of a set `S`. The file computes the degree of these
indices and identifies `H_{eᵢ}(x) = xᵢ` and `H_{1_S}(x) = ∏_{i ∈ S} xᵢ`. -/

/-- The degree of a multi-index `α`, the sum of its components: `|α| = Σᵢ αᵢ`. -/
def multiDegree (α : Fin n → ℕ) : ℕ := ∑ i, α i

/-- The unit multi-index `eᵢ`, with `1` in position `i` and `0` elsewhere. -/
def unitMultiIndex (i : Fin n) : Fin n → ℕ := fun j => if i = j then 1 else 0

/-- The multi-index `α + eᵢ`. -/
def addUnit (α : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  fun j => if i = j then α j + 1 else α j

/-- The multi-index `α - eᵢ`, with truncated subtraction (so it equals `α` when `αᵢ = 0`). -/
def subUnit (α : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  fun j => if i = j then α j - 1 else α j

@[simp] lemma addUnit_apply_self (α : Fin n → ℕ) (i : Fin n) :
    addUnit (n := n) α i i = α i + 1 := by
  simp [addUnit]

@[simp] lemma addUnit_apply_of_ne (α : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    addUnit (n := n) α i j = α j := by
  simp [addUnit, hij]

lemma subUnit_eq_zero_iff (α : Fin n → ℕ) (i : Fin n) :
    subUnit (n := n) α i = 0 ↔ α = 0 ∨ α = unitMultiIndex (n := n) i := by
  classical
  constructor
  · intro h
    by_cases hαi : α i = 0
    · left
      apply _root_.funext
      intro j
      by_cases hij : i = j
      · subst hij
        simp [hαi]
      · have : (subUnit (n := n) α i) j = 0 := by simp [h]
        simp [subUnit, hij] at this
        simpa [Pi.zero_apply] using this
    · right
      have hαi1 : α i = 1 := by
        -- From `subUnit α i i = 0` and `α i ≠ 0`, conclude `α i = 1`.
        have : (subUnit (n := n) α i) i = 0 := by simp [h]
        simp [subUnit] at this
        have hle1 : α i ≤ 1 := Nat.le_of_sub_eq_zero this
        have hge1 : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr hαi
        exact Nat.le_antisymm hle1 hge1
      apply _root_.funext
      intro j
      by_cases hij : i = j
      · subst hij
        simp [unitMultiIndex, hαi1]
      · have : (subUnit (n := n) α i) j = 0 := by simp [h]
        simp [subUnit, hij] at this
        simp [unitMultiIndex, hij, this]
  · rintro (rfl | rfl)
    · ext j
      simp [subUnit]
    · ext j
      by_cases hij : i = j
      · subst hij
        simp [subUnit, unitMultiIndex]
      · simp [subUnit, unitMultiIndex, hij]

lemma multiDegree_zero : multiDegree (0 : Fin n → ℕ) = 0 := by
  simp [multiDegree]

theorem multiDegree_addUnit (α : Fin n → ℕ) (i : Fin n) :
    multiDegree (n := n) (addUnit (n := n) α i) = multiDegree (n := n) α + 1 := by
  classical
  unfold multiDegree
  have h_sum_add :
      (∑ j : Fin n, addUnit (n := n) α i j) =
        Finset.sum (Finset.univ.erase i) (fun j => addUnit (n := n) α i j) + addUnit (n := n) α i i := by
    simpa using (Finset.univ.sum_erase_add (fun j => addUnit (n := n) α i j) (Finset.mem_univ i)).symm
  have h_sum_orig :
      (∑ j : Fin n, α j) = Finset.sum (Finset.univ.erase i) (fun j => α j) + α i := by
    simpa using (Finset.univ.sum_erase_add (fun j => α j) (Finset.mem_univ i)).symm
  have h_erase :
      Finset.sum (Finset.univ.erase i) (fun j => addUnit (n := n) α i j) =
        Finset.sum (Finset.univ.erase i) (fun j => α j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := by
      simpa [Finset.mem_erase] using hj
    have hij : i ≠ j := Ne.symm hji
    simp [addUnit, hij]
  calc
    (∑ j : Fin n, addUnit (n := n) α i j)
        = Finset.sum (Finset.univ.erase i) (fun j => addUnit (n := n) α i j) + addUnit (n := n) α i i := h_sum_add
    _ = Finset.sum (Finset.univ.erase i) (fun j => addUnit (n := n) α i j) + (α i + 1) := by
          simp [addUnit]
    _ = Finset.sum (Finset.univ.erase i) (fun j => α j) + (α i + 1) := by
          simp [h_erase]
    _ = (Finset.sum (Finset.univ.erase i) (fun j => α j) + α i) + 1 := by omega
    _ = (∑ j : Fin n, α j) + 1 := by
          simp [h_sum_orig, add_assoc, add_comm]

lemma multiDegree_unitMultiIndex (i : Fin n) : multiDegree (unitMultiIndex i) = 1 := by
  simp only [multiDegree, unitMultiIndex]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro j _ hji
    simp only [hji.symm, ↓reduceIte]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma multiDegree_subUnit (α : Fin n → ℕ) (i : Fin n) (hi : α i ≥ 1) :
    multiDegree (subUnit α i) = multiDegree α - 1 := by
  simp only [multiDegree, subUnit]
  -- Split off the i-th term and use that (α i - 1) + rest = (Σ α j) - 1
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.sum_insert (Finset.notMem_erase i _)]
  simp only [ite_true]
  conv_rhs =>
    rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.sum_insert (Finset.notMem_erase i _)]
  have h_rest : ∑ j ∈ Finset.univ.erase i, (if i = j then α j - 1 else α j) =
      ∑ j ∈ Finset.univ.erase i, α j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_erase, ne_eq] at hj
    have hij : i ≠ j := fun h => hj.1 h.symm
    simp only [hij, ↓reduceIte]
  rw [h_rest]
  omega

/-- The Hermite polynomial of a unit multi-index is the coordinate: `H_{eᵢ}(x) = xᵢ`. -/
lemma hermiteMulti_unitMultiIndex (i : Fin n) (x : Fin n → ℝ) :
    hermiteMulti (unitMultiIndex i) x = x i := by
  simp only [hermiteMulti, unitMultiIndex]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, hermite_one, aeval_X]
  · intro j _ hji
    simp only [hji.symm, ↓reduceIte, hermite_zero, map_one]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The 0/1 multi-index attached to a set `S`: `α_S i = 1` if `i ∈ S`, else `0`. -/
def setIndex (S : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ S then 1 else 0

lemma hermiteMulti_setIndex (S : Finset (Fin n)) (x : Fin n → ℝ) :
    hermiteMulti (n := n) (setIndex (n := n) S) x = ∏ i ∈ S, x i := by
  classical
  -- For `i ∈ S`, `hermite 1 = X` gives the factor `x i`; for `i ∉ S`, `hermite 0 = 1` gives `1`.
  unfold hermiteMulti
  have hfactor :
      (fun i : Fin n =>
        Polynomial.aeval (x i) (Polynomial.hermite ((setIndex (n := n) S) i))) =
        fun i : Fin n => if i ∈ S then x i else 1 := by
    funext i
    by_cases hi : i ∈ S
    · simp [setIndex, hi, Polynomial.aeval_X]
    · simp [setIndex, hi, Polynomial.hermite_zero, map_one]
  have hfilter : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i
    simp
  rw [hfactor]
  change (Finset.univ.prod (fun i : Fin n => if i ∈ S then x i else 1) = ∏ i ∈ S, x i)
  rw [Finset.prod_ite]
  simp [hfilter]
end Gaussian
