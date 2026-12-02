import Invariance.Mossel.Borell.SVD.NonSelfAdjoint

/-!
# Rectangular padding for the SVD Borell extension

Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, allows a
rectangular cross-covariance operator, while its SVD proof is stated for square operators. This
file supplies the finite-dimensional linear algebra behind the standard reduction: pad the
output space by zeroes and truncate the input space to the original coordinates.

The measure-level padding is in `Invariance.Mossel.Borell.SVD.RectangularJointPadding`. The
theorem `rectangularOperatorSquarePad_norm_bound` shows that the padded square operator on a
common ambient space `Fin N` keeps the operator-norm bound of the rectangular one.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

variable {n m N : ℕ}

/-- Pad a finite Euclidean vector into the first coordinates of a larger ambient space. -/
def euclideanFinInitialPad (n N : ℕ) : EuclideanFin n →ₗ[ℝ] EuclideanFin N where
  toFun x := WithLp.toLp 2
    (fun j : Fin N => if hj : (j : ℕ) < n then x ⟨j, hj⟩ else 0)
  map_add' x y := by
    ext j
    by_cases hj : (j : ℕ) < n
    · simp [hj]
    · simp [hj]
  map_smul' c x := by
    ext j
    by_cases hj : (j : ℕ) < n
    · simp [hj]
    · simp [hj]

/-- Truncate a finite Euclidean vector to its first `n` coordinates. -/
def euclideanFinTruncate (h : n ≤ N) : EuclideanFin N →ₗ[ℝ] EuclideanFin n where
  toFun x := WithLp.toLp 2 (fun i : Fin n => x (Fin.castLE h i))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

@[simp]
theorem euclideanFinInitialPad_apply_of_lt
    (x : EuclideanFin n) {j : Fin N} (hj : (j : ℕ) < n) :
    euclideanFinInitialPad n N x j = x ⟨j, hj⟩ := by
  simp [euclideanFinInitialPad, hj]

@[simp]
theorem euclideanFinInitialPad_apply_of_not_lt
    (x : EuclideanFin n) {j : Fin N} (hj : ¬ (j : ℕ) < n) :
    euclideanFinInitialPad n N x j = 0 := by
  simp [euclideanFinInitialPad, hj]

@[simp]
theorem euclideanFinTruncate_apply
    (h : n ≤ N) (x : EuclideanFin N) (i : Fin n) :
    euclideanFinTruncate h x i = x (Fin.castLE h i) := by
  simp [euclideanFinTruncate]

@[simp]
theorem euclideanFinTruncate_initialPad
    (h : n ≤ N) (x : EuclideanFin n) :
    euclideanFinTruncate h (euclideanFinInitialPad n N x) = x := by
  ext i
  simp [euclideanFinTruncate, euclideanFinInitialPad]

/-- Padding preserves the finite sum of squared coordinates. -/
lemma euclideanFinInitialPad_sum_sq_eq
    (h : n ≤ N) (x : EuclideanFin n) :
    (∑ j : Fin N, (euclideanFinInitialPad n N x j) ^ (2 : ℕ)) =
      ∑ i : Fin n, (x i) ^ (2 : ℕ) := by
  let e : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hmap :
      (∑ j ∈ Finset.univ.map e, (euclideanFinInitialPad n N x j) ^ (2 : ℕ)) =
        ∑ i : Fin n, (x i) ^ (2 : ℕ) := by
    rw [Finset.sum_map]
    simp [e]
  have hsubset : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin N)) := by
    intro j _hj
    simp
  have hsum_subset :
      (∑ j ∈ Finset.univ.map e, (euclideanFinInitialPad n N x j) ^ (2 : ℕ)) =
        ∑ j : Fin N, (euclideanFinInitialPad n N x j) ^ (2 : ℕ) := by
    refine Finset.sum_subset hsubset ?_
    intro j _hj hnot
    have hjnotlt : ¬ (j : ℕ) < n := by
      intro hjlt
      apply hnot
      rw [Finset.mem_map]
      exact ⟨⟨j, hjlt⟩, by simp, by ext; rfl⟩
    simp [hjnotlt]
  rw [← hsum_subset]
  exact hmap

/-- Padding into a larger initial-coordinate ambient space is an isometry. -/
lemma euclideanFinInitialPad_norm_eq
    (h : n ≤ N) (x : EuclideanFin n) :
    ‖euclideanFinInitialPad n N x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  calc
    ∑ j : Fin N, ‖(euclideanFinInitialPad n N x).ofLp j‖ ^ (2 : ℕ)
        = ∑ j : Fin N, (euclideanFinInitialPad n N x j) ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro j _hj
            rw [Real.norm_eq_abs, sq_abs]
    _ = ∑ i : Fin n, (x i) ^ (2 : ℕ) := euclideanFinInitialPad_sum_sq_eq h x
    _ = ∑ i : Fin n, ‖x.ofLp i‖ ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [Real.norm_eq_abs, sq_abs]

/-- Truncation can only decrease the finite sum of squared coordinates. -/
lemma euclideanFinTruncate_sum_sq_le
    (h : n ≤ N) (x : EuclideanFin N) :
    (∑ i : Fin n, (euclideanFinTruncate h x i) ^ (2 : ℕ)) ≤
      ∑ j : Fin N, (x j) ^ (2 : ℕ) := by
  let e : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hmap :
      (∑ j ∈ Finset.univ.map e, (x j) ^ (2 : ℕ)) =
        ∑ i : Fin n, (x (Fin.castLE h i)) ^ (2 : ℕ) := by
    rw [Finset.sum_map]
    rfl
  calc
    (∑ i : Fin n, (euclideanFinTruncate h x i) ^ (2 : ℕ))
        = ∑ i : Fin n, (x (Fin.castLE h i)) ^ (2 : ℕ) := by
            simp
    _ = ∑ j ∈ Finset.univ.map e, (x j) ^ (2 : ℕ) := hmap.symm
    _ ≤ ∑ j : Fin N, (x j) ^ (2 : ℕ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro j _hj
              simp
            · intro j _hj _hnot
              exact sq_nonneg (x j)

/-- Truncation to initial coordinates is norm-nonincreasing. -/
lemma euclideanFinTruncate_norm_le
    (h : n ≤ N) (x : EuclideanFin N) :
    ‖euclideanFinTruncate h x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin n, ‖(euclideanFinTruncate h x).ofLp i‖ ^ (2 : ℕ)
        = ∑ i : Fin n, (euclideanFinTruncate h x i) ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ j : Fin N, (x j) ^ (2 : ℕ) := euclideanFinTruncate_sum_sq_le h x
    _ = ∑ j : Fin N, ‖x.ofLp j‖ ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro j _hj
            rw [Real.norm_eq_abs, sq_abs]

/-- Initial-coordinate padding is adjoint to initial-coordinate truncation. -/
lemma euclideanFinInitialPad_inner_eq
    (h : n ≤ N) (x : EuclideanFin n) (y : EuclideanFin N) :
    inner ℝ (euclideanFinInitialPad n N x) y =
      inner ℝ x (euclideanFinTruncate h y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let e : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hmap :
      (∑ j ∈ Finset.univ.map e,
          inner ℝ ((euclideanFinInitialPad n N x) j) (y j)) =
        ∑ i : Fin n, inner ℝ (x i) ((euclideanFinTruncate h y) i) := by
    rw [Finset.sum_map]
    simp [e]
  have hsubset : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin N)) := by
    intro j _hj
    simp
  have hsum_subset :
      (∑ j ∈ Finset.univ.map e,
          inner ℝ ((euclideanFinInitialPad n N x) j) (y j)) =
        ∑ j : Fin N, inner ℝ ((euclideanFinInitialPad n N x) j) (y j) := by
    refine Finset.sum_subset hsubset ?_
    intro j _hj hnot
    have hjnotlt : ¬ (j : ℕ) < n := by
      intro hjlt
      apply hnot
      rw [Finset.mem_map]
      exact ⟨⟨j, hjlt⟩, by simp, by ext; rfl⟩
    simp [hjnotlt]
  rw [← hsum_subset]
  exact hmap

/-- Right initial-coordinate padding is adjoint to initial-coordinate truncation. -/
lemma euclideanFinInitialPad_inner_eq_left
    (h : n ≤ N) (x : EuclideanFin N) (y : EuclideanFin n) :
    inner ℝ x (euclideanFinInitialPad n N y) =
      inner ℝ (euclideanFinTruncate h x) y := by
  calc
    inner ℝ x (euclideanFinInitialPad n N y)
        = inner ℝ (euclideanFinInitialPad n N y) x := real_inner_comm _ _
    _ = inner ℝ y (euclideanFinTruncate h x) := euclideanFinInitialPad_inner_eq h y x
    _ = inner ℝ (euclideanFinTruncate h x) y := real_inner_comm _ _

/--
Embed a rectangular operator `C : ℝ^m → ℝ^n` as a square operator on `ℝ^N`
by first truncating the input to the first `m` coordinates, applying `C`, and
then padding the output into the first `n` coordinates.
-/
def rectangularOperatorSquarePad
    (hm : m ≤ N) (C : EuclideanFin m →ₗ[ℝ] EuclideanFin n) :
    EuclideanFin N →ₗ[ℝ] EuclideanFin N :=
  (euclideanFinInitialPad n N).comp (C.comp (euclideanFinTruncate hm))

@[simp]
theorem rectangularOperatorSquarePad_apply_initialPad
    (hm : m ≤ N) (C : EuclideanFin m →ₗ[ℝ] EuclideanFin n) (v : EuclideanFin m) :
    rectangularOperatorSquarePad hm C (euclideanFinInitialPad m N v) =
      euclideanFinInitialPad n N (C v) := by
  simp [rectangularOperatorSquarePad]

/--
The bilinear form of the square-padded rectangular operator is exactly the
original rectangular bilinear form evaluated on truncated vectors.
-/
theorem rectangularOperatorSquarePad_inner_eq
    (hn : n ≤ N) (hm : m ≤ N)
    (C : EuclideanFin m →ₗ[ℝ] EuclideanFin n)
    (u v : EuclideanFin N) :
    inner ℝ u (rectangularOperatorSquarePad hm C v) =
      inner ℝ (euclideanFinTruncate hn u) (C (euclideanFinTruncate hm v)) := by
  rw [rectangularOperatorSquarePad]
  exact euclideanFinInitialPad_inner_eq_left hn u (C (euclideanFinTruncate hm v))

/--
The square-padded rectangular operator has the same operator-norm bound as the
original rectangular operator.
-/
theorem rectangularOperatorSquarePad_norm_bound
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : n ≤ N) (hm : m ≤ N)
    (C : EuclideanFin m →ₗ[ℝ] EuclideanFin n)
    (hC : ∀ x : EuclideanFin m, ‖C x‖ ≤ ρ * ‖x‖) :
    ∀ x : EuclideanFin N, ‖rectangularOperatorSquarePad hm C x‖ ≤ ρ * ‖x‖ := by
  intro x
  calc
    ‖rectangularOperatorSquarePad hm C x‖
        = ‖C (euclideanFinTruncate hm x)‖ := by
            rw [rectangularOperatorSquarePad]
            exact euclideanFinInitialPad_norm_eq hn (C (euclideanFinTruncate hm x))
    _ ≤ ρ * ‖euclideanFinTruncate hm x‖ := hC _
    _ ≤ ρ * ‖x‖ := by
            exact mul_le_mul_of_nonneg_left (euclideanFinTruncate_norm_le hm x) hρ

end

end Invariance.Mossel
