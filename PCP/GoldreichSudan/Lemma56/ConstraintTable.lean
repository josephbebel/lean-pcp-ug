import PCP.Polynomial.Arithmetization

/-!
# Lemma 5.6: low-degree extension of the width-three constraint table

In the proof of Lemma 5.6 of Goldreich–Sudan, *Locally Testable Codes and PCPs of Almost-Linear
Length*, the padded width-three linear system `L''` is represented by its zero/one indicator on
triples of coefficients and triples of grid points, and then by the low-degree extension `L̂''` of
that table. This file constructs this polynomial and proves that it equals the indicator at
every point of the interpolation grid.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

/-- Number of coordinates in `(α₁, α₂, α₃, z₁, z₂, z₃)`, where each `zᵢ` has `m+1`
coordinates. -/
abbrev AlmssConstraintTableDim (m : ℕ) := 3 + 3 * (m + 1)

/-- A grid tuple `(α₁, α₂, α₃, z₁, z₂, z₃)` with `αᵢ ∈ H` and `zᵢ ∈ H^{m+1}`, at which the
width-three constraint indicator is tabulated. -/
abbrev AlmssConstraintTableKey (H : Finset K) (m : ℕ) :=
  (Fin 3 → H) × (Fin 3 → Fin (m + 1) → H)

/-- Flatten the paper's three coefficients and three points into one interpolation-grid point. -/
def almssConstraintGridPointOfKey {H : Finset K} {m : ℕ}
    (key : AlmssConstraintTableKey H m) :
    Fin (AlmssConstraintTableDim m) → H :=
  fun c =>
    match finSumFinEquiv.symm c with
    | .inl i => key.1 i
    | .inr ij =>
        let pair := finProdFinEquiv.symm ij
        key.2 pair.1 pair.2

/-- Read a flattened interpolation-grid point as the paper's three coefficients and points. -/
def almssConstraintKeyOfGridPoint {H : Finset K} {m : ℕ}
    (u : Fin (AlmssConstraintTableDim m) → H) : AlmssConstraintTableKey H m :=
  (fun i => u (finSumFinEquiv (.inl i)),
    fun i j => u (finSumFinEquiv (.inr (finProdFinEquiv (i, j)))))

omit [Field K] [DecidableEq K] in
@[simp]
theorem almssConstraintKeyOfGridPoint_gridPointOfKey {H : Finset K} {m : ℕ}
    (key : AlmssConstraintTableKey H m) :
    almssConstraintKeyOfGridPoint (almssConstraintGridPointOfKey key) = key := by
  ext <;> simp [almssConstraintKeyOfGridPoint, almssConstraintGridPointOfKey]

/-- The low-degree extension `Lhat` of the complete zero/one constraint table. -/
def almssConstraintTablePolynomial (H : Finset K) {m : ℕ}
    (table : Finset (AlmssConstraintTableKey H m)) :
    MvPolynomial (Fin (AlmssConstraintTableDim m)) K :=
  DHK.ReedMuller.LDE.gridInterpolation H
    (fun u => if almssConstraintKeyOfGridPoint u ∈ table then 1 else 0)

/-- The table interpolant has total degree at most `(3 + 3(m + 1)) · (|H| - 1)`: degree at most
`|H| - 1` in each coordinate. -/
theorem almssConstraintTablePolynomial_totalDegree_le (H : Finset K) {m : ℕ}
    (table : Finset (AlmssConstraintTableKey H m)) :
    (almssConstraintTablePolynomial H table).totalDegree ≤
      AlmssConstraintTableDim m * (H.card - 1) := by
  unfold almssConstraintTablePolynomial
  exact DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H _

/-- Flatten split coefficient and point arguments for evaluation of the table polynomial. -/
def almssConstraintTableAssignment {m : ℕ} (alpha : Fin 3 → K)
    (z : Fin 3 → Fin (m + 1) → K) : Fin (AlmssConstraintTableDim m) → K :=
  fun c =>
    match finSumFinEquiv.symm c with
    | .inl i => alpha i
    | .inr ij =>
        let pair := finProdFinEquiv.symm ij
        z pair.1 pair.2

/-- The split evaluation function used as `Lhat` by `RuleZero`. -/
def almssConstraintTableLhat (H : Finset K) {m : ℕ}
    (table : Finset (AlmssConstraintTableKey H m))
    (alpha : Fin 3 → K) (z : Fin 3 → Fin (m + 1) → K) : K :=
  MvPolynomial.eval (almssConstraintTableAssignment alpha z)
    (almssConstraintTablePolynomial H table)

/-- **Low-degree extension of `L''`.**

On every grid tuple, the interpolated polynomial equals the zero/one indicator of the imposed
width-three constraints. -/
theorem almssConstraintTableLhat_eval_grid (H : Finset K) {m : ℕ}
    (table : Finset (AlmssConstraintTableKey H m))
    (key : AlmssConstraintTableKey H m) :
    almssConstraintTableLhat H table (fun i => (key.1 i : K))
        (fun i j => (key.2 i j : K)) =
      if key ∈ table then 1 else 0 := by
  unfold almssConstraintTableLhat almssConstraintTablePolynomial
  have heval :
      almssConstraintTableAssignment (fun i => (key.1 i : K))
          (fun i j => (key.2 i j : K)) =
        DHK.ReedMuller.LDE.GridPoint.val (almssConstraintGridPointOfKey key) := by
    funext c
    cases h : finSumFinEquiv.symm c with
    | inl i =>
        simp [almssConstraintTableAssignment, almssConstraintGridPointOfKey,
          DHK.ReedMuller.LDE.GridPoint.val, h]
    | inr ij =>
        simp [almssConstraintTableAssignment, almssConstraintGridPointOfKey,
          DHK.ReedMuller.LDE.GridPoint.val, h]
  rw [heval, DHK.ReedMuller.LDE.eval_gridInterpolation,
    almssConstraintKeyOfGridPoint_gridPointOfKey]

end

end
end PCP.GoldreichSudan
