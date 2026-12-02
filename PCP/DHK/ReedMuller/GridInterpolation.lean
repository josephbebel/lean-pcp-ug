import Codes.ReedMuller.LDE
import Mathlib.LinearAlgebra.Lagrange

/-!
# Finite-grid interpolation for the Reed–Muller low-degree extension

This file constructs the low-degree extension of Definition 6.3 of Dinur–Harsha–Kindler
(arXiv:1505.06362): a table of values on a grid `Hᵐ` is extended to `Kᵐ` by Lagrange
interpolation.  We prove that the interpolant recovers the table values on the grid and bound its
individual and total degrees.  `gridLowDegreeExtension` is the interpolant as a
`GridLowDegreeExtension`, and `eval_gridLowDegreeExtension_eq_eval_padPrefixZero` is Claim 6.4
(the extensions of a table and of its zero-padding agree on the zero slice) for these
interpolants.
-/

namespace PCP.DHK
namespace ReedMuller
namespace LDE
open Codes.ReedMuller.LDE

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

/-- Points of the finite interpolation grid `grid^m`. -/
abbrev GridPoint (grid : Finset K) (m : ℕ) :=
  Fin m → grid

namespace GridPoint

/-- The underlying field-valued point of a grid point. -/
def val {grid : Finset K} {m : ℕ} (x : GridPoint grid m) : Fin m → K :=
  fun i => x i

omit [Field K] [DecidableEq K] in
@[simp]
theorem val_apply {grid : Finset K} {m : ℕ} (x : GridPoint grid m) (i : Fin m) :
    x.val i = x i := rfl

/-- The grid point with field coordinates `x`, given that every coordinate lies in the grid. -/
def ofMem {grid : Finset K} {m : ℕ} (x : Fin m → K)
    (hx : ∀ i : Fin m, x i ∈ grid) : GridPoint grid m :=
  fun i => ⟨x i, hx i⟩

omit [Field K] [DecidableEq K] in
@[simp]
theorem ofMem_apply {grid : Finset K} {m : ℕ} (x : Fin m → K)
    (hx : ∀ i : Fin m, x i ∈ grid) (i : Fin m) :
    ofMem x hx i = ⟨x i, hx i⟩ := rfl

omit [Field K] [DecidableEq K] in
@[simp]
theorem val_ofMem {grid : Finset K} {m : ℕ} (x : Fin m → K)
    (hx : ∀ i : Fin m, x i ∈ grid) :
    (ofMem x hx).val = x := rfl

end GridPoint

omit [DecidableEq K] in
/--
Embedding a univariate polynomial into one multivariate coordinate does not
increase that coordinate's degree, and creates no degree in the other
coordinates.
-/
theorem degreeOf_toMvPolynomial_le_natDegree {σ : Type*} [DecidableEq σ]
    (i j : σ) (p : Polynomial K) :
    MvPolynomial.degreeOf i ((Polynomial.toMvPolynomial j) p) ≤
      if i = j then p.natDegree else 0 := by
  classical
  conv_lhs =>
    rw [Polynomial.as_sum_support_C_mul_X_pow p]
  simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X, map_pow]
  calc
    MvPolynomial.degreeOf i
        (∑ n ∈ p.support, MvPolynomial.C (p.coeff n) * MvPolynomial.X j ^ n)
        ≤ p.support.sup fun n =>
            MvPolynomial.degreeOf i (MvPolynomial.C (p.coeff n) * MvPolynomial.X j ^ n) := by
          exact MvPolynomial.degreeOf_sum_le i p.support
            (fun n => MvPolynomial.C (p.coeff n) * MvPolynomial.X j ^ n)
    _ ≤ if i = j then p.natDegree else 0 := by
          apply Finset.sup_le
          intro n hn
          by_cases hij : i = j
          · subst j
            simp only [ite_true]
            calc
              MvPolynomial.degreeOf i (MvPolynomial.C (p.coeff n) * MvPolynomial.X i ^ n)
                  ≤ MvPolynomial.degreeOf i (MvPolynomial.X i ^ n) :=
                    MvPolynomial.degreeOf_C_mul_le _ _ _
              _ = n := MvPolynomial.degreeOf_X_self_pow i n
              _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
          · simp only [ite_false, hij]
            calc
              MvPolynomial.degreeOf i (MvPolynomial.C (p.coeff n) * MvPolynomial.X j ^ n)
                  ≤ MvPolynomial.degreeOf i (MvPolynomial.X j ^ n) :=
                    MvPolynomial.degreeOf_C_mul_le _ _ _
              _ = 0 := MvPolynomial.degreeOf_X_pow_of_ne n hij

omit [DecidableEq K] in
/-- Lifting a univariate polynomial into one multivariate coordinate does not increase total degree. -/
theorem totalDegree_toMvPolynomial_le_natDegree {σ : Type*}
    (p : Polynomial K) (i : σ) :
    ((Polynomial.toMvPolynomial i) p : MvPolynomial σ K).totalDegree ≤ p.natDegree := by
  classical
  conv_lhs =>
    rw [Polynomial.as_sum_support_C_mul_X_pow p]
  simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X, map_pow]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  calc
    (MvPolynomial.C (p.coeff n) * MvPolynomial.X i ^ n : MvPolynomial σ K).totalDegree
        ≤ (MvPolynomial.C (p.coeff n) : MvPolynomial σ K).totalDegree +
            (MvPolynomial.X i ^ n : MvPolynomial σ K).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ = n := by simp
    _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

omit [DecidableEq K] in
/--
Substituting appended coordinates by zero and keeping prefix coordinates as
variables does not create degree in a prefix coordinate at a single monomial.
-/
theorem degreeOf_prefixZeroSubst_pow_le {m₁ m₂ : ℕ}
    (i : Fin m₁) (j : Fin (m₁ + m₂)) (k : ℕ) :
    MvPolynomial.degreeOf i (prefixZeroSubst (K := K) m₁ m₂ j ^ k) ≤
      if j = Fin.castAdd m₂ i then k else 0 := by
  by_cases hji : j = Fin.castAdd m₂ i
  · subst j
    simp [prefixZeroSubst]
  · by_cases h : j.1 < m₁
    · have hj_ne : (⟨j.1, h⟩ : Fin m₁) ≠ i := by
        intro heqji
        apply hji
        apply Fin.ext
        exact congrArg (fun z : Fin m₁ => z.1) heqji
      have hpow :
          MvPolynomial.degreeOf i
              ((MvPolynomial.X (⟨j.1, h⟩ : Fin m₁) : MvPolynomial (Fin m₁) K) ^ k) = 0 :=
        MvPolynomial.degreeOf_X_pow_of_ne k
          (fun heq : i = ⟨j.1, h⟩ => hj_ne heq.symm)
      simp [prefixZeroSubst, h, hji, hpow]
    · have hzero :
          MvPolynomial.degreeOf i ((0 : MvPolynomial (Fin m₁) K) ^ k) = 0 := by
        cases k with
        | zero => simp
        | succ k => simp
      simp [prefixZeroSubst, h, hji, hzero]

omit [DecidableEq K] in
/--
The zero-slice substitution of a monomial has prefix-coordinate degree bounded
by the original monomial's exponent in the corresponding prefix variable.
-/
theorem degreeOf_restrictPrefixZero_monomial_le {m₁ m₂ : ℕ}
    (s : Fin (m₁ + m₂) →₀ ℕ) (c : K) (i : Fin m₁) :
    MvPolynomial.degreeOf i
      ((MvPolynomial.eval₂Hom MvPolynomial.C (prefixZeroSubst (K := K) m₁ m₂))
        ((MvPolynomial.monomial s) c)) ≤ s (Fin.castAdd m₂ i) := by
  classical
  rw [MvPolynomial.eval₂Hom_monomial]
  calc
    MvPolynomial.degreeOf i
        (MvPolynomial.C c * s.prod fun j k => prefixZeroSubst (K := K) m₁ m₂ j ^ k)
        ≤ MvPolynomial.degreeOf i
            (s.prod fun j k => prefixZeroSubst (K := K) m₁ m₂ j ^ k) :=
          MvPolynomial.degreeOf_C_mul_le _ _ _
    _ ≤ ∑ j ∈ s.support,
          MvPolynomial.degreeOf i (prefixZeroSubst (K := K) m₁ m₂ j ^ s j) := by
          simpa [Finsupp.prod] using
            MvPolynomial.degreeOf_prod_le i s.support
              (fun j => prefixZeroSubst (K := K) m₁ m₂ j ^ s j)
    _ ≤ s (Fin.castAdd m₂ i) := by
          calc
            ∑ j ∈ s.support,
                MvPolynomial.degreeOf i (prefixZeroSubst (K := K) m₁ m₂ j ^ s j)
                ≤ ∑ j ∈ s.support, if j = Fin.castAdd m₂ i then s j else 0 := by
                  apply Finset.sum_le_sum
                  intro j _hj
                  exact degreeOf_prefixZeroSubst_pow_le (K := K) i j (s j)
            _ = s (Fin.castAdd m₂ i) := by
                  by_cases hi : Fin.castAdd m₂ i ∈ s.support
                  · rw [Finset.sum_eq_single (Fin.castAdd m₂ i)]
                    · simp
                    · intro j _hj hji
                      simp [hji]
                    · intro hnot
                      exact (hnot hi).elim
                  · rw [Finsupp.notMem_support_iff.mp hi]
                    apply Finset.sum_eq_zero
                    intro j hj
                    have hne : j ≠ Fin.castAdd m₂ i := by
                      intro hjeq
                      subst j
                      exact hi hj
                    simp [hne]

omit [DecidableEq K] in
/--
Restricting a polynomial to the zero suffix slice cannot increase any prefix
coordinate degree.
-/
theorem degreeOf_restrictPrefixZero_le {m₁ m₂ : ℕ}
    (P : MvPolynomial (Fin (m₁ + m₂)) K) (i : Fin m₁) :
    MvPolynomial.degreeOf i (restrictPrefixZero (K := K) m₁ m₂ P) ≤
      MvPolynomial.degreeOf (Fin.castAdd m₂ i) P := by
  classical
  unfold restrictPrefixZero
  conv_lhs =>
    rw [P.as_sum]
  simp only [map_sum]
  calc
    MvPolynomial.degreeOf i
        (∑ s ∈ P.support,
          (MvPolynomial.eval₂Hom MvPolynomial.C (prefixZeroSubst (K := K) m₁ m₂))
            ((MvPolynomial.monomial s) ((P).coeff (s))))
        ≤ P.support.sup fun s =>
            MvPolynomial.degreeOf i
              ((MvPolynomial.eval₂Hom MvPolynomial.C (prefixZeroSubst (K := K) m₁ m₂))
                ((MvPolynomial.monomial s) ((P).coeff (s)))) := by
          exact MvPolynomial.degreeOf_sum_le i P.support
            (fun s =>
              (MvPolynomial.eval₂Hom MvPolynomial.C (prefixZeroSubst (K := K) m₁ m₂))
                ((MvPolynomial.monomial s) ((P).coeff (s))))
    _ ≤ MvPolynomial.degreeOf (Fin.castAdd m₂ i) P := by
          apply Finset.sup_le
          intro s hs
          exact
            (degreeOf_restrictPrefixZero_monomial_le
              (K := K) s ((P).coeff (s)) i).trans
              (MvPolynomial.le_degreeOf_of_mem_support (Fin.castAdd m₂ i) hs)

/--
The multivariate point indicator for one grid point.  It is the product of
the univariate Lagrange indicators in each coordinate.
-/
def gridPointIndicator {m : ℕ} (grid : Finset K) (x : GridPoint grid m) :
    MvPolynomial (Fin m) K :=
  ∏ i : Fin m, (Polynomial.toMvPolynomial i) (Lagrange.basis grid id (x i : K))

/-- Evaluation of the multivariate grid point indicator factors coordinatewise. -/
theorem eval_gridPointIndicator {m : ℕ} (grid : Finset K)
    (x : GridPoint grid m) (y : Fin m → K) :
    MvPolynomial.eval y (gridPointIndicator grid x) =
      ∏ i : Fin m, Polynomial.eval (y i) (Lagrange.basis grid id (x i : K)) := by
  simp [gridPointIndicator, MvPolynomial.eval_toMvPolynomial]

/-- The point indicator is `1` at its selected grid point. -/
theorem eval_gridPointIndicator_self {m : ℕ} (grid : Finset K)
    (x : GridPoint grid m) :
    MvPolynomial.eval x.val (gridPointIndicator grid x) = 1 := by
  rw [eval_gridPointIndicator]
  apply Finset.prod_eq_one
  intro i _hi
  have hcoord : Set.InjOn (id : K → K) grid := by
    intro a _ha b _hb h
    exact h
  exact Lagrange.eval_basis_self hcoord (x i).property

/-- The point indicator vanishes at every other grid point. -/
theorem eval_gridPointIndicator_eq_zero_of_ne {m : ℕ} (grid : Finset K)
    (x y : GridPoint grid m) (hne : y ≠ x) :
    MvPolynomial.eval y.val (gridPointIndicator grid x) = 0 := by
  rw [eval_gridPointIndicator]
  have hexists : ∃ i : Fin m, (y i : K) ≠ (x i : K) := by
    by_contra hnone
    apply hne
    funext i
    apply Subtype.ext
    have hsame : (y i : K) = (x i : K) := by
      by_contra hdiff
      exact hnone ⟨i, hdiff⟩
    exact hsame
  rcases hexists with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Lagrange.eval_basis_of_ne
      (v := (id : K → K)) (s := grid) (i := (x i : K)) (j := (y i : K))
      hi.symm (y i).property)

/--
Each coordinate degree of a multivariate grid-point indicator is at most
`grid.card - 1`, exactly as in the univariate Lagrange factor.
-/
theorem degreeOf_gridPointIndicator_le_card_sub_one {m : ℕ} (grid : Finset K)
    (x : GridPoint grid m) (i : Fin m) :
    MvPolynomial.degreeOf i (gridPointIndicator grid x) ≤ grid.card - 1 := by
  classical
  unfold gridPointIndicator
  calc
    MvPolynomial.degreeOf i
        (∏ j : Fin m, (Polynomial.toMvPolynomial j) (Lagrange.basis grid id (x j : K)))
        ≤ ∑ j : Fin m,
            MvPolynomial.degreeOf i
              ((Polynomial.toMvPolynomial j) (Lagrange.basis grid id (x j : K))) := by
          exact MvPolynomial.degreeOf_prod_le i Finset.univ
            (fun j : Fin m =>
              (Polynomial.toMvPolynomial j) (Lagrange.basis grid id (x j : K)))
    _ ≤ grid.card - 1 := by
          rw [Finset.sum_eq_single i]
          · have hcoord : Set.InjOn (id : K → K) grid := by
              intro a _ha b _hb h
              exact h
            have hdeg := degreeOf_toMvPolynomial_le_natDegree
              (K := K) i i (Lagrange.basis grid id (x i : K))
            simp only [ite_true] at hdeg
            rw [Lagrange.natDegree_basis hcoord (x i).property] at hdeg
            exact hdeg
          · intro j _hj hji
            have hdeg := degreeOf_toMvPolynomial_le_natDegree
              (K := K) i j (Lagrange.basis grid id (x j : K))
            have hne : i ≠ j := fun h => hji h.symm
            simp only [ite_false, hne] at hdeg
            exact Nat.eq_zero_of_le_zero hdeg
          · intro hi
            simp at hi

/--
The tensor-product point indicator has total degree at most
`m * (grid.card - 1)`.
-/
theorem totalDegree_gridPointIndicator_le {m : ℕ} (grid : Finset K)
    (x : GridPoint grid m) :
    (gridPointIndicator grid x).totalDegree ≤ m * (grid.card - 1) := by
  classical
  unfold gridPointIndicator
  calc
    (∏ i : Fin m, (Polynomial.toMvPolynomial i) (Lagrange.basis grid id (x i : K))).totalDegree
        ≤ ∑ i : Fin m,
            (((Polynomial.toMvPolynomial i) (Lagrange.basis grid id (x i : K))) :
              MvPolynomial (Fin m) K).totalDegree := by
          simpa using MvPolynomial.totalDegree_finsetProd
            (Finset.univ : Finset (Fin m))
            (fun i : Fin m =>
              ((Polynomial.toMvPolynomial i) (Lagrange.basis grid id (x i : K)) :
                MvPolynomial (Fin m) K))
    _ ≤ ∑ _i : Fin m, (grid.card - 1) := by
          apply Finset.sum_le_sum (s := Finset.univ)
          intro i _hi
          have hcoord : Set.InjOn (id : K → K) grid := by
            intro a _ha b _hb h
            exact h
          exact (totalDegree_toMvPolynomial_le_natDegree
            (K := K) (Lagrange.basis grid id (x i : K)) i).trans
            (by rw [Lagrange.natDegree_basis hcoord (x i).property])
    _ = m * (grid.card - 1) := by
          simp [Finset.card_univ]

/-- The finite-grid Lagrange interpolant for values on `grid^m`. -/
def gridInterpolation {m : ℕ} (grid : Finset K) (value : GridPoint grid m → K) :
    MvPolynomial (Fin m) K :=
  ∑ x : GridPoint grid m, MvPolynomial.C (value x) * gridPointIndicator grid x

/--
The grid interpolant recovers the prescribed value at every grid point (the interpolation
property of Definition 6.3 of Dinur–Harsha–Kindler).
-/
theorem eval_gridInterpolation {m : ℕ} (grid : Finset K)
    (value : GridPoint grid m → K) (y : GridPoint grid m) :
    MvPolynomial.eval y.val (gridInterpolation grid value) = value y := by
  classical
  unfold gridInterpolation
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single y]
  · simp [eval_gridPointIndicator_self]
  · intro x _hx hxy
    have hne : y ≠ x := fun h => hxy h.symm
    simp [eval_gridPointIndicator_eq_zero_of_ne grid x y hne]
  · intro hy
    simp at hy

/--
The finite-grid interpolant has individual degree at most `grid.card - 1` in
every coordinate.
-/
theorem degreeOf_gridInterpolation_le_card_sub_one {m : ℕ} (grid : Finset K)
    (value : GridPoint grid m → K) (i : Fin m) :
    MvPolynomial.degreeOf i (gridInterpolation grid value) ≤ grid.card - 1 := by
  classical
  unfold gridInterpolation
  calc
    MvPolynomial.degreeOf i
        (∑ x : GridPoint grid m, MvPolynomial.C (value x) * gridPointIndicator grid x)
        ≤ Finset.univ.sup fun x : GridPoint grid m =>
            MvPolynomial.degreeOf i (MvPolynomial.C (value x) * gridPointIndicator grid x) := by
          exact MvPolynomial.degreeOf_sum_le i Finset.univ
            (fun x : GridPoint grid m => MvPolynomial.C (value x) * gridPointIndicator grid x)
    _ ≤ grid.card - 1 := by
          apply Finset.sup_le
          intro x _hx
          exact (MvPolynomial.degreeOf_C_mul_le (gridPointIndicator grid x) i (value x)).trans
            (degreeOf_gridPointIndicator_le_card_sub_one grid x i)

/-- The finite-grid interpolant has total degree at most `m * (grid.card - 1)`. -/
theorem totalDegree_gridInterpolation_le {m : ℕ} (grid : Finset K)
    (value : GridPoint grid m → K) :
    (gridInterpolation grid value).totalDegree ≤ m * (grid.card - 1) := by
  classical
  unfold gridInterpolation
  apply MvPolynomial.totalDegree_finsetSum_le
  intro x _hx
  calc
    (MvPolynomial.C (value x) * gridPointIndicator grid x : MvPolynomial (Fin m) K).totalDegree
        ≤ (MvPolynomial.C (value x) : MvPolynomial (Fin m) K).totalDegree +
            (gridPointIndicator grid x).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ = (gridPointIndicator grid x).totalDegree := by simp
    _ ≤ m * (grid.card - 1) := totalDegree_gridPointIndicator_le grid x

/--
The finite-grid Lagrange interpolant as a `GridLowDegreeExtension`, for a nonempty grid: its
degree in each coordinate is less than the grid size and it agrees with the table on the grid
(Definition 6.3 of Dinur–Harsha–Kindler).
-/
def gridLowDegreeExtension {m : ℕ} (grid : Finset K) (hcard : 0 < grid.card)
    (value : (Fin m → K) → K) :
    GridLowDegreeExtension (K := K) grid value where
  poly := gridInterpolation grid (fun x => value x.val)
  degreeOf_lt_grid_card := by
    intro i
    exact (degreeOf_gridInterpolation_le_card_sub_one grid (fun x => value x.val) i).trans_lt
      (Nat.sub_one_lt (Nat.ne_of_gt hcard))
  eval_eq_on_grid := by
    intro x hx
    simpa using
      eval_gridInterpolation grid (fun y : GridPoint grid m => value y.val) (GridPoint.ofMem x hx)

/--
Claim 6.4 of Dinur–Harsha–Kindler for the Lagrange grid interpolants, when `0` lies in the grid.

If the padded table agrees with the original table on the zero-suffix slice of the grid, then
the two low-degree extensions agree on that slice at every field point.  The degree condition
on the zero slice needed by `GridLowDegreeExtension.eval_eq_eval_padPrefixZero_of_extensions`
comes from `degreeOf_restrictPrefixZero_le`.
-/
theorem eval_gridLowDegreeExtension_eq_eval_padPrefixZero {m₁ m₂ : ℕ}
    {grid : Finset K} (hcard : 0 < grid.card) (hzero : (0 : K) ∈ grid)
    {value₁ : (Fin m₁ → K) → K}
    {value₂ : (Fin (m₁ + m₂) → K) → K}
    (hvalue :
      ∀ x : Fin m₁ → K, (∀ i : Fin m₁, x i ∈ grid) →
        value₁ x = value₂ (padPrefixZero (K := K) m₁ m₂ x)) :
    ∀ x : Fin m₁ → K,
      MvPolynomial.eval x (gridLowDegreeExtension grid hcard value₁).poly =
        MvPolynomial.eval (padPrefixZero (K := K) m₁ m₂ x)
          (gridLowDegreeExtension grid hcard value₂).poly := by
  classical
  let P₁ : GridLowDegreeExtension (K := K) grid value₁ :=
    gridLowDegreeExtension grid hcard value₁
  let P₂ : GridLowDegreeExtension (K := K) grid value₂ :=
    gridLowDegreeExtension grid hcard value₂
  apply GridLowDegreeExtension.eval_eq_eval_padPrefixZero_of_extensions
    (K := K) (P₁ := P₁) (P₂ := P₂) hzero
  · intro i
    exact (degreeOf_restrictPrefixZero_le (K := K) P₂.poly i).trans_lt
      (P₂.degreeOf_lt_grid_card (Fin.castAdd m₂ i))
  · intro x hx
    exact hvalue x hx

end

end LDE
end ReedMuller
end PCP.DHK
