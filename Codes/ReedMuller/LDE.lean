import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Grid uniqueness of low-degree extensions

This file proves the polynomial identity principle behind Claim 6.4 of Dinur–Harsha–Kindler
(DHK), *Polynomially low error PCPs with polyloglog n queries via modular composition*
(arXiv:1505.06362): the low-degree extension of a padded word restricts to the low-degree
extension of the original word.

The paper pads a word by extra coordinates and observes that the low-degree
extension of the padded word restricts to the original low-degree extension on
the coordinate slice where the new coordinates are zero.  The algebraic step is
finite-grid uniqueness: two polynomials with individual
degree smaller than the grid size that agree on the interpolation grid agree
everywhere.
-/

namespace Codes
namespace ReedMuller

noncomputable section

namespace LDE

variable {K : Type*}

/-- Pad a point in `K^m₁` to `K^(m₁+m₂)` by appending zero coordinates. -/
def padPrefixZero [Zero K] (m₁ m₂ : ℕ) (x : Fin m₁ → K) :
    Fin (m₁ + m₂) → K :=
  fun j => if h : j.1 < m₁ then x ⟨j.1, h⟩ else 0

/--
The variable substitution corresponding to `padPrefixZero`: old coordinates
are sent to their variables and the appended coordinates are set to zero.
-/
def prefixZeroSubst [CommSemiring K] (m₁ m₂ : ℕ) (j : Fin (m₁ + m₂)) :
    MvPolynomial (Fin m₁) K :=
  if h : j.1 < m₁ then MvPolynomial.X ⟨j.1, h⟩ else 0

/-- Restrict a polynomial on `K^(m₁+m₂)` to the slice with appended zeros. -/
def restrictPrefixZero [CommSemiring K] (m₁ m₂ : ℕ)
    (P : MvPolynomial (Fin (m₁ + m₂)) K) :
    MvPolynomial (Fin m₁) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (prefixZeroSubst (K := K) m₁ m₂) P

/-- Evaluation of `restrictPrefixZero` is evaluation at the padded point. -/
theorem eval_restrictPrefixZero [CommSemiring K] (m₁ m₂ : ℕ)
    (P : MvPolynomial (Fin (m₁ + m₂)) K) (x : Fin m₁ → K) :
    MvPolynomial.eval x (restrictPrefixZero (K := K) m₁ m₂ P) =
      MvPolynomial.eval (padPrefixZero (K := K) m₁ m₂ x) P := by
  unfold restrictPrefixZero
  change
    MvPolynomial.eval₂Hom (RingHom.id K) x
        (MvPolynomial.eval₂Hom MvPolynomial.C (prefixZeroSubst (K := K) m₁ m₂) P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (padPrefixZero (K := K) m₁ m₂ x) P
  rw [MvPolynomial.eval₂Hom_C_eq_bind₁]
  change
    MvPolynomial.eval₂Hom (RingHom.id K) x
        (MvPolynomial.bind₁ (prefixZeroSubst (K := K) m₁ m₂) P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (padPrefixZero (K := K) m₁ m₂ x) P
  rw [MvPolynomial.eval₂Hom_bind₁]
  apply MvPolynomial.eval₂Hom_congr rfl ?_ rfl
  funext j
  by_cases h : j.1 < m₁
  · simp [prefixZeroSubst, padPrefixZero, h]
  · simp [prefixZeroSubst, padPrefixZero, h]

/--
Finite-grid uniqueness for the padding claim (DHK Claim 6.4).

If `P₁` and the zero-slice restriction of `P₂` have individual degree smaller
than the size of the interpolation grid, and `P₁(x) = P₂(x, 0)` at every grid point `x`, then
the same holds at every point.
-/
theorem eval_eq_eval_padPrefixZero_of_grid_agree [Field K]
    {m₁ m₂ : ℕ} (grid : Finset K)
    (P₁ : MvPolynomial (Fin m₁) K)
    (P₂ : MvPolynomial (Fin (m₁ + m₂)) K)
    (hdeg₁ : ∀ i : Fin m₁, P₁.degreeOf i < grid.card)
    (hdeg₂ :
      ∀ i : Fin m₁,
        (restrictPrefixZero (K := K) m₁ m₂ P₂).degreeOf i < grid.card)
    (hgrid :
      ∀ x : Fin m₁ → K,
        (∀ i : Fin m₁, x i ∈ grid) →
          MvPolynomial.eval x P₁ =
            MvPolynomial.eval (padPrefixZero (K := K) m₁ m₂ x) P₂) :
    ∀ x : Fin m₁ → K,
      MvPolynomial.eval x P₁ =
        MvPolynomial.eval (padPrefixZero (K := K) m₁ m₂ x) P₂ := by
  classical
  let P₂res : MvPolynomial (Fin m₁) K := restrictPrefixZero (K := K) m₁ m₂ P₂
  let R : MvPolynomial (Fin m₁) K := P₁ - P₂res
  have hRdeg : ∀ i : Fin m₁, R.degreeOf i < grid.card := by
    intro i
    have hle : R.degreeOf i ≤ max (P₁.degreeOf i) (P₂res.degreeOf i) := by
      exact MvPolynomial.degreeOf_sub_le i P₁ P₂res
    exact hle.trans_lt (max_lt (hdeg₁ i) (hdeg₂ i))
  have hReval :
      ∀ x : Fin m₁ → K, (∀ i : Fin m₁, x i ∈ grid) →
        MvPolynomial.eval x R = 0 := by
    intro x hx
    have hxgrid := hgrid x hx
    simp [R, P₂res, eval_restrictPrefixZero, hxgrid]
  have hRzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R (fun _ : Fin m₁ => grid) hRdeg hReval
  intro x
  have hxzero : MvPolynomial.eval x R = 0 := by
    rw [hRzero]
    simp
  exact sub_eq_zero.mp (by
    simpa [R, P₂res, eval_restrictPrefixZero] using hxzero)

/-! ## Low-degree extensions on a grid -/

/--
A low-degree extension of values on a finite interpolation grid, as in DHK Definition 6.3: a
polynomial whose degree in each variable is less than the grid size and which agrees with `value`
on the grid. Values away from the grid are irrelevant.
-/
structure GridLowDegreeExtension [Field K] {m : ℕ}
    (grid : Finset K) (value : (Fin m → K) → K) where
  poly : MvPolynomial (Fin m) K
  degreeOf_lt_grid_card : ∀ i : Fin m, poly.degreeOf i < grid.card
  eval_eq_on_grid :
    ∀ x : Fin m → K, (∀ i : Fin m, x i ∈ grid) →
      MvPolynomial.eval x poly = value x

namespace GridLowDegreeExtension

variable [Field K]

/--
Finite-grid uniqueness for low-degree extensions: if two extensions on the same grid have values
that agree on every grid point, then their polynomial evaluations agree everywhere.
-/
theorem eval_eq_of_grid_agree {m : ℕ} {grid : Finset K}
    {value₁ value₂ : (Fin m → K) → K}
    (P₁ : GridLowDegreeExtension (K := K) grid value₁)
    (P₂ : GridLowDegreeExtension (K := K) grid value₂)
    (hgrid : ∀ x : Fin m → K, (∀ i : Fin m, x i ∈ grid) → value₁ x = value₂ x) :
    ∀ x : Fin m → K, MvPolynomial.eval x P₁.poly = MvPolynomial.eval x P₂.poly := by
  classical
  let R : MvPolynomial (Fin m) K := P₁.poly - P₂.poly
  have hRdeg : ∀ i : Fin m, R.degreeOf i < grid.card := by
    intro i
    have hle : R.degreeOf i ≤ max (P₁.poly.degreeOf i) (P₂.poly.degreeOf i) := by
      exact MvPolynomial.degreeOf_sub_le i P₁.poly P₂.poly
    exact hle.trans_lt (max_lt (P₁.degreeOf_lt_grid_card i) (P₂.degreeOf_lt_grid_card i))
  have hReval :
      ∀ x : Fin m → K, (∀ i : Fin m, x i ∈ grid) →
        MvPolynomial.eval x R = 0 := by
    intro x hx
    have h₁ := P₁.eval_eq_on_grid x hx
    have h₂ := P₂.eval_eq_on_grid x hx
    have hvalue := hgrid x hx
    simp [R, h₁, h₂, hvalue]
  have hRzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R (fun _ : Fin m => grid) hRdeg hReval
  intro x
  have hxzero : MvPolynomial.eval x R = 0 := by
    rw [hRzero]
    simp
  exact sub_eq_zero.mp (by simpa [R] using hxzero)

omit [Field K] in
/--
Appending zero coordinates preserves membership in a grid containing zero.
-/
theorem padPrefixZero_mem_grid [Zero K] {m₁ m₂ : ℕ} {grid : Finset K}
    (hzero : (0 : K) ∈ grid) {x : Fin m₁ → K}
    (hx : ∀ i : Fin m₁, x i ∈ grid) :
    ∀ j : Fin (m₁ + m₂), padPrefixZero (K := K) m₁ m₂ x j ∈ grid := by
  intro j
  by_cases h : j.1 < m₁
  · simpa [padPrefixZero, h] using hx ⟨j.1, h⟩
  · simpa [padPrefixZero, h] using hzero

/--
The zero-slice restriction of a low-degree extension on `K^(m₁+m₂)`, as a low-degree extension on
`K^(m₁)` of the values at padded points `(x, 0)`.

The individual-degree bound for the restricted polynomial is taken as the hypothesis
`hsliceDegree`, the condition used by the interpolation uniqueness argument. It also follows from
the degree bound on `P`, since substituting `0` for variables does not raise the degree in any
remaining variable.
-/
def zeroSlice {m₁ m₂ : ℕ} {grid : Finset K}
    {value : (Fin (m₁ + m₂) → K) → K}
    (P : GridLowDegreeExtension (K := K) grid value)
    (hzero : (0 : K) ∈ grid)
    (hsliceDegree :
      ∀ i : Fin m₁,
        (restrictPrefixZero (K := K) m₁ m₂ P.poly).degreeOf i < grid.card) :
    GridLowDegreeExtension (K := K) grid
      (fun x : Fin m₁ → K => value (padPrefixZero (K := K) m₁ m₂ x)) where
  poly := restrictPrefixZero (K := K) m₁ m₂ P.poly
  degreeOf_lt_grid_card := hsliceDegree
  eval_eq_on_grid := by
    intro x hx
    rw [eval_restrictPrefixZero]
    exact P.eval_eq_on_grid
      (padPrefixZero (K := K) m₁ m₂ x)
      (padPrefixZero_mem_grid (K := K) hzero hx)

/--
DHK Claim 6.4, for low-degree extensions on a grid.

Let `P₁` be a low-degree extension of the original table, and let `P₂` be
a low-degree extension of the padded table on a grid containing `0`, such that the restriction
of `P₂` to the zero slice has degree less than the grid size in each variable (`hsliceDegree`). If
the padded table restricts to the original table on the zero slice of the grid, then
`P₁(x) = P₂(x, 0)` at every point `x` of `K^(m₁)`.
-/
theorem eval_eq_eval_padPrefixZero_of_extensions {m₁ m₂ : ℕ} {grid : Finset K}
    {value₁ : (Fin m₁ → K) → K}
    {value₂ : (Fin (m₁ + m₂) → K) → K}
    (P₁ : GridLowDegreeExtension (K := K) grid value₁)
    (P₂ : GridLowDegreeExtension (K := K) grid value₂)
    (hzero : (0 : K) ∈ grid)
    (hsliceDegree :
      ∀ i : Fin m₁,
        (restrictPrefixZero (K := K) m₁ m₂ P₂.poly).degreeOf i < grid.card)
    (hvalue :
      ∀ x : Fin m₁ → K, (∀ i : Fin m₁, x i ∈ grid) →
        value₁ x = value₂ (padPrefixZero (K := K) m₁ m₂ x)) :
    ∀ x : Fin m₁ → K,
      MvPolynomial.eval x P₁.poly =
        MvPolynomial.eval (padPrefixZero (K := K) m₁ m₂ x) P₂.poly := by
  intro x
  have hslice :
      MvPolynomial.eval x P₁.poly =
        MvPolynomial.eval x
          (zeroSlice (K := K) P₂ hzero hsliceDegree).poly :=
    eval_eq_of_grid_agree
      (K := K) P₁ (zeroSlice (K := K) P₂ hzero hsliceDegree) hvalue x
  simpa [zeroSlice, eval_restrictPrefixZero] using hslice

end GridLowDegreeExtension

end LDE

end

end ReedMuller
end Codes
