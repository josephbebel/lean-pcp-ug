import PCP.DHK.ReedMuller.ProductPolynomial

/-!
# Polynomial bundling in the Reed–Muller decoder

This file formalizes the polynomial-level content of the bundling step in the Reed–Muller based
PCP decoder of Dinur–Harsha–Kindler (arXiv:1505.06362, Section 6.3, equation (6.2)).  A finite
family of polynomials `qᵢ(x)` is bundled into one polynomial in selector variables `y` and data
variables `x` by

`g₄(y,x) = ∑ᵢ qᵢ(x) wᵢ(y)`.

The file proves the evaluation identity, recovery of a selected member, and the total degree
bound.  With grid point indicators as selector weights it also proves the `g₄ → g₃ → g₂`
restrictions of Claim 6.13 and the two `g₃` checks of the verification protocol
(`g₃(z₀,z₀) = 1` and `g₃(z₀,x) · g₃(z₀,y) = g₃(x,y)`) for the bundled product polynomial.
-/

namespace PCP.DHK
namespace ReedMuller
namespace LDE

open scoped BigOperators

noncomputable section

section Semiring

variable {K X Y I : Type*} [CommSemiring K]

/-- Polynomial bundling `g₄(y,x)=∑ᵢ qᵢ(x)wᵢ(y)`. -/
def bundlePolynomial [Fintype I]
    (q : I → MvPolynomial X K) (w : I → MvPolynomial Y K) :
    MvPolynomial (Y ⊕ X) K :=
  ∑ i : I, MvPolynomial.rename Sum.inr (q i) * MvPolynomial.rename Sum.inl (w i)

/-- Evaluating the bundled polynomial at `(y,x)` gives `∑ᵢ qᵢ(x) wᵢ(y)`. -/
theorem eval_bundlePolynomial [Fintype I]
    (q : I → MvPolynomial X K) (w : I → MvPolynomial Y K)
    (y : Y → K) (x : X → K) :
    MvPolynomial.eval (Sum.elim y x) (bundlePolynomial q w) =
      ∑ i : I, MvPolynomial.eval x (q i) * MvPolynomial.eval y (w i) := by
  simp [bundlePolynomial, MvPolynomial.eval_rename]

/--
If the selector polynomials are Kronecker at selected points, then the bundled
polynomial recovers the selected member of the family.
-/
theorem eval_bundlePolynomial_selected [Fintype I] [DecidableEq I]
    (q : I → MvPolynomial X K) (w : I → MvPolynomial Y K)
    (selected : I → (Y → K))
    (hself : ∀ i, MvPolynomial.eval (selected i) (w i) = 1)
    (hother : ∀ i j, j ≠ i → MvPolynomial.eval (selected i) (w j) = 0)
    (i : I) (x : X → K) :
    MvPolynomial.eval (Sum.elim (selected i) x) (bundlePolynomial q w) =
      MvPolynomial.eval x (q i) := by
  rw [eval_bundlePolynomial]
  rw [Finset.sum_eq_single i]
  · rw [hself]
    simp
  · intro j _hj hji
    rw [hother i j hji]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Total-degree bound for the bundled polynomial. -/
theorem totalDegree_bundlePolynomial_le [Fintype I]
    (q : I → MvPolynomial X K) (w : I → MvPolynomial Y K) {dq dw : ℕ}
    (hq : ∀ i, (q i).totalDegree ≤ dq)
    (hw : ∀ i, (w i).totalDegree ≤ dw) :
    (bundlePolynomial q w).totalDegree ≤ dq + dw := by
  unfold bundlePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _hi
  calc
    (MvPolynomial.rename Sum.inr (q i) * MvPolynomial.rename Sum.inl (w i)).totalDegree
        ≤ (MvPolynomial.rename Sum.inr (q i)).totalDegree +
            (MvPolynomial.rename Sum.inl (w i)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ dq + dw := by
          exact Nat.add_le_add
            ((MvPolynomial.totalDegree_rename_le Sum.inr (q i)).trans (hq i))
            ((MvPolynomial.totalDegree_rename_le Sum.inl (w i)).trans (hw i))

end Semiring

section FieldGridSelector

variable {K X I : Type*} [Field K] [DecidableEq K]

/--
Selector recovery with finite-grid Lagrange point indicators as weights: if the bundled indices
are assigned injectively to grid points, evaluating the bundle at `(selected i, x)` gives
`qᵢ(x)`.  This is the `g₄ → g₃` restriction of Claim 6.13 of Dinur–Harsha–Kindler at the
polynomial level.
-/
theorem eval_bundlePolynomial_gridPointSelector [Fintype I] [DecidableEq I]
    {t : ℕ} (grid : Finset K)
    (q : I → MvPolynomial X K)
    (selected : I → GridPoint grid t)
    (hselected : Function.Injective selected)
    (i : I) (x : X → K) :
    MvPolynomial.eval (Sum.elim (selected i).val x)
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) =
      MvPolynomial.eval x (q i) := by
  rw [eval_bundlePolynomial]
  rw [Finset.sum_eq_single i]
  · rw [eval_gridPointIndicator_self grid (selected i)]
    simp
  · intro j _hj hji
    have hne : selected i ≠ selected j := by
      intro heq
      exact hji (hselected heq.symm)
    rw [eval_gridPointIndicator_eq_zero_of_ne grid (selected j) (selected i) hne]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/--
Total-degree bound for the bundle `g₄` when the selector weights are finite-grid point
indicators.
-/
theorem totalDegree_bundlePolynomial_gridPointSelector_le [Fintype I]
    {t : ℕ} (grid : Finset K)
    (q : I → MvPolynomial X K) (selected : I → GridPoint grid t) {dq : ℕ}
    (hq : ∀ i, (q i).totalDegree ≤ dq) :
    (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))).totalDegree ≤
      dq + t * (grid.card - 1) := by
  exact totalDegree_bundlePolynomial_le q
    (fun j : I => gridPointIndicator grid (selected j)) hq
    (fun j => totalDegree_gridPointIndicator_le grid (selected j))

/--
If the bundled entry at index `idxG₃` is the product polynomial `g₃(x,y) = P(x) P(y)`, then
evaluating the bundle at its selector point and `(x,y)` gives `P(x) P(y)`.
-/
theorem eval_bundleProductPolynomial_gridPointSelector [Fintype I] [DecidableEq I]
    {σ : Type*} {t : ℕ} (grid : Finset K)
    (P : MvPolynomial σ K)
    (q : I → MvPolynomial (σ ⊕ σ) K)
    (selected : I → GridPoint grid t)
    (hselected : Function.Injective selected)
    (idxG₃ : I)
    (hq : q idxG₃ = productPolynomial P)
    (x y : σ → K) :
    MvPolynomial.eval (Sum.elim (selected idxG₃).val (Sum.elim x y))
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) =
      MvPolynomial.eval x P * MvPolynomial.eval y P := by
  rw [eval_bundlePolynomial_gridPointSelector grid q selected hselected idxG₃ (Sum.elim x y)]
  rw [hq, eval_productPolynomial]

/--
The `g₄ → g₂` restriction of Claim 6.13 of Dinur–Harsha–Kindler: if `P(z₀) = 1`, selecting the
bundled product entry and restricting to the slice `(z₀,x)` gives `P(x)`.
-/
theorem eval_bundleProductPolynomial_gridPointSelector_anchor_left
    [Fintype I] [DecidableEq I]
    {σ : Type*} {t : ℕ} (grid : Finset K)
    (P : MvPolynomial σ K)
    (q : I → MvPolynomial (σ ⊕ σ) K)
    (selected : I → GridPoint grid t)
    (hselected : Function.Injective selected)
    (idxG₃ : I)
    (hq : q idxG₃ = productPolynomial P)
    {z₀ : σ → K} (hz₀ : MvPolynomial.eval z₀ P = 1)
    (x : σ → K) :
    MvPolynomial.eval (Sum.elim (selected idxG₃).val (Sum.elim z₀ x))
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) =
      MvPolynomial.eval x P := by
  rw [eval_bundleProductPolynomial_gridPointSelector grid P q selected hselected idxG₃ hq]
  rw [hz₀, one_mul]

/--
If `P(z₀) = 1`, the bundled product entry takes the value `1` at `(z₀,z₀)`.  This is the
completeness identity for the verifier check `g̃₃(z₀,z₀) = 1` after `g₃` has been bundled into
`g₄`.
-/
theorem eval_bundleProductPolynomial_gridPointSelector_anchor_anchor
    [Fintype I] [DecidableEq I]
    {σ : Type*} {t : ℕ} (grid : Finset K)
    (P : MvPolynomial σ K)
    (q : I → MvPolynomial (σ ⊕ σ) K)
    (selected : I → GridPoint grid t)
    (hselected : Function.Injective selected)
    (idxG₃ : I)
    (hq : q idxG₃ = productPolynomial P)
    {z₀ : σ → K} (hz₀ : MvPolynomial.eval z₀ P = 1) :
    MvPolynomial.eval (Sum.elim (selected idxG₃).val (Sum.elim z₀ z₀))
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) =
      1 := by
  rw [eval_bundleProductPolynomial_gridPointSelector grid P q selected hselected idxG₃ hq]
  rw [hz₀, one_mul]

/--
If `P(z₀) = 1`, the bundled product entry passes the multiplication check
`g₃(z₀,x) · g₃(z₀,y) = g₃(x,y)` of the verification protocol.
-/
theorem eval_bundleProductPolynomial_gridPointSelector_anchor_mul
    [Fintype I] [DecidableEq I]
    {σ : Type*} {t : ℕ} (grid : Finset K)
    (P : MvPolynomial σ K)
    (q : I → MvPolynomial (σ ⊕ σ) K)
    (selected : I → GridPoint grid t)
    (hselected : Function.Injective selected)
    (idxG₃ : I)
    (hq : q idxG₃ = productPolynomial P)
    {z₀ : σ → K} (hz₀ : MvPolynomial.eval z₀ P = 1)
    (x y : σ → K) :
    MvPolynomial.eval (Sum.elim (selected idxG₃).val (Sum.elim z₀ x))
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) *
      MvPolynomial.eval (Sum.elim (selected idxG₃).val (Sum.elim z₀ y))
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) =
      MvPolynomial.eval (Sum.elim (selected idxG₃).val (Sum.elim x y))
        (bundlePolynomial q (fun j : I => gridPointIndicator grid (selected j))) := by
  rw [eval_bundleProductPolynomial_gridPointSelector_anchor_left
    grid P q selected hselected idxG₃ hq hz₀ x]
  rw [eval_bundleProductPolynomial_gridPointSelector_anchor_left
    grid P q selected hselected idxG₃ hq hz₀ y]
  rw [eval_bundleProductPolynomial_gridPointSelector grid P q selected hselected idxG₃ hq]

end FieldGridSelector

end

end LDE
end ReedMuller
end PCP.DHK
