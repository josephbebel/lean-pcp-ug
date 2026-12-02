import Grassmann.HGraph.Beta

/-!
# Full-row-rank row-space fibers

Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), repeatedly switches between a subspace and an ordered basis of it, i.e. a full-row-rank
matrix with that row space. This file proves the finite fiber facts behind that switch: for a
fixed full-row-rank `d × r` map `A`, premultiplication by the invertible `d × d` matrices `M[d,d]`
enumerates exactly the full-row-rank maps with the same row space as `A`, so this fiber has
`β_{d,d}` elements. It also shows that membership in a row space is preserved and reflected by an
injective outer map (`FullRowRankMap.apply_mem_rowSpace_comp_iff`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

section
open Grassmann.FullRowRankMap

/-- Equal-row-count containment of full-row-rank row spaces is equality. -/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_eq_of_le_same_fin {d r : ℕ}
    (A B : FullRowRankMap (Fin d) (Fin r)) (hAB : A.rowSpace ≤ B.rowSpace) :
    A.rowSpace = B.rowSpace := by
  apply Submodule.eq_of_le_of_finrank_eq hAB
  rw [finrank_rowSpace A, finrank_rowSpace B]

/--
The containment fiber over a fixed row space is equivalent to the equality
fiber, when the candidate maps have the same row count.
-/
def _root_.Grassmann.FullRowRankMap.rowSpaceLeEquivRowSpaceEq {d r : ℕ} (A : FullRowRankMap (Fin d) (Fin r)) :
    {B : FullRowRankMap (Fin d) (Fin r) // B.rowSpace ≤ A.rowSpace} ≃
      {B : FullRowRankMap (Fin d) (Fin r) // B.rowSpace = A.rowSpace} where
  toFun B := ⟨B.1, rowSpace_eq_of_le_same_fin B.1 A B.2⟩
  invFun B := ⟨B.1, le_of_eq B.2⟩
  left_inv B := by
    apply Subtype.ext
    rfl
  right_inv B := by
    apply Subtype.ext
    rfl

/--
Square premultiplication by a fixed full-row-rank map enumerates exactly the
ordered full-row-rank bases of its row space.
-/
def _root_.Grassmann.FullRowRankMap.squareCompRowSpaceEquiv {d r : ℕ} (A : FullRowRankMap (Fin d) (Fin r)) :
    FullRowRankMap (Fin d) (Fin d) ≃
      {B : FullRowRankMap (Fin d) (Fin r) // B.rowSpace = A.rowSpace} :=
  (factorThroughRowSpaceEquiv A).trans (rowSpaceLeEquivRowSpaceEq A)

/-- A fixed `d`-dimensional row space has `β_{d,d}` ordered full-row-rank bases. -/
theorem _root_.Grassmann.FullRowRankMap.card_rowSpaceEqFiber_fin {d r : ℕ} (A : FullRowRankMap (Fin d) (Fin r)) :
    Fintype.card {B : FullRowRankMap (Fin d) (Fin r) // B.rowSpace = A.rowSpace} =
      beta d d := by
  unfold beta
  exact (Fintype.card_congr (squareCompRowSpaceEquiv A)).symm

/--
Sum over square premultiplications as a sum over all ordered bases of the same
row space.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_comp_square_eq_sum_rowSpaceEqFiber {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (f : FullRowRankMap (Fin d) (Fin r) → ℝ) :
    (∑ Q : FullRowRankMap (Fin d) (Fin d), f (A.comp Q)) =
      ∑ B : {B : FullRowRankMap (Fin d) (Fin r) // B.rowSpace = A.rowSpace}, f B.1 :=
  Equiv.sum_comp (squareCompRowSpaceEquiv A)
    (fun B : {B : FullRowRankMap (Fin d) (Fin r) // B.rowSpace = A.rowSpace} => f B.1)

/--
For an injective outer map, row-space membership after composition is exactly
row-space membership before applying the outer map.
-/
theorem _root_.Grassmann.FullRowRankMap.apply_mem_rowSpace_comp_iff {τ : Type*} {κ ι : Type*}
    (A : FullRowRankMap κ ι) (B : FullRowRankMap τ κ) (v : κ → F2) :
    ((A : (κ → F2) →ₗ[F2] (ι → F2)) v) ∈ (A.comp B).rowSpace ↔
      v ∈ B.rowSpace := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply A.2
    exact hc
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

end

end Grassmann.Pseudorandom
