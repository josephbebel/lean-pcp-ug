import Grassmann.Pseudorandom.RowSpace.Fibers
import Grassmann.Pseudorandom.RowSpace.SemiDiagonal

/-!
# Avoiding the first row under composition

Lemma 3.11 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), uses the following fact. If `A` is a full-rank `(d+1) × r` matrix with
rows `v₁, ..., v_{d+1}`, then composing `A` with the full-rank `d × (d+1)` matrices whose row space
does not contain `e₁` gives exactly the full-rank `d × r` matrices whose row space is a
`d`-dimensional subspace of `rowSpace(A)` not containing `v₁` (`avoidFirstCompEquiv`). This file
proves that bijection and its counting and summation forms.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

/-- The image of the first coordinate vector under an outer full-row-rank map. -/
def fullRowRankFirstImage {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin r)) : Fin r → F2 :=
  (A : (Fin (d + 1) → F2) →ₗ[F2] (Fin r → F2)) (firstBasisVector d)

/-- Full-row-rank maps whose row space avoids `e₁` form a finite type. -/
instance fintypeRowSpaceAvoidsFirst {d r : ℕ} :
    Fintype {Q : FullRowRankMap (Fin d) (Fin (r + 1)) //
      firstBasisVector r ∉ Q.rowSpace} := by
  classical
  exact Fintype.ofFinite _

/--
Full-row-rank maps inside a fixed row space and avoiding the image of `e₁` form
a finite type.
-/
instance fintypeRowSpaceLeAndAvoidsFirstImage {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin r)) :
    Fintype {B : FullRowRankMap (Fin d) (Fin r) //
      B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace} := by
  classical
  exact Fintype.ofFinite _

/--
Composition `Q ↦ A ∘ Q` is a bijection from the full-row-rank `d × (d+1)` maps whose row space
avoids `e₁` onto the full-row-rank `d × r` maps whose row space lies in `rowSpace A` and avoids
the image `A e₁` (`fullRowRankFirstImage A`).
-/
def avoidFirstCompEquiv {d r : ℕ} (A : FullRowRankMap (Fin (d + 1)) (Fin r)) :
    {Q : FullRowRankMap (Fin d) (Fin (d + 1)) // firstBasisVector d ∉ Q.rowSpace} ≃
      {B : FullRowRankMap (Fin d) (Fin r) //
        B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace} where
  toFun Q := ⟨A.comp Q.1, FullRowRankMap.rowSpace_comp_le_left A Q.1, by
    intro hmem
    have hpre :
        firstBasisVector d ∈ Q.1.rowSpace := by
      exact (FullRowRankMap.apply_mem_rowSpace_comp_iff A Q.1
        (firstBasisVector d)).mp (by
          simpa [fullRowRankFirstImage] using hmem)
    exact Q.2 hpre⟩
  invFun B :=
    ⟨FullRowRankMap.factorThroughRowSpace A B.1 B.2.1, by
      intro hpre
      have hmem :
          fullRowRankFirstImage A ∈
            (A.comp (FullRowRankMap.factorThroughRowSpace A B.1 B.2.1)).rowSpace := by
        have hraw :=
          (FullRowRankMap.apply_mem_rowSpace_comp_iff A
            (FullRowRankMap.factorThroughRowSpace A B.1 B.2.1)
            (firstBasisVector d)).mpr hpre
        simpa [fullRowRankFirstImage] using hraw
      rw [FullRowRankMap.comp_factorThroughRowSpace A B.1 B.2.1] at hmem
      exact B.2.2 hmem⟩
  left_inv Q := by
    apply Subtype.ext
    exact (FullRowRankMap.factorThroughRowSpaceEquiv A).left_inv Q.1
  right_inv B := by
    apply Subtype.ext
    exact FullRowRankMap.comp_factorThroughRowSpace A B.1 B.2.1

/-- Cardinality form of `avoidFirstCompEquiv`. -/
theorem card_rowSpaceLeAndAvoidsFirstImage_eq_avoidFirst {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin r)) :
    Fintype.card {B : FullRowRankMap (Fin d) (Fin r) //
      B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace} =
      Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace} :=
  (Fintype.card_congr (avoidFirstCompEquiv A)).symm

/--
Sum form of Lemma 3.11: composing the `e₁`-avoiding matrices is the same as
summing over ordered bases of sub-row-spaces avoiding the first image.
-/
theorem sum_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin r))
    (f : FullRowRankMap (Fin d) (Fin r) → ℝ) :
    (∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
      firstBasisVector d ∉ Q.rowSpace}, f (A.comp Q.1)) =
      ∑ B : {B : FullRowRankMap (Fin d) (Fin r) //
        B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace}, f B.1 :=
  Equiv.sum_comp (avoidFirstCompEquiv A)
    (fun B : {B : FullRowRankMap (Fin d) (Fin r) //
      B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace} => f B.1)

/-- `sum_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage` for functions of the tuple
`tupleLinearMapAction (A ∘ Q) x`. -/
theorem sum_tupleLinearMapAction_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage
    {d r : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (A : FullRowRankMap (Fin (d + 1)) (Fin r))
    (G : HVertex (Fin d) V → ℝ) (x : HVertex (Fin r) V) :
    (∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
      firstBasisVector d ∉ Q.rowSpace},
      G (tupleLinearMapAction
        ((A.comp Q.1) : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) =
      ∑ B : {B : FullRowRankMap (Fin d) (Fin r) //
        B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace},
        G (tupleLinearMapAction (B.1 : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x) :=
  sum_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage A
    (fun B : FullRowRankMap (Fin d) (Fin r) =>
      G (tupleLinearMapAction (B : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x))

end Grassmann.Pseudorandom
