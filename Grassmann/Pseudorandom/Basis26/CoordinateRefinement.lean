import Boolean.FiniteGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Finite coordinate refinements

Exact laws for changing one summand of a finitely supported coordinate space. These are the
building blocks of the coordinate change to the basis (26) of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5, whose factors change
one group of variables at a time (see `Grassmann.Pseudorandom.Basis26.BlockTransport`). Keeping
these constructions independent of geometric dependent types makes the basis-(26) refinements
elaborate predictably.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Change the coordinates on the left summand while preserving the right
summand. -/
def Basis26.refineLeftFinsuppEquiv
    {α β γ : Type*} (e : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2)) :
    ((α ⊕ β) →₀ F2) ≃ₗ[F2] ((γ ⊕ β) →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
    (e.prodCongr (LinearEquiv.refl F2 _)).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- Split off a right coordinate block, change its coordinates, and rejoin
the unchanged remainder. -/
def Basis26.isolateAndRefineRightFinsuppEquiv
    {α β γ δ : Type*} (separate : α ≃ β ⊕ γ)
    (e : (γ →₀ F2) ≃ₗ[F2] (δ →₀ F2)) :
    (α →₀ F2) ≃ₗ[F2] ((β ⊕ δ) →₀ F2) :=
  (Finsupp.domLCongr separate).trans <|
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
      ((LinearEquiv.refl F2 _).prodCongr e).trans
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- Reassociate four coordinate blocks from `A ⊕ (core ⊕ (Y ⊕ Z))` into the
`core × (A × Y × Z)` shape used by the Lemma A.2 coordinate change (which acts on the `a, y, z`
variables and fixes the core). -/
def Basis26.reassociateCoreThreeWayFinsuppEquiv
    {α β γ δ : Type*} :
    ((α ⊕ (β ⊕ (γ ⊕ δ))) →₀ F2) ≃ₗ[F2]
      ((β →₀ F2) × (((α →₀ F2) × (γ →₀ F2)) × (δ →₀ F2))) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
    ((LinearEquiv.refl F2 _).prodCongr
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
        ((LinearEquiv.refl F2 _).prodCongr
          (Finsupp.sumFinsuppLEquivProdFinsupp F2)))).trans
      { toFun := fun x => (x.2.1, ((x.1, x.2.2.1), x.2.2.2))
        invFun := fun x => (x.2.1.1, (x.1, (x.2.1.2, x.2.2)))
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl
        map_add' := by intro x y; rfl
        map_smul' := by intro c x; rfl }

/-- Splitting a Finsupp on a sum sends a left singleton to the left factor. -/
theorem Basis26.sumFinsuppEquiv_single_left
    {α β : Type*} (j : α) (a : F2) :
    Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.single (Sum.inl j : α ⊕ β) a) =
      (Finsupp.single j a, 0) := by
  apply Prod.ext
  · ext k
    simp
  · ext k
    simp

/-- Splitting a Finsupp on a sum sends a right singleton to the right factor. -/
theorem Basis26.sumFinsuppEquiv_single_right
    {α β : Type*} (j : β) (a : F2) :
    Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.single (Sum.inr j : α ⊕ β) a) =
      (0, Finsupp.single j a) := by
  apply Prod.ext
  · ext k
    simp
  · ext k
    simp

/-- Combining a left Finsupp with a zero right factor produces a left
singleton. -/
theorem Basis26.sumFinsuppEquiv_symm_single_left
    {α β : Type*} (j : α) (a : F2) :
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
        (Finsupp.single j a, (0 : β →₀ F2)) =
      Finsupp.single (Sum.inl j) a := by
  ext k
  rcases k with k | k <;> simp

/-- Combining a zero left factor with a right Finsupp produces a right
singleton. -/
theorem Basis26.sumFinsuppEquiv_symm_single_right
    {α β : Type*} (j : β) (a : F2) :
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
        ((0 : α →₀ F2), Finsupp.single j a) =
      Finsupp.single (Sum.inr j) a := by
  ext k
  rcases k with k | k <;> simp

/-- The four-block reassociation sends a Y singleton to the Y component and
sets the core, A, and Z components to zero. -/
theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_single_y
    {α β γ δ : Type*} (j : γ) (a : F2) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv (α := α) (β := β) (δ := δ))
        (Finsupp.single (Sum.inr (Sum.inr (Sum.inl j))) a) =
      (0, ((0, Finsupp.single j a), 0)) := by
  apply Prod.ext
  · ext k
    simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
  · apply Prod.ext
    · apply Prod.ext
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
    · ext k
      simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]

/-- The four-block reassociation sends a core singleton to the core component
and sets the A, Y, and Z components to zero. -/
theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_single_core
    {α β γ δ : Type*} (j : β) (a : F2) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv (α := α) (γ := γ) (δ := δ))
        (Finsupp.single (Sum.inr (Sum.inl j)) a) =
      (Finsupp.single j a, ((0, 0), 0)) := by
  apply Prod.ext
  · ext k
    simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
  · apply Prod.ext
    · apply Prod.ext
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
    · ext k
      simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]

/-- Refining the left summand transports a left singleton according to the
refining equivalence. -/
theorem Basis26.refineLeftFinsuppEquiv_single_left
    {α β γ : Type*} (e : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2))
    (j : α) (j' : γ) (a : F2) (h : e (Finsupp.single j a) = Finsupp.single j' a) :
    Basis26.refineLeftFinsuppEquiv (β := β) e
        (Finsupp.single (Sum.inl j : α ⊕ β) a) =
      Finsupp.single (Sum.inl j' : γ ⊕ β) a := by
  rw [Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_left, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, h, LinearEquiv.refl_apply,
    Basis26.sumFinsuppEquiv_symm_single_left]

/-- Refining the left summand fixes every right singleton. -/
theorem Basis26.refineLeftFinsuppEquiv_single_right
    {α β γ : Type*} (e : (α →₀ F2) ≃ₗ[F2] (γ →₀ F2))
    (j : β) (a : F2) :
    Basis26.refineLeftFinsuppEquiv e (Finsupp.single (Sum.inr j) a) =
      Finsupp.single (Sum.inr j) a := by
  rw [Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_right, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, map_zero, LinearEquiv.refl_apply,
    Basis26.sumFinsuppEquiv_symm_single_right]

/-- A singleton in the separated remainder is unchanged when only the right
coordinate block is refined. -/
theorem Basis26.isolateAndRefineRightFinsuppEquiv_single_left
    {α β γ δ : Type*} (separate : α ≃ β ⊕ γ)
    (e : (γ →₀ F2) ≃ₗ[F2] (δ →₀ F2))
    (j : α) (j' : β) (a : F2) (h : separate j = Sum.inl j') :
    Basis26.isolateAndRefineRightFinsuppEquiv separate e (Finsupp.single j a) =
      Finsupp.single (Sum.inl j') a := by
  rw [Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, h, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_left, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero,
    Basis26.sumFinsuppEquiv_symm_single_left]

end Grassmann.Pseudorandom
