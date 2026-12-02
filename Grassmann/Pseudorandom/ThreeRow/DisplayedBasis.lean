import Grassmann.Pseudorandom.ThreeRow.Basis
import Grassmann.Pseudorandom.ThreeRow.MixedProjection
import Grassmann.Subspace.SharedPrivateBasis

/-!
# Displayed bases for the three-row normal form

The construction of Appendix Lemma A.1 in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), orders the third-row basis as
`pure-left, pure-right, mixed`. Lemma 4.6 displays the normal form with the mixed `y_j + z_j`
block first, followed by the pure left and pure right tails. For the first two rowspaces, it
similarly displays the common mixed index before the pure tail. This file reindexes the A.1
bases into that order and synchronizes the row-two mixed basis with row one, so the displayed
coordinates agree across the first three rowspaces.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {E : Type v} {ω : Type w} {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/--
Reorder a row basis from `shared, pure-tail, mixed-head` to the Lemma 4.6
paper order `shared, mixed-head, pure-tail`.
-/
def ThreeRowNormalForm.rowIndexEquiv : (ω ⊕ (ι ⊕ τ)) ≃ (ω ⊕ (τ ⊕ ι)) where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inr j)
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inl t)
  invFun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl t) => Sum.inr (Sum.inr t)
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inl j)
  left_inv x := by
    cases x with
    | inl i =>
        rfl
    | inr s =>
        cases s <;> rfl
  right_inv x := by
    cases x with
    | inl i =>
        rfl
    | inr s =>
        cases s <;> rfl

/--
Reorder the third-row A.1 basis from `pure-left, pure-right, mixed` to the
Lemma 4.6 paper order `mixed, pure-left, pure-right`.
-/
def ThreeRowNormalForm.thirdRowIndexEquiv : ((ι ⊕ κ) ⊕ τ) ≃ (τ ⊕ (ι ⊕ κ)) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
    | Sum.inl (Sum.inr k) => Sum.inr (Sum.inr k)
    | Sum.inr t => Sum.inl t
  invFun
    | Sum.inl t => Sum.inr t
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inr k) => Sum.inl (Sum.inr k)
  left_inv x := by
    cases x with
    | inl s =>
        cases s <;> rfl
    | inr t =>
        rfl
  right_inv x := by
    cases x with
    | inl t =>
        rfl
    | inr s =>
        cases s <;> rfl

/--
Reorder the ambient shared/private/private basis into the displayed variable
order `w, y_head, y_tail, z_head, z_tail`.
-/
def ThreeRowNormalForm.variableIndexEquiv :
    ((ω ⊕ (ι ⊕ τ)) ⊕ (κ ⊕ τ)) ≃ (ω ⊕ ((τ ⊕ ι) ⊕ (τ ⊕ κ))) where
  toFun
    | Sum.inl (Sum.inl w) => Sum.inl w
    | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl (Sum.inr i))
    | Sum.inl (Sum.inr (Sum.inr t)) => Sum.inr (Sum.inl (Sum.inl t))
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inr (Sum.inr k))
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr (Sum.inl t))
  invFun
    | Sum.inl w => Sum.inl (Sum.inl w)
    | Sum.inr (Sum.inl (Sum.inl t)) => Sum.inl (Sum.inr (Sum.inr t))
    | Sum.inr (Sum.inl (Sum.inr i)) => Sum.inl (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inl t)) => Sum.inr (Sum.inr t)
    | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inl k)
  left_inv x := by
    cases x with
    | inl s =>
        cases s with
        | inl w =>
            rfl
        | inr p =>
            cases p <;> rfl
    | inr s =>
        cases s <;> rfl
  right_inv x := by
    cases x with
    | inl w =>
        rfl
    | inr s =>
        cases s with
        | inl p =>
            cases p <;> rfl
        | inr p =>
            cases p <;> rfl

/--
The first rowspace basis in Lemma 4.6 paper order:
`w`, then the mixed first-projection block, then the pure-left tail.
-/
def quotientByInfA1FstFirstRowPaperBasis {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : Basis (ω ⊕ (τ ⊕ ι)) K ↥A :=
  (quotientByInfA1FstFirstRowBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
    w u v m).reindex ThreeRowNormalForm.rowIndexEquiv

@[simp] theorem quotientByInfA1FstFirstRowPaperBasis_apply_shared
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ω) :
    ((quotientByInfA1FstFirstRowPaperBasis hA hU hUdis hUsup M hMle hMInr
        hPureDis hSup w u v m (Sum.inl i) : ↥A) : E) =
      w i := by
  simp [quotientByInfA1FstFirstRowPaperBasis, ThreeRowNormalForm.rowIndexEquiv]

@[simp] theorem quotientByInfA1FstFirstRowPaperBasis_apply_mixed
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (t : τ) :
    ((quotientByInfA1FstFirstRowPaperBasis hA hU hUdis hUsup M hMle hMInr
        hPureDis hSup w u v m (Sum.inr (Sum.inl t)) : ↥A) : E) =
      quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        u v m (Sum.inr t) := by
  simp [quotientByInfA1FstFirstRowPaperBasis, ThreeRowNormalForm.rowIndexEquiv]

@[simp] theorem quotientByInfA1FstFirstRowPaperBasis_apply_pureLeft
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ι) :
    ((quotientByInfA1FstFirstRowPaperBasis hA hU hUdis hUsup M hMle hMInr
        hPureDis hSup w u v m (Sum.inr (Sum.inr i)) : ↥A) : E) =
      quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        u v m (Sum.inl i) := by
  simp [quotientByInfA1FstFirstRowPaperBasis, ThreeRowNormalForm.rowIndexEquiv]

/--
The second rowspace basis in Lemma 4.6 paper order.  The mixed block is indexed
by the same first-projection basis used for row one, transported to the second
projection by `productFstSndRangeBasis`.
-/
def quotientByInfA1SndSecondRowPaperBasis {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : Basis (ω ⊕ (τ ⊕ κ)) K ↥B :=
  (quotientByInfA1SndSecondRowBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
    w u v (productFstSndRangeBasis M hMInr hMInl m)).reindex ThreeRowNormalForm.rowIndexEquiv

@[simp] theorem quotientByInfA1SndSecondRowPaperBasis_apply_shared
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ω) :
    ((quotientByInfA1SndSecondRowPaperBasis hB hV hVdis hVsup M hMle hMInr hMInl
        hPureDis hSup w u v m (Sum.inl i) : ↥B) : E) =
      w i := by
  simp [quotientByInfA1SndSecondRowPaperBasis, ThreeRowNormalForm.rowIndexEquiv]

@[simp] theorem quotientByInfA1SndSecondRowPaperBasis_apply_mixed
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (t : τ) :
    ((quotientByInfA1SndSecondRowPaperBasis hB hV hVdis hVsup M hMle hMInr hMInl
        hPureDis hSup w u v m (Sum.inr (Sum.inl t)) : ↥B) : E) =
      quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        u v (productFstSndRangeBasis M hMInr hMInl m) (Sum.inr t) := by
  simp [quotientByInfA1SndSecondRowPaperBasis, ThreeRowNormalForm.rowIndexEquiv]

@[simp] theorem quotientByInfA1SndSecondRowPaperBasis_apply_pureRight
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (k : κ) :
    ((quotientByInfA1SndSecondRowPaperBasis hB hV hVdis hVsup M hMle hMInr hMInl
        hPureDis hSup w u v m (Sum.inr (Sum.inr k)) : ↥B) : E) =
      quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        u v (productFstSndRangeBasis M hMInr hMInl m) (Sum.inl k) := by
  simp [quotientByInfA1SndSecondRowPaperBasis, ThreeRowNormalForm.rowIndexEquiv]

/--
The ambient `w,y,z` variable basis from Lemma 4.6.  It combines the shared
block, the first-row private A.1 block, and the synchronized second-row private
A.1 block, then reorders them as
`w, y_head, y_tail, z_head, z_tail`.
-/
def quotientByInfA1VariablePaperBasis {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Basis (ω ⊕ ((τ ⊕ ι) ⊕ (τ ⊕ κ))) K ↥(A ⊔ B) :=
  (intersectionPrivateBasisSup hV hUdis hVdis hUsup hVsup w
      (quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        u v m)
      (quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        u v (productFstSndRangeBasis M hMInr hMInl m))).reindex
    ThreeRowNormalForm.variableIndexEquiv

@[simp] theorem quotientByInfA1VariablePaperBasis_apply_shared
    {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ω) :
    ((quotientByInfA1VariablePaperBasis hA hB hU hV hUdis hVdis hUsup hVsup M hMle
        hMInr hMInl hPureDis hSup w u v m (Sum.inl i) : ↥(A ⊔ B)) : E) =
      w i := by
  simp [quotientByInfA1VariablePaperBasis, ThreeRowNormalForm.variableIndexEquiv]

@[simp] theorem quotientByInfA1VariablePaperBasis_apply_yMixed
    {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (t : τ) :
    ((quotientByInfA1VariablePaperBasis hA hB hU hV hUdis hVdis hUsup hVsup M hMle
        hMInr hMInl hPureDis hSup w u v m
        (Sum.inr (Sum.inl (Sum.inl t))) : ↥(A ⊔ B)) : E) =
      quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        u v m (Sum.inr t) := by
  simp [quotientByInfA1VariablePaperBasis, ThreeRowNormalForm.variableIndexEquiv]

@[simp] theorem quotientByInfA1VariablePaperBasis_apply_yPure
    {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ι) :
    ((quotientByInfA1VariablePaperBasis hA hB hU hV hUdis hVdis hUsup hVsup M hMle
        hMInr hMInl hPureDis hSup w u v m
        (Sum.inr (Sum.inl (Sum.inr i))) : ↥(A ⊔ B)) : E) =
      quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        u v m (Sum.inl i) := by
  simp [quotientByInfA1VariablePaperBasis, ThreeRowNormalForm.variableIndexEquiv]

@[simp] theorem quotientByInfA1VariablePaperBasis_apply_zMixed
    {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (t : τ) :
    ((quotientByInfA1VariablePaperBasis hA hB hU hV hUdis hVdis hUsup hVsup M hMle
        hMInr hMInl hPureDis hSup w u v m
        (Sum.inr (Sum.inr (Sum.inl t))) : ↥(A ⊔ B)) : E) =
      quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        u v (productFstSndRangeBasis M hMInr hMInl m) (Sum.inr t) := by
  simp [quotientByInfA1VariablePaperBasis, ThreeRowNormalForm.variableIndexEquiv]

@[simp] theorem quotientByInfA1VariablePaperBasis_apply_zPure
    {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (k : κ) :
    ((quotientByInfA1VariablePaperBasis hA hB hU hV hUdis hVdis hUsup hVsup M hMle
        hMInr hMInl hPureDis hSup w u v m
        (Sum.inr (Sum.inr (Sum.inr k))) : ↥(A ⊔ B)) : E) =
      quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        u v (productFstSndRangeBasis M hMInr hMInl m) (Sum.inl k) := by
  simp [quotientByInfA1VariablePaperBasis, ThreeRowNormalForm.variableIndexEquiv]

/--
The mixed vector in the lifted third-row A.1 family has quotient coordinate
equal to the sum of the corresponding first and second private mixed
coordinates.
-/
theorem quotientByInfA1FstLiftFamily_mixed_mkQ_eq_privateBasis_add
    {A B C U V : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hU : U ≤ A) (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (t : τ) :
    (A ⊓ B).mkQ
        ((quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
          (Sum.inr t) : C) : E) =
      (A ⊓ B).mkQ
          (((quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr
            hPureDis hSup u v m (Sum.inr t) : U) : E)) +
        (A ⊓ B).mkQ
          (((quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl
            hPureDis hSup u v (productFstSndRangeBasis M hMInr hMInl m)
            (Sum.inr t) : V) : E)) := by
  change
    (((quotientByInfThirdEquivImage hABC
      (quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m (Sum.inr t)) :
        quotientByInfThirdImage A B C) : E ⧸ (A ⊓ B))) =
      (((quotientByInfFirstPrivateEquiv hU hUdis hUsup
        (quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
          u v m (Sum.inr t)) : quotientByInfFirstImage A B) : E ⧸ (A ⊓ B))) +
        (((quotientByInfSecondPrivateEquiv hV hVdis hVsup
          (quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl
            hPureDis hSup u v (productFstSndRangeBasis M hMInr hMInl m)
            (Sum.inr t)) : quotientByInfSecondImage A B) : E ⧸ (A ⊓ B)))
  rw [quotientByInfThirdEquivImage_fstLift,
    quotientByInfFirstPrivateEquiv_fstPrivateBasis,
    quotientByInfSecondPrivateEquiv_sndPrivateBasis]
  simp [quotientByInfA1FstImageFamily, quotientByInfA1FstFamily,
    quotientByInfA1FstCoordinateBasis, quotientByInfA1SndCoordinateBasis,
    quotientByInfA1FstCoordinateFamily, quotientByInfA1SndCoordinateFamily,
    productA1FstCoordinateFamily, productA1SndCoordinateFamily, productA1FstFamily,
    submodulePairSumMap]
  rfl

/--
The pure-left vector in the lifted third-row A.1 family has the same quotient
coordinate as the corresponding first private pure vector.
-/
theorem quotientByInfA1FstLiftFamily_pureLeft_mkQ_eq_privateBasis
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ι) :
    (A ⊓ B).mkQ
        ((quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
          (Sum.inl (Sum.inl i)) : C) : E) =
      (A ⊓ B).mkQ
        (((quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr
          hPureDis hSup u v m (Sum.inl i) : U) : E)) := by
  change
    (((quotientByInfThirdEquivImage hABC
      (quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
        (Sum.inl (Sum.inl i))) : quotientByInfThirdImage A B C) : E ⧸ (A ⊓ B))) =
      (((quotientByInfFirstPrivateEquiv hU hUdis hUsup
        (quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
          u v m (Sum.inl i)) : quotientByInfFirstImage A B) : E ⧸ (A ⊓ B)))
  rw [quotientByInfThirdEquivImage_fstLift,
    quotientByInfFirstPrivateEquiv_fstPrivateBasis]
  simp [quotientByInfA1FstImageFamily, quotientByInfA1FstFamily,
    quotientByInfA1FstCoordinateBasis, quotientByInfA1FstCoordinateFamily,
    productA1FstCoordinateFamily, productA1FstFamily, productPureCoordFamily,
    submodulePairSumMap]

/--
The pure-right vector in the lifted third-row A.1 family has the same quotient
coordinate as the corresponding second private pure vector.
-/
theorem quotientByInfA1FstLiftFamily_pureRight_mkQ_eq_privateBasis
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : κ) :
    (A ⊓ B).mkQ
        ((quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
          (Sum.inl (Sum.inr i)) : C) : E) =
      (A ⊓ B).mkQ
        (((quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
          u v (productFstSndRangeBasis M hMInr hMInl m) (Sum.inl i) : V) : E)) := by
  change
    (((quotientByInfThirdEquivImage hABC
      (quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
        (Sum.inl (Sum.inr i))) : quotientByInfThirdImage A B C) : E ⧸ (A ⊓ B))) =
      (((quotientByInfSecondPrivateEquiv hV hVdis hVsup
        (quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
          u v (productFstSndRangeBasis M hMInr hMInl m)
          (Sum.inl i)) : quotientByInfSecondImage A B) : E ⧸ (A ⊓ B)))
  rw [quotientByInfThirdEquivImage_fstLift,
    quotientByInfSecondPrivateEquiv_sndPrivateBasis]
  simp [quotientByInfA1FstImageFamily, quotientByInfA1FstFamily,
    quotientByInfA1SndCoordinateBasis, quotientByInfA1SndCoordinateFamily,
    productA1SndCoordinateFamily, productA1FstFamily, productPureCoordFamily,
    submodulePairSumMap]

/--
The third rowspace basis in Lemma 4.6 paper order:
`y_j + z_j`, then the pure-left tail, then the pure-right tail.
-/
def quotientByInfA1ThirdRowPaperBasis {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : Basis (τ ⊕ (ι ⊕ κ)) K C :=
  (quotientByInfA1FstLiftBasis hC hABC M hMle hMInr hPureDis hSup u v m).reindex
    ThreeRowNormalForm.thirdRowIndexEquiv

@[simp] theorem quotientByInfA1ThirdRowPaperBasis_apply_mixed
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (t : τ) :
    quotientByInfA1ThirdRowPaperBasis hC hABC M hMle hMInr hPureDis hSup u v m
        (Sum.inl t) =
      quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m (Sum.inr t) := by
  simp [quotientByInfA1ThirdRowPaperBasis, ThreeRowNormalForm.thirdRowIndexEquiv,
    quotientByInfA1FstLiftBasis]

@[simp] theorem quotientByInfA1ThirdRowPaperBasis_apply_pureLeft
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ι) :
    quotientByInfA1ThirdRowPaperBasis hC hABC M hMle hMInr hPureDis hSup u v m
        (Sum.inr (Sum.inl i)) =
      quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m (Sum.inl (Sum.inl i)) := by
  simp [quotientByInfA1ThirdRowPaperBasis, ThreeRowNormalForm.thirdRowIndexEquiv,
    quotientByInfA1FstLiftBasis]

@[simp] theorem quotientByInfA1ThirdRowPaperBasis_apply_pureRight
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (k : κ) :
    quotientByInfA1ThirdRowPaperBasis hC hABC M hMle hMInr hPureDis hSup u v m
        (Sum.inr (Sum.inr k)) =
      quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m (Sum.inl (Sum.inr k)) := by
  simp [quotientByInfA1ThirdRowPaperBasis, ThreeRowNormalForm.thirdRowIndexEquiv,
    quotientByInfA1FstLiftBasis]

end Grassmann.Pseudorandom
