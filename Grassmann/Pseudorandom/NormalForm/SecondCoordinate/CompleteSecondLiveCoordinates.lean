import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteTermTwoShared

/-!
# Semantic live coordinates of the completed second row

The form-(18) second-row predicate selects exactly `{v,q,w,z}`.  This file
identifies that supported subtype with the canonical `z ⊕ {v,q,w}` carrier
used by the genuine K2 basis.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The generic form-(18) coordinates selected by the second-row predicate
are exactly the `z` tail followed by the `{v,q,w}` core. -/
def FirstThree.secondRowSupportEquiv
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {row0 row1 core : Submodule K E} {α : Type*} :
    {coordinate : FirstThree.CoreTailFullVariableIndex row0 row1 core α //
        FirstThree.coreTailFullVariableIsSecondRow coordinate} ≃
      FirstThree.SecondTailIndex row0 row1 core ⊕
        FirstThree.SecondCoreForm18Index row0 row1 core where
  toFun coordinate := by
    rcases coordinate with ⟨coordinate, hcoordinate⟩
    rcases coordinate with a | ((v | ((p | u) | (q | w))) | (y | z))
    · simp [FirstThree.coreTailFullVariableIsSecondRow] at hcoordinate
    · exact Sum.inr (Sum.inl v)
    · simp [FirstThree.coreTailFullVariableIsSecondRow] at hcoordinate
    · simp [FirstThree.coreTailFullVariableIsSecondRow] at hcoordinate
    · exact Sum.inr (Sum.inr (Sum.inl q))
    · exact Sum.inr (Sum.inr (Sum.inr w))
    · simp [FirstThree.coreTailFullVariableIsSecondRow] at hcoordinate
    · exact Sum.inl z
  invFun
    | Sum.inl z =>
        ⟨Sum.inr (Sum.inr (Sum.inr z)), by
          simp [FirstThree.coreTailFullVariableIsSecondRow]⟩
    | Sum.inr (Sum.inl v) =>
        ⟨Sum.inr (Sum.inl (Sum.inl v)), by
          simp [FirstThree.coreTailFullVariableIsSecondRow]⟩
    | Sum.inr (Sum.inr (Sum.inl q)) =>
        ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl q)))), by
          simp [FirstThree.coreTailFullVariableIsSecondRow]⟩
    | Sum.inr (Sum.inr (Sum.inr w)) =>
        ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr w)))), by
          simp [FirstThree.coreTailFullVariableIsSecondRow]⟩
  left_inv coordinate := by
    rcases coordinate with ⟨coordinate, hcoordinate⟩
    rcases coordinate with a | ((v | ((p | u) | (q | w))) | (y | z))
    all_goals simp [FirstThree.coreTailFullVariableIsSecondRow] at hcoordinate ⊢
  right_inv coordinate := by
    rcases coordinate with z | (v | (q | w)) <;> rfl

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The exact form-(18) coordinate carrier of the completed physical M2 row. -/
abbrev CompleteSecondLiveIndex
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :=
  {coordinate : CompleteForm18Index A removedBlock complement //
    FirstThree.coreTailFullVariableIsSecondRow coordinate}

/-- The completed M2 live support is exactly `z ⊕ {v,q,w}`, in the order used
by `CompleteSecondLiveCoefficients`. -/
def completeSecondLiveIndexEquiv
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    CompleteSecondLiveIndex A removedBlock complement ≃
      CompleteForm18ZIndex A removedBlock ⊕
        CompleteSecondCoreIndex (A := A) (removedBlock := removedBlock) :=
  FirstThree.secondRowSupportEquiv

end

end Grassmann.Pseudorandom.NormalForm.Generated
