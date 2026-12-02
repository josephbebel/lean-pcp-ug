import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.FirstRowUBasis

/-!
# The adapted first-row form-(18) basis

The matched `p`, enlarged `Gamma`/complementary `GammaBar`, Appendix A.2 `y`,
and canonical `v` bases combine into one basis of the M1 form-(18)
coefficient product.  The Lemma 7.2 tail/shared/private rows are then an exact
subfamily of this basis; the only omitted form-(18) block is `Gamma`.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable (construction : CompleteBasis26 A)

/-- The unchanged form-(18) `v` coordinate index. -/
abbrev CompleteBasis26.FirstVIndex :=
  NormalForm.BlockBridge.VIndex
    (completeThreeWiseQuotientRows A construction.removedBlock 0)
    (completeThreeWiseQuotientRows A construction.removedBlock 1)
    (completeForm18Core A construction.removedBlock)

/-- The direct coefficient product of the four M1 form-(18) blocks `v,p,u,y`. -/
abbrev CompleteBasis26.FirstForm18Coefficients :=
  (construction.FirstVIndex →₀ F2) ×
    ((CompleteForm18PQIndex A construction.removedBlock →₀ F2) ×
      ((CompleteForm18UIndex A construction.removedBlock →₀ F2) ×
        (CompleteForm18YIndex A construction.removedBlock →₀ F2)))

/-- The fully adapted M1 form-(18) basis index. -/
abbrev CompleteBasis26.FirstForm18Index :=
  construction.FirstVIndex ⊕
    (construction.FirstPIndex ⊕
      (construction.FirstUIndex ⊕ construction.FirstYIndex))

/-- The complete adapted basis of M1 form-(18) coefficients. -/
noncomputable def CompleteBasis26.firstForm18Basis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Module.Basis construction.FirstForm18Index F2
      construction.FirstForm18Coefficients :=
  (Finsupp.basisSingleOne (R := F2) (ι := construction.FirstVIndex)).prod
    (construction.firstPBasis.prod
      (construction.firstUBasis.prod (construction.firstYBasis hnormal)))

/-- The form-(18) part of the private M1 tail in Lemma 7.2. -/
abbrev CompleteBasis26.FirstTailForm18Index :=
  construction.FirstVIndex ⊕
    (construction.fourth.core.partition.deltaTail ⊕
      (construction.fourth.core.partition.omega1 ⊕
        (construction.fourth.core.partition.omega2 ⊕
          construction.FirstGammaBarIndex)))

/-- The shared `(W,Y,D)` source blocks in Lemma 7.2. -/
abbrev CompleteBasis26.FirstSharedIndex :=
  (Fin construction.fourth.n1 ⊕ Fin construction.fourth.n2) ⊕
    construction.FirstDelta0ComplementIndex

/-- The private `(Q,N,P,T)` source blocks in Lemma 7.2. -/
abbrev CompleteBasis26.FirstPrivateIndex :=
  ((construction.FirstDelta0RangeIndex ⊕
      construction.fourth.core.partition.delta1) ⊕
    Fin construction.fourth.n5) ⊕ Fin construction.fourth.n6

/-- The retained M1 form-(18) rows, in Lemma 3.20 paper order. -/
abbrev CompleteBasis26.FirstActiveForm18Index :=
  construction.FirstTailForm18Index ⊕
    (construction.FirstSharedIndex ⊕ construction.FirstPrivateIndex)

/-- Locate each retained paper block in the complete adapted M1 basis. -/
def CompleteBasis26.firstActiveToFull :
    construction.FirstActiveForm18Index → construction.FirstForm18Index
  | Sum.inl (Sum.inl index) => Sum.inl index
  | Sum.inl (Sum.inr (Sum.inl index)) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr index))))
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl index))) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inr index)))
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl index)))) =>
      Sum.inr (Sum.inl (Sum.inr index))
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr index)))) =>
      Sum.inr (Sum.inr (Sum.inl (Sum.inr index)))
  | Sum.inr (Sum.inl (Sum.inl (Sum.inl index))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl index)))))
  | Sum.inr (Sum.inl (Sum.inl (Sum.inr index))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr index)))))
  | Sum.inr (Sum.inl (Sum.inr index)) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr index))))))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl index)))) =>
      Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl index))))))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr index)))) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr index)))))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr index))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr index))))
  | Sum.inr (Sum.inr (Sum.inr index)) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr index)))

/-- Recover a retained paper index from its position in the full M1 basis. -/
def CompleteBasis26.firstActiveOfFull :
    construction.FirstForm18Index → Option construction.FirstActiveForm18Index
  | Sum.inl index => some (Sum.inl (Sum.inl index))
  | Sum.inr (Sum.inl (Sum.inr index)) =>
      some (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl index)))))
  | Sum.inr (Sum.inl (Sum.inl (Sum.inr index))) =>
      some (Sum.inl (Sum.inr (Sum.inr (Sum.inl index))))
  | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr index)))) =>
      some (Sum.inl (Sum.inr (Sum.inl index)))
  | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr index))))) =>
      some (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr index)))))
  | Sum.inr
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr index)))))) =>
      some (Sum.inr (Sum.inl (Sum.inr index)))
  | Sum.inr
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl index)))))) =>
      some (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl index)))))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr index))) =>
      some (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr index)))))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl index))))) =>
      some (Sum.inr (Sum.inl (Sum.inl (Sum.inl index))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr index))))) =>
      some (Sum.inr (Sum.inl (Sum.inl (Sum.inr index))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr index)))) =>
      some (Sum.inr (Sum.inr (Sum.inl (Sum.inr index))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr index))) =>
      some (Sum.inr (Sum.inr (Sum.inr index)))

/-- The retained-index classifier is a left inverse of its basis location. -/
@[simp] theorem CompleteBasis26.firstActiveOfFull_toFull
    (index : construction.FirstActiveForm18Index) :
    construction.firstActiveOfFull (construction.firstActiveToFull index) = some index := by
  rcases index with (v | (tail | (omega1 | (omega2 | gammaBar)))) |
      (((sigma1 | sigma2) | delta0Complement) |
        (((delta0Range | delta1) | phi5) | phi6)) <;> rfl

/-- Distinct paper blocks occupy distinct vectors of the complete M1 basis. -/
theorem CompleteBasis26.firstActiveToFull_injective :
    Function.Injective construction.firstActiveToFull := by
  intro left right h
  have hrecover := congrArg construction.firstActiveOfFull h
  rw [construction.firstActiveOfFull_toFull,
    construction.firstActiveOfFull_toFull] at hrecover
  exact Option.some.inj hrecover

/-- The retained tail/shared/private form-(18) coefficient family. -/
noncomputable def CompleteBasis26.firstActiveForm18Coefficient
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    construction.FirstActiveForm18Index → construction.FirstForm18Coefficients :=
  fun index => construction.firstForm18Basis hnormal
    (construction.firstActiveToFull index)

/-- The retained Lemma 7.2 form-(18) rows are linearly independent. -/
theorem CompleteBasis26.firstActiveForm18Coefficient_linearIndependent
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    LinearIndependent F2 (construction.firstActiveForm18Coefficient hnormal) :=
  (construction.firstForm18Basis hnormal).linearIndependent.comp
    construction.firstActiveToFull construction.firstActiveToFull_injective

end

end Grassmann.Pseudorandom.NormalForm.Generated
