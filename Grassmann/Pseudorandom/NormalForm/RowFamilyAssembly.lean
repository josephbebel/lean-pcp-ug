import Grassmann.Pseudorandom.NormalForm.Pullback.ThirdFourthRowOriginal

/-!
# Bases of the four row spaces in generated coordinates

For the normal form of §5 of Khot–Minzer–Safra (ECCC TR18-006), this file names the final
families for the four rows: each is the form-(18) row family of the double quotient, lifted
through the two quotients of §5.1 and completed by bases of the removed intersection blocks.
`generatedFactorRowFamilyGood` says that a family is a basis of the row space with exactly `i`
vectors, and `generatedFactor_originalPullbackRowFamilies_good` proves it for all four families.
The file ends with dimension identities for the rows after removing the four-wise intersection
and the three-wise blocks.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- A family `T : κ → Fin (fourRowSpaceDim A) → F2` is a basis of the generated row space of
row `s`: it is linearly independent, spans `generatedFactorRowSpace A s`, and has exactly `i`
members. -/
def NormalForm.Assembly.generatedFactorRowFamilyGood {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (κ : Type*) [Fintype κ] (T : κ → Fin (fourRowSpaceDim A) → F2) : Prop :=
  LinearIndependent F2 T ∧
    Submodule.span F2 (Set.range T) = NormalForm.Assembly.generatedFactorRowSpace A s ∧
      Fintype.card κ = i

/-- The index of the final basis of row `0`: the first-row form-(18) index lifted through both
quotients and completed by the two removed intersection blocks. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstRowOriginalIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 0
    (NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A)

/-- The final basis of row `0` in generated coordinates, indexed by
`GeneratedFactorFirstRowOriginalIndex`. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstRowOriginalFamily {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorFirstRowOriginalIndex A →
      Fin (fourRowSpaceDim A) → F2 :=
  NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 0
    (NormalForm.Assembly.generatedFactorFirstRowOriginalLift A)

/-- The index of the final basis of row `1`, built as for row `0`. -/
abbrev NormalForm.Assembly.GeneratedFactorSecondRowOriginalIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 1
    (NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A)

/-- The final basis of row `1` in generated coordinates. -/
noncomputable def NormalForm.Assembly.generatedFactorSecondRowOriginalFamily {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorSecondRowOriginalIndex A →
      Fin (fourRowSpaceDim A) → F2 :=
  NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 1
    (NormalForm.Assembly.generatedFactorSecondRowOriginalLift A)

/-- The index of the final basis of row `2`, which depends on the §5.2 complement `U`. -/
abbrev NormalForm.Assembly.GeneratedFactorThirdRowOriginalIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 2
    (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U)

/-- The final basis of row `2` in generated coordinates, for a complement `U` of the form-(18)
core in the third row. -/
noncomputable def NormalForm.Assembly.generatedFactorThirdRowOriginalFamily {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.GeneratedFactorThirdRowOriginalIndex A U →
      Fin (fourRowSpaceDim A) → F2 :=
  NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 2
    (NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup)

/-- The index of the final basis of row `3`: the seven Appendix A.2 blocks of sizes
`n₁, …, n₇` and the kernel completion, lifted through both quotients and completed by the
removed intersection blocks. -/
abbrev NormalForm.Assembly.GeneratedFactorFourthRowOriginalIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) : Type :=
  NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 3
    (NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
      A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇)

/-- The final basis of row `3` in generated coordinates, built from the coefficient lifts
`coeffLift`, the kernel basis `coeffKernel`, and the fact that their evaluated family spans the
fourth row of the double quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorFourthRowOriginalFamily {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    NormalForm.Assembly.GeneratedFactorFourthRowOriginalIndex
        A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
      Fin (fourRowSpaceDim A) → F2 :=
  NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 3
    (NormalForm.Assembly.generatedFactorFourthRowOriginalLift
      A hPairDis coeffLift coeffKernel hEvalSpan)

/--
The four final row families are bases of the four generated row spaces, each with `i` vectors
(`generatedFactorRowFamilyGood`), provided `U` is a complement of the form-(18) core in the third
row and the evaluated fourth-row family is linearly independent and spans the fourth row of the
double quotient. The proof lifts the double-quotient bases through the two quotients of §5.1;
the existence of the fourth-row data is `NormalForm.Assembly.exists_fourthA2Completion_le_rows`.
-/
theorem NormalForm.Assembly.generatedFactor_originalPullbackRowFamilies_good
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis coeffLift coeffKernel))
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    NormalForm.Assembly.generatedFactorRowFamilyGood A 0
        (NormalForm.Assembly.GeneratedFactorFirstRowOriginalIndex A)
        (NormalForm.Assembly.generatedFactorFirstRowOriginalFamily A) ∧
      NormalForm.Assembly.generatedFactorRowFamilyGood A 1
        (NormalForm.Assembly.GeneratedFactorSecondRowOriginalIndex A)
        (NormalForm.Assembly.generatedFactorSecondRowOriginalFamily A) ∧
      NormalForm.Assembly.generatedFactorRowFamilyGood A 2
        (NormalForm.Assembly.GeneratedFactorThirdRowOriginalIndex A U)
        (NormalForm.Assembly.generatedFactorThirdRowOriginalFamily A U hUsup) ∧
      NormalForm.Assembly.generatedFactorRowFamilyGood A 3
        (NormalForm.Assembly.GeneratedFactorFourthRowOriginalIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇)
        (NormalForm.Assembly.generatedFactorFourthRowOriginalFamily
          A hPairDis coeffLift coeffKernel hEvalSpan) := by
  dsimp [NormalForm.Assembly.generatedFactorRowFamilyGood,
    NormalForm.Assembly.generatedFactorFirstRowOriginalFamily,
    NormalForm.Assembly.generatedFactorSecondRowOriginalFamily,
    NormalForm.Assembly.generatedFactorThirdRowOriginalFamily,
    NormalForm.Assembly.generatedFactorFourthRowOriginalFamily,
    NormalForm.Assembly.GeneratedFactorFirstRowOriginalIndex,
    NormalForm.Assembly.GeneratedFactorSecondRowOriginalIndex,
    NormalForm.Assembly.GeneratedFactorThirdRowOriginalIndex,
    NormalForm.Assembly.GeneratedFactorFourthRowOriginalIndex]
  exact ⟨
    ⟨NormalForm.Assembly.generatedFactor_firstRowOriginalPullbackFamily_linearIndependent A,
      NormalForm.Assembly.generatedFactor_firstRowOriginalPullbackFamily_span_eq A,
      NormalForm.Assembly.generatedFactor_firstRowOriginalPullbackIndex_rowCount A⟩,
    ⟨NormalForm.Assembly.generatedFactor_secondRowOriginalPullbackFamily_linearIndependent A,
      NormalForm.Assembly.generatedFactor_secondRowOriginalPullbackFamily_span_eq A,
      NormalForm.Assembly.generatedFactor_secondRowOriginalPullbackIndex_rowCount A⟩,
    ⟨NormalForm.Assembly.generatedFactor_thirdRowOriginalPullbackFamily_linearIndependent
        A hUdis hUsup,
      NormalForm.Assembly.generatedFactor_thirdRowOriginalPullbackFamily_span_eq A hUsup,
      NormalForm.Assembly.generatedFactor_thirdRowOriginalPullbackIndex_rowCount
        A hUdis hUsup⟩,
    ⟨NormalForm.Assembly.generatedFactor_fourthRowOriginalPullbackFamily_linearIndependent
        A coeffLift coeffKernel hEvalLI hEvalSpan,
      NormalForm.Assembly.generatedFactor_fourthRowOriginalPullbackFamily_span_eq
        A coeffLift coeffKernel hEvalSpan,
      NormalForm.Assembly.generatedFactor_fourthRowOriginalPullbackIndex_rowCount
        A coeffLift coeffKernel hEvalLI hEvalSpan⟩⟩

/--
For each row `s`, the dimension of the row modulo the four-wise intersection and the three-wise
blocks, plus the dimension of the three-wise part of row `s`, plus the dimension of the four-wise
intersection, equals `i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourwise_threewise_quotient_finrank_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
              N.mkQ) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow0Part A) +
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i ∧
      Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
                N.mkQ) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow1Part A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i ∧
      Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
                N.mkQ) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow2Part A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i ∧
      Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map
                N.mkQ) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow3Part A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
  have hthree :=
    NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_finrank_splits A
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits A
  omega

/--
The sum over the four rows of the identities of
`generatedFactor_fourwise_threewise_quotient_finrank_splits`: the dimensions of the four rows
modulo both removed blocks, plus the dimensions of the four three-wise parts, plus four times the
dimension of the four-wise intersection, equal `4 i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourwise_threewise_total_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
              N.mkQ) +
          Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
              N.mkQ) +
        Module.finrank F2
          ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
            N.mkQ) +
      Module.finrank F2
        ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map
          N.mkQ) +
      (Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow0Part A) +
            Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow1Part A) +
          Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow2Part A) +
        Module.finrank F2 ↥(NormalForm.Assembly.generatedFactorThreewiseRow3Part A)) +
      4 * Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        4 * i := by
  dsimp only
  have hsplits :=
    NormalForm.Assembly.generatedFactor_fourwise_threewise_quotient_finrank_splits A
  omega

/--
The dimensions of the four rows modulo the four-wise intersection, plus four times the dimension
of the four-wise intersection, equal `4 i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_total_finrank_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) +
        4 * Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      4 * i := by
  have hsplits := NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits A
  omega

/--
The dimensions of the four rows modulo both removed blocks, plus three times the dimension of
the sum `N` of the three-wise blocks, plus four times the dimension of the four-wise
intersection, equal `4 i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourwise_threewise_removedSup_total_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
                N.mkQ) +
            Module.finrank F2
              ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
                N.mkQ) +
          Module.finrank F2
            ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
              N.mkQ) +
        Module.finrank F2
          ↥((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map
            N.mkQ) +
      3 * Module.finrank F2 ↥N +
      4 * Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        4 * i := by
  dsimp only
  have hthree :=
    NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_total_finrank_eq A
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_total_finrank_eq A
  omega

/-- The four-wise intersection has dimension at most `i`. -/
theorem NormalForm.Assembly.generatedFactor_fourwiseIntersection_finrank_le_rows {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) ≤ i := by
  have hsplits := NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits A
  omega


end

end Grassmann.Pseudorandom
