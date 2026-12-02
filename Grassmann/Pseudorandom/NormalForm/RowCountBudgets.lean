import Grassmann.Pseudorandom.NormalForm.GeneratedFactorNormalization

/-!
# Row counts in the form-(18) presentation

Dimension counts for the form-(18) presentation of §5.2 of Khot–Minzer–Safra (ECCC TR18-006).
All statements are in generated coordinates, after the two quotients of §5.1 (by the four-wise
intersection of the rows, then by the intersection of the first three rows). The file proves:

* for each of the first three rows, the form-(18) row index plus the two removed intersection
  blocks has `i` elements, and a complement `U` (the paper's `a` block) with this property
  exists (`generatedFactor_exists_firstThreeForm18RowCard_splits`,
  `generatedFactor_firstThreeForm18_rowCount_splits`,
  `generatedFactor_firstThreeCoreTailForm18Families`);
* for the fourth row, the seven-block family of Appendix A.2 pulled back to form-(18)
  coefficients and completed by a kernel basis is a basis of the fourth row of size at most `i`
  (`exists_fourthA2Completion_le_rows`);
* the retained `a, y, z` variable index of §5.3 has at most `3 i` elements
  (`generatedFactor_firstThreeA2VariableIndex_card_le_three_mul_rows`);
* the fourth row lies in the span of the form-(18) variables of the first three rows
  (`exists_fourth_le_fullVariableSpan`).

The hypothesis `hnormal` on several statements says that every row space lies in the span of the
other three, the main case of §5.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/--
For a complement `U` of the form-(18) core in the third row, each of the three form-(18) row
indices, plus the dimensions of the first-three intersection and the four-wise intersection
removed in §5.1, has `i` elements.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18RowCard_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard A +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i ∧
    NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard A +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i ∧
    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard A U +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i := by
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  have hrow :=
    NormalForm.Assembly.firstThreeQuotient_finrank_splits A
  have hcard0 :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowIndex_card_eq_finrank A
  have hcard1 :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowIndex_card_eq_finrank A
  have hcard2 :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowIndex_card_eq_finrank
      A hUdis hUsup
  have hrow0 :
      Module.finrank F2 Q0 +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
    simpa [Q0] using hrow.1
  have hrow1 :
      Module.finrank F2 Q1 +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
    simpa [Q1] using hrow.2.1
  have hrow2 :
      Module.finrank F2 Q2 +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
    simpa [Q2] using hrow.2.2.1
  constructor
  · omega
  constructor
  · omega
  · omega

/--
There is a §5.2 complement `U` (the `a` block) of the form-(18) core `C` in the third row, also
disjoint from the span of the first two rows, for which the three row counts of
`generatedFactor_firstThreeForm18RowCard_splits` hold.
-/
theorem NormalForm.Assembly.generatedFactor_exists_firstThreeForm18RowCard_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    ∃ U : Submodule F2
        (((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A),
      let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
      let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
      let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
      let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
      U ≤ Q2 ∧
        Disjoint C U ∧
          Disjoint (Q0 ⊔ Q1) U ∧
            C ⊔ U = Q2 ∧
              NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard A +
                    Module.finrank F2
                      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
                  Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
                i ∧
              NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard A +
                    Module.finrank F2
                      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
                  Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
                i ∧
              NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard A U +
                    Module.finrank F2
                      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
                  Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
                i := by
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  rcases NormalForm.FirstThree.exists_thirdRowComplement_with_finrank Q0 Q1 Q2 with
    ⟨U, hUle, hUdis, hPairDis, hUsup, _hUfin⟩
  have hsplits :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18RowCard_splits
      A (by exact hUdis) (by exact hUsup)
  refine ⟨U, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, hsplits.1, hsplits.2.1, hsplits.2.2⟩
  · simpa [Q2] using hUle
  · exact hUdis
  · simpa [Q0, Q1] using hPairDis
  · exact hUsup

/--
Lemma 5.2 for the fourth row, in coefficient space. Given a seven-block family of Appendix A.2
(with linearly independent `a`, `y` and `z` parts) spanning the three-way quotient of the fourth
row, there are lifts of the seven blocks to form-(18) coefficients and a basis of the kernel of
the projection `q` such that `q ∘ lift` is the seven-block family, and lifts plus kernel basis
form a linearly independent family spanning the fourth-row coefficient submodule, of total size
at most `i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion_le_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    let W := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
    let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
    ∃ lift :
        FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) → W,
      ∃ kernel : Fin (Module.finrank F2 (LinearMap.ker q)) → W,
        q ∘ lift =
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇ ∧
          LinearIndependent F2
            (fun s :
                FourCorrelation.Lemma52.SevenBlockIndex
                    (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆)
                    (Fin n₇) ⊕ Fin (Module.finrank F2 (LinearMap.ker q)) =>
              ((Sum.elim lift kernel s : W) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) ∧
            Submodule.span F2
                (Set.range fun s :
                    FourCorrelation.Lemma52.SevenBlockIndex
                        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆)
                        (Fin n₇) ⊕ Fin (Module.finrank F2 (LinearMap.ker q)) =>
                  ((Sum.elim lift kernel s : W) :
                    NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoefficientSpace A U)) =
              W ∧
              Module.finrank F2 W =
                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                  Module.finrank F2 (LinearMap.ker q) ∧
                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                    Module.finrank F2 (LinearMap.ker q) ≤ i := by
  dsimp only
  let W := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
  let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  rcases NormalForm.Assembly.generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion
      A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ with
    ⟨lift, kernel, hlift, hLI, hspanW, hfin⟩
  have hWle : Module.finrank F2 W ≤ i := by
    have hWrank :
        Module.finrank F2 W =
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
      dsimp [W]
      exact NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq_rowspace
        A hnormal hPairDis hUsup
    have hrow :=
      (NormalForm.Assembly.firstThreeQuotient_finrank_splits
        A).2.2.2
    omega
  refine ⟨lift, kernel, hlift, hLI, hspanW, hfin, ?_⟩
  have hWle' :
      Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) ≤ i := by
    simpa [W] using hWle
  omega

/--
Lemma 5.2 for the fourth row, after evaluating the coefficients. Under the hypotheses of
`generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion_le_rows`, there are a lift and a
kernel basis such that `q ∘ lift` is the seven-block family and the evaluated family
`generatedFactorFourthPullbackEvaluatedFamily` is linearly independent and spans the fourth row
in the double quotient. Moreover the coefficient submodule has dimension
`n₁ + ⋯ + n₇ + dim (ker q)`, which is at most `i`.
-/
theorem
    NormalForm.Assembly.fourthA2_exists_completion_le_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
    ∃ lift :
        FourCorrelation.Lemma52.SevenBlockIndex
          (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      ∃ kernel : Fin (Module.finrank F2 (LinearMap.ker q)) →
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
        q ∘ lift =
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
            z₇ ∧
          LinearIndependent F2
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis lift kernel) ∧
            Submodule.span F2
                (Set.range
                  (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                    A hPairDis lift kernel)) =
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ∧
              Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                    A hPairDis) =
                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                  Module.finrank F2 (LinearMap.ker q) ∧
                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                    Module.finrank F2 (LinearMap.ker q) ≤ i := by
  dsimp only
  let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  rcases NormalForm.Assembly.generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion_le_rows
      A hnormal hPairDis hUsup a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
      hspan hA hY hZ with
    ⟨lift, kernel, hlift, hLIcoeff, hspanW, hfin, hle⟩
  have hFourth :
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
      A hnormal hUsup
  refine ⟨lift, kernel, hlift, ?_, ?_, hfin, hle⟩
  · exact NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_linearIndependent
      A hPairDis lift kernel hLIcoeff
  · exact NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_span_eq
      A hPairDis lift kernel hFourth hspanW

/--
Existence form of Lemma 5.2 for the fourth row. If every row space lies in the span of the
other three (`hnormal`), there are a §5.2 complement `U` and a seven-block family of
Appendix A.2 (linearly independent `a`, `y`, `z` parts and blocks, `σ₄` in the span of
`y₁, y₅`) spanning the three-way quotient of the fourth row, of size `n₁ + ⋯ + n₇ ≤ i`, together
with a lift and a kernel basis as in `fourthA2_exists_completion_le_rows`: the evaluated family
is a basis of the fourth row in the double quotient, of size at most `i`.
-/
theorem
    NormalForm.Assembly.exists_fourthA2Completion_le_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    ∃ U : Submodule F2
        (((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A),
      U ≤ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ∧
        Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U ∧
          ∃ hPairDis :
            Disjoint
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
                NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U,
            NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
                NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ∧
              ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
                ∃ (a₁ : Fin n₁ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                  (y₁ : Fin n₁ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
                  (z₁ : Fin n₁ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
                ∃ (a₂ : Fin n₂ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                  (y₂ : Fin n₂ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)),
                ∃ (a₃ : Fin n₃ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                  (z₃ : Fin n₃ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
                ∃ (a₄ : Fin n₄ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                  (σ₄ : Fin n₄ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2)),
                ∃ (y₅ : Fin n₅ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
                  (z₅ : Fin n₅ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
                ∃ (y₆ : Fin n₆ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
                  (z₇ : Fin n₇ →
                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2)),
                  LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
                    LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆) ∧
                      LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇) ∧
                        LinearIndependent F2
                          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂
                            a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇) ∧
                          (∀ j,
                            σ₄ j ∈ Submodule.span F2 (Set.range (Sum.elim y₁ y₅))) ∧
                            Submodule.span F2
                                (Set.range
                                  (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂
                                    a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)) =
                              NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule
                                A hPairDis ∧
                              Module.finrank F2
                                  (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule
                                    A hPairDis) =
                                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ ∧
                                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ ≤ i ∧
                                  let q :=
                                    NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
                                      A hPairDis
                                  ∃ lift :
                                      FourCorrelation.Lemma52.SevenBlockIndex
                                        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄)
                                        (Fin n₅) (Fin n₆) (Fin n₇) →
                                        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                          A hPairDis,
                                    ∃ kernel : Fin (Module.finrank F2 (LinearMap.ker q)) →
                                        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                          A hPairDis,
                                      q ∘ lift =
                                        AppendixA2.sevenBlockFamily a₁ y₁ z₁
                                          a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ ∧
                                        LinearIndependent F2
                                          (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                                            A hPairDis lift kernel) ∧
                                          Submodule.span F2
                                              (Set.range
                                                (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                                                  A hPairDis lift kernel)) =
                                            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace
                                              A 3 ∧
                                            Module.finrank F2
                                                (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                                  A hPairDis) =
                                              n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                                                Module.finrank F2 (LinearMap.ker q) ∧
                                              n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ +
                                                  Module.finrank F2 (LinearMap.ker q) ≤ i := by
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  rcases NormalForm.FirstThree.exists_thirdRowComplement_with_finrank Q0 Q1 Q2 with
    ⟨U, hUle, hUdis, hPairDis, hUsup, _hUfin⟩
  have hUle' :
      U ≤ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
    simpa [Q2] using hUle
  have hUdis' :
      Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U := by
    exact hUdis
  have hPairDis' :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U := by
    simpa [Q0, Q1] using hPairDis
  have hUsup' :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
    exact hUsup
  rcases NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_exists_fin_sevenBlockFamily
      A hPairDis' with
    ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
      y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hspan, hrank⟩
  have hSeven :
      LinearIndependent F2
        (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
          z₇) :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  have hleSeven :
      n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ ≤ i := by
    have hle :=
      NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_le_rowspace
        A hnormal hPairDis' hUsup'
    have hrow :=
      (NormalForm.Assembly.firstThreeQuotient_finrank_splits
        A).2.2.2
    omega
  rcases NormalForm.Assembly.fourthA2_exists_completion_le_rows
      A hnormal hPairDis' hUsup' a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
      hspan hA hY hZ with
    ⟨lift, kernel, hlift, hEvalLI, hEvalSpan, hfin, hle⟩
  refine ⟨U, hUle', hUdis', hPairDis', hUsup', n₁, n₂, n₃, n₄, n₅, n₆, n₇,
    a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄, y₅, z₅, y₆, z₇, hA, hY, hZ,
    hSeven, hσ, hspan, hrank, hleSeven, ?_⟩
  dsimp only
  exact ⟨lift, kernel, hlift, hEvalLI, hEvalSpan, hfin, hle⟩

/--
The Appendix A.2 coefficient submodule of the fourth row (§5.3) has dimension at most `i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis) ≤ i := by
  have hA2le :=
    NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le_rowspace
      A hnormal hPairDis hUsup
  have hrow :=
    (NormalForm.Assembly.firstThreeQuotient_finrank_splits A).2.2.2
  omega

/--
The three-way quotient of the fourth row (§5.3) has dimension at most `i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_le_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) ≤ i := by
  rw [NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_eq]
  exact NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le_rows
    A hnormal hPairDis hUsup

/--
The dimensions of the four rows in the double quotient, plus three times the dimension of the
first-three intersection, add up to the total dimension of the four rows modulo the four-wise
intersection.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_total_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) +
        3 * Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) =
      Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact
    NormalForm.TripleQuotient.tripleIntersectionQuotient_total_finrank_eq
      (K := F2)
      (A := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (B := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (M3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (D := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hfour

/--
The dimensions of the four rows in the double quotient, plus three times the dimension of the
first-three intersection and four times that of the four-wise intersection, equal `4 i`.
-/
theorem
    NormalForm.Assembly.firstThreeQuotient_total_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) +
        3 * Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        4 * Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      4 * i := by
  have htriple :=
    NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_total_finrank_eq A
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits A
  omega

/--
The §5.2 row counts, as an existence statement. There is a complement `U` of the core
`M₃ ∩ (M₁ ⊔ M₂)` in the third row `M₃`, disjoint from `M₁ ⊔ M₂`, such that the first two rows
split into their cores plus the paper's `y` and `z` tails, the third row splits into the core
plus `U` (the `a` block), and for each of the three rows these dimensions plus the dimensions of
the first-three and four-wise intersections add up to `i`.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18_rowCount_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    ∃ U : Submodule F2
        (((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A),
      U ≤ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ∧
        Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U ∧
          Disjoint
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            U ∧
          NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ∧
          Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore A) +
                Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail A) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
            i ∧
          Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore A) +
                Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail A) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
            i ∧
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) +
                Module.finrank F2 U +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
            i := by
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  rcases NormalForm.FirstThree.exists_thirdRowComplement_with_finrank Q0 Q1 Q2 with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hUfin⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Q2] using hUle
  · exact hUdis
  · simpa [Q0, Q1] using hPairDis
  · exact hUsup
  · have hrow :=
      NormalForm.Assembly.firstThreeQuotient_finrank_splits A
    have htail :=
      NormalForm.FirstThree.firstTailComplement_finrank_eq Q0 Q1 C
    have hrow0 :
        Module.finrank F2 Q0 +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i := by
      simpa [Q0] using hrow.1
    have htail0 :
        Module.finrank F2 Q0 =
          Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail A) := by
      exact htail
    omega
  · have hrow :=
      NormalForm.Assembly.firstThreeQuotient_finrank_splits A
    have htail :=
      NormalForm.FirstThree.secondTailComplement_finrank_eq Q0 Q1 C
    have hrow1 :
        Module.finrank F2 Q1 +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i := by
      simpa [Q1] using hrow.2.1
    have htail1 :
        Module.finrank F2 Q1 =
          Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail A) := by
      exact htail
    omega
  · have hrow :=
      NormalForm.Assembly.firstThreeQuotient_finrank_splits A
    have hrow2 :
        Module.finrank F2 Q2 +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i := by
      simpa [Q2] using hrow.2.2.1
    have hUfin' :
        Module.finrank F2 Q2 =
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) +
            Module.finrank F2 U := by
      exact hUfin
    omega

/--
The form-(18) presentation of §5.2 for the first three rows. There is a complement `U` of the
core `C` in the third row, disjoint from the span of the first two rows, such that each of the
three form-(18) row families is linearly independent and spans its row in the double quotient,
the full variable family is linearly independent and spans the sum of the three rows, and the
row counts of `generatedFactor_firstThreeForm18_rowCount_splits` hold.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    ∃ U : Submodule F2
        (((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A),
      let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
      let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
      let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
      let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
      U ≤ Q2 ∧
        Disjoint C U ∧
          Disjoint (Q0 ⊔ Q1) U ∧
            C ⊔ U = Q2 ∧
              LinearIndependent F2
                (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A) ∧
                Submodule.span F2
                    (Set.range
                      (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A)) =
                  Q0 ∧
                  LinearIndependent F2
                    (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A) ∧
                    Submodule.span F2
                        (Set.range
                          (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily
                            A)) =
                      Q1 ∧
                      LinearIndependent F2
                        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U) ∧
                        Submodule.span F2
                            (Set.range
                              (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
                                A U)) =
                          Q2 ∧
                          LinearIndependent F2
                            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily
                              A U) ∧
                            Submodule.span F2
                                (Set.range
                                  (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily
                                    A U)) =
                              (Q0 ⊔ Q1) ⊔ Q2 ∧
                              Module.finrank F2
                                      (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore
                                        A) +
                                    Module.finrank F2
                                      (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail
                                        A) +
                                  Module.finrank F2
                                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
                                  Module.finrank F2
                                    (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
                                i ∧
                              Module.finrank F2
                                      (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore
                                        A) +
                                    Module.finrank F2
                                      (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail
                                        A) +
                                  Module.finrank F2
                                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
                                  Module.finrank F2
                                    (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
                                i ∧
                              Module.finrank F2 C + Module.finrank F2 U +
                                  Module.finrank F2
                                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
                                  Module.finrank F2
                                    (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
                                i := by
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  have hABC : Q0 ⊓ Q1 ⊓ Q2 = ⊥ := by
    simpa [Q0, Q1, Q2] using
      (NormalForm.Assembly.firstThreeQuotient_coreTail A).1
  rcases NormalForm.FirstThree.exists_firstThreeCoreTailForm18Families Q0 Q1 Q2 hABC with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI, hSecondSpan,
      hThirdLI, hThirdSpan, hFullLI, hFullSpan, hUfin⟩
  refine ⟨U, ?_⟩
  dsimp only
  refine ⟨hUle, ?_, hPairDis, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hUdis
  · exact hUsup
  · exact hFirstLI
  · exact hFirstSpan
  · exact hSecondLI
  · exact hSecondSpan
  · exact hThirdLI
  · exact hThirdSpan
  · exact hFullLI
  · exact hFullSpan
  · have hrow :=
      NormalForm.Assembly.firstThreeQuotient_finrank_splits A
    have htail :=
      NormalForm.FirstThree.firstTailComplement_finrank_eq Q0 Q1 C
    have hrow0 :
        Module.finrank F2 Q0 +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i := by
      simpa [Q0] using hrow.1
    have htail0 :
        Module.finrank F2 Q0 =
          Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail A) := by
      exact htail
    omega
  · have hrow :=
      NormalForm.Assembly.firstThreeQuotient_finrank_splits A
    have htail :=
      NormalForm.FirstThree.secondTailComplement_finrank_eq Q0 Q1 C
    have hrow1 :
        Module.finrank F2 Q1 +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i := by
      simpa [Q1] using hrow.2.1
    have htail1 :
        Module.finrank F2 Q1 =
          Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail A) := by
      exact htail
    omega
  · have hrow :=
      NormalForm.Assembly.firstThreeQuotient_finrank_splits A
    have hrow2 :
        Module.finrank F2 Q2 +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i := by
      simpa [Q2] using hrow.2.2.1
    have hUfin' :
        Module.finrank F2 Q2 = Module.finrank F2 C + Module.finrank F2 U := by
      exact hUfin
    have hUfin'' :
        Module.finrank F2 Q2 =
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) +
            Module.finrank F2 U := by
      simpa [C] using hUfin'
    omega

/--
Row count for the retained `a, y, z` variable index of §5.3: its size, plus the dimensions of
the three dropped core blocks, plus three times the dimensions of the first-three and four-wise
intersections, equals `3 i`.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeA2VariableIndex_card_budget
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard A U +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore A) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) +
        3 * Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
      3 * Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      3 * i := by
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  have hcard :=
    NormalForm.Assembly.generatedFactor_firstThreeA2VariableIndex_card_eq_finrank A U
  have hrow :=
    NormalForm.Assembly.firstThreeQuotient_finrank_splits A
  have htail0 :=
    NormalForm.FirstThree.firstTailComplement_finrank_eq Q0 Q1 C
  have htail1 :=
    NormalForm.FirstThree.secondTailComplement_finrank_eq Q0 Q1 C
  have hrow0 :
      Module.finrank F2 Q0 +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
    simpa [Q0] using hrow.1
  have hrow1 :
      Module.finrank F2 Q1 +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
    simpa [Q1] using hrow.2.1
  have hrow2 :
      Module.finrank F2 Q2 +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
    simpa [Q2] using hrow.2.2.1
  have htail0' :
      Module.finrank F2 Q0 =
        Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail A) := by
    exact htail0
  have htail1' :
      Module.finrank F2 Q1 =
        Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail A) := by
    exact htail1
  have hUfin :
      Module.finrank F2 Q2 =
        Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) +
          Module.finrank F2 U := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq C U
    rw [hUdis.eq_bot, hUsup] at hdim
    simpa [Q2, C] using hdim
  omega

/--
The row count of `generatedFactor_firstThreeA2VariableIndex_card_budget`, stated for the
retained §5.3 coefficient space instead of its variable index.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeA2ThreeWaySpace_finrank_budget
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.finrank F2 (NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore A) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore A) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) +
        3 * Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
      3 * Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      3 * i := by
  have hspace :=
    NormalForm.Assembly.generatedFactor_firstThreeA2ThreeWaySpace_finrank_eq_card A U
  have hbudget :=
    NormalForm.Assembly.generatedFactor_firstThreeA2VariableIndex_card_budget
      A hUdis hUsup
  omega

/--
The retained `a, y, z` variable index of §5.3 has at most `3 i` elements.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeA2VariableIndex_card_le_three_mul_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeA2VariableCard A U ≤ 3 * i := by
  have hbudget :=
    NormalForm.Assembly.generatedFactor_firstThreeA2VariableIndex_card_budget
      A hUdis hUsup
  omega

/--
The starting point of §5.3. If every row space lies in the span of the other three, there is a
§5.2 complement `U` such that the fourth row in the double quotient lies in the span of the
form-(18) variables of the first three rows. The Appendix A.2 normalization of the fourth row is
applied inside this span.
-/
theorem
    NormalForm.Assembly.exists_fourth_le_fullVariableSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    ∃ U : Submodule F2
        (((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A),
      let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
      let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
      let Q2 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
      let Q3 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3
      let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
      U ≤ Q2 ∧
        Disjoint C U ∧
          Disjoint (Q0 ⊔ Q1) U ∧
            C ⊔ U = Q2 ∧
              Q3 ≤ NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, hpack⟩
  dsimp only at hpack ⊢
  rcases hpack with
    ⟨hUle, hUdis, hPairDis, hUsup, _hFirstLI, _hFirstSpan, _hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hrow0,
      _hrow1, _hrow2⟩
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, ?_⟩
  exact NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
    A hnormal hUsup


end

end Grassmann.Pseudorandom
