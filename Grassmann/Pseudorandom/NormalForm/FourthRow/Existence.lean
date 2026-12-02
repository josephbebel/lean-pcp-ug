import Grassmann.Pseudorandom.NormalForm.RowCountBudgets

/-!
# Existence of the fourth-row seven-block family

Part of §5.2–5.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), in generated coordinates (the four row spaces inside `F2^d`,
`d = fourRowSpaceDim A`). Under the §5.1 normalization `hnormal` (each row space lies in the
span of the other three), this file proves that there is a Section 5.2 `a`-complement `U` for
which Appendix Lemma A.2 gives the seven fourth-row blocks with total rank at most the row
count `i`, and collects the resulting row families of all four rows together with their exact
row counts.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/--
§5.3 in generated coordinates, under the normalization `hnormal`.

There is a Section 5.2 `a`-complement `U` (with `U ≤ Q₂`, `U` disjoint from the core `C` and
from `Q₀ ⊔ Q₁`, and `C ⊔ U = Q₂`) for which Appendix Lemma A.2 gives the seven fourth-row
blocks in the `a × y × z` coefficient space: linearly independent, spanning the fourth-row
three-way submodule, of total rank `n₁ + ⋯ + n₇ ≤ i`.
-/
theorem NormalForm.Assembly.generatedFactor_exists_fourthA2SevenBlockFamily_le_rows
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
                                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ ≤ i := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, hpack⟩
  dsimp only at hpack
  rcases hpack with
    ⟨hUle, hUdis, hPairDis, hUsup, _hFirstLI, _hFirstSpan, _hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hrow0,
      _hrow1, _hrow2⟩
  rcases NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_exists_fin_sevenBlockFamily
      A hPairDis with
    ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
      y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hspan, hrank⟩
  have hSeven :
      LinearIndependent F2
        (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
          z₇) :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, n₁, n₂, n₃, n₄, n₅, n₆, n₇,
    a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄, y₅, z₅, y₆, z₇, hA, hY, hZ,
    hSeven, hσ, hspan, hrank, ?_⟩
  have hle :=
    NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_le_rows
      A hnormal hPairDis hUsup
  omega

/--
§5.2–5.3 in generated coordinates, under the normalization `hnormal`.

There is one Section 5.2 `a`-complement `U` such that: the first three quotient rowspaces
have the paper's form-(18) bases; the full form-(18) variable family is a basis of
`Q₀ ⊔ Q₁ ⊔ Q₂`; the fourth quotient rowspace lies in its span; for each of the first three
rows, the dimensions of its core and tail (`C` and `U` for the third row) plus those of the
first-three and four-wise intersections add up to `i`; and Appendix Lemma A.2 gives the seven
fourth-row blocks in the `a × y × z` coefficient space with total rank at most `i`.
-/
theorem
    NormalForm.Assembly.exists_fourthA2SevenBlockPackage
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
          ∃ hPairDis : Disjoint (Q0 ⊔ Q1) U,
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
                              Q3 ≤
                                NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan
                                  A U ∧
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
                                i ∧
                              ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
                                ∃ (a₁ : Fin n₁ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                                  (y₁ : Fin n₁ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex
                                      A →₀ F2))
                                  (z₁ : Fin n₁ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex
                                      A →₀ F2)),
                                ∃ (a₂ : Fin n₂ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                                  (y₂ : Fin n₂ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex
                                      A →₀ F2)),
                                ∃ (a₃ : Fin n₃ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                                  (z₃ : Fin n₃ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex
                                      A →₀ F2)),
                                ∃ (a₄ : Fin n₄ → (Basis.ofVectorSpaceIndex F2 U →₀ F2))
                                  (σ₄ : Fin n₄ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex
                                      A →₀ F2)),
                                ∃ (y₅ : Fin n₅ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex
                                      A →₀ F2))
                                  (z₅ : Fin n₅ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex
                                      A →₀ F2)),
                                ∃ (y₆ : Fin n₆ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex
                                      A →₀ F2))
                                  (z₇ : Fin n₇ →
                                    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex
                                      A →₀ F2)),
                                  LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄) ∧
                                    LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆) ∧
                                      LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇) ∧
                                        LinearIndependent F2
                                          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂
                                            a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇) ∧
                                          (∀ j,
                                            σ₄ j ∈
                                              Submodule.span F2
                                                (Set.range (Sum.elim y₁ y₅))) ∧
                                            Submodule.span F2
                                              (Set.range
                                                (AppendixA2.sevenBlockFamily a₁ y₁ z₁
                                                  a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇)) =
                                              NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule
                                                A hPairDis ∧
                                              Module.finrank F2
                                                  (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule
                                                    A hPairDis) =
                                                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ ∧
                                                n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ ≤ i := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, hpack⟩
  dsimp only at hpack ⊢
  rcases hpack with
    ⟨hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI,
      hSecondSpan, hThirdLI, hThirdSpan, hFullLI, hFullSpan, hrow0, hrow1, hrow2⟩
  have hFourth :
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
      A hnormal hUsup
  rcases NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_exists_fin_sevenBlockFamily
      A hPairDis with
    ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
      y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hspan, hrank⟩
  have hSeven :
      LinearIndependent F2
        (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
          z₇) :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  have hle :=
    NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_le_rows
      A hnormal hPairDis hUsup
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI,
    hSecondSpan, hThirdLI, hThirdSpan, hFullLI, hFullSpan, hFourth, hrow0, hrow1,
    hrow2, n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, hA, hY, hZ, hSeven, hσ, hspan, hrank, ?_⟩
  omega

/--
An evaluated fourth-row pullback family that is linearly independent and spans the
fourth quotient rowspace has as many elements as that rowspace's rank.
-/
theorem NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_card_eq_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (kernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis lift kernel))
    (hspan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis lift kernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    Fintype.card
        (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
  have hfin :=
    finrank_span_eq_card hLI
  rw [hspan] at hfin
  exact hfin.symm

/--
If the evaluated fourth-row pullback family is linearly independent and spans the fourth
quotient rowspace, then its index cardinality plus the dimension of the four-wise intersection
is the row count `i`.
-/
theorem NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_rowCount_split
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (kernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis lift kernel))
    (hspan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis lift kernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    Fintype.card
          (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
            A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i := by
  have hcard :=
    NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_card_eq_finrank
      A lift kernel hLI hspan
  have hfour :=
    NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_fourth_finrank_eq A
  have hrow :=
    (NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits A).2.2.2
  omega

/--
The four quotient row families in generated coordinates, under the normalization `hnormal`.

There is a Section 5.2 `a`-complement `U` such that the first three quotient rowspaces have
the paper's form-(18) bases, with the row counts of `exists_fourthA2SevenBlockPackage`, and the
fourth quotient rowspace has as basis the evaluated Lemma 5.2 pullback-completion family, whose
index cardinality plus the dimension of the four-wise intersection is `i`.
-/
theorem
    NormalForm.Assembly.exists_fourthPullbackFamilies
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
          ∃ hPairDis : Disjoint (Q0 ⊔ Q1) U,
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
                              Q3 ≤
                                NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan
                                  A U ∧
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
                                i ∧
                              ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
                                ∃ lift :
                                    FourCorrelation.Lemma52.SevenBlockIndex
                                      (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄)
                                      (Fin n₅) (Fin n₆) (Fin n₇) →
                                      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                        A hPairDis,
                                  ∃ kernel :
                                      Fin
                                          (Module.finrank F2
                                            (LinearMap.ker
                                              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
                                                A hPairDis))) →
                                        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                          A hPairDis,
                                    LinearIndependent F2
                                      (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                                        A hPairDis lift kernel) ∧
                                      Submodule.span F2
                                          (Set.range
                                            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                                              A hPairDis lift kernel)) =
                                        Q3 ∧
                                        Fintype.card
                                                (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
                                                  A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
                                              Module.finrank F2
                                                (NormalForm.Assembly.generatedFactorFourwiseIntersection
                                                  A) =
                                          i := by
  rcases NormalForm.Assembly.exists_fourthA2SevenBlockPackage
      A hnormal with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI,
      hSecondSpan, hThirdLI, hThirdSpan, hFullLI, hFullSpan, hFourth, hrow0,
      hrow1, hrow2, n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃,
      z₃, a₄, σ₄, y₅, z₅, y₆, z₇, hA, hY, hZ, _hSeven, _hσ, hspan, _hrank,
      _hleSeven⟩
  rcases NormalForm.Assembly.fourthA2_exists_completion_le_rows
      A hnormal hPairDis hUsup a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
      hspan hA hY hZ with
    ⟨lift, kernel, _hlift, hEvalLI, hEvalSpan, _hfin, _hle⟩
  have hcard :
      Fintype.card
              (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
                A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
          i :=
    NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_rowCount_split
      A lift kernel hEvalLI hEvalSpan
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI,
    hSecondSpan, hThirdLI, hThirdSpan, hFullLI, hFullSpan, hFourth, hrow0,
    hrow1, hrow2, n₁, n₂, n₃, n₄, n₅, n₆, n₇, lift, kernel, hEvalLI,
    hEvalSpan, hcard⟩

/--
The four quotient row families in generated coordinates with exact row counts, under the
normalization `hnormal`.

The first three quotient rows use the form-(18) bases and the fourth uses the evaluated
Lemma 5.2 pullback family; for each row, the family's cardinality plus the dimensions of the
intersection blocks quotiented away before it (the first-three intersection and the four-wise
intersection for rows 0–2, the four-wise intersection for row 3) is `i`. This is the form used
when the quotient rows are pulled back through the §5.1 quotients.
-/
theorem
    NormalForm.Assembly.exists_fourthPullbackRowCounts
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
          ∃ hPairDis : Disjoint (Q0 ⊔ Q1) U,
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
                          ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
                            ∃ lift :
                                FourCorrelation.Lemma52.SevenBlockIndex
                                  (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄)
                                  (Fin n₅) (Fin n₆) (Fin n₇) →
                                  NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                    A hPairDis,
                              ∃ kernel :
                                  Fin
                                      (Module.finrank F2
                                        (LinearMap.ker
                                          (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
                                            A hPairDis))) →
                                    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                                      A hPairDis,
                                LinearIndependent F2
                                  (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                                    A hPairDis lift kernel) ∧
                                  Submodule.span F2
                                      (Set.range
                                        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                                          A hPairDis lift kernel)) =
                                    Q3 ∧
                                    NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard
                                          A +
                                        Module.finrank F2
                                          (NormalForm.Assembly.generatedFactorFirstThreeIntersection
                                            A) +
                                        Module.finrank F2
                                          (NormalForm.Assembly.generatedFactorFourwiseIntersection
                                            A) =
                                      i ∧
                                    NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard
                                          A +
                                        Module.finrank F2
                                          (NormalForm.Assembly.generatedFactorFirstThreeIntersection
                                            A) +
                                        Module.finrank F2
                                          (NormalForm.Assembly.generatedFactorFourwiseIntersection
                                            A) =
                                      i ∧
                                    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard
                                          A U +
                                        Module.finrank F2
                                          (NormalForm.Assembly.generatedFactorFirstThreeIntersection
                                            A) +
                                        Module.finrank F2
                                          (NormalForm.Assembly.generatedFactorFourwiseIntersection
                                            A) =
                                      i ∧
                                    Fintype.card
                                            (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
                                              A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
                                          Module.finrank F2
                                            (NormalForm.Assembly.generatedFactorFourwiseIntersection
                                              A) =
                                        i := by
  rcases NormalForm.Assembly.exists_fourthPullbackFamilies
      A hnormal with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI,
      hSecondSpan, hThirdLI, hThirdSpan, _hFullLI, _hFullSpan, _hFourth,
      _hrow0, _hrow1, _hrow2, n₁, n₂, n₃, n₄, n₅, n₆, n₇, lift, kernel,
      hEvalLI, hEvalSpan, hFourthCard⟩
  have hRows :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18RowCard_splits
      A hUdis hUsup
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, hFirstLI, hFirstSpan, hSecondLI,
    hSecondSpan, hThirdLI, hThirdSpan, n₁, n₂, n₃, n₄, n₅, n₆, n₇, lift,
    kernel, hEvalLI, hEvalSpan, hRows.1, hRows.2.1, hRows.2.2, hFourthCard⟩


end

end Grassmann.Pseudorandom
