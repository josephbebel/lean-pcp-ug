import Grassmann.Pseudorandom.NormalForm.GeneratedFactorCore

/-!
# Row indices of the first three rows

Index types, cardinalities and row families for the Section 5.2 form-(18) presentation of the
first three rows (rows 0–2) in generated coordinates, in the normal form of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): the core/tail row families, the split of the variables into mixed, pure-left and
pure-right parts, and the identities expressing the third-row family in the full variables.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- Index type for the generated Section 5.2 first-row form-(18) family. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.FirstThree.CoreTailFirstRowForm18Index
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Index type for the generated Section 5.2 second-row form-(18) family. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.FirstThree.CoreTailSecondRowForm18Index
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Index type for the generated Section 5.2 third-row form-(18) family. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  NormalForm.FirstThree.CoreTailThirdRowForm18Index
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (Basis.ofVectorSpaceIndex F2 U)

/-- Cardinality of the generated Section 5.2 first-row form-(18) index. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Fintype.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A)

/-- Cardinality of the generated Section 5.2 second-row form-(18) index. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Fintype.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A)

/-- Cardinality of the generated Section 5.2 third-row form-(18) index. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : ℕ :=
  Fintype.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U)

/-- First-row generated core/tail form-(18) family after the Section 5.1 quotients. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A →
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.coreTailFirstRowForm18Family
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Second-row generated core/tail form-(18) family after the Section 5.1 quotients. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A →
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.coreTailSecondRowForm18Family
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- Third-row generated core/tail form-(18) family for a chosen `a` complement. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U →
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.coreTailThirdRowForm18Family
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    (Basis.ofVectorSpace F2 U)

/-- The generic Section 5.2 first-row form-(18) index has cardinality `rank(A)`. -/
theorem NormalForm.Assembly.coreTailFirstRowForm18Index_card_eq_finrank
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [StrongRankCondition K] (A B C : Submodule K E)
    [Fintype (NormalForm.FirstThree.CoreTailFirstRowForm18Index A B C)] :
    Fintype.card (NormalForm.FirstThree.CoreTailFirstRowForm18Index A B C) =
      Module.finrank K A := by
  have hLI :
      LinearIndependent K
        (NormalForm.FirstThree.coreTailFirstRowForm18Family A B C) :=
    NormalForm.FirstThree.coreTailFirstRowForm18Family_linearIndependent A B C
  have hfin :=
    finrank_span_of_linearIndependent
      (NormalForm.FirstThree.coreTailFirstRowForm18Family A B C) hLI
  rw [NormalForm.FirstThree.coreTailFirstRowForm18Family_span A B C] at hfin
  exact hfin.symm

/-- The generic Section 5.2 second-row form-(18) index has cardinality `rank(B)`. -/
theorem NormalForm.Assembly.coreTailSecondRowForm18Index_card_eq_finrank
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [StrongRankCondition K] (A B C : Submodule K E)
    [Fintype (NormalForm.FirstThree.CoreTailSecondRowForm18Index A B C)] :
    Fintype.card (NormalForm.FirstThree.CoreTailSecondRowForm18Index A B C) =
      Module.finrank K B := by
  have hLI :
      LinearIndependent K
        (NormalForm.FirstThree.coreTailSecondRowForm18Family A B C) :=
    NormalForm.FirstThree.coreTailSecondRowForm18Family_linearIndependent A B C
  have hfin :=
    finrank_span_of_linearIndependent
      (NormalForm.FirstThree.coreTailSecondRowForm18Family A B C) hLI
  rw [NormalForm.FirstThree.coreTailSecondRowForm18Family_span A B C] at hfin
  exact hfin.symm

/--
The generic Section 5.2 third-row form-(18) index has cardinality `rank(M3)`
when the displayed `a` complement completes the third row.
-/
theorem NormalForm.Assembly.coreTailThirdRowForm18Index_card_eq_finrank
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [StrongRankCondition K] {A B C M3 U : Submodule K E}
    {α : Type*} [Fintype (NormalForm.FirstThree.CoreTailThirdRowForm18Index A B C α)]
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUdis : Disjoint C U) (hUsup : C ⊔ U = M3) (a : Basis α K U) :
    Fintype.card (NormalForm.FirstThree.CoreTailThirdRowForm18Index A B C α) =
      Module.finrank K M3 := by
  have hLI :
      LinearIndependent K
        (NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a) :=
    NormalForm.FirstThree.coreTailThirdRowForm18Family_linearIndependent
      hC hABC hUdis a
  have hfin :=
    finrank_span_of_linearIndependent
      (NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a) hLI
  rw [NormalForm.FirstThree.coreTailThirdRowForm18Family_span hC hABC hUsup a] at hfin
  exact hfin.symm

/--
The generic full Section 5.2 form-(18) variable index has cardinality equal to the dimension
of the span of the first three row spaces, when the `a` complement completes the third row.
-/
theorem NormalForm.Assembly.coreTailFullVariableIndex_card_eq_finrank_firstThree
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [StrongRankCondition K] {A B C M3 U : Submodule K E}
    {α : Type*} [Fintype (NormalForm.FirstThree.CoreTailFullVariableIndex A B C α)]
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (hUsup : C ⊔ U = M3) (a : Basis α K U) :
    Fintype.card (NormalForm.FirstThree.CoreTailFullVariableIndex A B C α) =
      Module.finrank K (((A ⊔ B) ⊔ M3 : Submodule K E)) := by
  have hLI :
      LinearIndependent K
        (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a) :=
    NormalForm.FirstThree.coreTailFullVariableFamily_linearIndependent
      hC hABC hdis a
  have hfin :=
    finrank_span_of_linearIndependent
      (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a) hLI
  rw [NormalForm.FirstThree.coreTailFullVariableFamily_span_firstThree
    hC hABC hUsup a] at hfin
  exact hfin.symm

/-- The first generated form-(18) row-family index has cardinality `rank(Q0)`. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowIndex_card_eq_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard A =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) := by
  exact NormalForm.Assembly.coreTailFirstRowForm18Index_card_eq_finrank
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The second generated form-(18) row-family index has cardinality `rank(Q1)`. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowIndex_card_eq_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard A =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) := by
  exact NormalForm.Assembly.coreTailSecondRowForm18Index_card_eq_finrank
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The third generated form-(18) row-family index has cardinality `rank(Q2)`. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowIndex_card_eq_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard A U =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) := by
  exact NormalForm.Assembly.coreTailThirdRowForm18Index_card_eq_finrank
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (M3 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (U := U)
    (hC := NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (hABC := NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    (hUdis := hUdis)
    (hUsup := hUsup)
    (a := Basis.ofVectorSpace F2 U)

/-- Index type of the generated Section 5.2 form-(18) variables. -/
@[reducible] def NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  NormalForm.FirstThree.CoreTailFullVariableIndex
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (Basis.ofVectorSpaceIndex F2 U)

/-- Full generated Section 5.2 variable family for a chosen `a` complement. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.coreTailFullVariableFamily
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    (Basis.ofVectorSpace F2 U)

/-- The generated first-three mixed-complement index used by the diagonal `p+q`
third-row block. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  Basis.ofVectorSpaceIndex F2
    (productFstRange
      (ThreeRowNormalForm.mixedComplement
        (NormalForm.FirstThree.firstInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.FirstThree.secondInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))

/-- The generated pure-left `u` index in the §5.2 form-(18) core. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  Basis.ofVectorSpaceIndex F2
    (productPureLeftCoord
      (quotientByInfThirdPairCoordinates
        (NormalForm.FirstThree.firstInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.FirstThree.secondInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))

/-- The generated pure-right `w` index in the §5.2 form-(18) core. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  Basis.ofVectorSpaceIndex F2
    (productPureRightCoord
      (quotientByInfThirdPairCoordinates
        (NormalForm.FirstThree.firstInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.FirstThree.secondInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))

/-- The third-row index for a generated mixed diagonal `p+q` row. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeMixedThirdRowIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U :=
  Sum.inr (Sum.inl mi)

/-- The `p`-copy full-variable coordinate of a generated mixed diagonal row. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mi))))

/-- The `q`-copy full-variable coordinate of a generated mixed diagonal row. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi))))

/-- The `u`-copy full-variable coordinate of a generated pure-left third-row. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pl))))

/-- The `w`-copy full-variable coordinate of a generated pure-right third-row. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (pr : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr pr))))

/--
The §5.2 display of a mixed third row in generated coordinates: the mixed third-row basis
vector is the sum of the matched full-variable `p` and `q` copies.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedThirdRowIndex A mi) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) := by
  change
    NormalForm.FirstThree.coreTailThirdRowForm18Family
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
        (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
        (Basis.ofVectorSpace F2 U) (Sum.inr (Sum.inl mi)) =
      NormalForm.FirstThree.coreTailFullVariableFamily
          (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
          (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
          (Basis.ofVectorSpace F2 U)
          (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mi))))) +
        NormalForm.FirstThree.coreTailFullVariableFamily
          (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
          (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
          (Basis.ofVectorSpace F2 U)
          (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi)))))
  exact
    NormalForm.FirstThree.coreTailThirdRowForm18Family_mixed_eq_fullVariable_add
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
      (Basis.ofVectorSpace F2 U) mi

/-- Generated-coordinate version of the §5.2 pure-left third-row display. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U
        (Sum.inr (Sum.inr (Sum.inl pl))) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) := by
  let Acore :=
    NormalForm.FirstThree.firstInteractiveCore
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
  let Bcore :=
    NormalForm.FirstThree.secondInteractiveCore
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  have hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  have hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  have hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
  have hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
  change ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
      hCcore hABCcore (Sum.inr (Sum.inl pl)) : C) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A) = _
  rw [ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_correctedVariable_yPure
    hAcore hBcore hCcore hABCcore pl]
  rfl

/-- Generated-coordinate version of the §5.2 pure-right third-row display. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (pr : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U
        (Sum.inr (Sum.inr (Sum.inr pr))) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) := by
  let Acore :=
    NormalForm.FirstThree.firstInteractiveCore
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
  let Bcore :=
    NormalForm.FirstThree.secondInteractiveCore
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  have hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  have hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  have hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
  have hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
  change ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
      hCcore hABCcore (Sum.inr (Sum.inr pr)) : C) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A) = _
  rw [ThreeRowNormalForm.thirdRowBasis_pureRight_eq_correctedVariable_zPure
    hAcore hBcore hCcore hABCcore pr]
  rfl

/-- Finiteness of the full generated Section 5.2 form-(18) variable index. -/
@[reducible]
noncomputable def NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Fintype (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U) := by
  classical
  let Q0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0
  let Q1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1
  let C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A
  let Acore := NormalForm.FirstThree.firstInteractiveCore Q0 Q1 C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore Q0 Q1 C
  let mixed := productFstRange (ThreeRowNormalForm.mixedComplement Acore Bcore C)
  let pureLeft :=
    productPureLeftCoord (quotientByInfThirdPairCoordinates Acore Bcore C)
  let pureRight :=
    productPureRightCoord (quotientByInfThirdPairCoordinates Acore Bcore C)
  let Y := NormalForm.FirstThree.firstTailComplement Q0 Q1 C
  let Z := NormalForm.FirstThree.secondTailComplement Q0 Q1 C
  letI : Fintype ↥U := Fintype.ofFinite ↥U
  letI : Fintype ↥(Acore ⊓ Bcore) := Fintype.ofFinite ↥(Acore ⊓ Bcore)
  letI : Fintype ↥mixed := Fintype.ofFinite ↥mixed
  letI : Fintype ↥pureLeft := Fintype.ofFinite ↥pureLeft
  letI : Fintype ↥pureRight := Fintype.ofFinite ↥pureRight
  letI : Fintype ↥Y := Fintype.ofFinite ↥Y
  letI : Fintype ↥Z := Fintype.ofFinite ↥Z
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥U) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥U)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥(Acore ⊓ Bcore)) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥(Acore ⊓ Bcore))
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥mixed) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥mixed)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥pureLeft) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥pureLeft)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥pureRight) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥pureRight)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥Y) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥Y)
  letI : Fintype ↥(Basis.ofVectorSpaceIndex F2 ↥Z) :=
    Fintype.ofFinite ↥(Basis.ofVectorSpaceIndex F2 ↥Z)
  dsimp [NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex,
    NormalForm.FirstThree.CoreTailFullVariableIndex, NormalForm.FirstThree.CoreTailVariableIndex,
    NormalForm.FirstThree.CoreVariableIndex, NormalForm.FirstThree.TailPairIndex,
    NormalForm.FirstThree.FirstTailIndex, NormalForm.FirstThree.SecondTailIndex, Q0, Q1, C,
    Acore, Bcore, mixed, pureLeft, pureRight, Y, Z]
  infer_instance

/-- Cardinality of the full generated Section 5.2 form-(18) variable index. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : ℕ :=
  letI := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A U
  Fintype.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)

/--
The full generated first-three form-(18) variable index has cardinality equal
to the finrank of the first-three generated quotient span.
-/
theorem
    NormalForm.Assembly.fullVariableIndex_card_eq_firstThreeFinrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableCard A U =
      Module.finrank F2
        (((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
            Submodule F2
              (((Fin (fourRowSpaceDim A) → F2) ⧸
                  NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
                NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) := by
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A U
  exact NormalForm.Assembly.coreTailFullVariableIndex_card_eq_finrank_firstThree
    (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    (M3 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (U := U)
    (hC := NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
    (hABC := NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
    (hdis := hPairDis)
    (hUsup := hUsup)
    (a := Basis.ofVectorSpace F2 U)


end

end Grassmann.Pseudorandom
