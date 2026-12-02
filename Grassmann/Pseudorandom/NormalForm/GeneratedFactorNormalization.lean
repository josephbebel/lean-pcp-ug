import Grassmann.Pseudorandom.NormalForm.FourthRow.CoefficientSpaces

/-!
# Normalization of the generated-coordinate rowspaces

§5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), in generated coordinates. The normalization hypothesis `hnormal` says that each
row space `(A s).rowSpace` lies in the span of the other three (no row has a *fresh* vector).
The file shows that this is preserved by the quotients of §5.1 (by the four-wise intersection,
by the first-three intersection, i.e. the intersection of the row spaces of `M₁, M₂, M₃` modulo
the four-wise one, and by all three-wise blocks), that the quotient rowspaces then
span the whole quotient space (any three of them already do), and that the fourth row lies in
the span of the Section 5.2 form-(18) variables. It also proves the dimension counts
(each row's quotient dimension plus the dimensions of the blocks removed is the row count `i`).
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/--
§5.1 normalization in generated coordinates.

Under `hnormal`, quotienting the generated-factor rowspaces by their common four-wise
intersection gives quotient rowspaces with trivial four-wise intersection, each still contained
in the sum of the other three.
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_normalization {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊓
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ⊓
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) ⊓
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 = ⊥) ∧
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ≤
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 ⊔
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 ∧
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 ≤
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 ⊔
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 ∧
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 ≤
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 ∧
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 := by
  have hnofresh :=
    forall_rowSpace_factorMap_le_otherThree_of_forall_le A hnormal
  have h0 :
      NormalForm.Assembly.generatedFactorRowSpace A 0 ≤
        NormalForm.Assembly.generatedFactorRowSpace A 1 ⊔
          NormalForm.Assembly.generatedFactorRowSpace A 2 ⊔
            NormalForm.Assembly.generatedFactorRowSpace A 3 := by
    have h := hnofresh 0
    simp [otherThreeRowSpaceSpan] at h
    exact h
  have h1 :
      NormalForm.Assembly.generatedFactorRowSpace A 1 ≤
        NormalForm.Assembly.generatedFactorRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorRowSpace A 2 ⊔
            NormalForm.Assembly.generatedFactorRowSpace A 3 := by
    have h := hnofresh 1
    simp [otherThreeRowSpaceSpan] at h
    exact h
  have h2 :
      NormalForm.Assembly.generatedFactorRowSpace A 2 ≤
        NormalForm.Assembly.generatedFactorRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorRowSpace A 3 := by
    have h := hnofresh 2
    simp [otherThreeRowSpaceSpan] at h
    exact h
  have h3 :
      NormalForm.Assembly.generatedFactorRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorRowSpace A 2 := by
    have h := hnofresh 3
    simp [otherThreeRowSpaceSpan, firstThreeRowSpaceSpan] at h
    exact h
  have h :=
    FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_normalization
      (NormalForm.Assembly.generatedFactorRowSpace A 0)
      (NormalForm.Assembly.generatedFactorRowSpace A 1)
      (NormalForm.Assembly.generatedFactorRowSpace A 2)
      (NormalForm.Assembly.generatedFactorRowSpace A 3)
      h0 h1 h2 h3
  dsimp [NormalForm.Assembly.generatedFactorFourwiseIntersection,
    NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] at h
  exact h

/--
Under `hnormal`, any three of the four-wise quotient rowspaces span the whole quotient space.
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_otherThree_sup_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    ((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) ⊔
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 = ⊤) ∧
      ((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 = ⊤) ∧
        ((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
              NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ⊔
            NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 = ⊤) ∧
          ((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
                NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ⊔
              NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 = ⊤) := by
  have hnorm := NormalForm.Assembly.generatedFactor_fourwiseQuotient_normalization A hnormal
  exact submodule_otherThree_sup_eq_top_of_four_sup_eq_top_of_forall_le
    (NormalForm.Assembly.generatedFactor_fourwiseQuotient_sup_eq_top A)
    hnorm.2.1 hnorm.2.2.1 hnorm.2.2.2.1 hnorm.2.2.2.2

/--
Under `hnormal`, after the four-wise quotient and the quotient by all §5.1 three-wise blocks,
each rowspace is still contained in the sum of the other three.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_noFresh
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ≤
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ ⊔
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ ⊔
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ ∧
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ ≤
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ ⊔
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ ∧
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ ≤
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ ⊔
              (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ ∧
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ ≤
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
              (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ ⊔
                (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ := by
  have hnorm := NormalForm.Assembly.generatedFactor_fourwiseQuotient_normalization A hnormal
  exact
    NormalForm.Assembly.threewiseRemovedSup_quotient_noFresh
      (K := F2)
      (A0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (A1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (A2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (A3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hnorm.2.1 hnorm.2.2.1 hnorm.2.2.2.1 hnorm.2.2.2.2

/--
Under `hnormal`, any three of the rowspaces obtained by quotienting by all §5.1 three-wise
blocks span the whole quotient space.
-/
theorem NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_otherThree_sup_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    let N : Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      NormalForm.Assembly.generatedFactorThreewiseRemovedSup A
    (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ ⊔
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ) ⊔
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ = ⊤) ∧
      (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ) ⊔
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ = ⊤) ∧
        (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
              (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ) ⊔
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map N.mkQ = ⊤) ∧
          (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map N.mkQ ⊔
                (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map N.mkQ) ⊔
              (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map N.mkQ =
            ⊤) := by
  dsimp only
  have hnofresh :=
    NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_noFresh A hnormal
  exact submodule_otherThree_sup_eq_top_of_four_sup_eq_top_of_forall_le
    (NormalForm.Assembly.generatedFactor_threewiseRemovedSup_quotient_sup_eq_top A)
    hnofresh.1 hnofresh.2.1 hnofresh.2.2.1 hnofresh.2.2.2

/--
Under `hnormal`, after the four-wise quotient and the first-three intersection quotient, each
rowspace `Q_s` is still contained in the sum of the other three.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ≤
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ∧
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ≤
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ∧
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ≤
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ∧
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  have hnorm := NormalForm.Assembly.generatedFactor_fourwiseQuotient_normalization A hnormal
  let H := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  constructor
  · have h0 :=
      submodule_map_mkQ_le_triple_sup_of_le_triple_sup
        (N := H) hnorm.2.1
    simpa [H, NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
      using h0
  constructor
  · have h1 :=
      submodule_map_mkQ_le_triple_sup_of_le_triple_sup
        (N := H) hnorm.2.2.1
    simpa [H, NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
      using h1
  constructor
  · have h2 :=
      submodule_map_mkQ_le_triple_sup_of_le_triple_sup
        (N := H) hnorm.2.2.2.1
    simpa [H, NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
      using h2
  · have h3 :=
      submodule_map_mkQ_le_triple_sup_of_le_triple_sup
        (N := H) hnorm.2.2.2.2
    simpa [H, NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
      using h3

/--
Under `hnormal`, any three of the first-three triple-quotient rowspaces span the whole quotient
space.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_otherThree_sup_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 = ⊤) ∧
      ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 = ⊤) ∧
        ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 = ⊤) ∧
          ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
                NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 = ⊤) := by
  have hnofresh :=
    NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh A hnormal
  exact submodule_otherThree_sup_eq_top_of_four_sup_eq_top_of_forall_le
    (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_sup_eq_top A)
    hnofresh.1 hnofresh.2.1 hnofresh.2.2.1 hnofresh.2.2.2

/--
Under `hnormal`, the first three triple-quotient rowspaces span the whole quotient space.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_firstThree_sup_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) = ⊤ := by
  have htop := NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_sup_eq_top A
  have hfourth :=
    (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh A hnormal).2.2.2
  apply le_antisymm le_top
  have hle :
      (((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) ≤
        ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) := by
    exact sup_le
      (le_rfl :
        ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) ≤
        ((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2))
      hfourth
  rw [← htop]
  exact hle

/--
Under `hnormal`, once the Section 5.2 `a`-complement `U` completes the third row
(`C ⊔ U = Q₂`), the form-(18) variables span the whole first-three triple-quotient space.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U = ⊤ := by
  rw [NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq A hUsup]
  exact NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_firstThree_sup_eq_top
    A hnormal

/--
Under `hnormal`, with `U` a Section 5.2 `a`-complement disjoint from `Q₀ ⊔ Q₁` and completing
the third row, the number of form-(18) variables equals the dimension of the first-three
triple-quotient space.
-/
theorem
    NormalForm.Assembly.fullVariableIndex_card_eq_ambientFinrank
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
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableCard A U =
      Module.finrank F2
        (((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A) := by
  have hcard :=
    NormalForm.Assembly.fullVariableIndex_card_eq_firstThreeFinrank
      A hPairDis hUsup
  have htop :=
    NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_firstThree_sup_eq_top
      A hnormal
  rw [htop] at hcard
  simpa using hcard

/--
Under `hnormal`, once the Section 5.2 `a`-complement completes the third row
(`C ⊔ U = Q₂`), the fourth quotient rowspace is contained in the span of the form-(18)
variables.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 ≤
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U := by
  have hspan :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableSpan_eq
      A hUsup
  have hfourth :=
    (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh A hnormal).2.2.2
  rw [hspan]
  exact hfourth

/--
The fourth-row submodule inside the first-three variable span maps back to the fourth quotient
rowspace.
-/
theorem NormalForm.Assembly.generatedFactor_fourthInFirstThreeForm18Span_map_subtype_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U).map
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
  let S := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U
  let Q3 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3
  have hle : Q3 ≤ S := by
    simpa [S, Q3] using
      NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
        A hnormal hUsup
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hle hx⟩, hx, rfl⟩

/--
Viewing the fourth quotient rowspace inside the first-three variable span preserves its rank.
-/
theorem NormalForm.Assembly.generatedFactor_fourthInFirstThreeForm18Span_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
  let S := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U
  let Q3 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3
  have hle : Q3 ≤ S := by
    simpa [S, Q3] using
      NormalForm.Assembly.generatedFactor_firstThreeForm18_fourth_le_fullVariableSpan
        A hnormal hUsup
  exact finrank_comap_subtype_eq_of_le Q3 S hle

/--
Under `hnormal`, the fourth quotient rowspace has the same rank after being expressed in the
form-(18) coefficient space.
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq_rowspace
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
        (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
  rw [NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq]
  exact NormalForm.Assembly.generatedFactor_fourthInFirstThreeForm18Span_finrank_eq
    A hnormal hUsup

/--
Under `hnormal`, quotienting the fourth row down to the §5.3 `a × y × z` coefficient space does
not increase its rank.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le_rowspace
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
        (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis) ≤
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
  calc
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis) ≤
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
      NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le A hPairDis
    _ = Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :=
      NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq_rowspace
        A hnormal hPairDis hUsup

/--
The three-way §5.3 quotient image of the fourth row has rank at most that of the fourth
quotient rowspace.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_le_rowspace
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
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) ≤
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
  rw [NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_finrank_eq]
  exact NormalForm.Assembly.generatedFactor_fourthA2CoefficientSubmodule_finrank_le_rowspace
    A hnormal hPairDis hUsup

/--
Each generated-factor quotient rowspace plus the common four-wise block has
dimension `i`, the original number of rows.
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) = i ∧
      Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A) = i ∧
        Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A) = i ∧
          Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) +
              Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A) = i := by
  have h :=
    FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_finrank_splits
      (NormalForm.Assembly.generatedFactorRowSpace A 0)
      (NormalForm.Assembly.generatedFactorRowSpace A 1)
      (NormalForm.Assembly.generatedFactorRowSpace A 2)
      (NormalForm.Assembly.generatedFactorRowSpace A 3)
  dsimp [NormalForm.Assembly.generatedFactorFourwiseIntersection,
    NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] at h
  have hdim0 := NormalForm.Assembly.generatedFactorRowSpace_finrank A 0
  have hdim1 := NormalForm.Assembly.generatedFactorRowSpace_finrank A 1
  have hdim2 := NormalForm.Assembly.generatedFactorRowSpace_finrank A 2
  have hdim3 := NormalForm.Assembly.generatedFactorRowSpace_finrank A 3
  rw [hdim0, hdim1, hdim2, hdim3] at h
  exact h

/--
For each of the first three rows, the dimension of the first-three triple-quotient rowspace plus
that of the first-three intersection is the dimension of the four-wise quotient rowspace.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_finrank_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) =
      Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) ∧
      Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) =
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ∧
      Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) =
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) := by
  exact
    NormalForm.TripleQuotient.tripleIntersectionQuotient_finrank_splits
      (K := F2)
      (A := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (B := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (M3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)

/--
After the common four-wise block has been removed, quotienting by the
first-three triple intersection does not change the fourth rowspace dimension.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_fourth_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) =
      Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  exact
    NormalForm.TripleQuotient.tripleIntersectionQuotient_fourth_finrank_eq
      (K := F2)
      (A := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (B := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (M3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (D := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hfour

/--
Row counts after both §5.1 quotients: for each of the first three rows, the triple-quotient
rowspace dimension plus the dimensions of the first-three and four-wise intersections is `i`;
for the fourth row, its dimension plus that of the four-wise intersection is `i`.
-/
theorem
    NormalForm.Assembly.firstThreeQuotient_finrank_splits
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i ∧
      Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) +
            Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i ∧
      Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) +
            Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i ∧
      Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) +
          Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        i := by
  have htriple :=
    NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_finrank_splits A
  have hfourth :=
    NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_fourth_finrank_eq A
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_finrank_splits A
  omega


end

end Grassmann.Pseudorandom
