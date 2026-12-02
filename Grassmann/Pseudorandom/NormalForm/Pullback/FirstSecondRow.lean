import Grassmann.Pseudorandom.NormalForm.FourthRow.Existence

/-!
# Pulling the first and second rows back through the first-three quotient

Part of §5.1–5.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), in generated coordinates. The form-(18) bases of the first and
second quotient rows live modulo the first-three intersection; this file lifts them back to the
four-wise quotient and completes them by a basis of the first-three intersection. For each of
the two rows it defines the index, the lift and the completed family, proves that the family is
linearly independent and spans the four-wise quotient row, and counts its elements: the
cardinality plus the dimension of the four-wise intersection is the row count `i`.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/--
The part of a fourwise-quotient rowspace killed by the first-three quotient.
For rows `0,1,2` (zero-based, i.e. `M₁, M₂, M₃`) this is the common first-three block; for row
`3` (`M₄`) it is zero after the four-wise block has been removed.
-/
def NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule F2 (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A s) :=
  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).comap
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A s).subtype

/-- Index set after pulling the first displayed form-(18) row back one quotient. -/
abbrev NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 0))

/-- The first displayed form-(18) row, completed by the first-three kernel block. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (lift :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A →
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) :
    NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A →
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  fun s =>
    ((Sum.elim lift
        (quotientKernelBasisInclusion
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        s :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- The first displayed form-(18) quotient row family is independent. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A) := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, _hUle, _hUdis, _hPairDis, _hUsup, hFirstLI, _hFirstSpan, _hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hrow0,
      _hrow1, _hrow2⟩
  exact hFirstLI

/-- The first displayed form-(18) quotient row family spans the first quotient row. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.span F2
        (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, _hUle, _hUdis, _hPairDis, _hUsup, _hFirstLI, hFirstSpan, _hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hrow0,
      _hrow1, _hrow2⟩
  exact hFirstSpan

/-- Each first-row displayed quotient vector lies in the first quotient image. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_mem
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A j ∈
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A j ∈
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 := by
    rw [← NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_span_eq A]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace] using hmem

/-- Chosen lift of the first displayed form-(18) row through the first-three quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A →
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_mem A)

/-- The chosen first-row lift maps to the displayed quotient vector. -/
theorem NormalForm.Assembly.generatedFactor_firstRowFirstThreeLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) :
    ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0).subtype)
        (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A j) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_mem A) j

/-- The first-row first-three pullback family is linearly independent. -/
theorem
    NormalForm.Assembly.firstRowPullback_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
        (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A)) := by
  let W0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A
  let lift := NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A
  let kernel := quotientKernelBasisInclusion W0 N
  have hq_ind :
      LinearIndependent F2 ((N.mkQ.comp W0.subtype) ∘ lift) := by
    simpa [lift, q, W0, N, NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W0 N q
          (NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_mem A)
          (NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_linearIndependent
            A)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W0 N
  have hk_span : Submodule.span F2 (Set.range kernel) = N.comap W0.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W0 N
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W0 N lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s =>
      ((Sum.elim lift kernel s : W0) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  exact hLI

/-- The first-row first-three pullback family spans the first fourwise quotient row. -/
theorem NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
            (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A))) =
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 := by
  let W0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowFamily A
  let lift := NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A
  let kernel := quotientKernelBasisInclusion W0 N
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (N.mkQ.comp W0.subtype) =
        W0.map N.mkQ := by
    simpa [lift, q, W0, N, NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W0 N q
          (NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_mem A)
          (by
            simpa [W0, N, q,
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowFamily_span_eq
                  A)
  have hk_span : N.comap W0.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W0 N]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W0 N lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s =>
          ((Sum.elim lift kernel s : W0) :
            ((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) = W0
  exact hspan

/-- The first row contains the full first-three quotient kernel. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_zero_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 0) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) := by
  let W0 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  have hNleW0 : N ≤ W0 := by
    intro x hx
    exact hx.1.1
  exact finrank_comap_subtype_eq_of_le N W0 hNleW0

/--
The cardinality of the completed first-row pullback index plus the dimension of the four-wise
intersection is the row count `i`.
-/
theorem NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Fintype.card
          (NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 0) := by
    simp only [NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_zero_finrank_eq A
  have hrow :=
    (NormalForm.Assembly.firstThreeQuotient_finrank_splits
      A).1
  have hcard_eq :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowIndex_card_eq_finrank
      A
  have hcard_eq' :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) := by
    change NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard A =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    exact hcard_eq
  omega

/-- Index set after pulling the second displayed form-(18) row back one quotient. -/
abbrev NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 1))

/-- The second displayed form-(18) row, completed by the first-three kernel block. -/
noncomputable def NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (lift :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A →
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) :
    NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A →
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  fun s =>
    ((Sum.elim lift
        (quotientKernelBasisInclusion
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        s :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- The second displayed form-(18) quotient row family is independent. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A) := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, _hUle, _hUdis, _hPairDis, _hUsup, _hFirstLI, _hFirstSpan, hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hrow0,
      _hrow1, _hrow2⟩
  exact hSecondLI

/-- The second displayed form-(18) quotient row family spans the second quotient row. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.span F2
        (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
  rcases NormalForm.Assembly.generatedFactor_firstThreeCoreTailForm18Families A with
    ⟨U, _hUle, _hUdis, _hPairDis, _hUsup, _hFirstLI, _hFirstSpan, _hSecondLI,
      hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hrow0,
      _hrow1, _hrow2⟩
  exact hSecondSpan

/-- Each second-row displayed quotient vector lies in the second quotient image. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_mem
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A j ∈
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A j ∈
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
    rw [← NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_span_eq A]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace] using hmem

/-- Chosen lift of the second displayed form-(18) row through the first-three quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A →
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_mem A)

/-- The chosen second-row lift maps to the displayed quotient vector. -/
theorem NormalForm.Assembly.generatedFactor_secondRowFirstThreeLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) :
    ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).subtype)
        (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A j) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_mem A) j

/-- The second-row first-three pullback family is linearly independent. -/
theorem
    NormalForm.Assembly.secondRowPullback_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
        (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A)) := by
  let W1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A
  let lift := NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A
  let kernel := quotientKernelBasisInclusion W1 N
  have hq_ind :
      LinearIndependent F2 ((N.mkQ.comp W1.subtype) ∘ lift) := by
    simpa [lift, q, W1, N, NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W1 N q
          (NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_mem A)
          (NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_linearIndependent
            A)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W1 N
  have hk_span : Submodule.span F2 (Set.range kernel) = N.comap W1.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W1 N
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W1 N lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s =>
      ((Sum.elim lift kernel s : W1) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  exact hLI

/-- The second-row first-three pullback family spans the second fourwise quotient row. -/
theorem NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
            (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A))) =
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 := by
  let W1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowFamily A
  let lift := NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A
  let kernel := quotientKernelBasisInclusion W1 N
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (N.mkQ.comp W1.subtype) =
        W1.map N.mkQ := by
    simpa [lift, q, W1, N, NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W1 N q
          (NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_mem A)
          (by
            simpa [W1, N, q,
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowFamily_span_eq
                  A)
  have hk_span : N.comap W1.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W1 N]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W1 N lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s =>
          ((Sum.elim lift kernel s : W1) :
            ((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) = W1
  exact hspan

/-- The second row contains the full first-three quotient kernel. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_one_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 1) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) := by
  let W1 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  have hNleW1 : N ≤ W1 := by
    intro x hx
    exact hx.1.2
  exact finrank_comap_subtype_eq_of_le N W1 hNleW1

/--
The cardinality of the completed second-row pullback index plus the dimension of the four-wise
intersection is the row count `i`.
-/
theorem NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Fintype.card
          (NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 1) := by
    simp only [NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_one_finrank_eq A
  have hrow :=
    (NormalForm.Assembly.firstThreeQuotient_finrank_splits
      A).2.1
  have hcard_eq :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowIndex_card_eq_finrank
      A
  have hcard_eq' :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) := by
    change NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard A =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    exact hcard_eq
  omega


end

end Grassmann.Pseudorandom
