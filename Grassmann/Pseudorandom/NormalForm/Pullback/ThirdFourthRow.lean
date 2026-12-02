import Grassmann.Pseudorandom.NormalForm.Pullback.FirstSecondRow

/-!
# Pulling the third and fourth rows back through the first-three quotient

In the construction of the normal form (18) of Khot–Minzer–Safra (ECCC TR18-006), the four
row spaces of `A` are first taken modulo their four-wise intersection and then modulo the
intersection of the first three rows. This file lifts the displayed third and fourth rows of
form (18) from the double quotient back to the four-wise quotient, completes each lifted row by
a basis of the part of that row killed by the first-three quotient, and proves that the
resulting family is linearly independent, spans the row's image in the four-wise quotient, and
has `i - dim (four-wise intersection)` elements. For the fourth row the killed part is zero.
The first and second rows are treated the same way in
`Grassmann.Pseudorandom.NormalForm.Pullback.FirstSecondRow`.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- Index set after pulling the third displayed form-(18) row back one quotient. -/
abbrev NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 2))

/-- The first-three-pullback index corresponding to a mixed diagonal third-row
basis vector. -/
abbrev NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackMixedIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U :=
  Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedThirdRowIndex A mi)

/-- The third displayed form-(18) row, completed by the first-three kernel block. -/
noncomputable def NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (lift :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U →
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) :
    NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U →
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  fun s =>
    ((Sum.elim lift
        (quotientKernelBasisInclusion
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        s :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- The third displayed form-(18) quotient row family is independent. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U) := by
  simpa [NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily] using
    NormalForm.FirstThree.coreTailThirdRowForm18Family_linearIndependent
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
      hUdis (Basis.ofVectorSpace F2 U)

/-- The third displayed form-(18) quotient row family spans the third quotient row. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Submodule.span F2
        (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  simpa [NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily] using
    NormalForm.FirstThree.coreTailThirdRowForm18Family_span
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
      hUsup (Basis.ofVectorSpace F2 U)

/-- Each third-row displayed quotient vector lies in the third quotient image. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mem
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j ∈
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j ∈
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
    rw [← NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
      A hUsup]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace] using hmem

/-- Chosen lift of the third displayed form-(18) row through the first-three quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U →
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mem A hUsup)

/-- The chosen third-row lift maps to the displayed quotient vector. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowFirstThreeLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) :
    ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).subtype)
        (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup j) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mem A hUsup) j

/--
The first-three quotient lift preserves the mixed third-row diagonal display:
after applying the first-three quotient map, the lifted mixed row is the sum of
the matched generated full-variable `p` and `q` copies.
-/
theorem NormalForm.Assembly.generatedFactor_thirdRowFirstThreeLift_mixed_mkQ_eq_fullVariable_add
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).subtype)
        (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedThirdRowIndex A mi)) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) := by
  rw [NormalForm.Assembly.generatedFactor_thirdRowFirstThreeLift_mkQ]
  exact
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add
      A mi

/-- The third-row first-three pullback family is linearly independent. -/
theorem
    NormalForm.Assembly.thirdRowPullback_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
        (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup)) := by
  let W2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U
  let lift := NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup
  let kernel := quotientKernelBasisInclusion W2 N
  have hq_ind :
      LinearIndependent F2 ((N.mkQ.comp W2.subtype) ∘ lift) := by
    simpa [lift, q, W2, N, NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W2 N q
          (NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mem A
            hUsup)
          (NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_linearIndependent
            A hUdis)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W2 N
  have hk_span : Submodule.span F2 (Set.range kernel) = N.comap W2.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W2 N
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W2 N lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s =>
      ((Sum.elim lift kernel s : W2) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  exact hLI

/-- The third-row first-three pullback family spans the third fourwise quotient row. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
            (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup))) =
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 := by
  let W2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U
  let lift := NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup
  let kernel := quotientKernelBasisInclusion W2 N
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (N.mkQ.comp W2.subtype) =
        W2.map N.mkQ := by
    simpa [lift, q, W2, N, NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W2 N q
          (NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mem A
            hUsup)
          (by
            simpa [W2, N, q,
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
                  A hUsup)
  have hk_span : N.comap W2.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W2 N]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W2 N lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s =>
          ((Sum.elim lift kernel s : W2) :
            ((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) = W2
  exact hspan

/-- The third row contains the full first-three quotient kernel. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_two_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 2) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) := by
  let W2 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  have hNleW2 : N ≤ W2 := by
    intro x hx
    exact hx.2
  exact finrank_comap_subtype_eq_of_le N W2 hNleW2

/-- The completed third-row pullback index has `i` elements once the dimension of the four-wise
intersection is added back: `card + dim (four-wise intersection) = i`. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Fintype.card
          (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 2) := by
    simp only [NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_two_finrank_eq A
  have hrow :=
    (NormalForm.Assembly.firstThreeQuotient_finrank_splits
      A).2.2.1
  have hcard_eq :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowIndex_card_eq_finrank
      A hUdis hUsup
  have hcard_eq' :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) := by
    change NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard A U =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    exact hcard_eq
  omega

/-- The fourth row has no first-three quotient kernel after the four-wise block is killed. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_three_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 3) =
      0 := by
  let W3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  have hdis : Disjoint W3 N := by
    simpa [W3, N, NormalForm.Assembly.generatedFactorFirstThreeIntersection] using
      (submodule_tripleIntersection_disjoint_fourth_of_fourfold_eq_bot
        (A := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
        (B := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
        (C := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
        (D := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
        hfour)
  have hbot : N.comap W3.subtype = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    change (x : ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A)) ∈ N at hx
    have hx0 :
        (x : ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A)) = 0 := by
      rw [Submodule.disjoint_def] at hdis
      exact hdis (x :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A)) x.2 hx
    exact Subtype.ext hx0
  change Module.finrank F2 (N.comap W3.subtype) = 0
  rw [hbot]
  simp

/-- Index set after pulling the evaluated fourth row back through the first-three quotient. -/
abbrev NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) : Type :=
  NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
      A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 3))

/-- The evaluated fourth row, completed by the first-three quotient kernel. -/
noncomputable def NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (lift :
      NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) :
    NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
        A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  fun s =>
    ((Sum.elim lift
        (quotientKernelBasisInclusion
          (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        s :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- Each evaluated fourth-row quotient vector lies in the fourth quotient image. -/
theorem NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_mem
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
    (hspan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    (j : NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) :
    NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
        A hPairDis coeffLift coeffKernel j ∈
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis coeffLift coeffKernel j ∈
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace] using hmem

/-- Chosen lift of the evaluated fourth row through the first-three quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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
    (hspan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
        A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
      A hPairDis coeffLift coeffKernel)
    (NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_mem
      A coeffLift coeffKernel hspan)

/-- The chosen fourth-row lift maps to the evaluated quotient vector. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowFirstThreeLift_mkQ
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
    (hspan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    (j : NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) :
    ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3).subtype)
        (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
          A hPairDis coeffLift coeffKernel hspan j) =
      NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
        A hPairDis coeffLift coeffKernel j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
      A hPairDis coeffLift coeffKernel)
    (NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_mem
      A coeffLift coeffKernel hspan) j

/-- The fourth-row first-three pullback family is linearly independent. -/
theorem
    NormalForm.Assembly.fourthRowPullback_linearIndependent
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
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
        (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
          A hPairDis coeffLift coeffKernel hEvalSpan)) := by
  let W3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
    A hPairDis coeffLift coeffKernel
  let lift := NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
    A hPairDis coeffLift coeffKernel hEvalSpan
  let kernel := quotientKernelBasisInclusion W3 N
  have hq_ind :
      LinearIndependent F2 ((N.mkQ.comp W3.subtype) ∘ lift) := by
    simpa [lift, q, W3, N, NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W3 N q
          (NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_mem
            A coeffLift coeffKernel hEvalSpan)
          hEvalLI
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W3 N
  have hk_span : Submodule.span F2 (Set.range kernel) = N.comap W3.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W3 N
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W3 N lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s =>
      ((Sum.elim lift kernel s : W3) :
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  exact hLI

/-- The fourth-row first-three pullback family spans the fourth fourwise quotient row. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_span_eq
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
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
            (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
              A hPairDis coeffLift coeffKernel hEvalSpan))) =
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 := by
  let W3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3
  let N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A
  let q := NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
    A hPairDis coeffLift coeffKernel
  let lift := NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
    A hPairDis coeffLift coeffKernel hEvalSpan
  let kernel := quotientKernelBasisInclusion W3 N
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (N.mkQ.comp W3.subtype) =
        W3.map N.mkQ := by
    simpa [lift, q, W3, N, NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W3 N q
          (NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_mem
            A coeffLift coeffKernel hEvalSpan)
          (by
            simpa [W3, N, q,
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
              using hEvalSpan)
  have hk_span : N.comap W3.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W3 N]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W3 N lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s =>
          ((Sum.elim lift kernel s : W3) :
            ((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) = W3
  exact hspan

/-- The completed fourth-row pullback index has `i` elements once the dimension of the four-wise
intersection is added back: `card + dim (four-wise intersection) = i`. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackIndex_rowCount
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
    Fintype.card
          (NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
            A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
            A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) =
        Fintype.card
          (NormalForm.Assembly.GeneratedFactorFourthPullbackIndex
            A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeQuotientKernelPart A 3) := by
    simp only [NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_firstThreeQuotientKernelPart_three_finrank_eq A
  have hrow :=
    NormalForm.Assembly.generatedFactor_fourthPullbackEvaluatedFamily_rowCount_split
      A coeffLift coeffKernel hEvalLI hEvalSpan
  omega


end

end Grassmann.Pseudorandom
