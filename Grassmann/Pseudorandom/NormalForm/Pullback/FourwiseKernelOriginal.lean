import Grassmann.Pseudorandom.NormalForm.Pullback.ThirdFourthRow

/-!
# Pulling rows back through the four-wise quotient

Part of §5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), in generated coordinates. A row family of the four-wise quotient is
lifted to the original generated rowspace and completed by a basis of the four-wise
intersection. For the first and second rows (already pulled back through the first-three
quotient) this file defines the lift, proves that the completed family is linearly independent
and spans the original rowspace, and shows that its index has exactly `i` elements. It also
proves that the completed third-row family lies in the third four-wise quotient row.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- The part of a generated rowspace killed by the common four-wise quotient. -/
def NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule F2 (NormalForm.Assembly.generatedFactorRowSpace A s) :=
  (NormalForm.Assembly.generatedFactorFourwiseIntersection A).comap
    (NormalForm.Assembly.generatedFactorRowSpace A s).subtype

/--
The part of each generated rowspace killed by the four-wise quotient has the dimension of the
four-wise intersection (the rowspace contains the whole intersection).
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotientKernelPart_finrank_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart A s) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A) := by
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let W := NormalForm.Assembly.generatedFactorRowSpace A s
  have hHleW : H ≤ W := by
    intro x hx
    fin_cases s
    · exact hx.1.1.1
    · exact hx.1.1.2
    · exact hx.1.2
    · exact hx.2
  exact finrank_comap_subtype_eq_of_le H W hHleW

/-- Index set after pulling a fourwise-quotient row family back to its original rowspace. -/
abbrev NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) (ι : Type*) :=
  ι ⊕ Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart A s))

/-- A fourwise-quotient row family completed by the common four-wise kernel block. -/
noncomputable def NormalForm.Assembly.generatedFactorOriginalPullbackFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    {ι : Type*}
    (lift : ι → NormalForm.Assembly.generatedFactorRowSpace A s) :
    NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A s ι →
      (Fin (fourRowSpaceDim A) → F2) :=
  fun t =>
    ((Sum.elim lift
        (quotientKernelBasisInclusion
          (NormalForm.Assembly.generatedFactorRowSpace A s)
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        t :
      NormalForm.Assembly.generatedFactorRowSpace A s) :
        Fin (fourRowSpaceDim A) → F2)

/-- The completed first-row fourwise-quotient family lies in the first quotient image. -/
theorem NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_mem_fourwise
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A) :
    NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
        (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A) j ∈
      (NormalForm.Assembly.generatedFactorRowSpace A 0).map
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
          (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A) j ∈
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 := by
    rw [← NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_span_eq A]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] using hmem

/-- Chosen lift of the completed first row through the common four-wise quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorFirstRowOriginalLift {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A →
      NormalForm.Assembly.generatedFactorRowSpace A 0 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
      (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A))
    (NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_mem_fourwise A)

/-- The chosen first-row original lift maps to the fourwise-quotient pullback family. -/
theorem NormalForm.Assembly.generatedFactor_firstRowOriginalLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A) :
    ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorRowSpace A 0).subtype)
        (NormalForm.Assembly.generatedFactorFirstRowOriginalLift A j) =
      NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
        (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A) j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
      (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A))
    (NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_mem_fourwise A) j

/-- The first-row original pullback family is linearly independent. -/
theorem NormalForm.Assembly.generatedFactor_firstRowOriginalPullbackFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 0
        (NormalForm.Assembly.generatedFactorFirstRowOriginalLift A)) := by
  let W0 := NormalForm.Assembly.generatedFactorRowSpace A 0
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
    (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A)
  let lift := NormalForm.Assembly.generatedFactorFirstRowOriginalLift A
  let kernel := quotientKernelBasisInclusion W0 H
  have hq_ind : LinearIndependent F2 ((H.mkQ.comp W0.subtype) ∘ lift) := by
    simpa [lift, q, W0, H, NormalForm.Assembly.generatedFactorFirstRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W0 H q
          (NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_mem_fourwise
            A)
          (NormalForm.Assembly.firstRowPullback_linearIndependent
            A)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W0 H
  have hk_span : Submodule.span F2 (Set.range kernel) = H.comap W0.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W0 H
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W0 H lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s => ((Sum.elim lift kernel s : W0) : Fin (fourRowSpaceDim A) → F2))
  exact hLI

/-- The first-row original pullback family spans the original generated rowspace. -/
theorem NormalForm.Assembly.generatedFactor_firstRowOriginalPullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 0
            (NormalForm.Assembly.generatedFactorFirstRowOriginalLift A))) =
      NormalForm.Assembly.generatedFactorRowSpace A 0 := by
  let W0 := NormalForm.Assembly.generatedFactorRowSpace A 0
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorFirstRowFirstThreePullbackFamily A
    (NormalForm.Assembly.generatedFactorFirstRowFirstThreeLift A)
  let lift := NormalForm.Assembly.generatedFactorFirstRowOriginalLift A
  let kernel := quotientKernelBasisInclusion W0 H
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (H.mkQ.comp W0.subtype) =
        W0.map H.mkQ := by
    simpa [lift, q, W0, H, NormalForm.Assembly.generatedFactorFirstRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W0 H q
          (NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_mem_fourwise
            A)
          (by
            simpa [W0, H, q, NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackFamily_span_eq
                  A)
  have hk_span : H.comap W0.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W0 H]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W0 H lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s => ((Sum.elim lift kernel s : W0) : Fin (fourRowSpaceDim A) → F2))) =
    W0
  exact hspan

/-- The completed first-row original pullback index has exactly `i` rows. -/
theorem NormalForm.Assembly.generatedFactor_firstRowOriginalPullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Fintype.card
        (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 0
          (NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A)) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 0
            (NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A)) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorFirstRowFirstThreePullbackIndex A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart A 0) := by
    simp only [NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_fourwiseQuotientKernelPart_finrank_eq A 0
  have hrow :=
    NormalForm.Assembly.generatedFactor_firstRowFirstThreePullbackIndex_rowCount A
  omega

/-- The completed second-row fourwise-quotient family lies in the second quotient image. -/
theorem NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_mem_fourwise
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A) :
    NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
        (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A) j ∈
      (NormalForm.Assembly.generatedFactorRowSpace A 1).map
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
          (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A) j ∈
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 := by
    rw [← NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_span_eq A]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] using hmem

/-- Chosen lift of the completed second row through the common four-wise quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorSecondRowOriginalLift {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A →
      NormalForm.Assembly.generatedFactorRowSpace A 1 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
      (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A))
    (NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_mem_fourwise A)

/-- The chosen second-row original lift maps to the fourwise-quotient pullback family. -/
theorem NormalForm.Assembly.generatedFactor_secondRowOriginalLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (j : NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A) :
    ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorRowSpace A 1).subtype)
        (NormalForm.Assembly.generatedFactorSecondRowOriginalLift A j) =
      NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
        (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A) j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
      (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A))
    (NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_mem_fourwise A) j

/-- The second-row original pullback family is linearly independent. -/
theorem NormalForm.Assembly.generatedFactor_secondRowOriginalPullbackFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 1
        (NormalForm.Assembly.generatedFactorSecondRowOriginalLift A)) := by
  let W1 := NormalForm.Assembly.generatedFactorRowSpace A 1
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
    (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A)
  let lift := NormalForm.Assembly.generatedFactorSecondRowOriginalLift A
  let kernel := quotientKernelBasisInclusion W1 H
  have hq_ind : LinearIndependent F2 ((H.mkQ.comp W1.subtype) ∘ lift) := by
    simpa [lift, q, W1, H, NormalForm.Assembly.generatedFactorSecondRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W1 H q
          (NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_mem_fourwise
            A)
          (NormalForm.Assembly.secondRowPullback_linearIndependent
            A)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W1 H
  have hk_span : Submodule.span F2 (Set.range kernel) = H.comap W1.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W1 H
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W1 H lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s => ((Sum.elim lift kernel s : W1) : Fin (fourRowSpaceDim A) → F2))
  exact hLI

/-- The second-row original pullback family spans the original generated rowspace. -/
theorem NormalForm.Assembly.generatedFactor_secondRowOriginalPullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 1
            (NormalForm.Assembly.generatedFactorSecondRowOriginalLift A))) =
      NormalForm.Assembly.generatedFactorRowSpace A 1 := by
  let W1 := NormalForm.Assembly.generatedFactorRowSpace A 1
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorSecondRowFirstThreePullbackFamily A
    (NormalForm.Assembly.generatedFactorSecondRowFirstThreeLift A)
  let lift := NormalForm.Assembly.generatedFactorSecondRowOriginalLift A
  let kernel := quotientKernelBasisInclusion W1 H
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (H.mkQ.comp W1.subtype) =
        W1.map H.mkQ := by
    simpa [lift, q, W1, H, NormalForm.Assembly.generatedFactorSecondRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W1 H q
          (NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_mem_fourwise
            A)
          (by
            simpa [W1, H, q, NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackFamily_span_eq
                  A)
  have hk_span : H.comap W1.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W1 H]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W1 H lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s => ((Sum.elim lift kernel s : W1) : Fin (fourRowSpaceDim A) → F2))) =
    W1
  exact hspan

/-- The completed second-row original pullback index has exactly `i` rows. -/
theorem NormalForm.Assembly.generatedFactor_secondRowOriginalPullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Fintype.card
        (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 1
          (NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A)) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 1
            (NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A)) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorSecondRowFirstThreePullbackIndex A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart A 1) := by
    simp only [NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_fourwiseQuotientKernelPart_finrank_eq A 1
  have hrow :=
    NormalForm.Assembly.generatedFactor_secondRowFirstThreePullbackIndex_rowCount A
  omega

/-- The completed third-row fourwise-quotient family lies in the third quotient image. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_mem_fourwise
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U) :
    NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
        (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup) j ∈
      (NormalForm.Assembly.generatedFactorRowSpace A 2).map
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
          (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup) j ∈
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2 := by
    rw [← NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_span_eq
      A hUsup]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] using hmem


end

end Grassmann.Pseudorandom
