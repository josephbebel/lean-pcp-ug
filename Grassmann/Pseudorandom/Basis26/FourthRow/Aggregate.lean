import Grassmann.Pseudorandom.Basis26.FourthRowA7.Residual
import Grassmann.Pseudorandom.Basis26.FourthRow.DeltaOneRouting
import Grassmann.Pseudorandom.Basis26.FourthRow.HeadSigma

/-!
# The aggregate fourth row of basis (26)

Part of the construction of basis (26) in Khot–Minzer–Safra, "Pseudorandom sets in Grassmann
graph have near-perfect expansion" (ECCC TR18-006), §5.5, used for the factor `λ₄` of
equation (29). The fourth-row generators are the coefficient lifts of the six head Lemma A.2
blocks (the families `A₁ … A₆` of basis (19)) and of the A7 range vectors (the family
`A₇a = {z_k + p_s : k ∈ Ψ₇a, s ∈ Δ₀'}` produced by Step 2 of §5.5). They are written in the
simultaneous basis (the Lemma A.3 change of basis applied to the matched `p` and `q` variables
at once), split into static and live coordinates
(`Basis26.Source.simultaneousStaticLiveCoordinateEquiv`; the live coordinates are the Fourier
variables `K₁ … K₄` of §7, the static ones are held fixed). Each generator is the clean
(`σ`-free) `K₄` row of equation (29), placed in the live coordinates, plus a residual made of
the `σ` terms and corrections that the simultaneous basis keeps.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The static/live coordinates, in the simultaneous basis, of the fourth-row coefficient lift of
one of the six head Lemma A.2 blocks `A₁ … A₆`. -/
noncomputable def Basis26.Source.fourthHeadAtom
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.simultaneousSplitIndex A →₀ F2 :=
  source.simultaneousStaticLiveCoordinateEquiv A
    (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition
          (source.sharedA2.a2CoefficientLift source.finePartition
            (Basis26.FourthRow.headA2Index A source.sharedA2 head)))))

/-- The residual part of a head generator's coordinates: its form-(18) core `σ` and
`σ(y_{Φ₁,Φ₅})` tail coordinates, the A11 correction (Step 3 of §5.5) and the three Step 1
corrections (`P`, `Y`, `Z`), written in static/live coordinates. -/
noncomputable def Basis26.Source.fourthHeadResidual
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.simultaneousSplitIndex A →₀ F2 :=
  source.simultaneousStaticLiveCoordinateEquiv A
    (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
      ((Basis26.FourthRow.a2SigmaCoordinates A source.sharedA2
            source.finePartition
            (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
          Basis26.FourthRow.a2SigmaYTailCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 head)) +
        Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup
          (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
      Basis26.FourthRow.step1PCorrectionCoordinates A source.sharedA2
        source.finePartition hnormal hUsup
        (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
      Basis26.FourthRow.step1YCorrectionCoordinates A source.sharedA2
        source.finePartition hnormal hUsup
        (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
      Basis26.FourthRow.step1ZCorrectionCoordinates A source.sharedA2
        source.finePartition hnormal hUsup
        (Basis26.FourthRow.headA2Index A source.sharedA2 head)))

/-- Equation (29) of TR18-006 for the six head blocks of the fourth row: the coordinates of a
head generator are its residual `fourthHeadResidual` plus the clean `K₄` head row
`Basis26.FourthRow.cleanHeadRow`, placed in the live coordinates. -/
theorem Basis26.Source.fourthHeadAtom_eq_residual_add_clean
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthHeadAtom A hnormal hUsup head =
      source.fourthHeadResidual A hnormal hUsup head +
        Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head)) := by
  have hclean :
      source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (Finsupp.mapDomain (fun c => Sum.inl (Sum.inl (Sum.inr c)))
              (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head))) =
        Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head)) := by
    rcases head with (((((j | j) | j) | j) | j) | j) <;>
      simp [Basis26.FourthRow.cleanHeadRow,
        Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add] <;>
      rfl
  unfold Basis26.Source.fourthHeadAtom
    Basis26.Source.fourthHeadResidual
  rw [Basis26.FourthRow.fullBasisCoordinates_a2Head]
  simp only [Finsupp.mapDomain_add, map_add]
  rw [hclean]

/-- The static/live coordinates, in the simultaneous basis, of the fourth-row lift of the
`j`-th A7 range vector (the `j`-th row of `A₇a`). -/
noncomputable def Basis26.Source.fourthA7RangeAtom
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis) (j : Fin source.a7Rank) :
    source.simultaneousSplitIndex A →₀ F2 :=
  source.simultaneousStaticLiveCoordinateEquiv A
    (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition
          (Basis26.FourthRow.a7AmbientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7RangeVector source.finePartition j)))))

/-- The residual part of an A7 range generator's coordinates: the image of the A7 range vector
under `Basis26.FourthRow.fullA7ResidualMap`, written in static/live coordinates. -/
noncomputable def Basis26.Source.fourthA7RangeResidual
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis) (j : Fin source.a7Rank) :
    source.simultaneousSplitIndex A →₀ F2 :=
  source.simultaneousStaticLiveCoordinateEquiv A
    (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
        source.finePartition hnormal hUsup
        (source.sharedA2.a7RangeVector source.finePartition j)))

/-- The clean row `z_{Ψ₇a} + p_{Δ₀'}` of equation (29) for the `j`-th A7 range vector, as a
vector of live coordinates. -/
def Basis26.Source.fourthA7CleanRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (j : Fin source.a7Rank) :
    source.simultaneousLiveIndex →₀ F2 :=
  Finsupp.single (Sum.inr (cleanKPQ_P0Index j)) 1 +
    Finsupp.single (Sum.inr (cleanKPQ_Z0Index j)) 1

/-- Equation (29) of TR18-006 for the A7 range generators of the fourth row: the coordinates of
the `j`-th generator are its residual `fourthA7RangeResidual` plus the clean row
`fourthA7CleanRow j`, placed in the live coordinates. -/
theorem Basis26.Source.fourthA7RangeAtom_eq_residual_add_clean
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis) (j : Fin source.a7Rank) :
    source.fourthA7RangeAtom A hnormal hUsup j =
      source.fourthA7RangeResidual A hnormal hUsup j +
        Finsupp.mapDomain Sum.inr (source.fourthA7CleanRow j) := by
  let transport :
      (source.sharedA2.fullA7SimultaneousCoefficientIndex
          source.finePartition →₀ F2) →ₗ[F2]
        (source.simultaneousSplitIndex A →₀ F2) :=
    (source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      (Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl))
  have hclean :
      transport
          (Finsupp.mapDomain Sum.inr
            (Finsupp.single (Sum.inl (Sum.inl j)) 1 +
              Finsupp.single (Sum.inr (Sum.inl j)) 1)) =
        Finsupp.mapDomain Sum.inr (source.fourthA7CleanRow j) := by
    let zRange : source.sharedA2.simultaneousResidualIndex A
        source.finePartition :=
      Sum.inl (Sum.inr (Sum.inl j))
    let p : source.sharedA2.simultaneousPIndex source.finePartition :=
      Sum.inl (Sum.inl (Sum.inl j))
    let pRange : source.sharedA2.simultaneousResidualIndex A
        source.finePartition :=
      source.sharedA2.simultaneousResidualPIndex A source.finePartition p
    let zFull :
        source.sharedA2.fullA7SimultaneousCoefficientIndex
          source.finePartition :=
      Sum.inr (Sum.inl (Sum.inl j))
    let pFull :
        source.sharedA2.fullA7SimultaneousCoefficientIndex
          source.finePartition :=
      Sum.inr (Sum.inr (Sum.inl j))
    have hzOriginal :
        source.simultaneousOriginalResidualIndex A zRange =
          Sum.inl (Sum.inl zFull) := by
      unfold Basis26.Source.simultaneousOriginalResidualIndex
      rw [Equiv.symm_apply_eq]
      rfl
    have hpOriginal :
        source.simultaneousOriginalResidualIndex A pRange =
          Sum.inl (Sum.inl pFull) := by
      unfold Basis26.Source.simultaneousOriginalResidualIndex pRange p
      rw [Equiv.symm_apply_eq]
      rfl
    have hz :
        source.simultaneousStaticLiveEquiv A
            (source.simultaneousOriginalResidualIndex A zRange) =
          Sum.inr (Sum.inr (cleanKPQ_Z0Index j)) := by
      calc
        _ = source.simultaneousRoutedResidualIndex A zRange :=
          source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A zRange
        _ = _ := by
          rfl
    have hp :
        source.simultaneousStaticLiveEquiv A
            (source.simultaneousOriginalResidualIndex A pRange) =
          Sum.inr (Sum.inr (cleanKPQ_P0Index j)) := by
      calc
        _ = source.simultaneousStaticLiveEquiv A
              (source.simultaneousOriginalResidualIndex A pRange) := by
            rfl
        _ = source.simultaneousRoutedResidualIndex A pRange :=
          source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A pRange
        _ = _ := by
          unfold pRange
          rw [Basis26.Source.simultaneousRoutedResidualIndex,
            Basis26.Source.simultaneousResidualRoutingEquiv_apply_p]
          rfl
    have hembed :
        Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (Finsupp.mapDomain Sum.inr
              (Finsupp.single (Sum.inl (Sum.inl j)) 1 +
                Finsupp.single (Sum.inr (Sum.inl j)) 1)) =
          Finsupp.single
              (source.simultaneousOriginalResidualIndex A zRange) (1 : F2) +
            Finsupp.single
              (source.simultaneousOriginalResidualIndex A pRange) 1 := by
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [hzOriginal, hpOriginal]
      rfl
    calc
      _ = transport
            (Finsupp.mapDomain Sum.inr
              (Finsupp.single (Sum.inl (Sum.inl j)) 1 +
                Finsupp.single (Sum.inr (Sum.inl j)) 1)) := rfl
      _ = source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.single
                (source.simultaneousOriginalResidualIndex A zRange) 1 +
              Finsupp.single
                (source.simultaneousOriginalResidualIndex A pRange) 1) := by
          exact congrArg (source.simultaneousStaticLiveCoordinateEquiv A) hembed
      _ = _ := by
        rw [map_add]
        unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
        rw [Finsupp.domLCongr_single, Finsupp.domLCongr_single, hz, hp]
        unfold Basis26.Source.fourthA7CleanRow
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          Finsupp.mapDomain_single]
        exact add_comm _ _
  unfold Basis26.Source.fourthA7RangeAtom
    Basis26.Source.fourthA7RangeResidual
  have ha7 := Basis26.FourthRow.fullBasisCoordinates_a7 A
    source.sharedA2 source.finePartition hnormal hUsup
    (source.sharedA2.a7RangeVector source.finePartition j)
  change transport
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition
          (Basis26.FourthRow.a7AmbientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7RangeVector source.finePartition j)))) =
    transport
        (Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
          source.finePartition hnormal hUsup
          (source.sharedA2.a7RangeVector source.finePartition j)) +
      Finsupp.mapDomain Sum.inr (source.fourthA7CleanRow j)
  calc
    _ = transport
          (Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
              source.finePartition hnormal hUsup
              (source.sharedA2.a7RangeVector source.finePartition j) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.a7GraphSplitMap A source.sharedA2
                source.finePartition
                (source.sharedA2.a7RangeVector source.finePartition j))) := by
        exact congrArg transport ha7
    _ = transport
          (Basis26.FourthRow.fullA7ResidualMap A source.sharedA2
            source.finePartition hnormal hUsup
            (source.sharedA2.a7RangeVector source.finePartition j)) +
        transport
          (Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a7GraphSplitMap A source.sharedA2
              source.finePartition
              (source.sharedA2.a7RangeVector source.finePartition j))) := by
        exact transport.map_add _ _
    _ = _ := by
      congr 1
      exact (congrArg
        (fun x => transport (Finsupp.mapDomain Sum.inr x))
        (Basis26.FourthRow.a7GraphSplitMap_apply_range A source.sharedA2
          source.finePartition j)).trans hclean

end Grassmann.Pseudorandom
