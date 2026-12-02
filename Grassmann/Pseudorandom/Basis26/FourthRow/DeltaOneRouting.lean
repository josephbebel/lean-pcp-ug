import Grassmann.Pseudorandom.Basis26.FourthRow.DeltaOneCoordinates
import Grassmann.Pseudorandom.Basis26.FourthRow.Types
import Grassmann.Pseudorandom.Basis26.FirstRow.K1PrivateAtoms
import Grassmann.Pseudorandom.FinePartition.A7.SimultaneousPCoordinates

/-!
# The `Δ₁` generators of the fourth row

In the construction of basis (26) of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph
have near-perfect expansion" (ECCC TR18-006), the `Δ₁` `P`-pivot of an `A₈` lift (the family
`A₈ = {p_i + σ(q) : i ∈ Δ₁}` of Lemma A.3) has coefficient one in every coordinate system: after
the A11 shear (Step 3 of §5.5), the Lemma A.2 and A7 (Step 2) coordinate changes and the
`q`-side refinement of the simultaneous basis (the copy, on the matched `q` variables, of the
change made on `p`, so that `pᵢ + qᵢ` stays in `M₃`). This file locates that pivot in the
simultaneous coordinates and in the static/live split of basis (26), where it is the live
coordinate of the `K4.N1` atom (the `p_{Δ₁}` input of `λ₄`, role `N` of equation (29)). The
result is the `Δ₁` case of equation (29): every `Δ₁` generator is its `σ` residual plus the
clean `K4.N1` row (`Basis26.Source.fourthDeltaOneAtom_eq_residual_add_clean`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The simultaneous basis-(26) coordinate of the `Δ₁` `P`-pivot of the `j`-th `A₈` lift. -/
def Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    S.fullA7SimultaneousCoefficientIndex H :=
  Sum.inl
    (Sum.inl
      (Sum.inl
        (Sum.inr
          (Sum.inl
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))))))

/-- In the simultaneous basis-(26) coordinates, an `A₈` lift has coefficient one at its `Δ₁`
`P`-pivot. -/
theorem Basis26.FourthRow.fullBasis26SimultaneousCoordinates_fineCoreLift_deltaOneP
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H
          ((FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inl j))) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))
        (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex S H j) = 1 := by
  rw [Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex]
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP]
  exact Basis26.FourthRow.fullBasis26CoordinateEquiv_apply_fineCoreLift_deltaOneP
    A hnormal hUsup S H j

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (S : FinePartition.SevenBlockData A hPairDis)
variable (H : Basis26.FinePartition A hPairDis)

/-- The `A₈` lift of `j ∈ Δ₁`, as a vector of the full form-(18) coefficient space. -/
noncomputable def Basis26.FourthRow.deltaOneAmbientLift (j : H.delta1) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2 :=
  ((FinePartition.CorePQLift.fineCorePQLift A H
      (Sum.inl (Sum.inl (Sum.inl j))) :
        NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)

/-- The simultaneous basis-(26) coordinates of the `A₈` lift of `j ∈ Δ₁`. -/
noncomputable def Basis26.FourthRow.deltaOneCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : H.delta1) : S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  S.fullA7SimultaneousCoordinateEquiv H
    (S.fullBasis26CoordinateEquiv A hnormal hUsup H
      (Basis26.FourthRow.deltaOneAmbientLift A H j))

/-- The coordinates of the `A₈` lift of `j ∈ Δ₁` with the `Δ₁` `P`-pivot erased; all `Q`, core
and A11 `σ` coordinates are kept. -/
noncomputable def Basis26.FourthRow.deltaOneResidual
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : H.delta1) : S.fullA7SimultaneousCoefficientIndex H →₀ F2 :=
  (Basis26.FourthRow.deltaOneCoordinates A S H hnormal hUsup j).erase
    (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex S H j)

/-- The coordinates of the `A₈` lift of `j ∈ Δ₁` are its residual `deltaOneResidual` plus the
unit vector at the `Δ₁` `P`-pivot, and the residual vanishes at that pivot. -/
theorem Basis26.FourthRow.deltaOneCoordinates_eq_residual_add_pivot
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : H.delta1) :
    Basis26.FourthRow.deltaOneCoordinates A S H hnormal hUsup j =
        Basis26.FourthRow.deltaOneResidual A S H hnormal hUsup j +
          Finsupp.single
            (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex S H j) 1 ∧
      Basis26.FourthRow.deltaOneResidual A S H hnormal hUsup j
          (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex S H j) = 0 := by
  let coords := Basis26.FourthRow.deltaOneCoordinates A S H hnormal hUsup j
  let pivot := Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex S H j
  have hpivot : coords pivot = 1 := by
    exact Basis26.FourthRow.fullBasis26SimultaneousCoordinates_fineCoreLift_deltaOneP
      A hnormal hUsup S H j
  constructor
  · change coords = coords.erase pivot + Finsupp.single pivot 1
    have hsplit := (Finsupp.erase_add_single pivot coords).symm
    rw [hpivot] at hsplit
    exact hsplit
  · change coords.erase pivot pivot = 0
    simp

end

/-- The static/live relabeling `Basis26.Source.simultaneousStaticLiveEquiv` sends the `Δ₁`
`P`-pivot to the live coordinate `P1` of the fourth-row `K4.N1` atom. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_fourthDeltaOneP
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (j : source.finePartition.delta1) :
    source.nonDeltaCountEquiv (Sum.inl (Sum.inl (Sum.inl j))) =
        Sum.inl (Sum.inl (Sum.inl
          (source.deltaOneIndexEquiv j))) ∧
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
              source.sharedA2 source.finePartition j))) =
        Sum.inr (Sum.inr (Fourier.NormalForm.cleanKPQ_P1Index
          (source.deltaOneIndexEquiv j))) := by
  have hrouted :
      source.nonDeltaCountEquiv (Sum.inl (Sum.inl (Sum.inl j))) =
        Sum.inl (Sum.inl (Sum.inl
          (source.deltaOneIndexEquiv j))) := by
    unfold Basis26.Source.nonDeltaCountEquiv
    rfl
  refine ⟨hrouted, ?_⟩
  have hinv :
      source.nonDeltaCountEquiv.symm
          (Sum.inl (Sum.inl (Sum.inl
            (source.deltaOneIndexEquiv j)))) =
        Sum.inl (Sum.inl (Sum.inl j)) := by
    rw [← hrouted]
    exact source.nonDeltaCountEquiv.symm_apply_apply _
  have hroute :=
    source.simultaneousStaticLiveEquiv_apply_privateK1Head A
      (Sum.inr (source.deltaOneIndexEquiv j))
  simpa [Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex,
    FinePartition.SevenBlockData.a7SimultaneousPHeadTargetIndex,
    Basis26.Source.privateK1HeadIndex, Basis26.Source.privateK1Index,
    eq29ClearedK1_P1, eq29ClearedK1Target, hinv] using hroute

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (source : Basis26.Source A hPairDis)

/-- The static/live coordinates of the `A₈` lift of `j ∈ Δ₁`. -/
noncomputable def Basis26.Source.fourthDeltaOneAtom
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : source.finePartition.delta1) :
    source.simultaneousSplitIndex A →₀ F2 :=
  source.simultaneousStaticLiveCoordinateEquiv A
    (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.FourthRow.deltaOneCoordinates A source.sharedA2
        source.finePartition hnormal hUsup j))

/-- The residual `deltaOneResidual` of the `A₈` lift of `j ∈ Δ₁`, in static/live coordinates. -/
noncomputable def Basis26.Source.fourthDeltaOneResidual
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : source.finePartition.delta1) :
    source.simultaneousSplitIndex A →₀ F2 :=
  source.simultaneousStaticLiveCoordinateEquiv A
    (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.FourthRow.deltaOneResidual A source.sharedA2
        source.finePartition hnormal hUsup j))

/-- The clean `p_{Δ₁}` row of equation (29), indexed as `K4.N1`. -/
noncomputable def Basis26.Source.fourthDeltaOneCleanRow
    (j : source.finePartition.delta1) :
    source.simultaneousLiveIndex →₀ F2 :=
  Finsupp.single
    (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) 1

/-- Equation (29) of TR18-006 for the `Δ₁` block of the fourth row: the static/live coordinates
of every `Δ₁` generator are its residual plus the clean `K4.N1` row
`fourthDeltaOneCleanRow`, placed in the live coordinates. -/
theorem Basis26.Source.fourthDeltaOneAtom_eq_residual_add_clean
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : source.finePartition.delta1) :
    source.fourthDeltaOneAtom A hnormal hUsup j =
      source.fourthDeltaOneResidual A hnormal hUsup j +
        Finsupp.mapDomain Sum.inr (source.fourthDeltaOneCleanRow A j) := by
  let transport :
      (source.sharedA2.fullA7SimultaneousCoefficientIndex
          source.finePartition →₀ F2) →ₗ[F2]
        (source.simultaneousSplitIndex A →₀ F2) :=
    (source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      (Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl))
  have hpivot :
      transport
          (Finsupp.single
            (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
              source.sharedA2 source.finePartition j) 1) =
        Finsupp.mapDomain Sum.inr (source.fourthDeltaOneCleanRow A j) := by
    have hroute :=
      (source.simultaneousStaticLiveEquiv_apply_fourthDeltaOneP A j).2
    unfold transport Basis26.Source.fourthDeltaOneCleanRow
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
    change
      Finsupp.domLCongr (source.simultaneousStaticLiveEquiv A)
          (Finsupp.single
            (Sum.inl (Sum.inl
              (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
                source.sharedA2 source.finePartition j))) 1) = _
    rw [Finsupp.domLCongr_single, hroute, Finsupp.mapDomain_single]
  have hsplit :=
    (Basis26.FourthRow.deltaOneCoordinates_eq_residual_add_pivot A
      source.sharedA2 source.finePartition hnormal hUsup j).1
  unfold Basis26.Source.fourthDeltaOneAtom
    Basis26.Source.fourthDeltaOneResidual
  change transport
      (Basis26.FourthRow.deltaOneCoordinates A source.sharedA2
        source.finePartition hnormal hUsup j) =
    transport
        (Basis26.FourthRow.deltaOneResidual A source.sharedA2
          source.finePartition hnormal hUsup j) +
      Finsupp.mapDomain Sum.inr (source.fourthDeltaOneCleanRow A j)
  calc
    _ = transport
          (Basis26.FourthRow.deltaOneResidual A source.sharedA2
              source.finePartition hnormal hUsup j +
            Finsupp.single
              (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
                source.sharedA2 source.finePartition j) 1) := by
        exact congrArg transport hsplit
    _ = transport
          (Basis26.FourthRow.deltaOneResidual A source.sharedA2
            source.finePartition hnormal hUsup j) +
        transport
          (Finsupp.single
            (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
              source.sharedA2 source.finePartition j) 1) := by
        exact transport.map_add _ _
    _ = _ := by
      rw [hpivot]

end

end Grassmann.Pseudorandom
