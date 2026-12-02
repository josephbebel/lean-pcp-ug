import Grassmann.Pseudorandom.Eq30.FourthRange.Readout
import Grassmann.Pseudorandom.Basis26.Private.LiveCoordinates

/-!
# Index transport for the clean `K_{PQ}` readout

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The clean `K_{PQ}` coordinates are
the live coordinates `CleanKPQIndex` of basis (26): `P0 = p_{Δ₀'}`, `Q0 = q_{Δ₀'}`,
`Z0 = z_{Ψ₇a}` (the pivots of `A₇a`, the range half of the §5.5 Step 2 split of `A₇`),
`P0'' = p_{Δ₀''}`, `Q0'' = q_{Δ₀''}`, `P1 = p_{Δ₁}` and `Q1 = q_{Δ₁}` ("clean" meaning with the
`σ(·)` terms removed). The *routed target* of an index is its image under the static/live index
equivalence `Basis26.Source.simultaneousStaticLiveEquiv`.

`Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ` is the `Z0` instance of a
general fact: if a *semantic residual* coordinate `r` embeds into the original
simultaneous basis index as `Sum.inl (Sum.inl j)`, i.e. it comes from the
`A₇` simultaneous coefficient block rather than from one of the two quotient
kernel blocks, then reading the static/live coordinate vector at `r`'s routed
target is reading the `A₇` simultaneous coordinate at `j`.

This file proves that general lemma and applies it to each of the seven
`CleanKPQIndex` blocks, giving the trichotomy `Basis26.Source.cleanKPQ_trichotomy`: every clean
`K_{PQ}` coordinate is a `Z0` coordinate, a live `P` copy (`P0`, `P0''`, `P1`) or a live `Q` copy
(`Q0`, `Q0''`, `Q1`). A live `P` copy reads the coefficient at a *matched `P` head target*, the
coordinate of the matched `p` pivot (`a7SimultaneousPHeadTargetIndex`), and similarly for `Q`.
The file also proves that the simultaneous `q`-side refinement (the Step 2 change of `p_{Δ₀}`
repeated on the matched `q_{Δ₀}`, so that `pᵢ + qᵢ` stays in `M₃`) fixes the `A₇` coefficient
summand, and that core-`q` axis vectors have zero matched `P` head coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

section Routing

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (source : Basis26.Source A hPairDis)

/-- **Generic index routing.**  If the static/live index equivalence sends the
`A₇` simultaneous coefficient index `j` to the live target `live`, then reading
a `mapDomain`-embedded `A₇` coordinate vector at `live` returns its `j`
coordinate.

`simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ` and
`simultaneousStaticLiveCoordinateEquiv_apply_clean` are instances of this statement, as is every
clean-`K_{PQ}` block readout lemma below. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_of_route
    (x : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition →₀ F2)
    (j : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition)
    (live : source.simultaneousSplitIndex A)
    (hroute : source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inl j)) =
      live) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
        live =
      x j := by
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm live = Sum.inl (Sum.inl j) :=
    (source.simultaneousStaticLiveEquiv A).symm_apply_eq.2 hroute.symm
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl) x)
        ((Function.Embedding.inl.trans Function.Embedding.inl) j) =
      x j
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]

/-- **Generic residual routing.**  Reading a `mapDomain`-embedded `A₇`
simultaneous coordinate vector at the routed target of a semantic residual
coordinate `r` returns the `A₇` coordinate at `r`'s original index `j`.

This is `simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ` with the
particular `Z0` residual coordinate abstracted away. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_routedResidual
    (x : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition →₀ F2)
    (r : source.sharedA2.simultaneousResidualIndex A source.finePartition)
    (j : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition)
    (hj : source.simultaneousOriginalResidualIndex A r =
      Sum.inl (Sum.inl j)) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
        (source.simultaneousRoutedResidualIndex A r) =
      x j := by
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (source.simultaneousRoutedResidualIndex A r) =
        Sum.inl (Sum.inl j) := by
    rw [← hj]
    exact (source.simultaneousStaticLiveEquiv A).symm_apply_eq.2
      (source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A r).symm
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl) x)
        ((Function.Embedding.inl.trans Function.Embedding.inl) j) =
      x j
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]

/-- The same statement phrased directly on the fourth coefficient live map:
the readout at a routed residual target is the final basis-(26) coordinate at
the residual coordinate's original index. -/
theorem Basis26.Source.fourthCoefficientLiveMap_apply_routedResidual
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (r : source.sharedA2.simultaneousResidualIndex A source.finePartition)
    (j : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition)
    (hj : source.simultaneousOriginalResidualIndex A r =
      Sum.inl (Sum.inl j))
    (live : source.simultaneousLiveIndex)
    (hlive : source.simultaneousRoutedResidualIndex A r = Sum.inr live) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient live =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1)) j := by
  have hgeneric :=
    source.simultaneousStaticLiveCoordinateEquiv_apply_routedResidual A
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
      r j hj
  rw [hlive] at hgeneric
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr live) = _
  exact hgeneric

/-! ### The six non-`Z0` clean `K_{PQ}` blocks

The module `Grassmann.Pseudorandom.Basis26.Private.LiveCoordinates` computes the targets of the
three matched live `P`/`Q` slots (`Δ₀' = Ψ7a`, `Δ₀''`, `Δ₁`) at the *index* level.  Applying
`simultaneousStaticLiveCoordinateEquiv_apply_of_route` to them gives the
readout lemmas for all six non-`Z0` blocks. -/

/-- Readout at a live `P` copy (`P0`, `P0''` or `P1`, according to the slot). -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_privatePLive
    (x : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition →₀ F2)
    (slot : source.LivePQSlot) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
        (Sum.inr (Sum.inr (source.privatePLiveIndex slot))) =
      x (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) :=
  source.simultaneousStaticLiveCoordinateEquiv_apply_of_route A x _ _
    (source.privateLivePHead_route A slot)

/-- Readout at a live `Q` copy (`Q0`, `Q0''` or `Q1`, according to the slot). -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_privateQLive
    (x : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition →₀ F2)
    (slot : source.LivePQSlot) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
        (Sum.inr (Sum.inr (source.privateQLiveIndex slot))) =
      x (source.sharedA2.a7QHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) :=
  source.simultaneousStaticLiveCoordinateEquiv_apply_of_route A x _ _
    (source.privateLiveQHead_route A slot)

end Routing

section CoefficientReadout

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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

/-- **The `A₁₁` shear of §5.5 Step 3 is invisible on every live coordinate.**  The fourth
coefficient live map equals the post-Step-1, pre-A11 live readout
`Basis26.Source.a7LiveCoordinate` of the Step-1 normalized coefficient. -/
theorem Basis26.Source.fourthCoefficientLiveMap_eq_a7LiveCoordinate
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (live : source.simultaneousLiveIndex) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient live =
      source.a7LiveCoordinate A hnormal hUsup live
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              coefficient.1))) := by
  have hsplit :=
    source.sharedA2.fullBasisCoordinates_eq_preA11_add_correction
      A source.finePartition hnormal hUsup coefficient.1
  have hnil := source.a7LiveCoordinate_nilpotent_eq_zero A hnormal hUsup
    (FinePartition.Step1.step1ZAmbientShear A U
      (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
        source.finePartition)
      (FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition)
        (FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1))) live
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr live) = _
  rw [hsplit]
  rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
  unfold Basis26.Source.a7LiveCoordinate at hnil ⊢
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply,
    Finsupp.lmapDomain_apply, LinearEquiv.coe_coe] at hnil ⊢
  rw [hnil, add_zero]

/-- The fourth coefficient live map at a live `P` copy is the final basis-(26)
simultaneous coordinate at the corresponding `P` head target. -/
theorem Basis26.Source.fourthCoefficientLiveMap_apply_privatePLive
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (slot : source.LivePQSlot) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inr (source.privatePLiveIndex slot)) =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
          (source.privateLiveHeadIndex A slot)) := by
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr (Sum.inr (source.privatePLiveIndex slot))) = _
  exact source.simultaneousStaticLiveCoordinateEquiv_apply_privatePLive A _ slot

/-- The fourth coefficient live map at a live `Q` copy is the final basis-(26)
simultaneous coordinate at the corresponding `Q` head target. -/
theorem Basis26.Source.fourthCoefficientLiveMap_apply_privateQLive
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (slot : source.LivePQSlot) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inr (source.privateQLiveIndex slot)) =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
        (source.sharedA2.a7QHeadTargetIndex source.finePartition
          (source.privateLiveHeadIndex A slot)) := by
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr (Sum.inr (source.privateQLiveIndex slot))) = _
  exact source.simultaneousStaticLiveCoordinateEquiv_apply_privateQLive A _ slot

/-- Post-Step-1, pre-A11 form of the live `P` readout: the `A₁₁` shear is
invisible, so the readout is the simultaneous coordinate of the Step-1
normalized coefficient at the `P` head target. -/
theorem Basis26.Source.fourthCoefficientLiveMap_privatePLive_preA11
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (slot : source.LivePQSlot) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inr (source.privatePLiveIndex slot)) =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                source.finePartition)
              (FinePartition.Step1.step1AmbientShear A source.finePartition
                coefficient.1)))))
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
          (source.privateLiveHeadIndex A slot)) := by
  rw [source.fourthCoefficientLiveMap_eq_a7LiveCoordinate A hnormal hUsup]
  unfold Basis26.Source.a7LiveCoordinate
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply,
    Finsupp.lmapDomain_apply, LinearEquiv.coe_coe]
  exact source.simultaneousStaticLiveCoordinateEquiv_apply_privatePLive A _ slot

/-- Post-Step-1, pre-A11 form of the live `Q` readout. -/
theorem Basis26.Source.fourthCoefficientLiveMap_privateQLive_preA11
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (slot : source.LivePQSlot) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inr (source.privateQLiveIndex slot)) =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                source.finePartition)
              (FinePartition.Step1.step1AmbientShear A source.finePartition
                coefficient.1)))))
        (source.sharedA2.a7QHeadTargetIndex source.finePartition
          (source.privateLiveHeadIndex A slot)) := by
  rw [source.fourthCoefficientLiveMap_eq_a7LiveCoordinate A hnormal hUsup]
  unfold Basis26.Source.a7LiveCoordinate
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply,
    Finsupp.lmapDomain_apply, LinearEquiv.coe_coe]
  exact source.simultaneousStaticLiveCoordinateEquiv_apply_privateQLive A _ slot

end CoefficientReadout

section CleanPQCases

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- **Every clean `K_{PQ}` coordinate is a `Z0` coordinate, a live `P` copy, or
a live `Q` copy.**  This is the trichotomy that reduces a statement about all
seven `P0, Q0, Z0, P0'', Q0'', P1, Q1` blocks to the three readout lemmas
above. -/
theorem Basis26.Source.cleanKPQ_trichotomy
    (source : Basis26.Source A hPairDis)
    (pq : CleanKPQIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    (∃ range : Fin source.a7Rank, pq = cleanKPQ_Z0Index range) ∨
      (∃ slot : source.LivePQSlot, pq = source.privatePLiveIndex slot) ∨
      ∃ slot : source.LivePQSlot, pq = source.privateQLiveIndex slot := by
  rcases pq with (((p0 | q0) | z0) | (p0pp | q0pp)) | (p1 | q1)
  · exact Or.inr (Or.inl ⟨Sum.inl (Sum.inl p0), rfl⟩)
  · exact Or.inr (Or.inr ⟨Sum.inl (Sum.inl q0), rfl⟩)
  · exact Or.inl ⟨z0, rfl⟩
  · exact Or.inr (Or.inl ⟨Sum.inl (Sum.inr p0pp), rfl⟩)
  · exact Or.inr (Or.inr ⟨Sum.inl (Sum.inr q0pp), rfl⟩)
  · exact Or.inr (Or.inl ⟨Sum.inr p1, rfl⟩)
  · exact Or.inr (Or.inr ⟨Sum.inr q1, rfl⟩)

end CleanPQCases

section A7CoefficientBranch

/-- **The simultaneous `q`-side refinement fixes the whole `A₇` coefficient
summand.**  `fullA7SimultaneousCoordinateEquiv_apply_a7Range` and
`fullA7SimultaneousCoordinateEquiv_apply_kernel` are the `Sum.inl (Sum.inl range)` and
`Sum.inl (Sum.inr psi)` instances; the statement holds for every coordinate of the summand
because the refinement only rewrites the *rest* block `a7CoefficientRestIndex`, the coordinates
other than the `z_{Ψ₇}` and `p_{Δ₀}` coordinates of the `A₇` change (it contains `q_{Δ₀}`).

The matched-head vanishing statements of
`Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing` use the further instance of the
`A₇` codomain summand `Sum.inr delta0`, which is where `a7SimultaneousPHeadTargetIndex` sends
the two `Δ₀` slots. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_a7Coefficient
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (coordinates : S.fullA7CoefficientIndex H →₀ F2)
    (c : S.a7CoefficientIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H coordinates
        (@Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
          (S.a7CoefficientIndex H) c) =
      coordinates
        (@Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H) c) := by
  unfold FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv
    Basis26.refineLeftFinsuppEquiv
  simp only [LinearEquiv.trans_apply]
  change (Finsupp.sumFinsuppLEquivProdFinsupp F2 coordinates).2 c = _
  rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]

/-- Specialization to the `Δ₀` matched-`P` head target: the two `Δ₀` slots of
`a7SimultaneousPHeadTargetIndex` land in the `A₇` codomain summand, so their
readout is the corresponding pre-refinement `A₇` coefficient. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_pHeadTarget_delta0
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (coordinates : S.fullA7CoefficientIndex H →₀ F2)
    (delta0 : S.qDelta0SplitIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H coordinates
        (S.a7SimultaneousPHeadTargetIndex H (Sum.inl delta0)) =
      coordinates (S.a7PHeadTargetIndex H (Sum.inl delta0)) :=
  S.fullA7SimultaneousCoordinateEquiv_apply_a7Coefficient H coordinates
    (Sum.inr delta0)

/-- Specialization to the non-`Δ₀` (i.e. `Δ₁`) matched-`P` head target.  This
is `fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP` phrased through
`a7SimultaneousPHeadTargetIndex`/`a7PHeadTargetIndex`. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_pHeadTarget_nonDelta
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (coordinates : S.fullA7CoefficientIndex H →₀ F2)
    (nonDelta : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H coordinates
        (S.a7SimultaneousPHeadTargetIndex H (Sum.inr nonDelta)) =
      coordinates (S.a7PHeadTargetIndex H (Sum.inr nonDelta)) :=
  S.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP H coordinates nonDelta

/-- **Uniform matched-`P` head readout.**  On *every* matched `P` head slot the
simultaneous refinement is the identity: it merely reassociates the index. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_pHeadTarget
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (coordinates : S.fullA7CoefficientIndex H →₀ F2)
    (head : S.a7PHeadIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H coordinates
        (S.a7SimultaneousPHeadTargetIndex H head) =
      coordinates (S.a7PHeadTargetIndex H head) := by
  rcases head with delta0 | nonDelta
  · exact S.fullA7SimultaneousCoordinateEquiv_pHeadTarget_delta0 H coordinates
      delta0
  · exact S.fullA7SimultaneousCoordinateEquiv_pHeadTarget_nonDelta H
      coordinates nonDelta

-- `maxHeartbeats` is raised: at the default, `whnf` times out on the statement of
-- `qAxis_simultaneousPHeadTarget_eq_zero`.
set_option maxHeartbeats 1000000 in
/-- **A core-`q` axis vector has zero coordinate at every matched `P` head
target.**  The `q` axis reads entirely into the matched `Q` head block, and the
two head blocks are disjoint copies of the simultaneous index set.

This is the `P`-side fact used for TR18-006 §5.5 Step 1's `z` clause: the
clause moves the `A₇` row by one core `q` vector, and that move is invisible to
every `P` head readout. -/
theorem FinePartition.SevenBlockData.qAxis_simultaneousPHeadTarget_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A)
    (head : S.a7PHeadIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H
      (S.fullA7CoordinateEquiv A hnormal hUsup H (Basis26.fullQAxisMap A U q))
      (S.a7SimultaneousPHeadTargetIndex H head) = 0 := by
  have hq := S.postStep1Basis26CoordinateEquiv_apply_qAxis A hnormal hUsup H q
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_qAxis] at hq
  rw [hq]
  unfold FinePartition.SevenBlockData.a7QFullCoordinateMap
  simp only [LinearMap.comp_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qHead, hqHead⟩
  rcases head with pDelta0 | pNonDelta <;>
    rcases qHead with deltaZero | nonDelta <;>
    simp only [FinePartition.SevenBlockData.a7QHeadTargetIndex,
      FinePartition.SevenBlockData.a7QNonDeltaRestIndex,
      FinePartition.SevenBlockData.a7SimultaneousPHeadTargetIndex,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hqHead

/-- Pre-refinement form of `qAxis_simultaneousPHeadTarget_eq_zero`. -/
theorem FinePartition.SevenBlockData.qAxis_pHeadTarget_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A)
    (head : S.a7PHeadIndex H) :
    (S.fullA7CoordinateEquiv A hnormal hUsup H (Basis26.fullQAxisMap A U q))
      (S.a7PHeadTargetIndex H head) = 0 := by
  rw [← S.fullA7SimultaneousCoordinateEquiv_pHeadTarget H]
  exact S.qAxis_simultaneousPHeadTarget_eq_zero A hnormal hUsup H q head

end A7CoefficientBranch

end Grassmann.Pseudorandom
