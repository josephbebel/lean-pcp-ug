import Grassmann.Pseudorandom.FinePartition.A7.CoordinateRange
import Grassmann.Pseudorandom.Basis26.Routing.GraphBasis
import Grassmann.Pseudorandom.FinePartition.FullA2.MatchedP
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption
import Grassmann.Pseudorandom.Basis26.Routing.PureLeftChart

/-!
# The `M₁` `p` block in basis (26)

The image of the `p` axis of `M₁` under the basis-(26) coordinate change (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006, §5.5 and
Lemma A.3). The matched `p` basis of Lemma A.3 (§5.4) is split as
`Δ₀ ⊕ (Δ₁ ⊕ ΔTail ⊕ Ω₁ ⊕ Ω₂)`, with `ΔTail = Δ₂ ∪ … ∪ Δ_m`. In §5.5 Step 2 the family
`A₇ = {z_k + σ(p, u) : k ∈ Ψ₇}` of basis (19) is split along the linear map `z_{Ψ₇} → p_{Δ₀}` read
off its `p_{Δ₀}` components, and the A₇ graph shear expresses the `Δ₀` axis in a basis
`Δ₀ = Δ₀' ∪ Δ₀''` in which `Δ₀'` spans the range of that map and `Δ₀''` is a complement. This file
defines the composite `a7PFullCoordinateMap`, shows that its range is the span of the post-A₇ `P`
head (the matched `p` coordinates after this change, `a7PHeadIndex`;
`a7PFullCoordinateMap_range`), and computes the whole coordinate change on the `p` axis: it is
`a7PFullCoordinateMap` plus the image of the Step 1 correction `p_i ↦ p_i + σ_i(u)`
(`fullBasis26CoordinateEquiv_apply_pAxis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The original form-(18) `p` coordinate inside the complete variable index. -/
def Basis26.FullPIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inl
    (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A p))

/-- The embedding of core-`p` coefficient vectors in the form-(18) coefficient space, on the
`p` axis. -/
def Basis26.fullPAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    NormalForm.BlockCount.CoreP A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (Basis26.FullPIndex A U)

section Step1ZAxis

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (S : FinePartition.SevenBlockData A hPairDis)
  (H : Basis26.FinePartition A hPairDis)

/-- The Step-1 `z`-pivot shear fixes the core `p` axis: it has zero Lemma A.2
projection. -/
theorem step1ZAmbientShear_apply_pAxis
    (p : NormalForm.BlockCount.CoreP A) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Basis26.fullPAxisMap A U p) =
      Basis26.fullPAxisMap A U p := by
  apply step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
  exact a2Projection_corePAxisMap A U p

/-- The core-`p` readout of the core-`p` axis lift is the coefficient itself. -/
theorem corePProj_fullPAxisMap
    (p : NormalForm.BlockCount.CoreP A) :
    NormalForm.BlockCount.corePProj A U (Basis26.fullPAxisMap A U p) = p :=
  corePProj_corePAxisMap A U p

/-- The Step-1 `p`-pivot shear on the core-`p` axis: it adds to `p` its pure-left correction
`step1PCorrection`, the paper's substitution `p_i ↦ p_i + σ_i(u)`. -/
theorem step1AmbientShear_apply_pAxis
    (p : NormalForm.BlockCount.CoreP A) :
    step1AmbientShear A H (Basis26.fullPAxisMap A U p) =
      Basis26.fullPAxisMap A U p +
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (step1PCorrection A H p) := by
  rw [step1AmbientShear_apply, corePProj_fullPAxisMap]

end FinePartition.Step1

end Step1ZAxis

/-- The A₁₁ shear of Step 3 fixes the whole original `p` axis, since that axis has no
pure-left coefficient. -/
theorem Basis26.ambientShear_apply_pAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (Basis26.fullPAxisMap A U p) =
      Basis26.fullPAxisMap A U p := by
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
  ext u
  change
    (Finsupp.mapDomain (Basis26.FullPIndex A U) p)
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨pIndex, hpIndex⟩
  simp [Basis26.FullPIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hpIndex

/-- The Lemma A.3 representation of the original `p` vector, embedded in the complete coefficient
space after the Lemma A.2 coordinates. -/
noncomputable def FinePartition.SevenBlockData.fullA2FineMatchedPMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.CoreP A →ₗ[F2]
      (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 (S.fullA2FineMatchedPIndex H)).comp
    ((Finsupp.domLCongr H.partition).toLinearMap.comp H.pBasis.repr.toLinearMap)

/-- Reassociating the form-(18) ambient sends the original `p` axis to the
`p` block of the unchanged core and leaves the Lemma A.2 coordinates zero. -/
theorem Basis26.fullVariableCoreThreeWayEquiv_apply_pAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (p : NormalForm.BlockCount.CoreP A) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Basis26.fullPAxisMap A U p) =
      (Finsupp.mapDomain
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p,
        0) := by
  have hfactor :
      Finsupp.mapDomain (Basis26.FullPIndex A U) p =
        Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core))
          (Finsupp.mapDomain
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p) := by
    rw [← Finsupp.mapDomain_comp]
    rfl
  change
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Finsupp.mapDomain (Basis26.FullPIndex A U) p) = _
  rw [hfactor]
  have hCore : Function.Injective
      (fun core : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A =>
        (Sum.inr (Sum.inl core) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) := by
    intro x y h
    simpa using h
  change
    (let splitFull := Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core))
          (Finsupp.mapDomain
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p))
     let splitCoreTail := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitFull.2
     let splitTail := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitCoreTail.2
     (splitCoreTail.1, ((splitFull.1, splitTail.1), splitTail.2))) = _
  simp only [Prod.mk.injEq]
  constructor
  · ext j
    simp [Finsupp.mapDomain_apply_of_injective hCore]
  · apply Prod.ext
    · apply Prod.ext
      · ext j
        simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨core, h⟩
        simp at h
      · ext j
        simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
          Finsupp.snd_sumFinsuppLEquivProdFinsupp]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨core, h⟩
        simp at h
    · ext j
      simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨core, h⟩
      simp at h

/-- The matched-core equivalence sends the `p` axis to the fine-partition representation given by
`H.pBasis`. -/
theorem Basis26.fineMatchedCoreCoordinateEquiv_apply_pAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (Finsupp.mapDomain
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p) =
      Finsupp.mapDomain
        (fun j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H =>
          (Sum.inr (Sum.inl (Sum.inl j)) :
            FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H))
        (Finsupp.equivMapDomain H.partition (H.pBasis.repr p)) := by
  calc
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
          (Finsupp.mapDomain
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p) =
        Grassmann.Pseudorandom.FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates A H
          (Finsupp.mapDomain
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p) :=
      Grassmann.Pseudorandom.FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply
        A H _
    _ = _ :=
      Grassmann.Pseudorandom.FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates_apply_pAxis
        A H p

/-- The complete Lemma A.2/matched-basis coordinate change restricts on the `p` axis to the
Lemma A.3 representation map `fullA2FineMatchedPMap`. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pAxis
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
    (p : NormalForm.BlockCount.CoreP A) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.fullPAxisMap A U p) =
      S.fullA2FineMatchedPMap H p := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [Basis26.fullVariableCoreThreeWayEquiv_apply_pAxis]
  simp
  rw [Basis26.fineMatchedCoreCoordinateEquiv_apply_pAxis]
  simp [Finsupp.sumElim_eq_add, ← Finsupp.mapDomain_comp,
    FinePartition.SevenBlockData.fullA2FineMatchedPMap]
  rfl

/-- The index of the post-A₇ `P` head: the two `Δ₀` parts followed by every Lemma A.3 block
other than `Δ₀`. -/
abbrev FinePartition.SevenBlockData.a7PHeadIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  S.qDelta0SplitIndex H ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H

/-- The matched-`p`/A₇ coordinate equivalence, built from `H.pBasis.repr` and the split of the
codomain `p_{Δ₀}` of the A₇ map into `Δ₀'` and `Δ₀''`. It is a change of coordinates, not only a
renaming of indices. -/
noncomputable def FinePartition.SevenBlockData.a7PHeadCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.CoreP A ≃ₗ[F2] (S.a7PHeadIndex H →₀ F2) := by
  let matched :
      NormalForm.BlockCount.CoreP A ≃ₗ[F2]
        (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H →₀ F2) :=
    H.pBasis.repr.trans (Finsupp.domLCongr H.partition)
  let exposeDelta0 :
      (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H →₀ F2) ≃ₗ[F2]
        ((H.delta0 →₀ F2) ×
          (FinePartition.A7.CoefficientShear.FineNonDeltaIndex H →₀ F2)) :=
    (Finsupp.domLCongr
      (FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
        H.omega1 H.omega2)).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2)
  let changeDelta0 :
      ((H.delta0 →₀ F2) ×
          (FinePartition.A7.CoefficientShear.FineNonDeltaIndex H →₀ F2)) ≃ₗ[F2]
        ((S.qDelta0SplitIndex H →₀ F2) ×
          (FinePartition.A7.CoefficientShear.FineNonDeltaIndex H →₀ F2)) :=
    (S.qDelta0CoordinateEquiv H).prodCongr (LinearEquiv.refl F2 _)
  exact matched.trans <| exposeDelta0.trans <| changeDelta0.trans
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- The embedding of the post-A₇ `P` head in the full A₇ coefficient index. -/
def FinePartition.SevenBlockData.a7PHeadTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7PHeadIndex H → S.fullA7CoefficientIndex H
  | Sum.inl delta0 => Sum.inr (Sum.inr delta0)
  | Sum.inr nonDelta =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl nonDelta))))

/-- The embedding of the matched-`p` head in the index after the simultaneous q-side A₇
refinement (which repeats the Step 2 change of `p_{Δ₀}` on the matched `q_{Δ₀}` block). The `p`
head is disjoint from the q-side `Δ₀` block, so this map only reassociates the sums. -/
def FinePartition.SevenBlockData.a7SimultaneousPHeadTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7PHeadIndex H → S.fullA7SimultaneousCoefficientIndex H
  | Sum.inl delta0 => Sum.inr (Sum.inr delta0)
  | Sum.inr nonDelta =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl nonDelta)))))

/-- A matched-`p` head coordinate, viewed as the corresponding `P`-copy coordinate of the
simultaneous static index. -/
def FinePartition.SevenBlockData.a7PHeadSimultaneousPIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7PHeadIndex H → S.simultaneousPIndex H
  | Sum.inl delta0 => Sum.inl (Sum.inl delta0)
  | Sum.inr nonDelta => Sum.inl (Sum.inr nonDelta)

/-- The simultaneous A₇ refinement sends each matched-`p` head basis vector to the basis vector
of its coordinate `a7SimultaneousPHeadTargetIndex` after the refinement. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : S.a7PHeadIndex H) (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single (S.a7PHeadTargetIndex H j) a) =
      Finsupp.single (S.a7SimultaneousPHeadTargetIndex H j) a := by
  rcases j with delta0 | nonDelta
  · exact Basis26.refineLeftFinsuppEquiv_single_right
      (S.a7SimultaneousRestCoordinateEquiv H) (Sum.inr delta0) a
  · apply Basis26.refineLeftFinsuppEquiv_single_left
    apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
    rfl

/-- The matched-`p`/A₇ coordinate map from core-`p` coefficients to the full A₇ coefficient
space: `a7PHeadCoordinateEquiv` followed by the embedding `a7PHeadTargetIndex`. -/
noncomputable def FinePartition.SevenBlockData.a7PFullCoordinateMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.CoreP A →ₗ[F2] (S.fullA7CoefficientIndex H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 (S.a7PHeadTargetIndex H)).comp
    (S.a7PHeadCoordinateEquiv H).toLinearMap

/-- The image of the `p` coordinate space of `M₁` is the span of the post-A₇ `P` head:
`Δ₀'`, `Δ₀''`, `Δ₁`, `ΔTail`, `Ω₁` and `Ω₂`. -/
theorem FinePartition.SevenBlockData.a7PFullCoordinateMap_range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    LinearMap.range (S.a7PFullCoordinateMap H) =
      Finsupp.supported F2 F2 (Set.range (S.a7PHeadTargetIndex H)) := by
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [← Submodule.map_top, ← Finsupp.supported_univ,
    Finsupp.lmapDomain_supported]
  congr 2
  exact Set.image_univ

/-- The fine Lemma A.3 coordinates of the `p` block of `M₁`, with `Δ₀` separated from the
remaining four blocks. -/
noncomputable def Basis26.FinePartition.pFineCoordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    (H.delta0 ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) →₀ F2 :=
  Finsupp.equivMapDomain
    (FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
      H.omega1 H.omega2)
    (Finsupp.equivMapDomain H.partition (H.pBasis.repr p))

/-- The embedding of a non-`Δ₀` coordinate of `M₁` in the part of the A₇ coefficient index that
the A₇ change fixes. -/
def FinePartition.SevenBlockData.a7NonDeltaRestIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    FinePartition.A7.CoefficientShear.FineNonDeltaIndex H →
      S.a7CoefficientRestIndex H :=
  fun nd => Sum.inl (Sum.inr (Sum.inl (Sum.inl nd)))

/-- After reassociation, the part of the matched `P` map in the remainder fixed by the A₇ change
consists of its four non-`Δ₀` blocks. -/
theorem FinePartition.SevenBlockData.a7PMap_rest
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    (Finsupp.sumFinsuppLEquivProdFinsupp F2
      (Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H)
        (S.fullA2FineMatchedPMap H p))).1 =
      Finsupp.mapDomain
        (S.a7NonDeltaRestIndex H)
        (Finsupp.comapDomain Sum.inr
          (H.pFineCoordinates p)
          Sum.inr_injective.injOn) := by
  have hpInj : Function.Injective (S.fullA2FineMatchedPIndex H) := by
    intro a b hab
    simpa [FinePartition.SevenBlockData.fullA2FineMatchedPIndex] using hab
  have hrestInj : Function.Injective (S.a7NonDeltaRestIndex H) := by
    intro a b hab
    simpa [FinePartition.SevenBlockData.a7NonDeltaRestIndex] using hab
  ext rest
  rcases rest with (v | ((nonDelta | pureLeft) | right)) | clean
  case inl.inr.inl.inl =>
    simp [Basis26.FinePartition.pFineCoordinates,
      FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
      FinePartition.SevenBlockData.fullA2FineMatchedPMap]
    change
      (Finsupp.mapDomain (S.fullA2FineMatchedPIndex H)
        (Finsupp.equivMapDomain H.partition (H.pBasis.repr p)))
          (S.fullA2FineMatchedPIndex H
            ((FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
              H.omega1 H.omega2).symm (Sum.inr nonDelta))) =
        (Finsupp.mapDomain (S.a7NonDeltaRestIndex H)
          (Finsupp.comapDomain Sum.inr (H.pFineCoordinates p)
            Sum.inr_injective.injOn))
            (S.a7NonDeltaRestIndex H nonDelta)
    rw [Finsupp.mapDomain_apply_of_injective hpInj,
      Finsupp.mapDomain_apply_of_injective hrestInj]
    simp [Basis26.FinePartition.pFineCoordinates]
  all_goals
    simp [Basis26.FinePartition.pFineCoordinates,
      FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
      FinePartition.SevenBlockData.fullA2FineMatchedPMap]
  all_goals
    trans 0
    · apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨j, hj⟩
      simp [FinePartition.SevenBlockData.fullA2FineMatchedPIndex] at hj
    · symm
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨nd, hnd⟩
      simp [FinePartition.SevenBlockData.a7NonDeltaRestIndex] at hnd

/-- The matched `p` map of `M₁` has no `z_{Ψ₇}` coordinate after separating the A₇ coefficient
pair `z_{Ψ₇} ⊕ p_{Δ₀}`. -/
theorem FinePartition.SevenBlockData.a7PMap_z7
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    Finsupp.comapDomain Sum.inl
        (Finsupp.comapDomain Sum.inr
          (Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H)
            (S.fullA2FineMatchedPMap H p))
          Sum.inr_injective.injOn)
        Sum.inl_injective.injOn = 0 := by
  ext z7
  simp [FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
    FinePartition.SevenBlockData.fullA2FineMatchedPMap]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, hj⟩
  simp [FinePartition.SevenBlockData.fullA2FineMatchedPIndex] at hj

/-- The `Δ₀` coordinate of the separated A₇ pair is the `Δ₀` part of the fine `p` coordinates of
`M₁`. -/
theorem FinePartition.SevenBlockData.a7PMap_delta0
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    Finsupp.comapDomain Sum.inr
        (Finsupp.comapDomain Sum.inr
          (Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H)
            (S.fullA2FineMatchedPMap H p))
          Sum.inr_injective.injOn)
        Sum.inr_injective.injOn =
      Finsupp.comapDomain Sum.inl (H.pFineCoordinates p)
        Sum.inl_injective.injOn := by
  have hinj : Function.Injective (S.fullA2FineMatchedPIndex H) := by
    intro a b hab
    simpa [FinePartition.SevenBlockData.fullA2FineMatchedPIndex] using hab
  ext d
  simp [Basis26.FinePartition.pFineCoordinates,
    FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv,
    FinePartition.SevenBlockData.fullA2FineMatchedPMap]
  change
    (Finsupp.mapDomain (S.fullA2FineMatchedPIndex H)
      (Finsupp.equivMapDomain H.partition (H.pBasis.repr p)))
        (S.fullA2FineMatchedPIndex H
          ((FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
            H.omega1 H.omega2).symm (Sum.inl d))) = _
  rw [Finsupp.mapDomain_apply_of_injective hinj]
  rw [Finsupp.equivMapDomain_apply]

/-- The A₇ shear, applied after the Lemma A.2 coordinates, sends the matched `p` coordinates into
the post-A₇ `P` head; the image is `a7PFullCoordinateMap`. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_pMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    S.a7MatchedCoordinateEquiv H (S.fullA2FineMatchedPMap H p) =
      S.a7PFullCoordinateMap H p := by
  rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv]
  have hpair :
      Finsupp.sumFinsuppLEquivProdFinsupp F2
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            (Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H)
              (S.fullA2FineMatchedPMap H p))).2) =
        (0, Finsupp.comapDomain Sum.inr
          (Finsupp.comapDomain Sum.inr
            (Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H)
              (S.fullA2FineMatchedPMap H p))
            Sum.inr_injective.injOn)
          Sum.inr_injective.injOn) := by
    apply Prod.ext
    · exact S.a7PMap_z7 H p
    · rfl
  simp only [LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rw [hpair]
  rw [S.a7PMap_rest H p]
  simp [FinePartition.SevenBlockData.qDelta0CoordinateEquiv.eq_def,
    FinePartition.SevenBlockData.a7Delta0Coordinates.eq_def,
    FinePartition.SevenBlockData.a7PFullCoordinateMap,
    FinePartition.SevenBlockData.a7PHeadCoordinateEquiv,
    Basis26.FinePartition.pFineCoordinates,
    S.a7PMap_delta0 H p]
  apply Finsupp.sumElim_mapDomain_reindex
  · funext nonDelta
    rfl
  · funext delta
    rfl

/-- After Step 1, the coordinate change on the `p` axis of `M₁` is the matched Lemma A.3/A₇ map
`a7PFullCoordinateMap`. -/
theorem FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pAxis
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
    (p : NormalForm.BlockCount.CoreP A) :
    S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
        (Basis26.fullPAxisMap A U p) =
      S.a7PFullCoordinateMap H p := by
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.ambientShear_apply_pAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pAxis,
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_pMap]

/-- The `y`/`z`/post-Step-1 part of the coordinate change on the core-`p` axis. Neither the `y`
clause nor the `z` clause meets the `p` axis (it has zero Lemma A.2 projection), so this part is
the matched Lemma A.3/A₇ map `a7PFullCoordinateMap`. -/
theorem FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pAxis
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
    (p : NormalForm.BlockCount.CoreP A) :
    ((FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)).trans
        ((FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection S H)).trans
          (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H)))
        (Basis26.fullPAxisMap A U p) =
      S.a7PFullCoordinateMap H p := by
  have hstep :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (Basis26.fullPAxisMap A U p) =
        Basis26.fullPAxisMap A U p := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    ext j
    rcases j with a | tail
    · rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨pIndex, hpIndex⟩
      simp [Basis26.FullPIndex] at hpIndex
    · rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨pIndex, hpIndex⟩
      simp [Basis26.FullPIndex] at hpIndex
  rw [LinearEquiv.trans_apply, hstep, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pAxis S H p,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.ambientShear_apply_pAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pAxis,
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_pMap]

/-- On the `p` axis of `M₁` the basis-(26) coordinate change is the matched Lemma A.3/A₇ map
plus the image of the Step-1 correction:
`fullBasis26CoordinateEquiv (fullPAxisMap p) =
  a7PFullCoordinateMap p + a7PureLeftFullCoordinateMap (step1PCorrection p)`.

This is the `p` analogue of `FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis`.
§5.5 Step 1 substitutes `p_i ↦ p_i + σ_i(u)` in the form-(18) ambient basis; the `y` and `z`
clauses do not meet the `p` axis (it has zero Lemma A.2 projection), and
`FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap` maps the correction into the
pure-left coordinates only. -/
theorem FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pAxis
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
    (p : NormalForm.BlockCount.CoreP A) :
    S.fullBasis26CoordinateEquiv A hnormal hUsup H
        (Basis26.fullPAxisMap A U p) =
      S.a7PFullCoordinateMap H p +
        S.a7PureLeftFullCoordinateMap H
          (FinePartition.Step1.step1PCorrection A H p) := by
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pAxis H p, map_add,
    FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup S H (FinePartition.Step1.step1PCorrection A H p),
    FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pAxis
      A hnormal hUsup S H p]

end Grassmann.Pseudorandom
