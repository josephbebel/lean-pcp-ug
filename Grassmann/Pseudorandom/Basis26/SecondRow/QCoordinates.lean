import Grassmann.Pseudorandom.Basis26.SecondRow.Space
import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# Second-row matched `Q` coordinates

This file follows the original form-(18) `q` axis (the standard basis vectors of the matched `q`
coordinates, with `pᵢ + qᵢ ∈ rowspan(M₃)`) through the coordinate changes of the basis-(26)
construction (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*, ECCC TR18-006, Section 5.5 and Appendix A), for use in the `K₂` range proof. The
A₁₁ shear (Step 3 of §5.5), the reassociation of the ambient into the core and the `a, y, z`
coordinates of Lemma A.2, and the A₇ graph shear (Step 2, along `z_{Ψ₇} → p_{Δ₀}`) leave it in
place, and the matched-core equivalence sends it to its Lemma A.3 representation `H.qBasis`. The
last section shows that the Step-1 `p`- and `z`-pivot shears fix the core `q` axis.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Changing both mixed bases sends the original right mixed axis exactly to
the changed right mixed axis. -/
theorem FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_qAxis
    {v p u q w blocks : Type*}
    (pChange : (p →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (qChange : (q →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (x : q →₀ F2) :
    FinePartition.MatchedCoreCoordinates.changeCoreBases pChange qChange
        (Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inr (Finsupp.mapDomain Sum.inl x))) =
      Finsupp.mapDomain
        (fun j : blocks =>
          (Sum.inr (Sum.inr (Sum.inl j)) :
            v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w))))
        (qChange x) := by
  unfold FinePartition.MatchedCoreCoordinates.changeCoreBases
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  dsimp only
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  simp
  have hIncl : Function.Injective
      (fun j : blocks =>
        (Sum.inr (Sum.inr (Sum.inl j)) :
          v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w)))) := by
    intro a b h
    simpa using h
  ext j
  rcases j with common | ((leftMixed | pureLeft) | (rightMixed | pureRight))
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · rw [Finsupp.mapDomain_apply_of_injective hIncl]
    simp
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h

/-- The named matched-core formula sends the original `q` axis to the
representation supplied by `H.qBasis`. -/
theorem FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates_apply_qAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates A H
        (Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) q) =
      Finsupp.mapDomain
        (fun j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H =>
          (Sum.inr (Sum.inr (Sum.inl j)) :
            FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H))
        (Finsupp.equivMapDomain H.partition (H.qBasis.repr q)) := by
  have hfactor :
      Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) q =
        Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inr (Finsupp.mapDomain Sum.inl q)) := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  rw [hfactor]
  unfold FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates
  exact FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_qAxis _ _ q

/-- The original form-(18) `q` coordinate in the complete variable index. -/
def Basis26.FullQIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (q : NormalForm.BlockCount.CoreQIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U q

/-- Embed the complete original `q` coefficient vector in the form-(18)
ambient. -/
def Basis26.fullQAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    NormalForm.BlockCount.CoreQ A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (Basis26.FullQIndex A U)

/-- The A₁₁ shear fixes the original `q` axis because it has no pure-left
coefficient. -/
theorem Basis26.ambientShear_apply_qAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (Basis26.fullQAxisMap A U q) =
      Basis26.fullQAxisMap A U q := by
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
  ext u
  change
    (Finsupp.mapDomain (Basis26.FullQIndex A U) q)
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qIndex, hqIndex⟩
  simp [Basis26.FullQIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable] at hqIndex

/-- Reassociating the complete form-(18) ambient places the original `q` axis in the unchanged
core and leaves all Lemma A.2 (`a`, `y`, `z`) coordinates zero. -/
theorem Basis26.fullVariableCoreThreeWayEquiv_apply_qAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (q : NormalForm.BlockCount.CoreQ A) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Basis26.fullQAxisMap A U q) =
      (Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) q, 0) := by
  have hfactor :
      Finsupp.mapDomain (Basis26.FullQIndex A U) q =
        Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core))
          (Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) q) := by
    rw [← Finsupp.mapDomain_comp]
    rfl
  change
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Finsupp.mapDomain (Basis26.FullQIndex A U) q) = _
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
          (Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) q))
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

/-- The matched-core equivalence sends the original `q` axis to the
Lemma A.3 representation supplied by `H.qBasis`. -/
theorem Basis26.fineMatchedCoreCoordinateEquiv_apply_qAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) q) =
      Finsupp.mapDomain
        (fun j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H =>
          (Sum.inr (Sum.inr (Sum.inl j)) :
            FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H))
        (Finsupp.equivMapDomain H.partition (H.qBasis.repr q)) := by
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  exact FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates_apply_qAxis A H q

/-- The matched Lemma A.3 `q` block inside the complete index after the Lemma A.2 change. -/
def FinePartition.SevenBlockData.fullA2FineMatchedQIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))

/-- The Lemma A.3 representation of the original `q` vector, embedded in the complete
coefficient space after the Lemma A.2 change. -/
noncomputable def FinePartition.SevenBlockData.fullA2FineMatchedQMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.CoreQ A →ₗ[F2]
      (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 (S.fullA2FineMatchedQIndex H)).comp
    ((Finsupp.domLCongr H.partition).toLinearMap.comp H.qBasis.repr.toLinearMap)

/-- On the original `q` axis, the complete Lemma A.2/matched-basis coordinate change is the
Lemma A.3 representation map `fullA2FineMatchedQMap`. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_qAxis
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
    (q : NormalForm.BlockCount.CoreQ A) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.fullQAxisMap A U q) =
      S.fullA2FineMatchedQMap H q := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [Basis26.fullVariableCoreThreeWayEquiv_apply_qAxis]
  simp
  rw [Basis26.fineMatchedCoreCoordinateEquiv_apply_qAxis]
  simp [Finsupp.sumElim_eq_add, ← Finsupp.mapDomain_comp,
    FinePartition.SevenBlockData.fullA2FineMatchedQMap]
  rfl

/-- A matched `q` coordinate in the part of the ambient fixed by the A₇ graph shear (everything
other than `z_{Ψ₇}` and `p_{Δ₀}`). -/
def FinePartition.SevenBlockData.a7QRestIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    S.a7CoefficientRestIndex H :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))

/-- The A₇ graph shear fixes every matched `q` atom because that atom lies in the fixed part,
disjoint from the sheared pair `(z_{Ψ₇}, p_{Δ₀})`. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_q
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) (a : F2) :
    S.a7MatchedCoordinateEquiv H
        (Finsupp.single (S.fullA2FineMatchedQIndex H j) a) =
      Finsupp.single (Sum.inl (S.a7QRestIndex H j)) a := by
  have hseparate :
      S.separateA7CoefficientIndexEquiv H (S.fullA2FineMatchedQIndex H j) =
        Sum.inl (S.a7QRestIndex H j) := by
    rfl
  rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv]
  rw [LinearEquiv.trans_apply, Finsupp.domLCongr_single, hseparate]
  rw [LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left]
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, map_zero]
  exact Basis26.sumFinsuppEquiv_symm_single_left _ _

/-- A two-term `F₂` sum vanishes when both terms do. Used to split the `z`-axis support argument
along the `z` clause of Step 1 of §5.5, which adds a `Q`-head term to the second row's `z`
readout. -/
theorem Basis26.Source.add_eq_zero_of_eq_zero {a b : F2} (ha : a = 0) (hb : b = 0) :
    a + b = 0 := by
  rw [ha, hb, add_zero]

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

/-- The Step-1 `z`-pivot shear fixes the core `q` axis, since `q` has zero Lemma A.2 projection.
So the shear adds `q` terms to `z` rather than changing the `q` coordinates. -/
theorem step1ZAmbientShear_apply_qAxis
    (q : NormalForm.BlockCount.CoreQ A) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Basis26.fullQAxisMap A U q) =
      Basis26.fullQAxisMap A U q := by
  apply step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
  exact a2Projection_coreQAxisMap A U q

/-- The core `q` axis has no core-`p` coordinate. -/
theorem corePProj_fullQAxisMap
    (q : NormalForm.BlockCount.CoreQ A) :
    NormalForm.BlockCount.corePProj A U (Basis26.fullQAxisMap A U q) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain (Basis26.FullQIndex A U) q)
      (Sum.inr (Sum.inl
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qIndex, hqIndex⟩
  simp [Basis26.FullQIndex,
    NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hqIndex

/-- The Step-1 `p`-pivot shear fixes the core `q` axis: it has zero core-`p`
readout. -/
theorem step1AmbientShear_apply_qAxis
    (q : NormalForm.BlockCount.CoreQ A) :
    step1AmbientShear A H (Basis26.fullQAxisMap A U q) =
      Basis26.fullQAxisMap A U q :=
  step1AmbientShear_eq_self_of_corePProj_eq_zero A H _
    (corePProj_fullQAxisMap (U := U) q)

end FinePartition.Step1

end Step1ZAxis

end Grassmann.Pseudorandom
