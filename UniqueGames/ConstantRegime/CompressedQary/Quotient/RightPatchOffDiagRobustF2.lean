import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.StagedDecodedSplitF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.RightPatchOffDiagIncidenceF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.RobustDecodeF2

/-!
# Right off-diagonal sampler to robust Grassmann decoding

This file connects the concrete right quotient-patch off-diagonal staged sampler to the
representative-aggregation robust decoder.  The key point is that, after forgetting the incoming
right incidences and concrete quotient-patch fibers, representative agreement is exactly the
standard binary off-diagonal Grassmann face-consistency event.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_rightOffDiagRobust : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_rightOffDiagRobust : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Uniform observation weights are ordinary uniform averages for weighted predicate mass. -/
theorem uniformObservationWeight_weightedMass_eq_avg
    {α : Type*} [Fintype α] (pred : α → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (fun x : α => uniformObservationWeight x) pred =
      Probability.avg (fun x : α => if pred x then (1 : ℝ) else 0) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  calc
    (∑ x : α, (uniformObservationWeight x : ℝ) *
        if pred x then (1 : ℝ) else 0)
        =
      ∑ x : α, if pred x then (uniformObservationWeight x : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _hx
        by_cases hx : pred x <;> simp [hx]
    _ =
      Probability.avg (fun x : α => if pred x then (1 : ℝ) else 0) := by
        exact uniformObservationWeight_indicator_sum_eq_avg pred

/-- Uniform indicator averages do not depend on the chosen decidability witness. -/
theorem avg_indicator_decidable_irrel
    {α : Type*} [Fintype α] (pred : α → Prop)
    (d₁ d₂ : DecidablePred pred) :
    Probability.avg (fun x : α => @ite ℝ (pred x) (d₁ x) (1 : ℝ) 0) =
      Probability.avg (fun x : α => @ite ℝ (pred x) (d₂ x) (1 : ℝ) 0) := by
  apply Probability.avg_eq_of_const
  intro x
  by_cases hx : pred x <;> simp [hx]

/--
Weighted mass of a predicate after pushing a staged right sampler forward to component-facing
inter pairs equals the weighted mass of the pulled-back predicate on staged keys.
-/
theorem rightInterPairWeightOfStagedSampler_weightedMass_eq_keyMass
    {v : G.V} (S : RightInterStagedSampler (G := G) (r := r) v)
    (pred : RightInterPair (G := G) (r := r) v → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (rightInterPairWeightOfStagedSampler (G := G) (r := r) S) pred =
      CompatibleEdgeMass.weightedMass S.keyWeight
        (fun key : S.Key => pred (S.toInterPair key)) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    rightInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum, coe_ite_nnreal, NNReal.coe_zero]
  calc
    (∑ p : RightInterPair (G := G) (r := r) v,
        (∑ key : S.Key,
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0) *
          if pred p then (1 : ℝ) else 0)
        =
      ∑ p : RightInterPair (G := G) (r := r) v,
        ∑ key : S.Key,
          (if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0) *
            if pred p then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _hp
        rw [Finset.sum_mul]
    _ =
      ∑ key : S.Key,
        ∑ p : RightInterPair (G := G) (r := r) v,
          (if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0) *
            if pred p then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ key : S.Key,
        (S.keyWeight key : ℝ) *
          if pred (S.toInterPair key) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro key _hkey
        rw [Finset.sum_eq_single (S.toInterPair key)]
        · simp
        · intro p _hp hp
          have hne : S.toInterPair key ≠ p := fun h => hp h.symm
          simp [hne]
        · intro hmem
          simp at hmem

/-- Representative pair agreement of a staged right sampler can be computed on staged keys. -/
theorem rightRepresentativePairSamplerOfStagedInter_representativePairAgreement_eq_keyMass
    {v : G.V}
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v) :
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
      ).representativePairAgreement =
      CompatibleEdgeMass.weightedMass stage.keyWeight
        (fun key : stage.Key =>
          rightInterPairRepresentativeAgree rep (stage.toInterPair key)) := by
  classical
  unfold RepresentativePairSampler.representativePairAgreement
  change
    CompatibleEdgeMass.weightedMass
        (rightInterPairWeightOfStagedSampler (G := G) (r := r) stage)
        (rightInterPairRepresentativeAgree rep) =
      CompatibleEdgeMass.weightedMass stage.keyWeight
        (fun key : stage.Key =>
          rightInterPairRepresentativeAgree rep (stage.toInterPair key))
  exact rightInterPairWeightOfStagedSampler_weightedMass_eq_keyMass
    (G := G) (r := r) stage (rightInterPairRepresentativeAgree rep)

namespace RightVertexQuotientPatchOffDiagKey

/-- Pointwise identification of the lifted right representative event with off-diagonal faces. -/
theorem representativeAgree_iff_offDiagFaceConsistent
    {v : G.V}
    (rep : QuotientObservationDualRepresentative G.b r)
    (key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :
    rightInterPairRepresentativeAgree rep key.toRightInterPair ↔
      GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) rep key.patchKey.grassmannKey := by
  simp only [rightInterPairRepresentativeAgree, toRightInterPair,
    rightObsDualImage_leftObservationPatch, rightObsDualImage_rightObservationPatch,
    GrassmannAgreement.grassmannOffDiagFaceConsistent,
    GrassmannAgreement.grassmannFaceConsistent]
  rw [RightQuotientPatchOffDiagKey.leftPatch_dualImageF2 key.patchKey,
    RightQuotientPatchOffDiagKey.rightPatch_dualImageF2 key.patchKey]

/--
Averaging right representative agreement over the lifted right-vertex key is the ordinary
off-diagonal Grassmann face-consistency mass.
-/
theorem representativeAgree_avg_eq_offDiagFaceConsistentMass
    {v : G.V}
    [Fintype (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (rep : QuotientObservationDualRepresentative G.b r) :
    Probability.avg
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          if rightInterPairRepresentativeAgree rep key.toRightInterPair then
            (1 : ℝ)
          else 0) =
      GrassmannAgreement.grassmannOffDiagMass
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r)
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
          (k := Nat.succ r) rep) := by
  classical
  let faceConsistent :
      RightQuotientPatchOffDiagBase G.b r → Prop :=
    fun s =>
      GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) rep s
  calc
    Probability.avg
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          if rightInterPairRepresentativeAgree rep key.toRightInterPair then
            (1 : ℝ)
          else 0)
        =
      Probability.avg
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          if faceConsistent key.patchKey.grassmannKey then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro key
        have hiff := representativeAgree_iff_offDiagFaceConsistent
          (G := G) (r := r) (v := v) rep key
        by_cases hrep : rightInterPairRepresentativeAgree rep key.toRightInterPair
        · have hoff : faceConsistent key.patchKey.grassmannKey := hiff.1 hrep
          simp [hrep, hoff]
        · have hoff : ¬ faceConsistent key.patchKey.grassmannKey := fun h => hrep (hiff.2 h)
          simp [hrep, hoff]
    _ =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v ×
            RightIncomingIncidence (G := G) v ×
              RightQuotientPatchOffDiagKey G.b r =>
          if faceConsistent data.2.2.grassmannKey then (1 : ℝ) else 0) := by
        rw [← GrassmannAgreement.avg_comp_equiv
          (equivProd (G := G) (r := r) v)
          (fun data : RightIncomingIncidence (G := G) v ×
              RightIncomingIncidence (G := G) v ×
                RightQuotientPatchOffDiagKey G.b r =>
            if faceConsistent data.2.2.grassmannKey then (1 : ℝ) else 0)]
        rfl
    _ =
      Probability.avg
        (fun key : RightQuotientPatchOffDiagKey G.b r =>
          if faceConsistent key.grassmannKey then (1 : ℝ) else 0) := by
        calc
          Probability.avg
              (fun data : RightIncomingIncidence (G := G) v ×
                  RightIncomingIncidence (G := G) v ×
                    RightQuotientPatchOffDiagKey G.b r =>
                if faceConsistent data.2.2.grassmannKey then (1 : ℝ) else 0)
              =
            Probability.avg
              (fun data :
                  RightIncomingIncidence (G := G) v ×
                    RightQuotientPatchOffDiagKey G.b r =>
                if faceConsistent data.2.grassmannKey then (1 : ℝ) else 0) := by
              exact avg_prod_ignore_left
                (α := RightIncomingIncidence (G := G) v)
                (β := RightIncomingIncidence (G := G) v ×
                  RightQuotientPatchOffDiagKey G.b r)
                (fun data : RightIncomingIncidence (G := G) v ×
                    RightQuotientPatchOffDiagKey G.b r =>
                  if faceConsistent data.2.grassmannKey then (1 : ℝ) else 0)
          _ =
            Probability.avg
              (fun key : RightQuotientPatchOffDiagKey G.b r =>
                if faceConsistent key.grassmannKey then (1 : ℝ) else 0) := by
              exact avg_prod_ignore_left
                (α := RightIncomingIncidence (G := G) v)
                (β := RightQuotientPatchOffDiagKey G.b r)
                (fun key : RightQuotientPatchOffDiagKey G.b r =>
                  if faceConsistent key.grassmannKey then (1 : ℝ) else 0)
    _ =
      Probability.avg
        (fun s : RightQuotientPatchOffDiagBase G.b r =>
          if faceConsistent s then (1 : ℝ) else 0) := by
        exact RightQuotientPatchOffDiagKey.grassmannKey_avg
          (m := G.b) (r := r)
          (F := fun s : RightQuotientPatchOffDiagBase G.b r =>
            if faceConsistent s then (1 : ℝ) else 0)
    _ =
      GrassmannAgreement.grassmannOffDiagMass
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r)
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
          (k := Nat.succ r) rep) := rfl

end RightVertexQuotientPatchOffDiagKey

/--
For the canonical lifted right off-diagonal staged sampler, representative pair agreement is the
ordinary off-diagonal Grassmann face-consistency mass of the representative family.
-/
theorem rightRepresentativePairAgreement_toRightInterStagedSampler_eq_offDiagFaceConsistentMass
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Fintype (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    [Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r) :
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep
      (RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler
        (G := G) (r := r) v hr)
      ).representativePairAgreement =
      GrassmannAgreement.grassmannOffDiagMass
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r)
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
          (k := Nat.succ r) rep) := by
  classical
  rw [rightRepresentativePairSamplerOfStagedInter_representativePairAgreement_eq_keyMass]
  change
    CompatibleEdgeMass.weightedMass
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          uniformObservationWeight key)
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          rightInterPairRepresentativeAgree rep
            ((RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler
              (G := G) (r := r) v hr).toInterPair key)) =
      GrassmannAgreement.grassmannOffDiagMass
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r)
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
          (k := Nat.succ r) rep)
  rw [uniformObservationWeight_weightedMass_eq_avg]
  calc
    Probability.avg
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          if rightInterPairRepresentativeAgree rep
              ((RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler
                (G := G) (r := r) v hr).toInterPair key) then
            (1 : ℝ)
          else 0)
        =
      Probability.avg
        (fun key : RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v =>
          if rightInterPairRepresentativeAgree rep key.toRightInterPair then
            (1 : ℝ)
          else 0) := by
        apply Probability.avg_eq_of_const
        intro key
        simp [RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler,
          RightInterStagedSampler.toInterPair,
          RightVertexQuotientPatchOffDiagKey.toRightInterPair]
        rfl
    _ =
      GrassmannAgreement.grassmannOffDiagMass
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r)
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
          (k := Nat.succ r) rep) := by
        exact
          RightVertexQuotientPatchOffDiagKey.representativeAgree_avg_eq_offDiagFaceConsistentMass
            (G := G) (r := r) (v := v) rep

/--
The canonical right staged sampler's representative agreement is bounded by ordinary Grassmann
pair agreement for the representative family.
-/
theorem rightRepresentativePairAgreement_toRightInterStagedSampler_le_grassmannPairAgreement
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2))]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2),
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b))
        (r := Nat.succ r - 2) (k := Nat.succ r - 1) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Fintype (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    [Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    [DecidablePred
      (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) rep)]
    [DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) rep)]
    (hcard_gt :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2),
        1 < Fintype.card
          (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 G.b))
            (r := Nat.succ r - 2) (k := Nat.succ r - 1) S)) :
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep
      (RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler
        (G := G) (r := r) v hr)
      ).representativePairAgreement ≤
      GrassmannAgreement.grassmannPairAgreement F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b))
        (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep := by
  classical
  rw [rightRepresentativePairAgreement_toRightInterStagedSampler_eq_offDiagFaceConsistentMass
    (G := G) (r := r) (v := v) hr rightDecoded rightVertexConsistency rep]
  unfold GrassmannAgreement.grassmannOffDiagMass GrassmannAgreement.finitePredicateMass
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  let pred : RightQuotientPatchOffDiagBase G.b r → Prop :=
    GrassmannAgreement.grassmannOffDiagFaceConsistent
      (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
      (k := Nat.succ r) rep
  have hle :
      Probability.avg
          (fun s : RightQuotientPatchOffDiagBase G.b r =>
            if pred s then (1 : ℝ) else 0) ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep := by
    simpa [pred] using
      GrassmannAgreement.grassmannOffDiagFaceConsistent_avg_le_pairAgreement
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) hk rep
        (Classical.choice
          (inferInstance :
            Nonempty
              (GrassmannAgreement.GrassmannSubspace F2
                (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2))))
        hcard_gt
  exact le_trans
    (le_of_eq (avg_indicator_decidable_irrel pred
      (fun s => Classical.propDecidable (pred s)) inferInstance))
    hle

/--
Existential form of the canonical right off-diagonal comparison.

This hides the fully expanded canonical staged sampler from downstream theorem statements.  The
mathematics is the same as
`rightRepresentativePairAgreement_toRightInterStagedSampler_le_grassmannPairAgreement`, but the
consumer receives a staged sampler together with the comparison bound.
-/
theorem exists_rightInterStagedSampler_representativePairAgreement_le_grassmannPairAgreement
    {v : G.V} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2))]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2),
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b))
        (r := Nat.succ r - 2) (k := Nat.succ r - 1) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r := Nat.succ r - 1) W)]
    [Fintype (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightQuotientPatchOffDiagBase G.b r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    [Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    [DecidablePred
      (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) rep)]
    [DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 G.b))
        (k := Nat.succ r) rep)]
    (hcard_gt :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b)) (Nat.succ r - 2),
        1 < Fintype.card
          (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 G.b))
            (r := Nat.succ r - 2) (k := Nat.succ r - 1) S)) :
    ∃ stage : RightInterStagedSampler (G := G) (r := r) v,
      (rightRepresentativePairSamplerOfStagedInter
        (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
        ).representativePairAgreement ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep := by
  refine
    ⟨RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler
      (G := G) (r := r) v hr, ?_⟩
  exact
    rightRepresentativePairAgreement_toRightInterStagedSampler_le_grassmannPairAgreement
      (G := G) (r := r) (v := v) hr
      rightDecoded rightVertexConsistency rep hcard_gt

/--
For a fixed right vertex, representative-explained mass under the concrete right observation
system is the ordinary uniform Grassmann patch-explained mass of the representative family.
-/
theorem rightDecodedVertexObservation_representativeExplainedMass_eq_grassmannPatchExplainedMass
    {v : G.V}
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (lam : AffineLabelSpace 2 G.b)
    [DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep
        ({GrassmannAgreement.dualEvalLinearF2 lam} :
          Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)))] :
    CompatibleEdgeMass.weightedMass
        (rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).weight
        ((rightDecodedVertexObservation (G := G) (r := r)
          rightDecoded rightVertexConsistency v).RepresentativeExplainedBy rep lam) =
      GrassmannAgreement.grassmannPatchExplainedMass rep
        ({GrassmannAgreement.dualEvalLinearF2 lam} :
          Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)) := by
  classical
  let explained :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r → Prop :=
    fun W =>
      rep W =
        GrassmannAgreement.GrassmannFunctional.globalRestrict
          (GrassmannAgreement.dualEvalLinearF2 lam) W
  have hweight :
      (rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency v).weight =
        fun patch :
            (rightDecodedVertexObservation (G := G) (r := r)
              rightDecoded rightVertexConsistency v).Patch =>
          uniformObservationWeight patch := rfl
  rw [hweight]
  rw [uniformObservationWeight_weightedMass_eq_avg]
  calc
    Probability.avg
        (fun patch :
            (rightDecodedVertexObservation (G := G) (r := r)
              rightDecoded rightVertexConsistency v).Patch =>
          if (rightDecodedVertexObservation (G := G) (r := r)
              rightDecoded rightVertexConsistency v).RepresentativeExplainedBy rep lam patch then
            (1 : ℝ)
          else 0)
        =
      Probability.avg
        (fun patch : RightObservationPatch (G := G) (r := r) v =>
          if explained (rightObsDualImage (G := G) (r := r) v patch) then
            (1 : ℝ)
          else 0) := by
        apply Probability.avg_eq_of_const
        intro patch
        simp only [rightDecodedVertexObservation, rightVertexObservation,
          QuotientObservationSystem.RepresentativeExplainedBy, explained,
          rightObsDualImage]
        by_cases h :
            rep
                (patch :
                  RightObservationPatch (G := G) (r := r) v).1.rightPatch.dualImageF2 =
              GrassmannAgreement.GrassmannFunctional.globalRestrict
                  (GrassmannAgreement.dualEvalLinearF2 lam)
                (patch :
                  RightObservationPatch (G := G) (r := r) v).1.rightPatch.dualImageF2
        · simp [h]
        · simp [h]
    _ =
      Probability.avg
        (fun data : RightIncomingIncidence (G := G) v × QuotientPatch 2 G.b r =>
          if explained data.2.dualImageF2 then (1 : ℝ) else 0) := by
        let obsEquiv := rightVertexFiberEquiv (G := G) (q := 2) (r := r) v
        rw [← GrassmannAgreement.avg_comp_equiv
          obsEquiv.symm
          (fun patch : RightObservationPatch (G := G) (r := r) v =>
            if explained (rightObsDualImage (G := G) (r := r) v patch) then
              (1 : ℝ)
            else 0)]
        rfl
    _ =
      Probability.avg
        (fun patch : QuotientPatch 2 G.b r =>
          if explained patch.dualImageF2 then (1 : ℝ) else 0) := by
        exact avg_prod_ignore_left
          (α := RightIncomingIncidence (G := G) v)
          (β := QuotientPatch 2 G.b r)
          (fun patch : QuotientPatch 2 G.b r =>
            if explained patch.dualImageF2 then (1 : ℝ) else 0)
    _ =
      Probability.avg
        (fun W :
            GrassmannAgreement.GrassmannSubspace F2
              (Module.Dual F2 (AffineLabelSpace 2 G.b)) r =>
          if explained W then (1 : ℝ) else 0) := by
        exact quotientPatch_dualImageF2_uniform (m := G.b) (r := r) explained
    _ =
      GrassmannAgreement.grassmannPatchExplainedMass rep
        ({GrassmannAgreement.dualEvalLinearF2 lam} :
          Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)) := by
        unfold GrassmannAgreement.grassmannPatchExplainedMass
          GrassmannAgreement.finitePredicateMass
        apply Probability.avg_eq_of_const
        intro W
        by_cases hW : explained W
        · have hlist :
              GrassmannAgreement.grassmannPatchExplainedByList rep
                ({GrassmannAgreement.dualEvalLinearF2 lam} :
                  Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)) W := by
            exact ⟨GrassmannAgreement.dualEvalLinearF2 lam, by simp, hW⟩
          simp [hW, hlist]
        · have hlist :
              ¬ GrassmannAgreement.grassmannPatchExplainedByList rep
                ({GrassmannAgreement.dualEvalLinearF2 lam} :
                  Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)) W := by
            intro h
            rcases h with ⟨ell, hell_mem, hell⟩
            simp at hell_mem
            subst ell
            exact hW hell
          simp [hW, hlist]

/--
A right Grassmann explained-mass lower bound gives the corresponding representative-miss bound
for the concrete right vertex observation.
-/
theorem rightDecodedVertexObservation_representativeMissMass_le_of_grassmannPatchExplainedMass
    {v : G.V}
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Nonempty (RightObservationPatch (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (lam : AffineLabelSpace 2 G.b)
    {ε : ℝ}
    [DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep
        ({GrassmannAgreement.dualEvalLinearF2 lam} :
          Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)))]
    (hmass :
      1 - ε ≤
        GrassmannAgreement.grassmannPatchExplainedMass rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2))) :
    (rightDecodedVertexObservation (G := G) (r := r)
      rightDecoded rightVertexConsistency v).representativeMissMass rep lam ≤ ε := by
  classical
  let Obs :=
    rightDecodedVertexObservation (G := G) (r := r)
      rightDecoded rightVertexConsistency v
  have hexpl_eq :
      CompatibleEdgeMass.weightedMass Obs.weight
          (Obs.RepresentativeExplainedBy rep lam) =
        GrassmannAgreement.grassmannPatchExplainedMass rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)) := by
    simpa [Obs] using
      rightDecodedVertexObservation_representativeExplainedMass_eq_grassmannPatchExplainedMass
        (G := G) (r := r) (v := v)
        rightDecoded rightVertexConsistency rep lam
  have hpartition :=
    CompatibleEdgeMass.weightedMass_add_compl Obs.weight
      (Obs.RepresentativeExplainedBy rep lam)
  have hweight :
      (∑ patch : Obs.Patch, (Obs.weight patch : ℝ)) = 1 := by
    change
      (∑ patch :
          (rightVertexObservation (G := G) (r := r) v
            (fun edge : RightObservationPatch (G := G) (r := r) v => rightDecoded edge.1)
            (rightVertexConsistency v)).Patch,
          (((rightVertexObservation (G := G) (r := r) v
            (fun edge : RightObservationPatch (G := G) (r := r) v => rightDecoded edge.1)
            (rightVertexConsistency v)).weight patch) : ℝ)) = 1
    exact
      rightVertexObservation_weight_sum_eq_one
        (G := G) (q := 2) (r := r) v
        (fun edge : RightObservationPatch (G := G) (r := r) v => rightDecoded edge.1)
        (rightVertexConsistency v)
  change
    CompatibleEdgeMass.weightedMass Obs.weight
        (Obs.RepresentativeExplainedBy rep lam) +
      Obs.representativeMissMass rep lam =
        ∑ patch : Obs.Patch, (Obs.weight patch : ℝ) at hpartition
  rw [hexpl_eq, hweight] at hpartition
  nlinarith

/--
Representative agreement for any staged right sampler is at most one.
-/
theorem rightRepresentativePairSamplerOfStagedInter_representativePairAgreement_le_one
    {v : G.V}
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v) :
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
      ).representativePairAgreement ≤ 1 := by
  classical
  unfold RepresentativePairSampler.representativePairAgreement
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (rightInterPairWeightOfStagedSampler (G := G) (r := r) stage)
      (rightInterPairRepresentativeAgree rep))
    (le_of_eq
      (rightRepresentativePairSamplerOfStagedInter_pairWeight_sum_eq_one
        (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage))

/--
The staged lower-bound parameter is nonnegative once the representative agreement is sampled
from a probability distribution.
-/
theorem xi_nonneg_of_rightRepresentativePairAgreement_lower
    {v : G.V}
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (stage : RightInterStagedSampler (G := G) (r := r) v)
    {ξ : ℝ}
    (hpair :
      1 - ξ ≤
        (rightRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
          ).representativePairAgreement) :
    0 ≤ ξ := by
  have hle :
      (rightRepresentativePairSamplerOfStagedInter
        (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
        ).representativePairAgreement ≤ 1 :=
    rightRepresentativePairSamplerOfStagedInter_representativePairAgreement_le_one
      (G := G) (r := r) (v := v) rightDecoded rightVertexConsistency rep stage
  nlinarith

/--
Local right robust decoding from an ordinary Grassmann pair-agreement lower bound for the
right quotient-patch representative.
-/
theorem rightUniformGrassmann_robustDecode_local_of_pairAgreement
    {v : G.V} (hr : 2 ≤ r)
    (hdim :
      r ≤ Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))
    [Fintype (Module.Dual F2 (AffineLabelSpace 2 G.b))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 G.b))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Nonempty (RightObservationPatch (G := G) (r := r) v)]
    [∀ j (S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) j),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) S)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : ∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) r,
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) W)
    [∀ ell : Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2,
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList rep
          ({ell} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)))]
    (Bpair : Pairing (Module.Dual F2 (AffineLabelSpace 2 G.b)))
    (hBpair : Bpair.flip.Nondegenerate)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hgrass :
      1 - ξ ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep) :
    ∃ lam : AffineLabelSpace 2 G.b,
      (rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency v).representativeMissMass rep lam ≤
        GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r ξ := by
  classical
  have hgrass' :
      1 - ξ ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := r - 1) rep := by
    simpa [Nat.succ_sub_one] using hgrass
  rcases
      GrassmannAgreement.robustVertexwiseGrassmannDecode_F2_concrete_14
        (V := AffineLabelSpace 2 G.b)
        (r := r) hr hdim (ξ := ξ) hξ0 Bpair hBpair
        rep hgrass' with
    ⟨lam, hmass⟩
  refine ⟨lam, ?_⟩
  let evalSet :
      Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2) :=
    {GrassmannAgreement.dualEvalLinearF2 lam}
  let dSource : DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep evalSet) :=
    fun W => Classical.propDecidable _
  let dTarget : DecidablePred
      (GrassmannAgreement.grassmannPatchExplainedByList rep evalSet) :=
    inferInstance
  have hmassRadius :
      1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) ξ ≤
        @GrassmannAgreement.grassmannPatchExplainedMass F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b)) _ _ _ r _ rep evalSet dTarget := by
    have hraw :
        1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) ξ ≤
          @GrassmannAgreement.grassmannPatchExplainedMass F2
            (Module.Dual F2 (AffineLabelSpace 2 G.b)) _ _ _ r _ rep evalSet dSource := by
      exact le_trans hmass
        (le_of_eq
          (GrassmannAgreement.grassmannPatchExplainedMass_decidable_irrel rep evalSet _ dSource))
    exact
      @GrassmannAgreement.le_grassmannPatchExplainedMass_congr_family F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) _ _ _ r _
        rep rep evalSet rfl dSource dTarget
        (1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 (Nat.succ r - 1) ξ)
        hraw
  have hmassLocal :
      1 - GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r ξ ≤
        GrassmannAgreement.grassmannPatchExplainedMass rep
          ({GrassmannAgreement.dualEvalLinearF2 lam} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)) := by
    simpa [evalSet, Nat.succ_sub_one] using hmassRadius
  exact
    rightDecodedVertexObservation_representativeMissMass_le_of_grassmannPatchExplainedMass
      (G := G) (r := r) (v := v)
      rightDecoded rightVertexConsistency rep lam
      (ε := GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r ξ)
      hmassLocal

/--
Local right robust decoding from a staged right sampler whose representative agreement is bounded
by the native off-diagonal Grassmann pair agreement.
-/
theorem rightUniformGrassmann_robustDecode_local_of_stagedPairAgreement
    {v : G.V} (hr : 2 ≤ r)
    (hdim :
      r ≤ Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))
    [Fintype (Module.Dual F2 (AffineLabelSpace 2 G.b))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 G.b))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [∀ j (S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) j),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) S)]
    [Nonempty (RightIncomingIncidence (G := G) v)]
    [Nonempty (RightObservationPatch (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    [∀ ell : Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2,
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList rep
          ({ell} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)))]
    (stage : RightInterStagedSampler (G := G) (r := r) v)
    (Bpair : Pairing (Module.Dual F2 (AffineLabelSpace 2 G.b)))
    (hBpair : Bpair.flip.Nondegenerate)
    {ξ : ℝ}
    (hstage_le :
      (rightRepresentativePairSamplerOfStagedInter
        (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
        ).representativePairAgreement ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep)
    (hpair :
      1 - ξ ≤
        (rightRepresentativePairSamplerOfStagedInter
          (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
          ).representativePairAgreement) :
    ∃ lam : AffineLabelSpace 2 G.b,
      (rightDecodedVertexObservation (G := G) (r := r)
        rightDecoded rightVertexConsistency v).representativeMissMass rep lam ≤
        GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r ξ := by
  classical
  let S :=
    rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency rep stage
  have hξ0 : 0 ≤ ξ := by
    change 1 - ξ ≤ S.representativePairAgreement at hpair
    exact xi_nonneg_of_rightRepresentativePairAgreement_lower
      (G := G) (r := r) (v := v) rightDecoded rightVertexConsistency rep stage hpair
  have hgrass :
      1 - ξ ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep :=
    le_trans hpair hstage_le
  exact
    rightUniformGrassmann_robustDecode_local_of_pairAgreement
      (G := G) (r := r) (v := v) hr hdim
      rightDecoded rightVertexConsistency rep Bpair hBpair hξ0 hgrass

/--
Global right robust-decoding input for the staged decoded-split theorem, obtained from
per-vertex staged agreement comparisons with ordinary off-diagonal Grassmann pair agreement.
-/
theorem rightUniformGrassmann_robustDecode_global_of_stagedPairAgreement
    (hr : 2 ≤ r)
    (hdim :
      r ≤ Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))
    [Fintype (Module.Dual F2 (AffineLabelSpace 2 G.b))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 G.b))]
    [DecidableEq (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) r)]
    [∀ j (S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) j),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 G.b)) S)]
    [∀ v : G.V, Nonempty (RightIncomingIncidence (G := G) v)]
    [∀ v : G.V, Nonempty (RightObservationPatch (G := G) (r := r) v)]
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    [∀ v (ell : Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2),
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList (rightRep v)
          ({ell} :
            Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2)))]
    (rightStage : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v)
    (Bpair : Pairing (Module.Dual F2 (AffineLabelSpace 2 G.b)))
    (hBpair : Bpair.flip.Nondegenerate)
    (rightξ rightζ : G.V → ℝ)
    (hstage_le : ∀ v : G.V,
      (rightRepresentativePairSamplerOfStagedInter
        (G := G) (r := r) v rightDecoded rightVertexConsistency
        (rightRep v) (rightStage v)).representativePairAgreement ≤
        GrassmannAgreement.grassmannPairAgreement F2
          (Module.Dual F2 (AffineLabelSpace 2 G.b))
          (r := Nat.succ r - 2) (k := Nat.succ r - 1) (rightRep v)) :
    ∀ v : G.V,
      1 - (rightξ v + 2 * rightζ v) ≤
          (rightRepresentativePairSamplerOfStagedInter
            (G := G) (r := r) v rightDecoded rightVertexConsistency
            (rightRep v) (rightStage v)).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 G.b,
          (rightDecodedVertexObservation (G := G) (r := r)
            rightDecoded rightVertexConsistency v).representativeMissMass (rightRep v) lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase 14 r
              (rightξ v + 2 * rightζ v) := by
  intro v hpair
  have :
      ∀ ell : Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2,
        DecidablePred
          (GrassmannAgreement.grassmannPatchExplainedByList (rightRep v)
            ({ell} :
              Finset (Module.Dual F2 (AffineLabelSpace 2 G.b) →ₗ[F2] F2))) :=
    fun ell => inferInstance
  exact
    rightUniformGrassmann_robustDecode_local_of_stagedPairAgreement
      (G := G) (r := r) (v := v) hr hdim
      rightDecoded rightVertexConsistency (rightRep v) (rightStage v)
      Bpair hBpair (hstage_le v) hpair

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
