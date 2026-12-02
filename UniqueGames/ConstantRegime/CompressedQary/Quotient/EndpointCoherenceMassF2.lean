import UniqueGames.ConstantRegime.CompressedQary.Quotient.RepresentativeAggregationF2

/-!
# Endpoint-coherence weighted mass lemmas

This file keeps the endpoint-coherence probability algebra independent of the full-atlas
geometry.  The intended downstream use is to instantiate the named events with full-atlas
endpoint incoherence, inter-pair disagreement, and representative disagreement without exposing
large endpoint-projection lambdas in public theorem statements.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace CompatibleEdgeMass

theorem weightedMass_eq_of_iff
    {E : Type*} [Fintype E] (w : E → NNReal)
    (event₁ event₂ : E → Prop)
    [DecidablePred event₁] [DecidablePred event₂]
    (heq : ∀ e, event₁ e ↔ event₂ e) :
    weightedMass w event₁ = weightedMass w event₂ := by
  classical
  unfold weightedMass weightedValue
  apply Finset.sum_congr rfl
  intro e _
  by_cases h₁ : event₁ e
  · have h₂ : event₂ e := (heq e).1 h₁
    simp [h₁, h₂]
  · have h₂ : ¬ event₂ e := by
      intro h₂
      exact h₁ ((heq e).2 h₂)
    simp [h₁, h₂]

theorem weightedMass_compl_le_of_one_sub_le
    {E : Type*} [Fintype E] (w : E → NNReal)
    (good : E → Prop) [DecidablePred good]
    {ε : ℝ}
    (hweight : (∑ e : E, (w e : ℝ)) = 1)
    (hgood : 1 - ε ≤ weightedMass w good) :
    weightedMass w (fun e => ¬ good e) ≤ ε := by
  classical
  have hpartition := weightedMass_add_compl w good
  nlinarith

theorem one_sub_le_weightedMass_of_compl_le
    {E : Type*} [Fintype E] (w : E → NNReal)
    (good : E → Prop) [DecidablePred good]
    {ε : ℝ}
    (hweight : (∑ e : E, (w e : ℝ)) = 1)
    (hbad : weightedMass w (fun e => ¬ good e) ≤ ε) :
    1 - ε ≤ weightedMass w good := by
  classical
  have hpartition := weightedMass_add_compl w good
  nlinarith

theorem weightedMass_named_compl_le_of_one_sub_le
    {E : Type*} [Fintype E] (w : E → NNReal)
    (good bad : E → Prop)
    [DecidablePred good] [DecidablePred bad]
    {ε : ℝ}
    (hbad_iff : ∀ e, bad e ↔ ¬ good e)
    (hweight : (∑ e : E, (w e : ℝ)) = 1)
    (hgood : 1 - ε ≤ weightedMass w good) :
    weightedMass w bad ≤ ε := by
  classical
  have hcompl : weightedMass w (fun e => ¬ good e) ≤ ε :=
    weightedMass_compl_le_of_one_sub_le w good hweight hgood
  have hbad_eq :
      weightedMass w bad = weightedMass w (fun e => ¬ good e) :=
    weightedMass_eq_of_iff w bad (fun e => ¬ good e) hbad_iff
  rw [hbad_eq]
  exact hcompl

theorem one_sub_le_weightedMass_of_named_compl_le
    {E : Type*} [Fintype E] (w : E → NNReal)
    (good bad : E → Prop)
    [DecidablePred good] [DecidablePred bad]
    {ε : ℝ}
    (hbad_iff : ∀ e, bad e ↔ ¬ good e)
    (hweight : (∑ e : E, (w e : ℝ)) = 1)
    (hbad : weightedMass w bad ≤ ε) :
    1 - ε ≤ weightedMass w good := by
  classical
  have hbad_eq :
      weightedMass w bad = weightedMass w (fun e => ¬ good e) :=
    weightedMass_eq_of_iff w bad (fun e => ¬ good e) hbad_iff
  rw [hbad_eq] at hbad
  exact one_sub_le_weightedMass_of_compl_le w good hweight hbad

theorem weightedMass_le_add_two_mul_of_union_three
    {a b c d ξ ζ : ℝ}
    (hunion : a ≤ b + c + d)
    (hb : b ≤ ζ) (hc : c ≤ ζ) (hd : d ≤ ξ) :
    a ≤ ξ + 2 * ζ := by
  nlinarith

/--
Endpoint-coherence union bound.

All events are named explicitly.  This avoids expensive downstream theorem statements with
large inline endpoint-projection lambdas and keeps decidable-instance comparisons local.
-/
theorem weightedMass_good_ge_of_bad_cover_three
    {E : Type*} [Fintype E] (w : E → NNReal)
    (good repBad leftBad rightBad interGood interBad : E → Prop)
    [DecidablePred good] [DecidablePred repBad]
    [DecidablePred leftBad] [DecidablePred rightBad]
    [DecidablePred interGood] [DecidablePred interBad]
    {ξ ζ : ℝ}
    (hweight : (∑ e : E, (w e : ℝ)) = 1)
    (hrepBad_iff : ∀ e, repBad e ↔ ¬ good e)
    (hinterBad_iff : ∀ e, interBad e ↔ ¬ interGood e)
    (hcover : ∀ e, repBad e → leftBad e ∨ rightBad e ∨ interBad e)
    (hleft : weightedMass w leftBad ≤ ζ)
    (hright : weightedMass w rightBad ≤ ζ)
    (hinter : 1 - ξ ≤ weightedMass w interGood) :
    1 - (ξ + 2 * ζ) ≤ weightedMass w good := by
  classical
  have hinterBad : weightedMass w interBad ≤ ξ :=
    weightedMass_named_compl_le_of_one_sub_le
      w interGood interBad hinterBad_iff hweight hinter
  have hrepBad : weightedMass w repBad ≤ ξ + 2 * ζ := by
    have hunion :=
      weightedMass_le_add_three_of_subset_union
        w repBad leftBad rightBad interBad hcover
    exact weightedMass_le_add_two_mul_of_union_three
      hunion hleft hright hinterBad
  exact one_sub_le_weightedMass_of_named_compl_le
    w good repBad hrepBad_iff hweight hrepBad

theorem weightedMass_good_ge_of_bad_cover_three_eq_badMass
    {E : Type*} [Fintype E] (w : E → NNReal)
    (good repBad leftBad rightBad interGood interBad : E → Prop)
    [DecidablePred good] [DecidablePred repBad]
    [DecidablePred leftBad] [DecidablePred rightBad]
    [DecidablePred interGood] [DecidablePred interBad]
    {ξ ζ badMass : ℝ}
    (hweight : (∑ e : E, (w e : ℝ)) = 1)
    (hrepBad_iff : ∀ e, repBad e ↔ ¬ good e)
    (hinterBad_iff : ∀ e, interBad e ↔ ¬ interGood e)
    (hcover : ∀ e, repBad e → leftBad e ∨ rightBad e ∨ interBad e)
    (hleftEq : weightedMass w leftBad = badMass)
    (hrightEq : weightedMass w rightBad = badMass)
    (hbad : badMass ≤ ζ)
    (hinter : 1 - ξ ≤ weightedMass w interGood) :
    1 - (ξ + 2 * ζ) ≤ weightedMass w good := by
  classical
  have hleft : weightedMass w leftBad ≤ ζ := by
    rw [hleftEq]
    exact hbad
  have hright : weightedMass w rightBad ≤ ζ := by
    rw [hrightEq]
    exact hbad
  exact weightedMass_good_ge_of_bad_cover_three
    w good repBad leftBad rightBad interGood interBad
    hweight hrepBad_iff hinterBad_iff hcover hleft hright hinter

/--
An abstract finite sampler with two endpoint projections onto the same patch space.

The important fields are the left and right marginal laws.  Downstream full-atlas code can prove
those laws once from its concrete off-diagonal sampler, then all endpoint-coherence algebra below
uses only this small interface.
-/
structure TwoEndpointMassSampler where
  Patch : Type*
  Pair : Type*
  patchFintype : Fintype Patch
  pairFintype : Fintype Pair
  patchWeight : Patch → NNReal
  pairWeight : Pair → NNReal
  left : Pair → Patch
  right : Pair → Patch
  patchWeight_sum :
    ((@Finset.univ Patch patchFintype).sum fun patch => (patchWeight patch : ℝ)) = 1
  pairWeight_sum :
    ((@Finset.univ Pair pairFintype).sum fun pair => (pairWeight pair : ℝ)) = 1
  left_marginal :
    ∀ (event : Patch → Prop) [DecidablePred event],
      @weightedMass Pair pairFintype pairWeight (fun pair => event (left pair)) _ =
        @weightedMass Patch patchFintype patchWeight event _
  right_marginal :
    ∀ (event : Patch → Prop) [DecidablePred event],
      @weightedMass Pair pairFintype pairWeight (fun pair => event (right pair)) _ =
        @weightedMass Patch patchFintype patchWeight event _

namespace TwoEndpointMassSampler

def patchMass (S : TwoEndpointMassSampler)
    (event : S.Patch → Prop) [DecidablePred event] : ℝ :=
  @weightedMass S.Patch S.patchFintype S.patchWeight event _

def pairMass (S : TwoEndpointMassSampler)
    (event : S.Pair → Prop) [DecidablePred event] : ℝ :=
  @weightedMass S.Pair S.pairFintype S.pairWeight event _

def leftEndpointMass (S : TwoEndpointMassSampler)
    (event : S.Patch → Prop) [DecidablePred event] : ℝ :=
  @weightedMass S.Pair S.pairFintype S.pairWeight (fun pair => event (S.left pair)) _

def rightEndpointMass (S : TwoEndpointMassSampler)
    (event : S.Patch → Prop) [DecidablePred event] : ℝ :=
  @weightedMass S.Pair S.pairFintype S.pairWeight (fun pair => event (S.right pair)) _

theorem leftEndpointMass_eq_patchMass
    (S : TwoEndpointMassSampler)
    (event : S.Patch → Prop) [DecidablePred event] :
    S.leftEndpointMass event = S.patchMass event := by
  exact S.left_marginal event

theorem rightEndpointMass_eq_patchMass
    (S : TwoEndpointMassSampler)
    (event : S.Patch → Prop) [DecidablePred event] :
    S.rightEndpointMass event = S.patchMass event := by
  exact S.right_marginal event

end TwoEndpointMassSampler

/--
Endpoint coherence data over a two-endpoint sampler.

The structure names the three predicates and stores their decidability instances.  This keeps
large concrete endpoint predicates out of theorem headers and prevents downstream proofs from
re-synthesizing expensive `DecidablePred` terms at every union-bound step.
-/
structure TwoEndpointCoherenceSystem (S : TwoEndpointMassSampler) where
  patchGood : S.Patch → Prop
  interGood : S.Pair → Prop
  representativeGood : S.Pair → Prop
  patchGoodDecidable : DecidablePred patchGood
  interGoodDecidable : DecidablePred interGood
  representativeGoodDecidable : DecidablePred representativeGood
  point :
    ∀ pair,
      patchGood (S.left pair) →
      patchGood (S.right pair) →
      interGood pair →
      representativeGood pair

namespace TwoEndpointCoherenceSystem

variable {S : TwoEndpointMassSampler}

def patchAgreementMass (C : TwoEndpointCoherenceSystem S) : ℝ := by
  classical
  letI : DecidablePred C.patchGood := C.patchGoodDecidable
  exact S.patchMass C.patchGood

def patchBadMass (C : TwoEndpointCoherenceSystem S) : ℝ := by
  classical
  letI : DecidablePred C.patchGood := C.patchGoodDecidable
  exact S.patchMass (fun patch => ¬ C.patchGood patch)

def leftBadMass (C : TwoEndpointCoherenceSystem S) : ℝ := by
  classical
  letI : DecidablePred C.patchGood := C.patchGoodDecidable
  exact S.leftEndpointMass (fun patch => ¬ C.patchGood patch)

def rightBadMass (C : TwoEndpointCoherenceSystem S) : ℝ := by
  classical
  letI : DecidablePred C.patchGood := C.patchGoodDecidable
  exact S.rightEndpointMass (fun patch => ¬ C.patchGood patch)

def interAgreementMass (C : TwoEndpointCoherenceSystem S) : ℝ := by
  classical
  letI : DecidablePred C.interGood := C.interGoodDecidable
  exact S.pairMass C.interGood

def representativeAgreementMass (C : TwoEndpointCoherenceSystem S) : ℝ := by
  classical
  letI : DecidablePred C.representativeGood := C.representativeGoodDecidable
  exact S.pairMass C.representativeGood

theorem patchBadMass_le_of_patchAgreementMass_ge
    (C : TwoEndpointCoherenceSystem S) {ζ : ℝ}
    (hpatch : 1 - ζ ≤ C.patchAgreementMass) :
    C.patchBadMass ≤ ζ := by
  classical
  let : Fintype S.Patch := S.patchFintype
  let : DecidablePred C.patchGood := C.patchGoodDecidable
  unfold patchAgreementMass patchBadMass TwoEndpointMassSampler.patchMass at *
  exact weightedMass_compl_le_of_one_sub_le
    S.patchWeight C.patchGood S.patchWeight_sum hpatch

theorem leftBadMass_eq_patchBadMass
    (C : TwoEndpointCoherenceSystem S) :
    C.leftBadMass = C.patchBadMass := by
  classical
  let : DecidablePred C.patchGood := C.patchGoodDecidable
  unfold leftBadMass patchBadMass TwoEndpointMassSampler.leftEndpointMass
    TwoEndpointMassSampler.patchMass
  exact S.left_marginal (fun patch => ¬ C.patchGood patch)

theorem rightBadMass_eq_patchBadMass
    (C : TwoEndpointCoherenceSystem S) :
    C.rightBadMass = C.patchBadMass := by
  classical
  let : DecidablePred C.patchGood := C.patchGoodDecidable
  unfold rightBadMass patchBadMass TwoEndpointMassSampler.rightEndpointMass
    TwoEndpointMassSampler.patchMass
  exact S.right_marginal (fun patch => ¬ C.patchGood patch)

theorem representativeAgreementMass_ge_of_endpointCoherence
    (C : TwoEndpointCoherenceSystem S)
    {ξ ζ : ℝ}
    (hinter : 1 - ξ ≤ C.interAgreementMass)
    (hpatch : 1 - ζ ≤ C.patchAgreementMass) :
    1 - (ξ + 2 * ζ) ≤ C.representativeAgreementMass := by
  classical
  let : Fintype S.Pair := S.pairFintype
  let : DecidablePred C.patchGood := C.patchGoodDecidable
  let : DecidablePred C.interGood := C.interGoodDecidable
  let : DecidablePred C.representativeGood := C.representativeGoodDecidable
  have hpatchBad : C.patchBadMass ≤ ζ :=
    C.patchBadMass_le_of_patchAgreementMass_ge hpatch
  have hleft : C.leftBadMass ≤ ζ := by
    rw [C.leftBadMass_eq_patchBadMass]
    exact hpatchBad
  have hright : C.rightBadMass ≤ ζ := by
    rw [C.rightBadMass_eq_patchBadMass]
    exact hpatchBad
  have hleftRaw :
      @weightedMass S.Pair S.pairFintype S.pairWeight
          (fun pair => ¬ C.patchGood (S.left pair)) _ ≤ ζ := by
    change C.leftBadMass ≤ ζ
    exact hleft
  have hrightRaw :
      @weightedMass S.Pair S.pairFintype S.pairWeight
          (fun pair => ¬ C.patchGood (S.right pair)) _ ≤ ζ := by
    change C.rightBadMass ≤ ζ
    exact hright
  have hinterRaw :
      1 - ξ ≤ @weightedMass S.Pair S.pairFintype S.pairWeight C.interGood _ := by
    change 1 - ξ ≤ C.interAgreementMass at hinter
    exact hinter
  have hmain :
      1 - (ξ + 2 * ζ) ≤
        @weightedMass S.Pair S.pairFintype S.pairWeight C.representativeGood _ :=
    weightedMass_good_ge_of_bad_cover_three
      (w := S.pairWeight)
      (good := C.representativeGood)
      (repBad := fun pair => ¬ C.representativeGood pair)
      (leftBad := fun pair => ¬ C.patchGood (S.left pair))
      (rightBad := fun pair => ¬ C.patchGood (S.right pair))
      (interGood := C.interGood)
      (interBad := fun pair => ¬ C.interGood pair)
      S.pairWeight_sum
      (by intro pair; rfl)
      (by intro pair; rfl)
      (by
        intro pair hrepBad
        by_cases hleftGood : C.patchGood (S.left pair)
        · by_cases hrightGood : C.patchGood (S.right pair)
          · by_cases hinterGood : C.interGood pair
            · exact False.elim (hrepBad (C.point pair hleftGood hrightGood hinterGood))
            · exact Or.inr (Or.inr hinterGood)
          · exact Or.inr (Or.inl hrightGood)
        · exact Or.inl hleftGood)
      hleftRaw hrightRaw hinterRaw
  change 1 - (ξ + 2 * ζ) ≤ C.representativeAgreementMass
  exact hmain

end TwoEndpointCoherenceSystem

end CompatibleEdgeMass

end

end UniqueGames.ConstantRegime
