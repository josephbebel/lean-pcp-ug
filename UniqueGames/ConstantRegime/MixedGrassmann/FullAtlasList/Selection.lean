import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Value
import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.FinalOutputF2
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Defs

/-!
# Auxiliary full-atlas list-valued route interface

Local pair-list decoding does not produce a canonical singleton decoded map by
argmax.  The main route is therefore a list-valued full-atlas robust theorem.
This file records the intermediate list-decoded input, exposes the local
full-atlas candidate-list projections, and keeps the old singleton bridge only
as a conditional adapter for the existing final route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/--
A value controlled by a normalized list mass at a fixed threshold.

This packages the repeated pattern `value ≤ τ + (1 - τ) * mass` together with the
`τ < 1` side condition needed to normalize it.
-/
structure FixedThresholdMassBound (value τ : ℝ) where
  tau_lt_one : τ < 1
  mass : ℝ
  value_le : value ≤ τ + (1 - τ) * mass

namespace FixedThresholdMassBound

/-- The normalized demand corresponding to a fixed-threshold mass bound. -/
def demand {value τ : ℝ} (_bound : FixedThresholdMassBound value τ) : ℝ :=
  (value - τ) / (1 - τ)

/-- The normalized value deficit corresponding to a fixed-threshold mass bound. -/
def valueDeficit {value τ : ℝ} (_bound : FixedThresholdMassBound value τ) : ℝ :=
  (1 - value) / (1 - τ)

/-- The mass deficit corresponding to a fixed-threshold mass bound. -/
def massDeficit {value τ : ℝ} (bound : FixedThresholdMassBound value τ) : ℝ :=
  1 - bound.mass

/-- A fixed-threshold bound controls its normalized demand by its mass. -/
theorem demand_le_mass {value τ : ℝ} (bound : FixedThresholdMassBound value τ) :
    bound.demand ≤ bound.mass := by
  exact normalizedValueMinusTau_div_le_mass_of_le_tau_add
    bound.tau_lt_one bound.value_le

/--
Deficit form of the same scalar inversion: if `value ≤ τ + (1 - τ) * mass`,
then the mass deficit is at most the normalized value deficit.

This is the local-to-cover arithmetic used by the cover-style decoder route in
`notes/archive/notes/ConstantRegime/20260614b.md`.
-/
theorem massDeficit_le_valueDeficit {value τ : ℝ}
    (bound : FixedThresholdMassBound value τ) :
    bound.massDeficit ≤ bound.valueDeficit := by
  have hden_pos : 0 < 1 - τ := by
    linarith [bound.tau_lt_one]
  rw [massDeficit, valueDeficit]
  rw [le_div_iff₀ hden_pos]
  nlinarith [bound.value_le]

end FixedThresholdMassBound

/-- A value controlled by a normalized list mass at a bundled threshold. -/
structure ThresholdMassBound (value : ℝ) where
  tau : ℝ
  fixed : FixedThresholdMassBound value tau

namespace ThresholdMassBound

/-- The mass part of a bundled-threshold mass bound. -/
def mass {value : ℝ} (bound : ThresholdMassBound value) : ℝ :=
  bound.fixed.mass

/-- The normalized demand for a bundled-threshold mass bound. -/
def demand {value : ℝ} (bound : ThresholdMassBound value) : ℝ :=
  bound.fixed.demand

/-- The normalized value deficit for a bundled-threshold mass bound. -/
def valueDeficit {value : ℝ} (bound : ThresholdMassBound value) : ℝ :=
  bound.fixed.valueDeficit

/-- The mass deficit for a bundled-threshold mass bound. -/
def massDeficit {value : ℝ} (bound : ThresholdMassBound value) : ℝ :=
  bound.fixed.massDeficit

/-- The original unnormalized threshold/mass bound. -/
theorem value_le {value : ℝ} (bound : ThresholdMassBound value) :
    value ≤ bound.tau + (1 - bound.tau) * bound.mass :=
  bound.fixed.value_le

/-- A bundled-threshold bound controls its normalized demand by its mass. -/
theorem demand_le_mass {value : ℝ} (bound : ThresholdMassBound value) :
    bound.demand ≤ bound.mass :=
  bound.fixed.demand_le_mass

/-- A bundled-threshold bound controls its mass deficit by its normalized value deficit. -/
theorem massDeficit_le_valueDeficit {value : ℝ} (bound : ThresholdMassBound value) :
    bound.massDeficit ≤ bound.valueDeficit :=
  bound.fixed.massDeficit_le_valueDeficit

end ThresholdMassBound

/-- The left full-atlas candidate lists at one auxiliary left vertex. -/
def leftAuxiliaryFullAtlasListDecoded
    (lists : AuxiliaryPatchListDecoded G r) (u : G.U) :
    QuotientPatch 2 G.a r → Finset (SmallLabelSpace 2 r) :=
  fun patch =>
    lists (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch)

/-- The right full-atlas candidate lists at one auxiliary right vertex. -/
def rightAuxiliaryFullAtlasListDecoded
    (lists : AuxiliaryPatchListDecoded G r) (v : G.V) :
    QuotientPatch 2 G.b r → Finset (SmallLabelSpace 2 r) :=
  fun patch =>
    lists (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch)

/--
List-decoded auxiliary full-atlas data at one native labeling.

The list masses are deliberately separate from the eventual singleton masses.  They are the
honest output of the pair-list local decoder.  The final route should consume these lists through
a list-valued full-atlas robust theorem; the singleton contract below is retained only as a
conditional compatibility adapter for the older singleton endpoint.
-/
structure AuxiliaryFullAtlasListDecodedInput
    {Labeling : Type*} {K τP : ℝ}
    (leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ)
    (Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit)
    (ℓ : Labeling) where
  lists : AuxiliaryPatchListDecoded G r
  M : ℕ
  M_pos : 0 < M
  list_nonempty : ∀ patch, (lists patch).Nonempty
  card_le : ∀ patch, (lists patch).card ≤ M
  projection : FixedThresholdMassBound (projectionValue ℓ) τP
  leftInter : ThresholdMassBound (Split.leftInterConsistencyValue ℓ)
  leftFiber : ThresholdMassBound (Split.leftFiberConsistencyValue ℓ)
  rightInter : ThresholdMassBound (Split.rightInterConsistencyValue ℓ)
  rightFiber : ThresholdMassBound (Split.rightFiberConsistencyValue ℓ)

namespace AuxiliaryFullAtlasListDecodedInput

variable {Labeling : Type*} {K τP : ℝ}
variable {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
variable {Split :
  (mixedGrassmannUGChosenWeights K
    leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
variable {ℓ : Labeling}

/-- Candidate-list contract for the left full atlas at one auxiliary left vertex. -/
def leftFullAtlasPatchCandidateLists
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (u : G.U) :
    FullAtlasPatchCandidateLists G.a r input.M where
  lists := leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) input.lists u
  M_pos := input.M_pos
  nonempty := by
    intro patch
    exact input.list_nonempty
      (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch)
  card_le := by
    intro patch
    exact input.card_le
      (auxiliaryLeftPatchVertex (G := G) (r := r) (u := u) patch)

/-- Candidate-list contract for the right full atlas at one auxiliary right vertex. -/
def rightFullAtlasPatchCandidateLists
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (v : G.V) :
    FullAtlasPatchCandidateLists G.b r input.M where
  lists := rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) input.lists v
  M_pos := input.M_pos
  nonempty := by
    intro patch
    exact input.list_nonempty
      (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch)
  card_le := by
    intro patch
    exact input.card_le
      (auxiliaryRightPatchVertex (G := G) (r := r) (v := v) patch)

/-- Normalized projection demand that a singleton selection must cover. -/
def projectionDemand
    (_input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) : ℝ :=
  _input.projection.demand

/-- Normalized left-inter demand that a singleton selection must cover. -/
def leftInterDemand
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) : ℝ :=
  input.leftInter.demand

/-- Normalized left-fiber demand that a singleton selection must cover. -/
def leftFiberDemand
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) : ℝ :=
  input.leftFiber.demand

/-- Normalized right-inter demand that a singleton selection must cover. -/
def rightInterDemand
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) : ℝ :=
  input.rightInter.demand

/-- Normalized right-fiber demand that a singleton selection must cover. -/
def rightFiberDemand
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) : ℝ :=
  input.rightFiber.demand

theorem projectionDemand_le_listMass
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) :
    input.projectionDemand ≤ input.projection.mass := by
  exact input.projection.demand_le_mass

theorem leftInterDemand_le_listMass
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) :
    input.leftInterDemand ≤ input.leftInter.mass := by
  exact input.leftInter.demand_le_mass

theorem leftFiberDemand_le_listMass
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) :
    input.leftFiberDemand ≤ input.leftFiber.mass := by
  exact input.leftFiber.demand_le_mass

theorem rightInterDemand_le_listMass
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) :
    input.rightInterDemand ≤ input.rightInter.mass := by
  exact input.rightInter.demand_le_mass

theorem rightFiberDemand_le_listMass
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) :
    input.rightFiberDemand ≤ input.rightFiber.mass := by
  exact input.rightFiber.demand_le_mass

end AuxiliaryFullAtlasListDecodedInput

/--
Conditional legacy list-to-singleton selection surface.

This is not intended to be proved from `AuxiliaryFullAtlasListDecodedInput` alone.  It requires a
singleton decoded value chosen from each local candidate list, plus enough agreement from that
selected map to absorb the four local list-threshold losses and the projection list-compatible
mass.  The main route is list-valued robust decoding.
-/
structure FullAtlasListToSingletonSelection
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ) where
  decoded : AuxiliaryPatchDecoded G r
  selected_mem : ∀ patch, decoded patch ∈ input.lists patch
  projectionListMass_le_singleton :
    input.projection.mass ≤
      CompatibleEdgeMass.weightedMass
        (uniformEdgeWeight (G := G) (r := r))
        (singletonProjectionCompatible
          (auxiliaryProjectionLeftDecoded (G := G) (r := r) decoded)
          (auxiliaryProjectionRightDecoded (G := G) (r := r) decoded))
  leftRep : G.U → QuotientObservationDualRepresentative G.a r
  leftInput : ∀ u : G.U,
    FullAtlasRobustEndpointInput G.a r
      (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
      (leftRep u)
  rightRep : G.V → QuotientObservationDualRepresentative G.b r
  rightInput : ∀ v : G.V,
    FullAtlasRobustEndpointInput G.b r
      (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
      (rightRep v)
  leftInterListBound :
    input.leftInter.tau + (1 - input.leftInter.tau) * input.leftInter.mass ≤
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          fullAtlasInterPairAgreement
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u))
  leftFiberListBound :
    input.leftFiber.tau + (1 - input.leftFiber.tau) * input.leftFiber.mass ≤
      CompatibleEdgeMass.weightedValue
        (fun u : G.U => uniformObservationWeight u)
        (fun u =>
          fullAtlasCanonicalFiberAgreement
            (leftAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded u)
            (leftRep u))
  rightInterListBound :
    input.rightInter.tau + (1 - input.rightInter.tau) * input.rightInter.mass ≤
      CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          fullAtlasInterPairAgreement
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v))
  rightFiberListBound :
    input.rightFiber.tau + (1 - input.rightFiber.tau) * input.rightFiber.mass ≤
      CompatibleEdgeMass.weightedValue
        (rightVertexEdgeMarginalWeight (G := G) (r := r))
        (fun v =>
          fullAtlasCanonicalFiberAgreement
            (rightAuxiliaryFullAtlasDecoded (G := G) (r := r) decoded v)
            (rightRep v))
  KLeft : ℝ
  KRight : ℝ
  hαLi0 : 0 < Split.αLi
  hαLf0 : 0 < Split.αLf
  hαRi0 : 0 < Split.αRi
  hαRf0 : 0 < Split.αRf
  hleftK :
    max
      (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) / Split.αLi)
      ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) + 1) / Split.αLf) ≤
        KLeft
  hrightK :
    max
      (GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) / Split.αRi)
      ((2 * GrassmannAgreement.robustGrassmannConstantF2WithBase 14
          (Nat.succ r - 1) + 1) / Split.αRf) ≤
        KRight
  hleftInter1 : Split.leftInterConsistencyValue ℓ ≤ 1
  hleftFiber1 : Split.leftFiberConsistencyValue ℓ ≤ 1
  hrightInter1 : Split.rightInterConsistencyValue ℓ ≤ 1
  hrightFiber1 : Split.rightFiberConsistencyValue ℓ ≤ 1
  hKLeft :
    (Fintype.card (QuotientPatch 2 G.a r) : ℝ) * KLeft ≤ K
  hKRight : KRight ≤ K

/--
Once the list-to-singleton selection theorem is supplied, the existing canonical decoded-split
input follows without any argmax or plurality assumption.
-/
def auxiliaryFullAtlasCanonicalDecodedSplitInput_of_listDecodedInput
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (hSelect : FullAtlasListToSingletonSelection (G := G) (r := r) input) :
    AuxiliaryFullAtlasCanonicalDecodedSplitInput (G := G) (r := r)
      leftConsistencyValue rightConsistencyValue projectionValue
      (K := K) (τP := τP) Split ℓ := by
  refine
    { decoded := hSelect.decoded
      hprojection := ?_
      leftRep := hSelect.leftRep
      leftInput := hSelect.leftInput
      rightRep := hSelect.rightRep
      rightInput := hSelect.rightInput
      leftInterValue := le_trans input.leftInter.value_le hSelect.leftInterListBound
      leftFiberValue := le_trans input.leftFiber.value_le hSelect.leftFiberListBound
      rightInterValue := le_trans input.rightInter.value_le hSelect.rightInterListBound
      rightFiberValue := le_trans input.rightFiber.value_le hSelect.rightFiberListBound
      KLeft := hSelect.KLeft
      KRight := hSelect.KRight
      hαLi0 := hSelect.hαLi0
      hαLf0 := hSelect.hαLf0
      hαRi0 := hSelect.hαRi0
      hαRf0 := hSelect.hαRf0
      hleftK := hSelect.hleftK
      hrightK := hSelect.hrightK
      hleftInter1 := hSelect.hleftInter1
      hleftFiber1 := hSelect.hleftFiber1
      hrightInter1 := hSelect.hrightInter1
      hrightFiber1 := hSelect.hrightFiber1
      hKLeft := hSelect.hKLeft
      hKRight := hSelect.hKRight }
  have hcoef : 0 ≤ 1 - τP := by
    linarith [input.projection.tau_lt_one]
  have hmul :
      (1 - τP) * input.projection.mass ≤
        (1 - τP) *
          CompatibleEdgeMass.weightedMass
            (uniformEdgeWeight (G := G) (r := r))
            (singletonProjectionCompatible
              (auxiliaryProjectionLeftDecoded (G := G) (r := r) hSelect.decoded)
              (auxiliaryProjectionRightDecoded (G := G) (r := r) hSelect.decoded)) :=
    mul_le_mul_of_nonneg_left hSelect.projectionListMass_le_singleton hcoef
  linarith [input.projection.value_le, hmul]

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
