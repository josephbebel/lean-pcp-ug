import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.RestrictionLocalSoundnessF2

/-!
# Aggregate soundness for repaired common-restriction values

This module averages the edge-dependent local pair-list bounds without replacing the common-label
cardinality or local threshold by a premature uniform majorant.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_auxiliaryCommonRestrictionAggregateSoundness :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_auxiliaryCommonRestrictionAggregateSoundness : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- The two left restricted tables have a common score-decoded functional. -/
def auxiliaryLeftCommonScoreDecodeCompatible
    (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryLeftConsistencyBaseEdge G r) : Prop :=
  ∃ a : AuxiliaryLeftCommonLabel e,
    a ∈ localQuotientScoreDecode (q := 2)
      (auxiliaryLeftCommonLabelEquiv e) L κ
      (auxiliaryLeftCommonSrcTable e ℓ) ∧
    a ∈ localQuotientScoreDecode (q := 2)
      (auxiliaryLeftCommonLabelEquiv e) L κ
      (auxiliaryLeftCommonTgtTable e ℓ)

/-- The two right restricted tables have a common score-decoded functional. -/
def auxiliaryRightCommonScoreDecodeCompatible
    (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryRightConsistencyBaseEdge G r) : Prop :=
  ∃ a : AuxiliaryRightCommonLabel e,
    a ∈ localQuotientScoreDecode (q := 2)
      (auxiliaryRightCommonLabelEquiv e) L κ
      (auxiliaryRightCommonSrcTable e ℓ) ∧
    a ∈ localQuotientScoreDecode (q := 2)
      (auxiliaryRightCommonLabelEquiv e) L κ
      (auxiliaryRightCommonTgtTable e ℓ)

/-- Base-weighted mass of left edges whose restricted endpoint tables have a common
score-decoded functional. -/
def auxiliaryLeftCommonScoreCompatibleMass
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass baseWeight
    (auxiliaryLeftCommonScoreDecodeCompatible L κ ℓ)

/-- Base-weighted mass of right edges whose restricted endpoint tables have a common
score-decoded functional. -/
def auxiliaryRightCommonScoreCompatibleMass
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass baseWeight
    (auxiliaryRightCommonScoreDecodeCompatible L κ ℓ)

/-- Edge-dependent left local pair-list soundness majorant. -/
def auxiliaryLeftCommonLocalSoundnessMajorant
    (ρ : ℝ) (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryLeftConsistencyBaseEdge G r) : ℝ :=
  auxiliaryCommonRestrictionLocalThreshold
      (Fintype.card (AuxiliaryLeftCommonLabel e)) ρ L κ +
    (1 - auxiliaryCommonRestrictionLocalThreshold
      (Fintype.card (AuxiliaryLeftCommonLabel e)) ρ L κ) *
      if auxiliaryLeftCommonScoreDecodeCompatible L κ ℓ e then 1 else 0

/-- Edge-dependent right local pair-list soundness majorant. -/
def auxiliaryRightCommonLocalSoundnessMajorant
    (ρ : ℝ) (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryRightConsistencyBaseEdge G r) : ℝ :=
  auxiliaryCommonRestrictionLocalThreshold
      (Fintype.card (AuxiliaryRightCommonLabel e)) ρ L κ +
    (1 - auxiliaryCommonRestrictionLocalThreshold
      (Fintype.card (AuxiliaryRightCommonLabel e)) ρ L κ) *
      if auxiliaryRightCommonScoreDecodeCompatible L κ ℓ e then 1 else 0

/-- The exact base-weighted aggregate of the left local soundness majorants. -/
def auxiliaryLeftCommonAggregateSoundnessMajorant
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (ρ : ℝ) (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
    (baseWeight e : ℝ) * auxiliaryLeftCommonLocalSoundnessMajorant ρ L κ ℓ e

/-- The exact base-weighted aggregate of the right local soundness majorants. -/
def auxiliaryRightCommonAggregateSoundnessMajorant
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (ρ : ℝ) (L : ℕ) (κ : ℝ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  ∑ e : AuxiliaryRightConsistencyBaseEdge G r,
    (baseWeight e : ℝ) * auxiliaryRightCommonLocalSoundnessMajorant ρ L κ ℓ e

/-- **Aggregate repaired left soundness.**  The left value is bounded by the exact average of its
edge-dependent pair-list majorants. -/
theorem auxiliaryLeftCommonRestrictionValue_le_aggregateSoundnessMajorant
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftCommonRestrictionValue baseWeight ρ ℓ ≤
      auxiliaryLeftCommonAggregateSoundnessMajorant baseWeight ρ L κ ℓ := by
  classical
  unfold auxiliaryLeftCommonRestrictionValue
    auxiliaryLeftCommonAggregateSoundnessMajorant
  apply Finset.sum_le_sum
  intro e _he
  apply mul_le_mul_of_nonneg_left
  · unfold auxiliaryLeftCommonLocalSoundnessMajorant
      auxiliaryLeftCommonScoreDecodeCompatible
    convert auxiliaryLeftCommonRestrictionLocalValue_le_tau_add_scoreDecodeCompatible
      e hρ L hκ ℓ using 1; simp
  · positivity

/-- **Aggregate repaired right soundness.**  The right value is bounded by the exact average of
its edge-dependent pair-list majorants. -/
theorem auxiliaryRightCommonRestrictionValue_le_aggregateSoundnessMajorant
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightCommonRestrictionValue baseWeight ρ ℓ ≤
      auxiliaryRightCommonAggregateSoundnessMajorant baseWeight ρ L κ ℓ := by
  classical
  unfold auxiliaryRightCommonRestrictionValue
    auxiliaryRightCommonAggregateSoundnessMajorant
  apply Finset.sum_le_sum
  intro e _he
  apply mul_le_mul_of_nonneg_left
  · unfold auxiliaryRightCommonLocalSoundnessMajorant
      auxiliaryRightCommonScoreDecodeCompatible
    convert auxiliaryRightCommonRestrictionLocalValue_le_tau_add_scoreDecodeCompatible
      e hρ L hκ ℓ using 1; simp
  · positivity

/-- Uniform-threshold left endpoint obtained from the exact varying-threshold aggregate.  The
compatibility event remains the genuine common-functional event; this theorem makes no patch-list
or cover-agreement claim. -/
theorem auxiliaryLeftCommonRestrictionValue_le_tau_add_scoreCompatibleMass
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (τ : ℝ)
    (hthreshold : ∀ e : AuxiliaryLeftConsistencyBaseEdge G r,
      auxiliaryCommonRestrictionLocalThreshold
        (Fintype.card (AuxiliaryLeftCommonLabel e)) ρ L κ ≤ τ) :
    auxiliaryLeftCommonRestrictionValue baseWeight ρ ℓ ≤
      τ + (1 - τ) *
        auxiliaryLeftCommonScoreCompatibleMass baseWeight L κ ℓ := by
  classical
  unfold auxiliaryLeftCommonRestrictionValue
    auxiliaryLeftCommonScoreCompatibleMass
  apply CompatibleEdgeMass.compressedValue_le_tau_add_compatibleDecodedMass
    baseWeight
    (fun e => auxiliaryLeftCommonRestrictionLocalValue e ρ ℓ)
    (auxiliaryLeftCommonScoreDecodeCompatible L κ ℓ)
    hbase
  intro e
  let localτ := auxiliaryCommonRestrictionLocalThreshold
    (Fintype.card (AuxiliaryLeftCommonLabel e)) ρ L κ
  calc
    auxiliaryLeftCommonRestrictionLocalValue e ρ ℓ ≤
        localτ + (1 - localτ) *
          (if auxiliaryLeftCommonScoreDecodeCompatible L κ ℓ e then 1 else 0) := by
      have hlocal :=
        auxiliaryLeftCommonRestrictionLocalValue_le_tau_add_scoreDecodeCompatible
          e hρ L hκ ℓ
      by_cases h :
          ∃ a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryLeftCommonLabelEquiv e) L κ
              (auxiliaryLeftCommonSrcTable e ℓ),
            a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryLeftCommonLabelEquiv e) L κ
              (auxiliaryLeftCommonTgtTable e ℓ)
      · simpa [localτ, auxiliaryLeftCommonScoreDecodeCompatible, h] using hlocal
      · simpa [localτ, auxiliaryLeftCommonScoreDecodeCompatible, h] using hlocal
    _ ≤ τ + (1 - τ) *
          (if auxiliaryLeftCommonScoreDecodeCompatible L κ ℓ e then 1 else 0) := by
      by_cases h : auxiliaryLeftCommonScoreDecodeCompatible L κ ℓ e <;>
        simp [h, localτ, hthreshold e]

/-- Uniform-threshold right endpoint obtained from the exact varying-threshold aggregate. -/
theorem auxiliaryRightCommonRestrictionValue_le_tau_add_scoreCompatibleMass
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (τ : ℝ)
    (hthreshold : ∀ e : AuxiliaryRightConsistencyBaseEdge G r,
      auxiliaryCommonRestrictionLocalThreshold
        (Fintype.card (AuxiliaryRightCommonLabel e)) ρ L κ ≤ τ) :
    auxiliaryRightCommonRestrictionValue baseWeight ρ ℓ ≤
      τ + (1 - τ) *
        auxiliaryRightCommonScoreCompatibleMass baseWeight L κ ℓ := by
  classical
  unfold auxiliaryRightCommonRestrictionValue
    auxiliaryRightCommonScoreCompatibleMass
  apply CompatibleEdgeMass.compressedValue_le_tau_add_compatibleDecodedMass
    baseWeight
    (fun e => auxiliaryRightCommonRestrictionLocalValue e ρ ℓ)
    (auxiliaryRightCommonScoreDecodeCompatible L κ ℓ)
    hbase
  intro e
  let localτ := auxiliaryCommonRestrictionLocalThreshold
    (Fintype.card (AuxiliaryRightCommonLabel e)) ρ L κ
  calc
    auxiliaryRightCommonRestrictionLocalValue e ρ ℓ ≤
        localτ + (1 - localτ) *
          (if auxiliaryRightCommonScoreDecodeCompatible L κ ℓ e then 1 else 0) := by
      have hlocal :=
        auxiliaryRightCommonRestrictionLocalValue_le_tau_add_scoreDecodeCompatible
          e hρ L hκ ℓ
      by_cases h :
          ∃ a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryRightCommonLabelEquiv e) L κ
              (auxiliaryRightCommonSrcTable e ℓ),
            a ∈ localQuotientScoreDecode (q := 2)
              (auxiliaryRightCommonLabelEquiv e) L κ
              (auxiliaryRightCommonTgtTable e ℓ)
      · simpa [localτ, auxiliaryRightCommonScoreDecodeCompatible, h] using hlocal
      · simpa [localτ, auxiliaryRightCommonScoreDecodeCompatible, h] using hlocal
    _ ≤ τ + (1 - τ) *
          (if auxiliaryRightCommonScoreDecodeCompatible L κ ℓ e then 1 else 0) := by
      by_cases h : auxiliaryRightCommonScoreDecodeCompatible L κ ℓ e <;>
        simp [h, localτ, hthreshold e]

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
