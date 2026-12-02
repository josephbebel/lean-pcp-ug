import UniqueGames.ConstantRegime.CompressedQary.ListCover.DeficitGap
import UniqueGames.ConstantRegime.DHKBridge.AffineClosedCover

/-!
# Robust full-atlas list cover with an explicit error constant

Affine sheaf gluing gives the zero-deficit cover. Any positive deficit costs
at least the reciprocal of the larger sampler size, so that size gives an
explicit robustness constant independent of the list-size bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionQuotientEdge

/-- The zero-deficit affine gluing bound extends to arbitrary bounded lists
with an error constant given by the agreement-test carrier sizes. -/
theorem fullAtlasListNoncoverMass_le_sampleBound_mul_coverDeficit
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (system : FullAtlasBoundedListSystemF2 m r M)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ fullAtlasListCoverGlobalListSize r M η ∧
      fullAtlasListNoncoverMass system.1 Λ ≤
        η + (fullAtlasListCoverSampleBound m r : ℝ) * system.coverDeficit := by
  by_cases hdef : system.coverDeficit = 0
  · obtain ⟨hfiber, hinter⟩ :=
      fullAtlasListCoverAgreement_exact_of_deficit_eq_zero system.1 hdef
    simpa [hdef] using
      AffineClosedCover.fullAtlasListZeroDeficitApproxCover_proof
        hr2 hrm system.1 system.2 hfiber hinter hη
  · refine ⟨∅, by simp, (fullAtlasListNoncoverMass_le_one system.1 ∅).trans ?_⟩
    have hgap := one_le_sampleBound_mul_coverDeficit_of_ne_zero system hdef
    linarith

/-- Local robust constant from the affine zero-deficit cover theorem. -/
theorem exists_local_robust_constant_of_zeroDeficitApproxCover_real
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (system : FullAtlasBoundedListSystemF2 m r M) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∀ {η : ℝ}, 0 < η →
        ∃ Λ : FullAtlasGlobalList m,
          Λ.card ≤ fullAtlasListCoverGlobalListSize r M η ∧
          fullAtlasListNoncoverMass system.1 Λ ≤
            η + C * system.coverDeficit := by
  exact ⟨fullAtlasListCoverSampleBound m r, by positivity,
    fun {_} hη => fullAtlasListNoncoverMass_le_sampleBound_mul_coverDeficit hr2 hrm system hη⟩

/-- Robust cover with the explicit sampler-size constant and the supplied
upper bounds on the two deficits. -/
theorem fullAtlasListRobustCover_with_sampleBound
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (input : FullAtlasListCoverAgreementInput m r M)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ fullAtlasListCoverGlobalListSize r M η ∧
      fullAtlasListNoncoverMass input.candidates.lists Λ ≤
        η + (fullAtlasListCoverSampleBound m r : ℝ) * (input.ξ + input.ζ) := by
  let system : FullAtlasBoundedListSystemF2 m r M :=
    ⟨input.candidates.lists, input.candidates.card_le⟩
  obtain ⟨Λ, hcard, hmiss⟩ :=
    fullAtlasListNoncoverMass_le_sampleBound_mul_coverDeficit hr2 hrm system hη
  refine ⟨Λ, hcard, hmiss.trans ?_⟩
  have hdef : system.coverDeficit ≤ input.ξ + input.ζ :=
    fullAtlasListCoverAgreementDeficit_le_inputDeficit input
  have hmul := mul_le_mul_of_nonneg_left hdef
    (Nat.cast_nonneg (α := ℝ) (fullAtlasListCoverSampleBound m r))
  linarith only [hmul]

/-- The robustness constant is uniform over bounded list systems. -/
theorem fullAtlasListRobustCover_of_zeroDeficitApproxCompactness_real
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∀ input : FullAtlasListCoverAgreementInput m r M,
        ∀ {η : ℝ}, 0 < η →
          ∃ Λ : FullAtlasGlobalList m,
            Λ.card ≤ fullAtlasListCoverGlobalListSize r M η ∧
            fullAtlasListNoncoverMass input.candidates.lists Λ
              ≤ η + C * (input.ξ + input.ζ) := by
  exact ⟨fullAtlasListCoverSampleBound m r, by positivity,
    fun input {_} hη => fullAtlasListRobustCover_with_sampleBound hr2 hrm input hη⟩

/-- The sampler-size constant on admissible dimensions, extended by zero. -/
noncomputable def fullAtlasListRobustCoverConstantOfZeroDeficitApprox_real
    (m r : ℕ) (_ : ℕ) : ℝ :=
  if Nonempty (QuotientPatch 2 m r) ∧ 2 ≤ r ∧ r ≤ m then
    fullAtlasListCoverSampleBound m r
  else 0

theorem fullAtlasListRobustCoverConstantOfZeroDeficitApprox_real_nonneg
    (m r M : ℕ) :
    0 ≤ fullAtlasListRobustCoverConstantOfZeroDeficitApprox_real m r M := by
  unfold fullAtlasListRobustCoverConstantOfZeroDeficitApprox_real
  split <;> positivity

/-- List-size and error parameters for the robust cover theorem. -/
noncomputable def fullAtlasListRobustCoverParamsOfZeroDeficitApprox_real :
    FullAtlasListRobustParameters where
  globalListSize := fullAtlasListCoverGlobalListSize
  error := fun m r M ξ ζ =>
    fullAtlasListRobustCoverConstantOfZeroDeficitApprox_real m r M * (ξ + ζ)

/-- Robust full-atlas list cover with error proportional to the agreement deficit (Q1). -/
noncomputable def fullAtlasListRobustCoverTheoremOfZeroDeficitApprox_real :
    FullAtlasListRobustCoverTheorem where
  params := fullAtlasListRobustCoverParamsOfZeroDeficitApprox_real
  decode := by
    intro m r M hpatch hr2 hrm input η hη
    let : Nonempty (QuotientPatch 2 m r) := hpatch
    obtain ⟨Λ, hcard, hmiss⟩ := fullAtlasListRobustCover_with_sampleBound hr2 hrm input hη
    refine ⟨Λ, hcard, ?_⟩
    rw [fullAtlasListNoncoverMass_eq_one_sub_coverMass input.candidates.lists Λ] at hmiss
    dsimp [fullAtlasListRobustCoverParamsOfZeroDeficitApprox_real]
    simp [fullAtlasListRobustCoverConstantOfZeroDeficitApprox_real, hpatch, hr2, hrm]
    linarith

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
