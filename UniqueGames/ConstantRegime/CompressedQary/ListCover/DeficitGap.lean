import Probability.Events.FiniteGap
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Compactness

/-!
# Finite gap in the full-atlas agreement tests

Both agreement tests are uniform on finite carriers. A positive combined
deficit therefore costs at least the reciprocal of the larger carrier size.
-/

namespace UniqueGames.ConstantRegime.AffineProjectionQuotientEdge

noncomputable section

/-- A positive upper bound on the size of either agreement-test carrier. -/
def fullAtlasListCoverSampleBound (m r : ℕ) : ℕ :=
  max 1 (max (Fintype.card (FullAtlasFiberPair m r)) (Fintype.card (FullAtlasInterPair m r)))

theorem fullAtlasListCoverSampleBound_pos (m r : ℕ) :
    0 < fullAtlasListCoverSampleBound m r :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem fullAtlasListFiberCoverAgreement_eq_eventProb {m r : ℕ}
    (lists : FullAtlasPatchLists m r) :
    fullAtlasListFiberCoverAgreement lists =
      Probability.eventProb (fullAtlasListFiberPairCoverAgree lists) :=
  rfl

theorem fullAtlasListInterCoverAgreement_eq_eventProb {m r : ℕ}
    (lists : FullAtlasPatchLists m r) :
    fullAtlasListInterCoverAgreement lists =
      Probability.eventProb (fullAtlasListInterPairCoverAgree lists) := by
  classical
  unfold fullAtlasListInterCoverAgreement
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  rfl

/-- A nonzero deficit contains at least one failed sample in one of the two
tests, or a full unit of deficit from an empty test. -/
theorem one_le_sampleBound_mul_coverDeficit_of_ne_zero {m r M : ℕ}
    (system : FullAtlasBoundedListSystemF2 m r M) (hdef : system.coverDeficit ≠ 0) :
    1 ≤ (fullAtlasListCoverSampleBound m r : ℝ) * system.coverDeficit := by
  have hinter := sub_nonneg.mpr (fullAtlasListInterCoverAgreement_le_one system.1)
  have hfiber := sub_nonneg.mpr (fullAtlasListFiberCoverAgreement_le_one system.1)
  unfold FullAtlasBoundedListSystemF2.coverDeficit at hdef ⊢
  by_cases hi : fullAtlasListInterCoverAgreement system.1 = 1
  · have hf : fullAtlasListFiberCoverAgreement system.1 ≠ 1 := by
      intro h
      simp [hi, h] at hdef
    have hsample : max 1 (Fintype.card (FullAtlasFiberPair m r)) ≤ fullAtlasListCoverSampleBound m r :=
      max_le_max_left _ (le_max_left _ _)
    have hgap := Probability.one_le_max_card_mul_one_sub_eventProb_of_ne_one
      (fullAtlasListFiberPairCoverAgree system.1)
      (by rwa [← fullAtlasListFiberCoverAgreement_eq_eventProb])
    rw [← fullAtlasListFiberCoverAgreement_eq_eventProb] at hgap
    rw [hi, sub_self, zero_add]
    exact hgap.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsample) hfiber)
  · have hsample : max 1 (Fintype.card (FullAtlasInterPair m r)) ≤ fullAtlasListCoverSampleBound m r :=
      max_le_max_left _ (le_max_right _ _)
    have hgap := Probability.one_le_max_card_mul_one_sub_eventProb_of_ne_one
      (fullAtlasListInterPairCoverAgree system.1)
      (by rwa [← fullAtlasListInterCoverAgreement_eq_eventProb])
    rw [← fullAtlasListInterCoverAgreement_eq_eventProb] at hgap
    apply hgap.trans
    apply mul_le_mul (by exact_mod_cast hsample) (le_add_of_nonneg_right hfiber) hinter
    positivity

/-- Below the one-sample deficit threshold both cover agreements are exact. -/
theorem fullAtlasListCoverAgreement_exact_of_budget_lt_inv_sampleBound {m r M : ℕ}
    (input : FullAtlasListCoverAgreementInput m r M)
    (hbudget : input.ξ + input.ζ < (fullAtlasListCoverSampleBound m r : ℝ)⁻¹) :
    fullAtlasListFiberCoverAgreement input.candidates.lists = 1 ∧
      fullAtlasListInterCoverAgreement input.candidates.lists = 1 := by
  let system : FullAtlasBoundedListSystemF2 m r M := ⟨input.candidates.lists, input.candidates.card_le⟩
  have hdef : system.coverDeficit = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < fullAtlasListCoverSampleBound m r :=
      Nat.cast_pos.mpr (fullAtlasListCoverSampleBound_pos m r)
    have hlt : system.coverDeficit < (fullAtlasListCoverSampleBound m r : ℝ)⁻¹ :=
      lt_of_le_of_lt (fullAtlasListCoverAgreementDeficit_le_inputDeficit input) hbudget
    have h := mul_lt_mul_of_pos_left hlt hpos
    rw [mul_inv_cancel₀ hpos.ne'] at h
    exact (not_lt_of_ge (one_le_sampleBound_mul_coverDeficit_of_ne_zero system hne)) h
  exact fullAtlasListCoverAgreement_exact_of_deficit_eq_zero input.candidates.lists hdef

end

end UniqueGames.ConstantRegime.AffineProjectionQuotientEdge
