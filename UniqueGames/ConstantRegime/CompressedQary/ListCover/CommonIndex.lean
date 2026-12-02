import UniqueGames.ConstantRegime.CompressedQary.ListCover.Defs

/-!
# Common-index full-atlas list covers

A finite list of ambient affine labels induces, on every quotient patch, the list of its local
restrictions.  Because the same ambient label indexes both endpoints, these induced local lists
have exact cover-style inter agreement and exact same-dual fiber agreement.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_fullAtlasCommonIndex : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fullAtlasCommonIndex : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {m r : ℕ}

/-- Patch-local candidate lists obtained by restricting one ambient global label list. -/
def fullAtlasPatchListsOfGlobalList
    (Λ : FullAtlasGlobalList m) : FullAtlasPatchLists m r := by
  classical
  exact fun patch => Λ.image patch.eval

@[simp]
theorem mem_fullAtlasPatchListsOfGlobalList
    (Λ : FullAtlasGlobalList m) (patch : QuotientPatch 2 m r)
    (a : SmallLabelSpace 2 r) :
    a ∈ fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ patch ↔
      ∃ lam ∈ Λ, patch.eval lam = a := by
  classical
  unfold fullAtlasPatchListsOfGlobalList
  exact Finset.mem_image

theorem fullAtlasPatchListsOfGlobalList_card_le
    (Λ : FullAtlasGlobalList m) (patch : QuotientPatch 2 m r) :
    (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ patch).card ≤ Λ.card := by
  classical
  unfold fullAtlasPatchListsOfGlobalList
  exact Finset.card_image_le

theorem fullAtlasPatchListsOfGlobalList_nonempty
    (Λ : FullAtlasGlobalList m) (hΛ : Λ.Nonempty)
    (patch : QuotientPatch 2 m r) :
    (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ patch).Nonempty := by
  classical
  rcases hΛ with ⟨lam, hlam⟩
  exact ⟨patch.eval lam, by
    rw [mem_fullAtlasPatchListsOfGlobalList]
    exact ⟨lam, hlam, rfl⟩⟩

/-- The global list used to create the local lists covers every induced local candidate. -/
theorem fullAtlasGlobalListCoversPatch_of_patchListsOfGlobalList
    (Λ : FullAtlasGlobalList m) (patch : QuotientPatch 2 m r) :
    fullAtlasGlobalListCoversPatch
      (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) Λ patch := by
  intro a ha
  rw [mem_fullAtlasPatchListsOfGlobalList] at ha
  rcases ha with ⟨lam, hmem, heval⟩
  exact ⟨lam, hmem, heval⟩

/-- Bounded nonempty patch candidate lists induced by a nonempty ambient global list. -/
def fullAtlasPatchCandidateListsOfGlobalList
    (Λ : FullAtlasGlobalList m) {M : ℕ}
    (hM : 0 < M) (hΛ : Λ.Nonempty) (hcard : Λ.card ≤ M) :
    FullAtlasPatchCandidateLists m r M where
  lists := fullAtlasPatchListsOfGlobalList Λ
  M_pos := hM
  nonempty := fullAtlasPatchListsOfGlobalList_nonempty Λ hΛ
  card_le := by
    intro patch
    exact le_trans (fullAtlasPatchListsOfGlobalList_card_le Λ patch) hcard

/--
Bounded nonempty patch candidate lists induced by adjoining one dummy ambient label.

This is the common-index version used when the upstream explanation list may be empty.
-/
def fullAtlasPatchCandidateListsOfGlobalListWithDummy
    (Λ : FullAtlasGlobalList m) (lam0 : AffineLabelSpace 2 m) {M : ℕ}
    (hcard : Λ.card ≤ M) :
    FullAtlasPatchCandidateLists m r (M + 1) where
  lists := fullAtlasPatchListsOfGlobalList (insert lam0 Λ)
  M_pos := Nat.succ_pos M
  nonempty := by
    intro patch
    exact fullAtlasPatchListsOfGlobalList_nonempty (insert lam0 Λ)
      ⟨lam0, by simp⟩ patch
  card_le := by
    intro patch
    have himage :
        (fullAtlasPatchListsOfGlobalList (m := m) (r := r)
          (insert lam0 Λ) patch).card ≤ (insert lam0 Λ).card :=
      fullAtlasPatchListsOfGlobalList_card_le (insert lam0 Λ) patch
    have hinsert : (insert lam0 Λ).card ≤ Λ.card + 1 :=
      Finset.card_insert_le lam0 Λ
    omega

/--
Two local restrictions of the same ambient label agree on the intersection of the patch dual
images.
-/
theorem fullAtlasPatchLabelFunctional_eval_agreeOnInf
    (left right : QuotientPatch 2 m r) (lam : AffineLabelSpace 2 m) :
    GrassmannAgreement.GrassmannFunctional.AgreeOnInf
      (fullAtlasPatchLabelFunctional (m := m) (r := r) left (left.eval lam))
      (fullAtlasPatchLabelFunctional (m := m) (r := r) right (right.eval lam)) := by
  intro x hx_left hx_right
  have hleft :
      fullAtlasPatchLabelFunctional (m := m) (r := r) left (left.eval lam) =
        GrassmannAgreement.GrassmannFunctional.globalRestrict
          (GrassmannAgreement.dualEvalLinearF2 lam) left.dualImageF2 :=
    (left.eval_iff_observationFunctionalF2_eq_globalRestrict (left.eval lam) lam).1 rfl
  have hright :
      fullAtlasPatchLabelFunctional (m := m) (r := r) right (right.eval lam) =
        GrassmannAgreement.GrassmannFunctional.globalRestrict
          (GrassmannAgreement.dualEvalLinearF2 lam) right.dualImageF2 :=
    (right.eval_iff_observationFunctionalF2_eq_globalRestrict (right.eval lam) lam).1 rfl
  have hleft_x := LinearMap.congr_fun hleft ⟨x, hx_left⟩
  have hright_x := LinearMap.congr_fun hright ⟨x, hx_right⟩
  calc
    fullAtlasPatchLabelFunctional (m := m) (r := r) left (left.eval lam) ⟨x, hx_left⟩
        = GrassmannAgreement.dualEvalLinearF2 lam x := by
          simp [GrassmannAgreement.GrassmannFunctional.globalRestrict] at hleft_x
          exact hleft_x
    _ = fullAtlasPatchLabelFunctional (m := m) (r := r) right (right.eval lam)
          ⟨x, hx_right⟩ := by
          simp [GrassmannAgreement.GrassmannFunctional.globalRestrict] at hright_x
          exact hright_x.symm

/-- Common-index induced patch lists have exact cover-style inter agreement on every pair. -/
theorem fullAtlasListInterPairCoverAgree_of_patchListsOfGlobalList
    (Λ : FullAtlasGlobalList m) (pair : FullAtlasInterPair m r) :
    fullAtlasListInterPairCoverAgree
      (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) pair := by
  constructor
  · intro a ha
    rw [mem_fullAtlasPatchListsOfGlobalList] at ha
    rcases ha with ⟨lam, hmem, heval⟩
    refine ⟨pair.rightPatch.eval lam, ?_, ?_⟩
    · rw [mem_fullAtlasPatchListsOfGlobalList]
      exact ⟨lam, hmem, rfl⟩
    · rw [← heval]
      exact fullAtlasPatchLabelFunctional_eval_agreeOnInf pair.leftPatch pair.rightPatch lam
  · intro b hb
    rw [mem_fullAtlasPatchListsOfGlobalList] at hb
    rcases hb with ⟨lam, hmem, heval⟩
    refine ⟨pair.leftPatch.eval lam, ?_, ?_⟩
    · rw [mem_fullAtlasPatchListsOfGlobalList]
      exact ⟨lam, hmem, rfl⟩
    · rw [← heval]
      exact fullAtlasPatchLabelFunctional_eval_agreeOnInf pair.leftPatch pair.rightPatch lam

/-- Fiber-transported local restriction of one ambient label is the global restriction on `W`. -/
theorem fullAtlasFiberLabelFunctional_eval_eq_globalRestrict
    {W : FullAtlasDualPatch m r}
    (patch : QuotientPatchFiberByDual m r W) (lam : AffineLabelSpace 2 m) :
    fullAtlasFiberLabelFunctional (m := m) (r := r) patch (patch.1.eval lam) =
      GrassmannAgreement.GrassmannFunctional.globalRestrict
        (GrassmannAgreement.dualEvalLinearF2 lam) W := by
  rcases patch with ⟨patch, hpatch⟩
  subst W
  exact (patch.eval_iff_observationFunctionalF2_eq_globalRestrict (patch.eval lam) lam).1 rfl

/-- Common-index induced patch lists have exact same-dual fiber cover agreement on every pair. -/
theorem fullAtlasListFiberPairCoverAgree_of_patchListsOfGlobalList
    (Λ : FullAtlasGlobalList m) (pair : FullAtlasFiberPair m r) :
    fullAtlasListFiberPairCoverAgree
      (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) pair := by
  constructor
  · intro a ha
    rw [mem_fullAtlasPatchListsOfGlobalList] at ha
    rcases ha with ⟨lam, hmem, heval⟩
    refine ⟨pair.p2.1.eval lam, ?_, ?_⟩
    · rw [mem_fullAtlasPatchListsOfGlobalList]
      exact ⟨lam, hmem, rfl⟩
    · rw [← heval]
      exact (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p1 lam).trans
        (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p2 lam).symm
  · intro b hb
    rw [mem_fullAtlasPatchListsOfGlobalList] at hb
    rcases hb with ⟨lam, hmem, heval⟩
    refine ⟨pair.p1.1.eval lam, ?_, ?_⟩
    · rw [mem_fullAtlasPatchListsOfGlobalList]
      exact ⟨lam, hmem, rfl⟩
    · rw [← heval]
      exact (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p1 lam).trans
        (fullAtlasFiberLabelFunctional_eval_eq_globalRestrict pair.p2 lam).symm

theorem fullAtlasListCoverMass_patchListsOfGlobalList_eq_one
    [Nonempty (QuotientPatch 2 m r)]
    (Λ : FullAtlasGlobalList m) :
    fullAtlasListCoverMass
      (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) Λ = 1 := by
  classical
  unfold fullAtlasListCoverMass
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  calc
    Probability.avg (fun patch : QuotientPatch 2 m r =>
        if fullAtlasGlobalListCoversPatch
            (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) Λ patch
        then (1 : ℝ) else 0)
        = Probability.avg (fun _patch : QuotientPatch 2 m r => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro patch
          simp [fullAtlasGlobalListCoversPatch_of_patchListsOfGlobalList Λ patch]
    _ = 1 := avg_const (α := QuotientPatch 2 m r) 1

theorem fullAtlasListInterCoverAgreement_patchListsOfGlobalList_eq_one
    [Nonempty (FullAtlasInterPair m r)]
    (Λ : FullAtlasGlobalList m) :
    fullAtlasListInterCoverAgreement
      (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) = 1 := by
  classical
  unfold fullAtlasListInterCoverAgreement
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  calc
    Probability.avg (fun pair : FullAtlasInterPair m r =>
        if fullAtlasListInterPairCoverAgree
            (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) pair
        then (1 : ℝ) else 0)
        = Probability.avg (fun _pair : FullAtlasInterPair m r => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro pair
          simp [fullAtlasListInterPairCoverAgree_of_patchListsOfGlobalList Λ pair]
    _ = 1 := avg_const (α := FullAtlasInterPair m r) 1

theorem fullAtlasListFiberCoverAgreement_patchListsOfGlobalList_eq_one
    [Nonempty (FullAtlasFiberPair m r)]
    (Λ : FullAtlasGlobalList m) :
    fullAtlasListFiberCoverAgreement
      (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) = 1 := by
  classical
  unfold fullAtlasListFiberCoverAgreement
  calc
    Probability.avg (fun pair : FullAtlasFiberPair m r =>
        if fullAtlasListFiberPairCoverAgree
            (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ) pair
        then (1 : ℝ) else 0)
        = Probability.avg (fun _pair : FullAtlasFiberPair m r => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro pair
          simp [fullAtlasListFiberPairCoverAgree_of_patchListsOfGlobalList Λ pair]
    _ = 1 := avg_const (α := FullAtlasFiberPair m r) 1

/-- Exact cover-agreement input produced by one nonempty ambient global list. -/
def fullAtlasListCoverAgreementInputOfGlobalList
    [Nonempty (FullAtlasInterPair m r)] [Nonempty (FullAtlasFiberPair m r)]
    (Λ : FullAtlasGlobalList m) {M : ℕ}
    (hM : 0 < M) (hΛ : Λ.Nonempty) (hcard : Λ.card ≤ M) :
    FullAtlasListCoverAgreementInput m r M where
  candidates := fullAtlasPatchCandidateListsOfGlobalList Λ hM hΛ hcard
  ξ := 0
  ζ := 0
  inter_cover_agreement := by
    change 1 - (0 : ℝ) ≤
      fullAtlasListInterCoverAgreement
        (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ)
    rw [fullAtlasListInterCoverAgreement_patchListsOfGlobalList_eq_one]
    norm_num
  fiber_cover_agreement := by
    change 1 - (0 : ℝ) ≤
      fullAtlasListFiberCoverAgreement
        (fullAtlasPatchListsOfGlobalList (m := m) (r := r) Λ)
    rw [fullAtlasListFiberCoverAgreement_patchListsOfGlobalList_eq_one]
    norm_num

/-- Exact cover-agreement input after adjoining one dummy ambient label. -/
def fullAtlasListCoverAgreementInputOfGlobalListWithDummy
    [Nonempty (FullAtlasInterPair m r)] [Nonempty (FullAtlasFiberPair m r)]
    (Λ : FullAtlasGlobalList m) (lam0 : AffineLabelSpace 2 m) {M : ℕ}
    (hcard : Λ.card ≤ M) :
    FullAtlasListCoverAgreementInput m r (M + 1) where
  candidates := fullAtlasPatchCandidateListsOfGlobalListWithDummy Λ lam0 hcard
  ξ := 0
  ζ := 0
  inter_cover_agreement := by
    change 1 - (0 : ℝ) ≤
      fullAtlasListInterCoverAgreement
        (fullAtlasPatchListsOfGlobalList (m := m) (r := r) (insert lam0 Λ))
    rw [fullAtlasListInterCoverAgreement_patchListsOfGlobalList_eq_one]
    norm_num
  fiber_cover_agreement := by
    change 1 - (0 : ℝ) ≤
      fullAtlasListFiberCoverAgreement
        (fullAtlasPatchListsOfGlobalList (m := m) (r := r) (insert lam0 Λ))
    rw [fullAtlasListFiberCoverAgreement_patchListsOfGlobalList_eq_one]
    norm_num

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
