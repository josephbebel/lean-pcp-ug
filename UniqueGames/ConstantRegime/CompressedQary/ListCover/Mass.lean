import UniqueGames.ConstantRegime.CompressedQary.ListCover.Defs

/-!
# Mass consequences of full-atlas list cover

The list-valued full-atlas robust theorem is naturally stated as a lower bound on cover mass.
Projection composition consumes upper bounds on non-cover mass.  This file contains the uniform
finite-mass conversion between those two forms.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_fullQuotientPatchAtlasListRobustMass : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fullQuotientPatchAtlasListRobustMass : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {m r : ℕ}

/-- Uniform non-cover mass is the complement of uniform cover mass. -/
theorem fullAtlasListNoncoverMass_eq_one_sub_coverMass
    [Nonempty (QuotientPatch 2 m r)]
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) :
    fullAtlasListNoncoverMass lists Λ =
      1 - fullAtlasListCoverMass lists Λ := by
  classical
  let cover : QuotientPatch 2 m r → Prop :=
    fullAtlasGlobalListCoversPatch lists Λ
  calc
    fullAtlasListNoncoverMass lists Λ =
        Probability.avg (fun patch : QuotientPatch 2 m r =>
          if cover patch then (0 : ℝ) else 1) := by
        unfold fullAtlasListNoncoverMass
        rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
        apply Probability.avg_eq_of_const
        intro patch
        by_cases hcover : cover patch <;> simp [cover, hcover]
    _ =
        1 - Probability.avg (fun patch : QuotientPatch 2 m r =>
          if cover patch then (1 : ℝ) else 0) := by
        calc
          Probability.avg (fun patch : QuotientPatch 2 m r =>
              if cover patch then (0 : ℝ) else 1)
              =
            Probability.avg (fun patch : QuotientPatch 2 m r =>
              1 - if cover patch then (1 : ℝ) else 0) := by
              apply Probability.avg_eq_of_const
              intro patch
              by_cases hcover : cover patch <;> simp [hcover]
          _ =
            1 - Probability.avg (fun patch : QuotientPatch 2 m r =>
              if cover patch then (1 : ℝ) else 0) :=
            GrassmannAgreement.finiteAvg_one_sub _
    _ = 1 - fullAtlasListCoverMass lists Λ := by
        unfold fullAtlasListCoverMass
        rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]

/-- A lower bound on list cover mass gives the corresponding upper bound on non-cover mass. -/
theorem fullAtlasListNoncoverMass_le_of_coverMass_ge
    [Nonempty (QuotientPatch 2 m r)]
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m)
    {η err : ℝ}
    (hcover : 1 - η - err ≤ fullAtlasListCoverMass lists Λ) :
    fullAtlasListNoncoverMass lists Λ ≤ η + err := by
  rw [fullAtlasListNoncoverMass_eq_one_sub_coverMass lists Λ]
  linarith

/--
Uniform non-cover mass is monotone under pointwise inclusion of local lists.

If every original candidate list is contained in a larger closed list, then any patch covered for
the larger list is covered for the original list.  Hence the original non-cover mass is no larger.
-/
theorem fullAtlasListNoncoverMass_le_of_pointwise_subset
    (lists lists' : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m)
    (hsubset : ∀ patch, lists patch ⊆ lists' patch) :
    fullAtlasListNoncoverMass lists Λ ≤ fullAtlasListNoncoverMass lists' Λ := by
  classical
  unfold fullAtlasListNoncoverMass
  exact CompatibleEdgeMass.weightedValue_le_of_pointwise
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (A := fun patch =>
      if ¬ fullAtlasGlobalListCoversPatch lists Λ patch then (1 : ℝ) else 0)
    (B := fun patch =>
      if ¬ fullAtlasGlobalListCoversPatch lists' Λ patch then (1 : ℝ) else 0)
    (by
      intro patch
      by_cases hcover : fullAtlasGlobalListCoversPatch lists Λ patch
      · by_cases hcover' : fullAtlasGlobalListCoversPatch lists' Λ patch
        · simp [hcover, hcover']
        · simp [hcover, hcover']
      · have hcover' : ¬ fullAtlasGlobalListCoversPatch lists' Λ patch := by
          intro hbig
          exact hcover
            (fullAtlasGlobalListCoversPatch_of_subset (hsubset patch) hbig)
        simp [hcover, hcover'])

/--
Non-cover form of the list-valued full-atlas robust cover theorem.

This is the form expected by the auxiliary list-cover bridge: a bounded global label list whose
failure to cover patch candidate lists is controlled by `η + error`.
-/
theorem FullAtlasListRobustCoverTheorem.decode_noncover
    (T : FullAtlasListRobustCoverTheorem)
    {m r M : ℕ}
    [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r)
    (hrm : r ≤ m)
    (input : FullAtlasListCoverAgreementInput m r M)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ T.params.globalListSize r M η ∧
      fullAtlasListNoncoverMass input.candidates.lists Λ ≤
        η + T.params.error m r M input.ξ input.ζ := by
  rcases T.decode hr2 hrm input hη with ⟨Λ, hcard, hcover⟩
  refine ⟨Λ, hcard, ?_⟩
  exact fullAtlasListNoncoverMass_le_of_coverMass_ge
    input.candidates.lists Λ hcover

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
