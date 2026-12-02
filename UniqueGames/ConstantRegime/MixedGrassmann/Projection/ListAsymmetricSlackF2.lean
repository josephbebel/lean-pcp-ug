import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListSlackF2

/-!
# Asymmetric cover-slack parameters for list-valued projection stitching

The auxiliary full-left atlas transfers to projection edges through a domination factor
`|QuotientPatch 2 m r|`.  The right atlas uses the projection-induced marginal directly.  This file
names the asymmetric cover parameters for the list-valued route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannListProjectionAsymmetricSlack :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannListProjectionAsymmetricSlack : NeZero 2 :=
  ⟨by decide⟩

/-- Left cover parameter before projection domination. -/
def fullAtlasListCoverLeftDominationEta (m r : ℕ) : ℝ :=
  1 / (64 * (Fintype.card (QuotientPatch 2 m r) : ℝ))

/-- Right cover parameter, with no quotient-patch domination factor. -/
def fullAtlasListCoverRightEta : ℝ :=
  1 / 64

/-- Default left global-list size for the domination-aware auxiliary list-cover route. -/
def fullAtlasListCoverLeftDominationGlobalListSize (m r M : ℕ) : ℕ :=
  AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize
    r M (fullAtlasListCoverLeftDominationEta m r)

/-- Default right global-list size for the domination-aware auxiliary list-cover route. -/
def fullAtlasListCoverRightGlobalListSize (r M : ℕ) : ℕ :=
  AffineProjectionQuotientEdge.fullAtlasListCoverGlobalListSize
    r M fullAtlasListCoverRightEta

/-- Collision budget closure for the domination-aware default left/right list sizes. -/
theorem fullAtlasListCoverAsymmetricGlobalListSize_collisionBudget_le_sixteenth_of_pow_ge
    {m r M : ℕ}
    (hpow :
      32 *
          (fullAtlasListCoverLeftDominationGlobalListSize m r M : ℝ) *
          (fullAtlasListCoverRightGlobalListSize r M : ℝ) ≤
        (2 : ℝ) ^ r) :
    binaryQuotientListCollisionBudgetF2 r
        (fullAtlasListCoverLeftDominationGlobalListSize m r M)
        (fullAtlasListCoverRightGlobalListSize r M) ≤
      1 / 16 :=
  binaryQuotientListCollisionBudgetF2_le_sixteenth_of_pow_ge hpow

/-- The left domination eta projects to exactly `1 / 64`. -/
theorem fullAtlasListCoverLeftDominationEta_projected
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)] :
    (Fintype.card (QuotientPatch 2 m r) : ℝ) *
        fullAtlasListCoverLeftDominationEta m r =
      1 / 64 := by
  have hcard_pos : 0 < (Fintype.card (QuotientPatch 2 m r) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance)
  have hden : (64 : ℝ) * (Fintype.card (QuotientPatch 2 m r) : ℝ) ≠ 0 := by
    nlinarith
  unfold fullAtlasListCoverLeftDominationEta
  field_simp [hden]

/--
With the domination-aware left eta, right eta `1/64`, collision at most `1/16`, and outer list
soundness at most `1/16`, the projection budget is at most `1/4`.
-/
theorem fullAtlasListCover_asymmetricEta_budget
    {m r NU NV : ℕ} [Nonempty (QuotientPatch 2 m r)] {sList : ℝ}
    (hcollision :
      binaryQuotientListCollisionBudgetF2 r NU NV ≤ 1 / 16)
    (houter : sList ≤ 1 / 16) :
    (Fintype.card (QuotientPatch 2 m r) : ℝ) *
          fullAtlasListCoverLeftDominationEta m r +
        fullAtlasListCoverRightEta +
        binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4 := by
  rw [fullAtlasListCoverLeftDominationEta_projected]
  unfold fullAtlasListCoverRightEta
  nlinarith

/--
Asymmetric default slack budget closed from a concrete quotient-rank dominance condition.

This matches the current auxiliary full-atlas bridge: the left cover parameter is scaled before
projection by the full-patch count, while the right parameter is used directly.
-/
theorem fullAtlasListCover_asymmetricEta_budget_of_pow_ge
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)] {sList : ℝ}
    (hpow :
      32 *
          (fullAtlasListCoverLeftDominationGlobalListSize m r M : ℝ) *
          (fullAtlasListCoverRightGlobalListSize r M : ℝ) ≤
        (2 : ℝ) ^ r)
    (houter : sList ≤ 1 / 16) :
    (Fintype.card (QuotientPatch 2 m r) : ℝ) *
          fullAtlasListCoverLeftDominationEta m r +
        fullAtlasListCoverRightEta +
        binaryQuotientListCollisionBudgetF2 r
          (fullAtlasListCoverLeftDominationGlobalListSize m r M)
          (fullAtlasListCoverRightGlobalListSize r M) +
        sList ≤ 1 / 4 :=
  fullAtlasListCover_asymmetricEta_budget
    (fullAtlasListCoverAsymmetricGlobalListSize_collisionBudget_le_sixteenth_of_pow_ge hpow)
    houter

end

end UniqueGames.ConstantRegime
