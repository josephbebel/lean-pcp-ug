import UniqueGames.ConstantRegime.MixedGrassmann.Projection.SingletonF2

/-!
# Binary collision-budget parameters for the singleton mixed-Grassmann route

This file records the parameter arithmetic around the binary quotient-collision
budget.  The distributional kernel-counting
theorem should instantiate `QuotientPatchCollisionBound 2 r (2 / 2^r)`; the
lemmas here prove that choosing `r ≥ 4` leaves room for an outer soundness budget
`s ≤ 1/8`, and package that closure into the object-level singleton soundness
theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

universe u v

/-- Lean-friendly binary quotient-collision budget `2^(1-r) = 2 / 2^r`. -/
def binaryQuotientCollisionBudgetF2 (r : ℕ) : ℝ :=
  2 / (2 : ℝ) ^ r

lemma binaryQuotientCollisionBudgetF2_nonneg (r : ℕ) :
    0 ≤ binaryQuotientCollisionBudgetF2 r := by
  unfold binaryQuotientCollisionBudgetF2
  positivity

/-- For `r ≥ 4`, the binary quotient-collision budget is at most `1/8`. -/
theorem binaryQuotientCollisionBudgetF2_le_eighth_of_four_le
    {r : ℕ} (hr : 4 ≤ r) :
    binaryQuotientCollisionBudgetF2 r ≤ 1 / 8 := by
  unfold binaryQuotientCollisionBudgetF2
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ r := by
    have hmono : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
    norm_num at hmono
    exact hmono
  have hden_pos : 0 < (2 : ℝ) ^ r := by
    positivity
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- At the first admissible binary parameter `r = 4`, the collision budget is exactly `1/8`. -/
theorem binaryQuotientCollisionBudgetF2_four_eq_eighth :
    binaryQuotientCollisionBudgetF2 4 = 1 / 8 := by
  norm_num [binaryQuotientCollisionBudgetF2]

/-- The paper-facing closure `χ_r + s ≤ 1/4` from `r ≥ 4` and `s ≤ 1/8`. -/
theorem binaryQuotientCollisionBudgetF2_add_sound_le_quarter
    {r : ℕ} {s : ℝ}
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8) :
    binaryQuotientCollisionBudgetF2 r + s ≤ 1 / 4 := by
  have hχ := binaryQuotientCollisionBudgetF2_le_eighth_of_four_le hr
  nlinarith

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level singleton soundness with the explicit binary collision budget.

The remaining geometric input is exactly the expected F2 quotient-collision
instantiation at budget `2 / 2^r`; this theorem closes the rest of the parameter
budget and returns the constant gap.
-/
theorem value_le_constantGap_of_singletonProjection_binaryCollisionBudget
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {s τP K γ : ℝ}
    (hCollision :
      QuotientPatchCollisionBound.{u, v} 2 r (binaryQuotientCollisionBudgetF2 r))
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterSound : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
            ≤ K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
            ≤ K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  exact M.value_le_constantGap_of_singletonProjection_chosenWeights
    (G := G) (r := r)
    hCollision hwP hwL hwR hK0 hτP0 hτP1 hτgap hγ
    (binaryQuotientCollisionBudgetF2_add_sound_le_quarter hr hs)
    hleftOne hrightOne houterSound hdecoded

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
