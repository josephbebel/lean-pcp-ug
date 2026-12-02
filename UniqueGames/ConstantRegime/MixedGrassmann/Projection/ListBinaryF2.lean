import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListF2
import UniqueGames.ConstantRegime.MixedGrassmann.QuotientPatchKernelF2

/-!
# Concrete binary list-projection endpoint

This file instantiates the list-valued projection route with the concrete F2 quotient-patch
collision counting theorem.  The remaining parameter condition is the expected list collision
budget

`NU * NV * binaryQuotientCollisionBudgetF2 r + sList ≤ 1 / 4`.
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

/-- Binary list-collision budget for quotient-patch projection composition. -/
def binaryQuotientListCollisionBudgetF2 (r NU NV : ℕ) : ℝ :=
  (NU : ℝ) * (NV : ℝ) * binaryQuotientCollisionBudgetF2 r

theorem binaryQuotientListCollisionBudgetF2_nonneg (r NU NV : ℕ) :
    0 ≤ binaryQuotientListCollisionBudgetF2 r NU NV := by
  unfold binaryQuotientListCollisionBudgetF2
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (binaryQuotientCollisionBudgetF2_nonneg r)

/--
Concrete parameter closure for the binary list-collision budget.

The list route pays the expected `NU * NV` union-bound factor.  If the quotient rank is chosen so
that `2^r` dominates `32 * NU * NV`, then the resulting collision contribution fits in the
`1/16` budget used by the slack endpoints.
-/
theorem binaryQuotientListCollisionBudgetF2_le_sixteenth_of_pow_ge
    {r NU NV : ℕ}
    (hpow : 32 * (NU : ℝ) * (NV : ℝ) ≤ (2 : ℝ) ^ r) :
    binaryQuotientListCollisionBudgetF2 r NU NV ≤ 1 / 16 := by
  have hden : 0 < (2 : ℝ) ^ r := by
    positivity
  unfold binaryQuotientListCollisionBudgetF2 binaryQuotientCollisionBudgetF2
  have hrewrite :
      (NU : ℝ) * (NV : ℝ) * (2 / (2 : ℝ) ^ r) =
        (2 * (NU : ℝ) * (NV : ℝ)) / (2 : ℝ) ^ r := by
    ring
  rw [hrewrite]
  rw [div_le_iff₀ hden]
  nlinarith

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Concrete F2 object-level constant-gap theorem for list-valued projection composition.

The concrete quotient-patch kernel bound supplies the list false-collision budget.  The caller
only needs bounded outer list soundness and the final scalar budget inequality for those list
sizes.
-/
theorem value_le_constantGap_of_listProjection_binaryQuotientPatch_of_listSound
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {NU NV : ℕ} {sList τP K γ : ℝ}
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hχs : binaryQuotientListCollisionBudgetF2 r NU NV + sList ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterListSound : G.ListSound NU NV sList)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftValue rightValue :
          AffineProjectionQuotientEdge G r → Finset (SmallLabelSpace 2 r),
        ∃ LU : G.U → Finset (AffineLabelSpace 2 G.a),
        ∃ LV : G.V → Finset (AffineLabelSpace 2 G.b),
          (∀ u, (LU u).card ≤ NU) ∧
          (∀ v, (LV v).card ≤ NV) ∧
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.listProjectionCompatible
                    leftValue rightValue)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listLeftNoncover leftValue LU)
            ≤ K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.listRightNoncover rightValue LV)
            ≤ K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  have hχs' :
      (NU : ℝ) * (NV : ℝ) * binaryQuotientCollisionBudgetF2 r + sList ≤ 1 / 4 := by
    simpa [binaryQuotientListCollisionBudgetF2] using hχs
  exact
    M.value_le_constantGap_of_listProjection_chosenWeights_of_pairCollision_listSound
      (G := G) (r := r)
      (χ := binaryQuotientCollisionBudgetF2 r)
      (hCollision :=
        quotientPatchPairCollisionBound_of_kernelCollisionBound
          (quotientPatchKernelCollisionBoundF2 r))
      hwP hwL hwR hK0 hτP0 hτP1 hτgap hγ hχs'
      hleftOne hrightOne houterListSound hdecoded

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
