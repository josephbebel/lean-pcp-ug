import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.RestrictionAggregateSoundnessF2

/-!
# Cardinality bounds for dependent common-restriction cubes

Every functional on a rank-at-most-`r` common dual image extends to a complete patch functional.
This gives the exact `2 ^ r` common-label cardinality bound and an explicit uniform local
soundness threshold for the repaired consistency games.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_auxiliaryCommonRestrictionCardinality :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_auxiliaryCommonRestrictionCardinality : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

/-- Every linear functional on a complete patch dual image is induced by a small patch label.
The patch shift is restored after applying finite-dimensional bidual evaluation. -/
theorem fullAtlasPatchLabelFunctional_surjective
    {m r : ℕ} (patch : QuotientPatch 2 m r) :
    Function.Surjective
      (fullAtlasPatchLabelFunctional (m := m) (r := r) patch) := by
  classical
  intro f
  let e : Module.Dual F2 (SmallLabelSpace 2 r) ≃ₗ[F2]
      ↥(patch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
    LinearEquiv.ofInjective patch.linearPartF2.dualMap
      (LinearMap.dualMap_injective_of_surjective patch.linearPartF2_surjective)
  let b : SmallLabelSpace 2 r :=
    (Module.evalEquiv F2 (SmallLabelSpace 2 r)).symm (f.comp e.toLinearMap)
  refine ⟨b + patch.data.shift, ?_⟩
  ext φ
  rcases φ.2 with ⟨ψ, hψ⟩
  have hφ :
      φ = ⟨patch.linearPartF2.dualMap ψ, patch.mem_dualImageF2_dualMap ψ⟩ := by
    apply Subtype.ext
    exact hψ.symm
  rw [hφ]
  rw [fullAtlasPatchLabelFunctional,
    patch.observationFunctionalF2_apply_dualMap]
  have he :
      e ψ =
        ⟨patch.linearPartF2.dualMap ψ, patch.mem_dualImageF2_dualMap ψ⟩ := by
    rfl
  rw [← he]
  change ψ ((b + patch.data.shift) - patch.data.shift) = f (e ψ)
  rw [add_sub_cancel_right]
  exact Module.apply_evalEquiv_symm_apply F2 (SmallLabelSpace 2 r) ψ
    (f.comp e.toLinearMap)

/-- The same surjectivity after transporting a concrete patch to its named dual-image fiber. -/
theorem fullAtlasFiberLabelFunctional_surjective
    {m r : ℕ} {W : FullAtlasDualPatch m r}
    (patch : QuotientPatchFiberByDual m r W) :
    Function.Surjective
      (fullAtlasFiberLabelFunctional (m := m) (r := r) patch) := by
  rcases patch with ⟨patch, rfl⟩
  exact fullAtlasPatchLabelFunctional_surjective patch

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Every left common functional extends to a source-patch local label. -/
theorem auxiliaryLeftCommonSrcLabel_surjective
    (e : AuxiliaryLeftConsistencyBaseEdge G r) :
    Function.Surjective (auxiliaryLeftCommonSrcLabel e) := by
  classical
  cases e with
  | inter data =>
      intro f
      rcases LinearMap.exists_extend f with ⟨g, hg⟩
      let gW :
          ↥(data.2.leftPatch.dualImageF2 :
            Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) →ₗ[F2] F2 :=
        g.comp (data.2.leftPatch.dualImageF2 :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))).subtype
      rcases fullAtlasPatchLabelFunctional_surjective data.2.leftPatch gW with
        ⟨a, ha⟩
      refine ⟨a, ?_⟩
      ext x
      change
        fullAtlasPatchLabelFunctional data.2.leftPatch a ⟨x.1, x.2.1⟩ = f x
      rw [ha]
      exact LinearMap.congr_fun hg x
  | fiber data =>
      exact fullAtlasFiberLabelFunctional_surjective data.2.p1

/-- Every right common functional extends to a source-patch local label. -/
theorem auxiliaryRightCommonSrcLabel_surjective
    (e : AuxiliaryRightConsistencyBaseEdge G r) :
    Function.Surjective (auxiliaryRightCommonSrcLabel e) := by
  classical
  cases e with
  | inter data =>
      intro f
      rcases LinearMap.exists_extend f with ⟨g, hg⟩
      let gW :
          ↥(data.2.leftPatch.dualImageF2 :
            Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b))) →ₗ[F2] F2 :=
        g.comp (data.2.leftPatch.dualImageF2 :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b))).subtype
      rcases fullAtlasPatchLabelFunctional_surjective data.2.leftPatch gW with
        ⟨a, ha⟩
      refine ⟨a, ?_⟩
      ext x
      change
        fullAtlasPatchLabelFunctional data.2.leftPatch a ⟨x.1, x.2.1⟩ = f x
      rw [ha]
      exact LinearMap.congr_fun hg x
  | fiber data =>
      exact fullAtlasFiberLabelFunctional_surjective data.2.p1

/-- A left common functional space has at most the `2 ^ r` complete patch labels. -/
theorem auxiliaryLeftCommonLabel_card_le
    (e : AuxiliaryLeftConsistencyBaseEdge G r) :
    Fintype.card (AuxiliaryLeftCommonLabel e) ≤ 2 ^ r := by
  have hcard := Fintype.card_le_of_surjective
    (auxiliaryLeftCommonSrcLabel e)
    (auxiliaryLeftCommonSrcLabel_surjective e)
  simpa using hcard

/-- A right common functional space has at most the `2 ^ r` complete patch labels. -/
theorem auxiliaryRightCommonLabel_card_le
    (e : AuxiliaryRightConsistencyBaseEdge G r) :
    Fintype.card (AuxiliaryRightCommonLabel e) ≤ 2 ^ r := by
  have hcard := Fintype.card_le_of_surjective
    (auxiliaryRightCommonSrcLabel e)
    (auxiliaryRightCommonSrcLabel_surjective e)
  simpa using hcard

/-- The local Fourier threshold is monotone in the cardinality of its label space. -/
theorem auxiliaryCommonRestrictionLocalThreshold_mono_card
    {commonR commonS : ℕ} (hcard : commonR ≤ commonS)
    (ρ : ℝ) (L : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    auxiliaryCommonRestrictionLocalThreshold commonR ρ L κ ≤
      auxiliaryCommonRestrictionLocalThreshold commonS ρ L κ := by
  unfold auxiliaryCommonRestrictionLocalThreshold
  have hcast : (commonR : ℝ) ≤ (commonS : ℝ) := by
    exact_mod_cast hcard
  have hinside :
      (commonR : ℝ) * (L : ℝ) * (1 - 1 / (2 : ℝ)) ≤
        (commonS : ℝ) * (L : ℝ) * (1 - 1 / (2 : ℝ)) := by
    gcongr
  have hsqrt := Real.sqrt_le_sqrt hinside
  have hmul :
      2 * Real.sqrt ((commonR : ℝ) * (L : ℝ) * (1 - 1 / (2 : ℝ))) * κ ≤
        2 * Real.sqrt ((commonS : ℝ) * (L : ℝ) * (1 - 1 / (2 : ℝ))) * κ := by
    gcongr
  linarith

/-- Explicit uniform threshold obtained by replacing each common-label cardinality with `2 ^ r`. -/
def auxiliaryCommonRestrictionUniformThreshold
    (r : ℕ) (ρ : ℝ) (L : ℕ) (κ : ℝ) : ℝ :=
  auxiliaryCommonRestrictionLocalThreshold (2 ^ r) ρ L κ

/-- The uniform common-restriction threshold is the threshold of the existing useful decoder. -/
theorem auxiliaryCommonRestrictionUniformThreshold_eq_usefulDecoder
    {R : ℕ} (ιA : SmallLabelSpace 2 r ≃ Fin R) (ρ : ℝ)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ) :
    auxiliaryCommonRestrictionUniformThreshold r ρ Dcross.L Dcross.κ = Dcross.τ := by
  have hR : 2 ^ r = R := by
    simpa using Fintype.card_congr ιA
  subst R
  simpa [auxiliaryCommonRestrictionUniformThreshold,
    auxiliaryCommonRestrictionLocalThreshold] using Dcross.τ_def.symm

/-- The explicit uniform threshold has the strict upper bound required for scalar inversion. -/
theorem auxiliaryCommonRestrictionUniformThreshold_lt_one
    {R : ℕ} (ιA : SmallLabelSpace 2 r ≃ Fin R) (ρ : ℝ)
    (Dcross : UsefulLocalCrossPairDecoder 2 R (SmallLabelSpace 2 r) ιA ρ) :
    auxiliaryCommonRestrictionUniformThreshold r ρ Dcross.L Dcross.κ < 1 := by
  rw [auxiliaryCommonRestrictionUniformThreshold_eq_usefulDecoder ιA ρ Dcross]
  exact Dcross.τ_lt_one

/-- Left repaired soundness with the explicit `2 ^ r` common-label threshold. -/
theorem auxiliaryLeftCommonRestrictionValue_le_uniformThreshold
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftCommonRestrictionValue baseWeight ρ ℓ ≤
      auxiliaryCommonRestrictionUniformThreshold r ρ L κ +
        (1 - auxiliaryCommonRestrictionUniformThreshold r ρ L κ) *
          auxiliaryLeftCommonScoreCompatibleMass baseWeight L κ ℓ := by
  apply auxiliaryLeftCommonRestrictionValue_le_tau_add_scoreCompatibleMass
    baseWeight hbase hρ L hκ ℓ
    (auxiliaryCommonRestrictionUniformThreshold r ρ L κ)
  intro e
  exact auxiliaryCommonRestrictionLocalThreshold_mono_card
    (auxiliaryLeftCommonLabel_card_le e) ρ L hκ.le

/-- Right repaired soundness with the explicit `2 ^ r` common-label threshold. -/
theorem auxiliaryRightCommonRestrictionValue_le_uniformThreshold
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightCommonRestrictionValue baseWeight ρ ℓ ≤
      auxiliaryCommonRestrictionUniformThreshold r ρ L κ +
        (1 - auxiliaryCommonRestrictionUniformThreshold r ρ L κ) *
          auxiliaryRightCommonScoreCompatibleMass baseWeight L κ ℓ := by
  apply auxiliaryRightCommonRestrictionValue_le_tau_add_scoreCompatibleMass
    baseWeight hbase hρ L hκ ℓ
    (auxiliaryCommonRestrictionUniformThreshold r ρ L κ)
  intro e
  exact auxiliaryCommonRestrictionLocalThreshold_mono_card
    (auxiliaryRightCommonLabel_card_le e) ρ L hκ.le

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
