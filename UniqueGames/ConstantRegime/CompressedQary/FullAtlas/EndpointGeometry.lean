import UniqueGames.ConstantRegime.CompressedQary.FullAtlas.EndpointRobust

/-!
# Concrete full-atlas endpoint geometry

This file constructs endpoint and Grassmann-comparison geometry from nonempty patch and
incidence spaces and the uniform sampler's endpoint marginal identities. It also supplies
the binary hyperplane-count bound for lower-face extensions used in the comparison.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_fullAtlasEndpointGeometry : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fullAtlasEndpointGeometry : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {m r : ℕ}

/--
Bundled geometry context for the uniform full-atlas inter-pair sampler.

The context requires nonempty dual-patch, off-diagonal base, and successor Grassmann spaces,
together with the left and right endpoint marginal identities.
-/
structure FullAtlasUniformInterPairContext (m r : ℕ) where
  dualPatchNonempty : Nonempty (FullAtlasDualPatch m r)
  offDiagBaseNonempty : Nonempty (RightQuotientPatchOffDiagBase m r)
  grassSuccNonempty : Nonempty (FullAtlasRobustGrass m (Nat.succ r))
  leftEndpointMarginal :
    ∀ (event : QuotientPatch 2 m r → Prop) [DecidablePred event],
      fullAtlasInterLeftEndpointMass event = fullAtlasPatchEventMass event
  rightEndpointMarginal :
    ∀ (event : QuotientPatch 2 m r → Prop) [DecidablePred event],
      fullAtlasInterRightEndpointMass event = fullAtlasPatchEventMass event

/-- Concrete full-atlas comparison context, with the lower-face cardinality fact pre-normalized. -/
structure FullAtlasUniformComparisonContext (m r : ℕ) extends
    FullAtlasUniformInterPairContext m r where
  grassLowerNonempty : Nonempty (FullAtlasRobustGrass m (Nat.succ r - 2))
  patchOverLowerCardGt : fullAtlasPatchOverLowerCardGt m r

/-- A feasible full-atlas dual patch gives a concrete quotient patch with that dual image. -/
theorem fullAtlasQuotientPatch_nonempty_of_dualPatch
    [Nonempty (FullAtlasDualPatch m r)] :
    Nonempty (QuotientPatch 2 m r) := by
  rcases (inferInstance : Nonempty (FullAtlasDualPatch m r)) with ⟨W⟩
  rcases exists_quotientPatch_dualImageF2_eq (m := m) (r := r) W with
    ⟨patch, _hpatch⟩
  exact ⟨patch⟩

/-- The staged full-atlas inter sampler is nonempty once its Grassmann off-diagonal base is. -/
theorem fullAtlasInterPair_nonempty_of_offDiagBase
    [Nonempty (RightQuotientPatchOffDiagBase m r)] :
    Nonempty (FullAtlasInterPair m r) := by
  rcases (inferInstance : Nonempty (RightQuotientPatchOffDiagBase m r)) with ⟨s⟩
  rcases RightQuotientPatchOffDiagKey.fiber_nonempty (m := m) (r := r) s with
    ⟨fiber⟩
  exact ⟨⟨s, fiber⟩⟩

/--
Concrete binary lower-extension size for the full-atlas comparison layer.

The comparison from representative endpoint agreement to ordinary lower Grassmann pair agreement
only needs that every `(r-1)` lower face has at least two `r`-patches above it.  This is the
finite-dimensional `F₂` hyperplane count with `k = r + 1`.
-/
theorem fullAtlas_patchOverLowerCardGt_of_dim
    [FiniteDimensional F2 (FullAtlasRobustDual m)]
    [Fintype (FullAtlasRobustDual m)]
    (hr : 1 ≤ r)
    (hdimSucc : Nat.succ r ≤ Module.finrank F2 (FullAtlasRobustDual m)) :
    ∀ S : FullAtlasRobustGrass m (Nat.succ r - 2),
      1 <
        Fintype.card
          (FullAtlasRobustPatchOver m
            (j := Nat.succ r - 2) (k := Nat.succ r - 1) S) := by
  intro S
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  exact
    GrassmannAgreement.grassmannPatchOver_hyperplane_card_gt_one_F2
      (V := FullAtlasRobustDual m) (k := Nat.succ r) hk hdimSucc S

/--
Concrete full-atlas endpoint geometry from the uniform full-atlas inter-pair sampler.

This packages the existing left/right endpoint marginal theorems into the sampler contract used
by the robust endpoint route.
-/
theorem fullAtlasEndpointGeometry_of_uniformInterPair
    (ctx : FullAtlasUniformInterPairContext m r) :
    FullAtlasEndpointGeometry m r where
  patchNonempty := by
    let : Nonempty (FullAtlasDualPatch m r) := ctx.dualPatchNonempty
    exact fullAtlasQuotientPatch_nonempty_of_dualPatch (m := m) (r := r)
  interPairNonempty := by
    let : Nonempty (RightQuotientPatchOffDiagBase m r) := ctx.offDiagBaseNonempty
    exact fullAtlasInterPair_nonempty_of_offDiagBase (m := m) (r := r)
  leftEndpointMarginal := ctx.leftEndpointMarginal
  rightEndpointMarginal := ctx.rightEndpointMarginal

/--
Concrete full-atlas Grassmann comparison geometry from the uniform inter-pair sampler and the
standard binary hyperplane-count lower bound.
-/
theorem fullAtlasGrassmannComparisonGeometry_of_uniformInterPair
    (ctx : FullAtlasUniformComparisonContext m r) :
    FullAtlasGrassmannComparisonGeometry m r where
  toFullAtlasEndpointGeometry :=
    fullAtlasEndpointGeometry_of_uniformInterPair (m := m) (r := r) ctx.toFullAtlasUniformInterPairContext
  dualPatchNonempty := ctx.dualPatchNonempty
  grassSuccNonempty := ctx.grassSuccNonempty
  grassLowerNonempty := ctx.grassLowerNonempty
  patchOverLowerCardGt := ctx.patchOverLowerCardGt

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
