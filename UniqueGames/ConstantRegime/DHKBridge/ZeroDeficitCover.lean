import UniqueGames.ConstantRegime.CompressedQary.ListCover.Compactness
import UniqueGames.ConstantRegime.DHKBridge.EmptyPropagation

/-!
# §6: arbitrary-list zero-deficit full-atlas cover via affine closure

This standalone file proves the arbitrary-list zero-deficit approximate-cover theorem
`fullAtlasListZeroDeficitApproxCover_F2` (statement `cover6_proof`) by *reduction* to the
affine-closed theorem `fullAtlasListZeroDeficitApproxCoverAffineClosed_F2`.  To keep the file
free of the affine-closed `sorry`, the affine-closed statement is taken as a hypothesis
parameter `affineClosed`.

The reduction follows §6 of the design note:
1. preservation of inter cover-agreement under pointwise affine closure
   (`interPairCoverAgree_affineClosureLists`), the missing companion to the existing
   `fiberPairCoverAgree_affineClosureLists`;
2. build affine-closed lists (handling empty patches);
3. convert pairwise preservation to averaged `= 1` form;
4. apply the affine-closed theorem at size `2^M`;
5. conclude by monotonicity of non-cover mass under pointwise inclusion.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators Classical

noncomputable section

local instance instFactNatPrimeTwo_compactness6 : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_compactness6 : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {m r : ℕ}

/-! ## Restriction of a patch functional to a sub-space, as a linear map. -/

/--
Restrict a Grassmann functional on `W` to the sub-submodule `inf ≤ W`, viewed as a linear map
into the dual of `inf`.  This is linear in the functional.
-/
def interInfRestrictMap
    (W : FullAtlasDualPatch m r)
    (inf : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
    (hinf : inf ≤ (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) :
    (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W) →ₗ[F2]
      Module.Dual F2 inf where
  toFun φ := φ.comp (Submodule.inclusion hinf)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

@[simp]
theorem interInfRestrictMap_apply
    (W : FullAtlasDualPatch m r)
    (inf : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
    (hinf : inf ≤ (W : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
    (φ : GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W)
    (x : inf) :
    interInfRestrictMap W inf hinf φ x = φ (Submodule.inclusion hinf x) := rfl

/-- The intersection of the two dual images of an inter pair. -/
def interPairInf (pair : FullAtlasInterPair m r) :
    Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)) :=
  (pair.leftPatch.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊓
    (pair.rightPatch.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))

theorem interPairInf_le_left (pair : FullAtlasInterPair m r) :
    interPairInf pair ≤
      (pair.leftPatch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
  inf_le_left

theorem interPairInf_le_right (pair : FullAtlasInterPair m r) :
    interPairInf pair ≤
      (pair.rightPatch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) :=
  inf_le_right

/--
`AgreeOnInf` of two patch functionals is equality after restriction to the intersection.

This is the bridge that turns the inter cover-agreement (a pointwise `AgreeOnInf` relation)
into an equality of restricted functionals, which is exactly the form preserved by linear
images and hence by affine closure.
-/
theorem agreeOnInf_iff_interInfRestrict_eq
    (pair : FullAtlasInterPair m r)
    (fL : GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) pair.leftPatch.dualImageF2)
    (fR : GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) pair.rightPatch.dualImageF2) :
    GrassmannAgreement.GrassmannFunctional.AgreeOnInf fL fR ↔
      interInfRestrictMap pair.leftPatch.dualImageF2 (interPairInf pair)
          (interPairInf_le_left pair) fL =
        interInfRestrictMap pair.rightPatch.dualImageF2 (interPairInf pair)
          (interPairInf_le_right pair) fR := by
  constructor
  · intro h
    ext x
    obtain ⟨xL, xR⟩ := Submodule.mem_inf.mp x.2
    have hleft :
        Submodule.inclusion (interPairInf_le_left pair) x =
          (⟨x.1, xL⟩ :
            (pair.leftPatch.dualImageF2 :
              Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) := by
      apply Subtype.ext
      rfl
    have hright :
        Submodule.inclusion (interPairInf_le_right pair) x =
          (⟨x.1, xR⟩ :
            (pair.rightPatch.dualImageF2 :
              Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) := by
      apply Subtype.ext
      rfl
    rw [interInfRestrictMap_apply, interInfRestrictMap_apply, hleft, hright]
    exact h x.1 xL xR
  · intro h x hxL hxR
    have hx : x ∈ interPairInf pair := Submodule.mem_inf.mpr ⟨hxL, hxR⟩
    have := LinearMap.congr_fun h ⟨x, hx⟩
    have hleft :
        Submodule.inclusion (interPairInf_le_left pair) (⟨x, hx⟩ : interPairInf pair) =
          (⟨x, hxL⟩ :
            (pair.leftPatch.dualImageF2 :
              Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) := by
      apply Subtype.ext
      rfl
    have hright :
        Submodule.inclusion (interPairInf_le_right pair) (⟨x, hx⟩ : interPairInf pair) =
          (⟨x, hxR⟩ :
            (pair.rightPatch.dualImageF2 :
              Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) := by
      apply Subtype.ext
      rfl
    rw [interInfRestrictMap_apply, interInfRestrictMap_apply, hleft, hright] at this
    exact this

/-! ## The composite affine map `a ↦ restrict(φ_patch a)`. -/

/-- Linear part of the restricted patch-label functional map for the left endpoint. -/
def interLeftRestrictLinear (pair : FullAtlasInterPair m r) :
    SmallLabelSpace 2 r →ₗ[F2] Module.Dual F2 (interPairInf pair) :=
  (interInfRestrictMap pair.leftPatch.dualImageF2 (interPairInf pair)
      (interPairInf_le_left pair)).comp
    (fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) pair.leftPatch)

/-- Constant translation of the restricted patch-label functional map for the left endpoint. -/
def interLeftRestrictConst (pair : FullAtlasInterPair m r) :
    Module.Dual F2 (interPairInf pair) :=
  interInfRestrictMap pair.leftPatch.dualImageF2 (interPairInf pair)
      (interPairInf_le_left pair)
    (-fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) pair.leftPatch
      pair.leftPatch.data.shift)

/-- Linear part of the restricted patch-label functional map for the right endpoint. -/
def interRightRestrictLinear (pair : FullAtlasInterPair m r) :
    SmallLabelSpace 2 r →ₗ[F2] Module.Dual F2 (interPairInf pair) :=
  (interInfRestrictMap pair.rightPatch.dualImageF2 (interPairInf pair)
      (interPairInf_le_right pair)).comp
    (fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) pair.rightPatch)

/-- Constant translation of the restricted patch-label functional map for the right endpoint. -/
def interRightRestrictConst (pair : FullAtlasInterPair m r) :
    Module.Dual F2 (interPairInf pair) :=
  interInfRestrictMap pair.rightPatch.dualImageF2 (interPairInf pair)
      (interPairInf_le_right pair)
    (-fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) pair.rightPatch
      pair.rightPatch.data.shift)

/-- The restricted left patch-label functional map is the displayed affine map. -/
theorem interLeftRestrict_eq
    (pair : FullAtlasInterPair m r) (a : SmallLabelSpace 2 r) :
    interInfRestrictMap pair.leftPatch.dualImageF2 (interPairInf pair)
        (interPairInf_le_left pair)
        (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.leftPatch a) =
      interLeftRestrictLinear pair a + interLeftRestrictConst pair := by
  rw [fullAtlasPatchLabelFunctional_eq_linearPart_add_shift]
  rw [map_add]
  rfl

/-- The restricted right patch-label functional map is the displayed affine map. -/
theorem interRightRestrict_eq
    (pair : FullAtlasInterPair m r) (b : SmallLabelSpace 2 r) :
    interInfRestrictMap pair.rightPatch.dualImageF2 (interPairInf pair)
        (interPairInf_le_right pair)
        (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.rightPatch b) =
      interRightRestrictLinear pair b + interRightRestrictConst pair := by
  rw [fullAtlasPatchLabelFunctional_eq_linearPart_add_shift]
  rw [map_add]
  rfl

/-! ## Inter cover-agreement as image-set equality, and its affine-closure preservation. -/

/-- Restricted left patch-label functional of a candidate label. -/
def interLeftRestrictLabel
    (pair : FullAtlasInterPair m r) (a : SmallLabelSpace 2 r) :
    Module.Dual F2 (interPairInf pair) :=
  interInfRestrictMap pair.leftPatch.dualImageF2 (interPairInf pair)
    (interPairInf_le_left pair)
    (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.leftPatch a)

/-- Restricted right patch-label functional of a candidate label. -/
def interRightRestrictLabel
    (pair : FullAtlasInterPair m r) (b : SmallLabelSpace 2 r) :
    Module.Dual F2 (interPairInf pair) :=
  interInfRestrictMap pair.rightPatch.dualImageF2 (interPairInf pair)
    (interPairInf_le_right pair)
    (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.rightPatch b)

theorem interLeftRestrictLabel_eq_affine
    (pair : FullAtlasInterPair m r) (a : SmallLabelSpace 2 r) :
    interLeftRestrictLabel pair a =
      interLeftRestrictLinear pair a + interLeftRestrictConst pair :=
  interLeftRestrict_eq pair a

theorem interRightRestrictLabel_eq_affine
    (pair : FullAtlasInterPair m r) (b : SmallLabelSpace 2 r) :
    interRightRestrictLabel pair b =
      interRightRestrictLinear pair b + interRightRestrictConst pair :=
  interRightRestrict_eq pair b

/--
Inter cover-agreement of `lists` on `pair` is equality of the restricted candidate-functional
image sets.
-/
theorem interPairCoverAgree_iff_image_eq
    (lists : FullAtlasPatchLists m r) (pair : FullAtlasInterPair m r) :
    fullAtlasListInterPairCoverAgree lists pair ↔
      (lists pair.leftPatch).image (interLeftRestrictLabel pair) =
        (lists pair.rightPatch).image (interRightRestrictLabel pair) := by
  classical
  unfold fullAtlasListInterPairCoverAgree
  rw [Finset.ext_iff]
  constructor
  · rintro ⟨hLR, hRL⟩
    intro φ
    constructor
    · intro hφ
      rcases Finset.mem_image.mp hφ with ⟨a, ha, haφ⟩
      rcases hLR a ha with ⟨b, hb, hab⟩
      refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
      rw [← haφ]
      have := (agreeOnInf_iff_interInfRestrict_eq pair
        (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.leftPatch a)
        (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.rightPatch b)).mp hab
      simpa [interLeftRestrictLabel, interRightRestrictLabel] using this.symm
    · intro hφ
      rcases Finset.mem_image.mp hφ with ⟨b, hb, hbφ⟩
      rcases hRL b hb with ⟨a, ha, hab⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      rw [← hbφ]
      have := (agreeOnInf_iff_interInfRestrict_eq pair
        (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.leftPatch a)
        (fullAtlasPatchLabelFunctional (m := m) (r := r) pair.rightPatch b)).mp hab
      simpa [interLeftRestrictLabel, interRightRestrictLabel] using this
  · intro hImg
    constructor
    · intro a ha
      have hmem : interLeftRestrictLabel pair a ∈
          (lists pair.leftPatch).image (interLeftRestrictLabel pair) :=
        Finset.mem_image.mpr ⟨a, ha, rfl⟩
      rw [hImg] at hmem
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hbφ⟩
      refine ⟨b, hb, ?_⟩
      apply (agreeOnInf_iff_interInfRestrict_eq pair _ _).mpr
      simpa [interLeftRestrictLabel, interRightRestrictLabel] using hbφ.symm
    · intro b hb
      have hmem : interRightRestrictLabel pair b ∈
          (lists pair.rightPatch).image (interRightRestrictLabel pair) :=
        Finset.mem_image.mpr ⟨b, hb, rfl⟩
      rw [← hImg] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a, ha, haφ⟩
      refine ⟨a, ha, ?_⟩
      apply (agreeOnInf_iff_interInfRestrict_eq pair _ _).mpr
      simpa [interLeftRestrictLabel, interRightRestrictLabel] using haφ

/--
Image-set commutation of the restricted-left map with affine closure.
-/
theorem image_interLeftRestrictLabel_affineClosure
    (pair : FullAtlasInterPair m r)
    (s : Finset (SmallLabelSpace 2 r)) (base : SmallLabelSpace 2 r) :
    (finsetAffineClosureF2 s base).image (interLeftRestrictLabel pair) =
      finsetAffineClosureF2 (s.image (interLeftRestrictLabel pair))
        (interLeftRestrictLabel pair base) := by
  classical
  have hpoint :
      ∀ x, interLeftRestrictLabel pair x =
        interLeftRestrictLinear pair x + interLeftRestrictConst pair :=
    interLeftRestrictLabel_eq_affine pair
  have hclosure :
      (finsetAffineClosureF2 s base).image (interLeftRestrictLabel pair) =
        (finsetAffineClosureF2 s base).image
          (fun x => interLeftRestrictLinear pair x + interLeftRestrictConst pair) := by
    apply Finset.image_congr
    intro x _
    exact hpoint x
  have hsrc :
      s.image (interLeftRestrictLabel pair) =
        s.image (fun x => interLeftRestrictLinear pair x + interLeftRestrictConst pair) := by
    apply Finset.image_congr
    intro x _
    exact hpoint x
  rw [hclosure, hsrc, hpoint base]
  exact image_finsetAffineClosureF2_affineMap
    (interLeftRestrictLinear pair) (interLeftRestrictConst pair) s base

/--
Image-set commutation of the restricted-right map with affine closure.
-/
theorem image_interRightRestrictLabel_affineClosure
    (pair : FullAtlasInterPair m r)
    (s : Finset (SmallLabelSpace 2 r)) (base : SmallLabelSpace 2 r) :
    (finsetAffineClosureF2 s base).image (interRightRestrictLabel pair) =
      finsetAffineClosureF2 (s.image (interRightRestrictLabel pair))
        (interRightRestrictLabel pair base) := by
  classical
  have hpoint :
      ∀ x, interRightRestrictLabel pair x =
        interRightRestrictLinear pair x + interRightRestrictConst pair :=
    interRightRestrictLabel_eq_affine pair
  have hclosure :
      (finsetAffineClosureF2 s base).image (interRightRestrictLabel pair) =
        (finsetAffineClosureF2 s base).image
          (fun x => interRightRestrictLinear pair x + interRightRestrictConst pair) := by
    apply Finset.image_congr
    intro x _
    exact hpoint x
  have hsrc :
      s.image (interRightRestrictLabel pair) =
        s.image (fun x => interRightRestrictLinear pair x + interRightRestrictConst pair) := by
    apply Finset.image_congr
    intro x _
    exact hpoint x
  rw [hclosure, hsrc, hpoint base]
  exact image_finsetAffineClosureF2_affineMap
    (interRightRestrictLinear pair) (interRightRestrictConst pair) s base

/-! ## Pointwise affine closure of arbitrary nonempty local lists.

When every local list is nonempty, the existing `FullAtlasPatchCandidateLists.affineClosureLists`
gives genuine affine cosets of size at most `2^M`.  The empty case is handled separately by the
all-or-nothing emptiness dichotomy.  We package the all-nonempty closure directly.
-/

/-- Chosen base point for the affine closure of one nonempty local list. -/
noncomputable def listBase
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty)
    (patch : QuotientPatch 2 m r) : SmallLabelSpace 2 r :=
  (hne patch).choose

theorem listBase_mem
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty)
    (patch : QuotientPatch 2 m r) :
    listBase lists hne patch ∈ lists patch :=
  (hne patch).choose_spec

/-- Pointwise affine closure of a nonempty local-list system around chosen bases. -/
noncomputable def affineClosedLists
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty) :
    FullAtlasPatchLists m r :=
  fun patch => finsetAffineClosureF2 (lists patch) (listBase lists hne patch)

theorem subset_affineClosedLists
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty) (patch) :
    lists patch ⊆ affineClosedLists lists hne patch :=
  subset_finsetAffineClosureF2 (lists patch) (listBase lists hne patch)

theorem affineClosedLists_nonempty
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty) (patch) :
    (affineClosedLists lists hne patch).Nonempty :=
  ⟨listBase lists hne patch,
    subset_affineClosedLists lists hne patch (listBase_mem lists hne patch)⟩

theorem affineClosedLists_card_le_pow {M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty)
    (hcard : ∀ patch, (lists patch).card ≤ M) (patch) :
    (affineClosedLists lists hne patch).card ≤ 2 ^ M := by
  calc
    (affineClosedLists lists hne patch).card ≤ 2 ^ (lists patch).card :=
      finsetAffineClosureF2_card_le_pow_card (lists patch) (listBase lists hne patch)
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (hcard patch)

theorem affineClosedLists_affineClosed
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty) :
    FullAtlasPatchListsAffineClosed (affineClosedLists lists hne) := by
  intro patch
  exact finsetAffineClosureF2_isAffineCoset_smallLabel (lists patch) (listBase lists hne patch)

/-! ## Inter cover-agreement survives pointwise affine closure. -/

/--
Exact inter cover-agreement is preserved by pointwise affine closure of nonempty local lists.

The proof reduces inter cover-agreement to restricted-image-set equality, uses affine-closure
commutation for the restricted left/right maps, and basepoint independence of affine closure.
This is the inter analogue of `fiberPairCoverAgree_affineClosureLists`.
-/
theorem interPairCoverAgree_affineClosureLists
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty)
    {pair : FullAtlasInterPair m r}
    (hcover : fullAtlasListInterPairCoverAgree lists pair) :
    fullAtlasListInterPairCoverAgree (affineClosedLists lists hne) pair := by
  classical
  -- Original cover-agreement as restricted-image equality.
  have horig :
      (lists pair.leftPatch).image (interLeftRestrictLabel pair) =
        (lists pair.rightPatch).image (interRightRestrictLabel pair) :=
    (interPairCoverAgree_iff_image_eq lists pair).mp hcover
  -- Closure-image of the left closed list.
  have hleft_image :
      (affineClosedLists lists hne pair.leftPatch).image (interLeftRestrictLabel pair) =
        finsetAffineClosureF2
          ((lists pair.leftPatch).image (interLeftRestrictLabel pair))
          (interLeftRestrictLabel pair (listBase lists hne pair.leftPatch)) := by
    unfold affineClosedLists
    exact image_interLeftRestrictLabel_affineClosure pair
      (lists pair.leftPatch) (listBase lists hne pair.leftPatch)
  have hright_image :
      (affineClosedLists lists hne pair.rightPatch).image (interRightRestrictLabel pair) =
        finsetAffineClosureF2
          ((lists pair.rightPatch).image (interRightRestrictLabel pair))
          (interRightRestrictLabel pair (listBase lists hne pair.rightPatch)) := by
    unfold affineClosedLists
    exact image_interRightRestrictLabel_affineClosure pair
      (lists pair.rightPatch) (listBase lists hne pair.rightPatch)
  -- The two restricted base images lie in the common original image set.
  have hbaseL_mem :
      interLeftRestrictLabel pair (listBase lists hne pair.leftPatch) ∈
        (lists pair.rightPatch).image (interRightRestrictLabel pair) := by
    rw [← horig]
    exact Finset.mem_image.mpr ⟨listBase lists hne pair.leftPatch,
      listBase_mem lists hne pair.leftPatch, rfl⟩
  have hbaseR_mem :
      interRightRestrictLabel pair (listBase lists hne pair.rightPatch) ∈
        (lists pair.rightPatch).image (interRightRestrictLabel pair) :=
    Finset.mem_image.mpr ⟨listBase lists hne pair.rightPatch,
      listBase_mem lists hne pair.rightPatch, rfl⟩
  -- Closure of the common image set is basepoint-independent between the two base images.
  have hclosure_eq :
      finsetAffineClosureF2
          ((lists pair.leftPatch).image (interLeftRestrictLabel pair))
          (interLeftRestrictLabel pair (listBase lists hne pair.leftPatch)) =
        finsetAffineClosureF2
          ((lists pair.rightPatch).image (interRightRestrictLabel pair))
          (interRightRestrictLabel pair (listBase lists hne pair.rightPatch)) := by
    calc
      finsetAffineClosureF2
          ((lists pair.leftPatch).image (interLeftRestrictLabel pair))
          (interLeftRestrictLabel pair (listBase lists hne pair.leftPatch))
          =
        finsetAffineClosureF2
          ((lists pair.rightPatch).image (interRightRestrictLabel pair))
          (interLeftRestrictLabel pair (listBase lists hne pair.leftPatch)) := by
            rw [horig]
      _ =
        finsetAffineClosureF2
          ((lists pair.rightPatch).image (interRightRestrictLabel pair))
          (interRightRestrictLabel pair (listBase lists hne pair.rightPatch)) :=
            finsetAffineClosureF2_eq_of_base_mem
              ((lists pair.rightPatch).image (interRightRestrictLabel pair))
              hbaseL_mem hbaseR_mem
  -- Conclude restricted-image equality for the closed lists, then re-derive cover-agreement.
  apply (interPairCoverAgree_iff_image_eq (affineClosedLists lists hne) pair).mpr
  rw [hleft_image, hright_image, hclosure_eq]

/-! ## Fiber cover-agreement survives pointwise affine closure (reusing existing infra). -/

/-- Package nonempty bounded local lists as a `FullAtlasPatchCandidateLists`. -/
noncomputable def toCandidateLists {M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hM : 0 < M)
    (hne : ∀ patch, (lists patch).Nonempty)
    (hcard : ∀ patch, (lists patch).card ≤ M) :
    FullAtlasPatchCandidateLists m r M where
  lists := lists
  M_pos := hM
  nonempty := hne
  card_le := hcard

/--
The empty-aware affine-closed lists coincide (patchwise) with the packaged-candidate affine
closure, since the affine closure is basepoint-independent inside the list.
-/
theorem affineClosedLists_eq_candidateClosure {M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hM : 0 < M)
    (hne : ∀ patch, (lists patch).Nonempty)
    (hcard : ∀ patch, (lists patch).card ≤ M) (patch) :
    affineClosedLists lists hne patch =
      (toCandidateLists lists hM hne hcard).affineClosureLists patch := by
  unfold affineClosedLists FullAtlasPatchCandidateLists.affineClosureLists
  apply finsetAffineClosureF2_eq_of_base_mem
  · exact listBase_mem lists hne patch
  · exact Classical.choose_spec
      ((toCandidateLists lists hM hne hcard).nonempty patch)

/-- Exact fiber cover-agreement is preserved by the empty-aware affine closure. -/
theorem fiberPairCoverAgree_affineClosedLists {M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hM : 0 < M)
    (hne : ∀ patch, (lists patch).Nonempty)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    {pair : FullAtlasFiberPair m r}
    [Fintype
      (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) pair.W)]
    (hcover : fullAtlasListFiberPairCoverAgree lists pair) :
    fullAtlasListFiberPairCoverAgree (affineClosedLists lists hne) pair := by
  have hcand :=
    (toCandidateLists lists hM hne hcard).fiberPairCoverAgree_affineClosureLists
      (pair := pair) hcover
  -- Rewrite both fiber lists to the candidate closure.
  have h1 := affineClosedLists_eq_candidateClosure lists hM hne hcard pair.p1.1
  have h2 := affineClosedLists_eq_candidateClosure lists hM hne hcard pair.p2.1
  unfold fullAtlasListFiberPairCoverAgree at hcand ⊢
  rw [show (affineClosedLists lists hne) pair.p1.1 =
        (toCandidateLists lists hM hne hcard).affineClosureLists pair.p1.1 from h1,
      show (affineClosedLists lists hne) pair.p2.1 =
        (toCandidateLists lists hM hne hcard).affineClosureLists pair.p2.1 from h2]
  exact hcand

/-! ## Averaged `= 1` agreement for the affine-closed lists. -/

/--
If the input inter cover-agreement averages to `1`, so does the affine-closed inter
cover-agreement.

When `FullAtlasInterPair m r` is empty the averaged agreement is `0`, contradicting the input
hypothesis, so the conclusion holds vacuously; when it is nonempty the input gives pointwise
agreement, preservation transports it to the closed lists, and the averaged value is again `1`.
-/
theorem affineClosedLists_interCoverAgreement_eq_one
    (lists : FullAtlasPatchLists m r)
    (hne : ∀ patch, (lists patch).Nonempty)
    (hinter : fullAtlasListInterCoverAgreement lists = 1) :
    fullAtlasListInterCoverAgreement (affineClosedLists lists hne) = 1 := by
  classical
  by_cases hpair : Nonempty (FullAtlasInterPair m r)
  · have := hpair
    unfold fullAtlasListInterCoverAgreement
    rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
    refine (finiteAvg_indicator_eq_one_iff
      (fun pair : FullAtlasInterPair m r =>
        fullAtlasListInterPairCoverAgree (affineClosedLists lists hne) pair)).mpr ?_
    intro pair
    exact interPairCoverAgree_affineClosureLists lists hne
      (fullAtlasListInterPairCoverAgree_of_coverAgreement_eq_one lists hinter pair)
  · -- Empty pair type: the input averaged agreement is `0`, contradicting `hinter = 1`.
    have : IsEmpty (FullAtlasInterPair m r) := not_nonempty_iff.mp hpair
    exfalso
    rw [show fullAtlasListInterCoverAgreement lists = 0 by
      unfold fullAtlasListInterCoverAgreement
      rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
      simp [Probability.avg]] at hinter
    norm_num at hinter

/--
If the input fiber cover-agreement averages to `1`, so does the affine-closed fiber
cover-agreement.
-/
theorem affineClosedLists_fiberCoverAgreement_eq_one {M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hM : 0 < M)
    (hne : ∀ patch, (lists patch).Nonempty)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    [∀ pair : FullAtlasFiberPair m r,
      Fintype
        (GrassmannAgreement.GrassmannFunctional F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) pair.W)]
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1) :
    fullAtlasListFiberCoverAgreement (affineClosedLists lists hne) = 1 := by
  classical
  by_cases hpair : Nonempty (FullAtlasFiberPair m r)
  · have := hpair
    unfold fullAtlasListFiberCoverAgreement
    refine (finiteAvg_indicator_eq_one_iff
      (fun pair : FullAtlasFiberPair m r =>
        fullAtlasListFiberPairCoverAgree (affineClosedLists lists hne) pair)).mpr ?_
    intro pair
    exact fiberPairCoverAgree_affineClosedLists lists hM hne hcard
      (fullAtlasListFiberPairCoverAgree_of_coverAgreement_eq_one lists hfiber pair)
  · have : IsEmpty (FullAtlasFiberPair m r) := not_nonempty_iff.mp hpair
    exfalso
    rw [show fullAtlasListFiberCoverAgreement lists = 0 by
      unfold fullAtlasListFiberCoverAgreement
      simp [Probability.avg]] at hfiber
    norm_num at hfiber

/-! ## All-or-nothing emptiness dichotomy under exact agreement.

Under exact (`= 1`) fiber and inter cover-agreement, list emptiness is constant across the whole
full-atlas: either every patch list is empty or every patch list is nonempty.  This is the global
connectivity propagation of the empty-propagation pair lemmas
(`fullAtlasListInterPairCoverAgree_left/right_eq_empty_of_...`,
`fullAtlasListFiberPairCoverAgree_first/second_eq_empty_of_...`) along the Grassmann/fiber atlas
graph, which is connected for `2 ≤ r ≤ m`.  It is exactly the connectivity used by Lemma 5.2 of
the affine-sheaf descent; here it is needed only as a `0/1` emptiness propagation, not the full
annihilator descent. -/

/--
All-or-nothing emptiness: under exact fiber and inter cover-agreement, if some patch list is
empty then every patch list is empty.

The full proof is the Grassmann/fiber-graph connectivity propagation of the pairwise
empty-propagation lemmas.  It is isolated here as the only genuinely-hard residual sub-step of the
§6 reduction; all the affine-closure machinery around it is fully proven.
-/
theorem forall_eq_empty_of_exists_eq_empty
    {m r : ℕ} (hr2 : 2 ≤ r)
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {patch0 : QuotientPatch 2 m r}
    (hempty : lists patch0 = ∅) :
    ∀ patch, lists patch = ∅ :=
  forall_lists_eq_empty_of_exists (le_trans (by norm_num) hr2) lists hfiber hinter hempty

/-- Either every patch list is empty, or every patch list is nonempty. -/
theorem forall_eq_empty_or_forall_nonempty
    {m r : ℕ} (hr2 : 2 ≤ r)
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1) :
    (∀ patch, lists patch = ∅) ∨ (∀ patch, (lists patch).Nonempty) := by
  classical
  by_cases hex : ∃ patch0, lists patch0 = ∅
  · obtain ⟨patch0, hpatch0⟩ := hex
    exact Or.inl (forall_eq_empty_of_exists_eq_empty hr2 lists hfiber hinter hpatch0)
  · simp only [not_exists, ← Finset.nonempty_iff_ne_empty] at hex
    exact Or.inr hex

/-! ## The §6 reduction theorem. -/

/-- Size identity: the affine-closed budget at `2^M` is the public arbitrary-list budget at `M`. -/
theorem affineClosedCoverGlobalListSize_pow_eq_coverGlobalListSize
    (r M : ℕ) (η : ℝ) :
    fullAtlasListAffineClosedCoverGlobalListSize r (2 ^ M) η =
      fullAtlasListCoverGlobalListSize r M η := rfl

/--
Arbitrary-list zero-deficit approximate full-atlas list cover over `F₂`, by reduction to the
affine-closed theorem.

The affine-closed theorem is consumed as the hypothesis `affineClosed` so that this proof does
not depend on its `sorry` placeholder.  The reduction itself is complete except for the isolated
all-or-nothing emptiness propagation `forall_eq_empty_of_exists_eq_empty`.
-/
theorem cover6_proof
    (affineClosed :
      ∀ {m r M : ℕ}, [Nonempty (QuotientPatch 2 m r)] →
        2 ≤ r → r ≤ m →
        (lists : FullAtlasPatchLists m r) →
        FullAtlasPatchListsAffineClosed lists →
        (∀ patch, (lists patch).card ≤ M) →
        fullAtlasListFiberCoverAgreement lists = 1 →
        fullAtlasListInterCoverAgreement lists = 1 →
        ∀ {η : ℝ}, 0 < η →
          ∃ Λ : FullAtlasGlobalList m,
            Λ.card ≤ fullAtlasListAffineClosedCoverGlobalListSize r M η ∧
            fullAtlasListNoncoverMass lists Λ ≤ η)
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (lists : FullAtlasPatchLists m r)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ fullAtlasListCoverGlobalListSize r M η ∧
      fullAtlasListNoncoverMass lists Λ ≤ η := by
  classical
  rcases forall_eq_empty_or_forall_nonempty hr2 lists hfiber hinter with hempty | hne
  · -- All patch lists empty: the empty global list covers everything.
    refine ⟨∅, ?_, ?_⟩
    · simp
    · rw [fullAtlasListNoncoverMass_eq_zero_of_cover_all lists ∅
        (fun patch => fullAtlasGlobalListCoversPatch_of_eq_empty (hempty patch))]
      exact le_of_lt hη
  · -- All patch lists nonempty: use the affine closure and apply `affineClosed` at `2^M`.
    have hMpos : 0 < 2 ^ M := Nat.pow_pos (by decide)
    set closed := affineClosedLists lists hne with hclosed_def
    have hclosed_card : ∀ patch, (closed patch).card ≤ 2 ^ M := fun patch =>
      affineClosedLists_card_le_pow lists hne hcard patch
    have hclosed_affine : FullAtlasPatchListsAffineClosed closed :=
      affineClosedLists_affineClosed lists hne
    -- Need `0 < M` to package candidate lists for the fiber preservation.
    have hMnat : 0 < M := by
      rcases (hne (Classical.arbitrary (QuotientPatch 2 m r))) with ⟨a, ha⟩
      have : 1 ≤ (lists (Classical.arbitrary (QuotientPatch 2 m r))).card :=
        Finset.card_pos.mpr ⟨a, ha⟩
      exact lt_of_lt_of_le Nat.zero_lt_one
        (le_trans this (hcard (Classical.arbitrary (QuotientPatch 2 m r))))
    have hclosed_fiber : fullAtlasListFiberCoverAgreement closed = 1 :=
      affineClosedLists_fiberCoverAgreement_eq_one lists hMnat hne hcard hfiber
    have hclosed_inter : fullAtlasListInterCoverAgreement closed = 1 :=
      affineClosedLists_interCoverAgreement_eq_one lists hne hinter
    obtain ⟨Λ, hΛcard, hΛmiss⟩ :=
      affineClosed (M := 2 ^ M) hr2 hrm closed hclosed_affine hclosed_card
        hclosed_fiber hclosed_inter hη
    refine ⟨Λ, ?_, ?_⟩
    · -- size budgets coincide.
      calc
        Λ.card ≤ fullAtlasListAffineClosedCoverGlobalListSize r (2 ^ M) η := hΛcard
        _ = fullAtlasListCoverGlobalListSize r M η :=
          affineClosedCoverGlobalListSize_pow_eq_coverGlobalListSize r M η
    · -- non-cover is monotone under `lists ⊆ closed`.
      calc
        fullAtlasListNoncoverMass lists Λ
            ≤ fullAtlasListNoncoverMass closed Λ :=
          fullAtlasListNoncoverMass_le_of_pointwise_subset lists closed Λ
            (fun patch => subset_affineClosedLists lists hne patch)
        _ ≤ η := hΛmiss

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
