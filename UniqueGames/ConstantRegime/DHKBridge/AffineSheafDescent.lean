import UniqueGames.ConstantRegime.CompressedQary.ListCover.Compactness
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Defs
import UniqueGames.ConstantRegime.DHKBridge.ZeroDeficitCover
import UniqueGames.ConstantRegime.DHKBridge.EmptyPropagation
import UniqueGames.AffinePatch.SheafGluing
import UniqueGames.AffinePatch.CoreModel

/-!
# §5.2–§5.4 concrete affine sheaf descent for the full atlas (note §5.2–§5.4)

This file builds the *concrete* affine sheaf and patch-adjacency bundle that feed the abstract §5
sheaf-gluing theorem `AffineSheafGluing.exists_global_affine_coset_of_patchAdjacency`, applied to the
full-atlas candidate lists.  The ambient `F₂`-space is `X = Module.Dual F2 (AffineLabelSpace 2 m)`
(the dual side of the compressed-qary atlas), and the family is the set of patch dual images
`patch.dualImageF2.carrier ≤ X`.

The descent construction consists of:

* `imageAffineCoset` — given an affine-closed nonempty list `s` and an affine map `φ` on the labels,
  the candidate-functional set `↑(s.image φ)` is an affine coset of dual functionals, with an
  explicit offset (`φ` of a chosen basepoint) and direction (span of the candidate differences).
* `descentSheaf` — the `AffineSheaf` over `X` whose offset/direction on a family patch reproduces
  that affine coset (representative-independent via exact fiber agreement `hfiber = 1`).
* `descentPatchAdjacency` — the `PatchAdjacency`: `adj` is dual-image Grassmann adjacency, `mem_left`/
  `mem_right` are membership in the family, `agree` is the exact inter cover-agreement
  (`hinter = 1`, via `interPairCoverAgree_iff_image_eq`); the `connected` field is the
  point-containing Grassmann connectivity supplied by `pointLink_connected`.

For a nonzero common point, `pointLink_connected` quotients by its span and lifts an unrestricted
Grassmann walk. At the zero point, it uses the unrestricted walk directly.
-/

namespace UniqueGames.ConstantRegime

namespace AffineSheafDescent
open Boolean

open scoped BigOperators Classical

noncomputable section

local instance instFactNatPrimeTwo_affineSheafDescent : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_affineSheafDescent : NeZero 2 :=
  ⟨by decide⟩

open ConstantRegime.AffineProjectionQuotientEdge

/-! ## Single-patch: the candidate-functional set is an affine coset. -/

/--
Given a finite affine-closed label set `s` (an affine coset `{x | x - base ∈ U}` with `a₀ ∈ s`) and
an affine map `φ = L + cst` of dual functionals, the image `↑(s.image φ)` is the affine coset of
`φ a₀` by the direction `U.map L`.

Affine-closedness of `s` is what upgrades the image of a spanning *set* of differences into the full
affine coset: every coset element `φ a₀ + L u` (`u ∈ U`) is realized because `a₀ + u ∈ s`.
-/
theorem image_eq_affineCoset_of_affineClosed
    {V D : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [AddCommGroup D] [Module F2 D]
    (s : Finset V) (a₀ : V)
    (U : Submodule F2 V) (haff : ∀ x, x ∈ s ↔ x - a₀ ∈ U)
    (L : V →ₗ[F2] D) (cst : D)
    (φ : V → D) (hφ : ∀ a, φ a = L a + cst) :
    (↑(s.image φ) : Set D) =
      {g | g - φ a₀ ∈ U.map L} := by
  classical
  ext g
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hdiff : a - a₀ ∈ U := (haff a).mp ha
    have : φ a - φ a₀ = L (a - a₀) := by
      rw [hφ a, hφ a₀, map_sub]; abel
    rw [this]
    exact Submodule.mem_map_of_mem hdiff
  · intro hg
    rw [Submodule.mem_map] at hg
    obtain ⟨u, hu, hLu⟩ := hg
    refine ⟨a₀ + u, (haff (a₀ + u)).mpr (by simpa using hu), ?_⟩
    have hLu' : L u = g - (L a₀ + cst) := by rw [hLu, hφ a₀]
    rw [hφ (a₀ + u), map_add, hLu']; abel

/-- The chosen affine basepoint of an affine-closed local list. -/
def someBase {r : ℕ} {s : Finset (SmallLabelSpace 2 r)}
    (haff : finsetIsAffineCosetF2 s) : SmallLabelSpace 2 r :=
  haff.choose

/-- The chosen affine direction subspace of an affine-closed local list. -/
def someDir {r : ℕ} {s : Finset (SmallLabelSpace 2 r)}
    (haff : finsetIsAffineCosetF2 s) : Submodule F2 (SmallLabelSpace 2 r) :=
  haff.choose_spec.choose

theorem someBase_someDir_spec {r : ℕ} {s : Finset (SmallLabelSpace 2 r)}
    (haff : finsetIsAffineCosetF2 s) :
    ∀ x, x ∈ s ↔ x - someBase haff ∈ someDir haff :=
  haff.choose_spec.choose_spec

/-- The candidate-functional set of a quotient patch is an affine coset of dual functionals: its
offset is `φ_patch (someBase)` and its direction is the image under the patch's linear part of the
affine-closure direction `someDir`. -/
theorem patchCandidates_eq_affineCoset
    {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (patch : QuotientPatch 2 m r)
    (haff : finsetIsAffineCosetF2 (lists patch)) :
    (↑((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)) :
        Set (GrassmannAgreement.GrassmannFunctional F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) patch.dualImageF2)) =
      AffineSheafGluing.affineCoset
        (K := F2)
        (Z := (patch.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
        (fullAtlasPatchLabelFunctional (m := m) (r := r) patch (someBase haff))
        (Submodule.map (fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) patch)
          (someDir haff)) := by
  classical
  have := image_eq_affineCoset_of_affineClosed (lists patch) (someBase haff)
    (someDir haff) (someBase_someDir_spec haff)
    (fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) patch)
    (-fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) patch patch.data.shift)
    (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)
    (fullAtlasPatchLabelFunctional_eq_linearPart_add_shift (m := m) (r := r) patch)
  simpa [AffineSheafGluing.affineCoset] using this

/-! ## The descent affine sheaf over `X = AmbientDual m`. -/

/-- The ambient `F₂`-dual space carrying all patch dual images. -/
abbrev X (m : ℕ) := Module.Dual F2 (AffineLabelSpace 2 m)

/-- The full-atlas patch family: the dual images, as plain submodules of `X`. -/
def descentFamily (m r : ℕ) : Set (Submodule F2 (X m)) :=
  Set.range (fun patch : QuotientPatch 2 m r =>
    (patch.dualImageF2 : Submodule F2 (X m)))

theorem mem_descentFamily {m r : ℕ} (patch : QuotientPatch 2 m r) :
    (patch.dualImageF2 : Submodule F2 (X m)) ∈ descentFamily m r :=
  ⟨patch, rfl⟩

/-- A chosen representative patch for a family submodule `W`. -/
def descentRepr {m r : ℕ} {W : Submodule F2 (X m)} (hW : W ∈ descentFamily m r) :
    QuotientPatch 2 m r :=
  hW.choose

theorem descentRepr_dualImage_eq {m r : ℕ} {W : Submodule F2 (X m)}
    (hW : W ∈ descentFamily m r) :
    ((descentRepr hW).dualImageF2 : Submodule F2 (X m)) = W :=
  hW.choose_spec

/-- Affine-closure hypothesis: every local list is an affine coset. -/
abbrev AffineClosedHyp {m r : ℕ} (lists : FullAtlasPatchLists m r) : Prop :=
  ∀ patch, finsetIsAffineCosetF2 (lists patch)

/-- The representative's candidate-functional offset, transported to `Module.Dual F2 ↥W`. -/
def descentOffset {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists) (W : Submodule F2 (X m)) :
    Module.Dual F2 W := by
  classical
  by_cases hW : W ∈ descentFamily m r
  · exact descentRepr_dualImage_eq hW ▸
      (fullAtlasPatchLabelFunctional (m := m) (r := r) (descentRepr hW)
        (someBase (hclosed (descentRepr hW))))
  · exact 0

/-- The representative's candidate-functional direction, transported to `Module.Dual F2 ↥W`. -/
def descentDir {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists) (W : Submodule F2 (X m)) :
    Submodule F2 (Module.Dual F2 W) := by
  classical
  by_cases hW : W ∈ descentFamily m r
  · exact descentRepr_dualImage_eq hW ▸
      (Submodule.map
        (fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) (descentRepr hW))
        (someDir (hclosed (descentRepr hW))))
  · exact ⊥

/-! ## Representative independence via exact fiber agreement. -/

/-- A `FullAtlasFiberPair` joining two patches with the same dual image (as a GrassmannSubspace). -/
def fiberPairOfDualEq {m r : ℕ} {p q : QuotientPatch 2 m r}
    (hdual : p.dualImageF2 = q.dualImageF2) : FullAtlasFiberPair m r :=
  { W := p.dualImageF2
    p1 := ⟨p, rfl⟩
    p2 := ⟨q, hdual.symm⟩ }

/-- Under exact fiber cover-agreement, two patches sharing a dual image have *equal* transported
candidate-functional sets.  This is the representative-independence of the descent sheaf's local
coset.  Stated via `fullAtlasFiberCandidateFunctionalSet`, whose transport handles the type cast. -/
theorem candidateSet_eq_of_dualImage_eq {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    {p q : QuotientPatch 2 m r} (hdual : p.dualImageF2 = q.dualImageF2) :
    fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists
        (⟨p, rfl⟩ : QuotientPatchFiberByDual m r p.dualImageF2) =
      fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists
        (⟨q, hdual.symm⟩ : QuotientPatchFiberByDual m r p.dualImageF2) := by
  classical
  have hcover : fullAtlasListFiberPairCoverAgree lists (fiberPairOfDualEq hdual) :=
    fullAtlasListFiberPairCoverAgree_of_coverAgreement_eq_one lists hfiber (fiberPairOfDualEq hdual)
  exact fullAtlasFiberCandidateFunctionalSet_eq_of_pair_coverAgree hcover

/-- Transport of `affineCoset` along an equality of the underlying submodule (carrier). -/
theorem affineCoset_transport {m : ℕ} {A W : Submodule F2 (X m)} (heq : A = W)
    (off : Module.Dual F2 A) (dir : Submodule F2 (Module.Dual F2 A)) :
    AffineSheafGluing.affineCoset (K := F2) (Z := W) (heq ▸ off) (heq ▸ dir) =
      heq ▸ AffineSheafGluing.affineCoset (K := F2) (Z := A) off dir := by
  cases heq; rfl

/-- The descent affine sheaf. -/
def descentSheaf {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists) :
    AffineSheafGluing.AffineSheaf (X := X m) where
  offset := descentOffset lists hclosed
  dir := descentDir lists hclosed

/-- **Sheaf local coset = representative candidate set.**  For a family submodule `W`, the sheaf's
local coset `affineCoset (offset W) (dir W)` is exactly the candidate-functional set of the chosen
representative patch (after transporting along `↑repr.dualImageF2 = W`).  This is pure unfolding of
the transport in `descentOffset`/`descentDir` together with `patchCandidates_eq_affineCoset`. -/
theorem descentSheaf_coset_eq_repr {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists)
    {W : Submodule F2 (X m)} (hW : W ∈ descentFamily m r) :
    AffineSheafGluing.affineCoset
        (K := F2) (Z := W)
        ((descentSheaf lists hclosed).offset W) ((descentSheaf lists hclosed).dir W) =
      descentRepr_dualImage_eq hW ▸
        (↑(((lists (descentRepr hW)).image
              (fullAtlasPatchLabelFunctional (m := m) (r := r) (descentRepr hW)))) :
          Set (GrassmannAgreement.GrassmannFunctional F2 (X m) (descentRepr hW).dualImageF2)) := by
  classical
  rw [patchCandidates_eq_affineCoset lists (descentRepr hW) (hclosed (descentRepr hW))]
  show AffineSheafGluing.affineCoset (K := F2) (Z := W)
    (descentOffset lists hclosed W) (descentDir lists hclosed W) = _
  rw [descentOffset, descentDir]
  simp only [hW, dite_eq_left]
  -- Both sides are `affineCoset` transported along the same equality `↑repr.dualImageF2 = W`.
  rw [affineCoset_transport (descentRepr_dualImage_eq hW)]

/-- `fullAtlasFiberCandidateFunctionalSet lists ⟨p, rfl⟩` is literally `(lists p).image φ_p`. -/
theorem fiberCandidateSet_self {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (p : QuotientPatch 2 m r) :
    fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists
        (⟨p, rfl⟩ : QuotientPatchFiberByDual m r p.dualImageF2) =
      (lists p).image (fullAtlasPatchLabelFunctional (m := m) (r := r) p) := by
  classical
  unfold fullAtlasFiberCandidateFunctionalSet
  simp only []
  -- `with_reducible`: plain `congr 1` retries `rfl` at default transparency on the
  -- `DecidableEq` instance goal, unfolding `FunLike.toDecidableEq` through the `Fintype`
  -- instances (~200k heartbeats) before giving up.
  with_reducible congr 1
  · exact Subsingleton.elim _ _
  · rfl

/-- Cast-coherence helper: with the source GrassmannSubspace `W` free and a free equality
`hd : W = patch.dualImageF2`, casting `patch`'s fiber-label candidate set (labels transported via
`hd`) along the carrier projection `hc` equals `patch`'s plain candidate set.  `W` free ⟹ `cases hd`
cancels both transports.  The result type is given via `cast` (with an explicit type equality
`hcty`) so the statement elaborates. -/
theorem carrierTransport_fiberCandidateSet {m r : ℕ}
    (patch : QuotientPatch 2 m r)
    {W : GrassmannAgreement.GrassmannSubspace F2 (X m) r}
    (hd : W = patch.dualImageF2)
    (lists : FullAtlasPatchLists m r)
    (hcty :
      Set (GrassmannAgreement.GrassmannFunctional F2 (X m) W) =
        Set (GrassmannAgreement.GrassmannFunctional F2 (X m) patch.dualImageF2)) :
    cast hcty
        (↑(fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists
          (⟨patch, hd.symm⟩ : QuotientPatchFiberByDual m r W)) :
          Set (GrassmannAgreement.GrassmannFunctional F2 (X m) W)) =
      (↑((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)) :
        Set (GrassmannAgreement.GrassmannFunctional F2 (X m) patch.dualImageF2)) := by
  classical
  cases hd
  rw [cast_eq, fiberCandidateSet_self]

/-- **Descent sheaf local coset = patch candidate set** (representative-independent).  For every
patch, the descent sheaf's local affine coset at its dual image is exactly that patch's
candidate-functional set.  Combines `descentSheaf_coset_eq_repr` (transport unfolding) with
fiber-agreement representative independence (`candidateSet_eq_of_dualImage_eq`); the two transports
(carrier-level from the descent and GrassmannSubspace-level from the fiber label) cancel by
`cases` on the GrassmannSubspace equality. -/
theorem descentSheaf_coset_eq_candidates {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (patch : QuotientPatch 2 m r) :
    AffineSheafGluing.affineCoset
        (K := F2)
        (Z := (patch.dualImageF2 : Submodule F2 (X m)))
        ((descentSheaf lists hclosed).offset (patch.dualImageF2 : Submodule F2 (X m)))
        ((descentSheaf lists hclosed).dir (patch.dualImageF2 : Submodule F2 (X m))) =
      (↑((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)) :
        Set (GrassmannAgreement.GrassmannFunctional F2 (X m) patch.dualImageF2)) := by
  classical
  have hW : (patch.dualImageF2 : Submodule F2 (X m)) ∈ descentFamily m r :=
    mem_descentFamily patch
  -- The representative shares a dual image with `patch` (as GrassmannSubspaces).
  have hdual : (descentRepr hW).dualImageF2 = patch.dualImageF2 :=
    GrassmannAgreement.GrassmannSubspace.ext (descentRepr_dualImage_eq hW)
  -- Fiber agreement: the representative's candidate set transports to the patch's.
  have hindep := candidateSet_eq_of_dualImage_eq lists hfiber hdual
  rw [fiberCandidateSet_self] at hindep
  rw [descentSheaf_coset_eq_repr lists hclosed hW, hindep]
  -- Goal: `heq ▸ ↑(candidateSet via fiberLabel ⟨patch, hdual.symm⟩) = ↑(image φ_patch (lists patch))`.
  -- The carrier transport `heq` (descent side) and the GrassmannSubspace transport `hdual.symm`
  -- (inside `fullAtlasFiberLabelFunctional ⟨patch, hdual.symm⟩`) are mutually inverse and cancel,
  -- leaving `patch`'s plain candidate set: a dependent-cast coherence identity.
  rw [eqRec_eq_cast]
  exact carrierTransport_fiberCandidateSet patch hdual lists _

/-! ## The descent restriction identity (gluing output ⟹ per-patch candidate cover). -/

/--
**Per-patch restriction identity.**  Given global gluing data `G` for the descent sheaf on the
family, the global coset `affineCoset G.f₀ G.K.dualAnnihilator` restricts on every patch's dual image
exactly to that patch's candidate-functional set.  This is `exists_global_affine_coset_on` composed
with `descentSheaf_coset_eq_candidates`.
-/
theorem descent_restrict_eq {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (G : AffineSheafGluing.GlobalAffineSheafDataOn (descentSheaf lists hclosed)
      (descentFamily m r))
    (patch : QuotientPatch 2 m r) :
    AffineSheafGluing.globalRestrict (patch.dualImageF2 : Submodule F2 (X m)) ''
        AffineSheafGluing.affineCoset (K := ZMod 2) G.f₀ G.K.dualAnnihilator =
      (↑((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)) :
        Set (GrassmannAgreement.GrassmannFunctional F2 (X m) patch.dualImageF2)) := by
  rw [AffineSheafGluing.exists_global_affine_coset_on (descentSheaf lists hclosed) G
        (patch.dualImageF2 : Submodule F2 (X m)) (mem_descentFamily patch)]
  exact descentSheaf_coset_eq_candidates lists hclosed hfiber patch

/-! ## The §5.5 dimension bound on the local image direction. -/

/--
**Dimension bound.**  The descent sheaf's local direction at a patch's dual image has dimension at
most `⌊log₂ M⌋`, because its affine coset is the candidate-functional set, of size `≤ |lists patch|
≤ M`, and over `F₂` an affine coset of size `≤ M` has direction of dimension `≤ ⌊log₂ M⌋`.
-/
theorem descentSheaf_dir_finrank_le {m r M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    (patch : QuotientPatch 2 m r)
    [Fintype (GrassmannAgreement.GrassmannFunctional F2 (X m) patch.dualImageF2)] :
    Module.finrank F2 ((descentSheaf lists hclosed).dir
        (patch.dualImageF2 : Submodule F2 (X m))) ≤ Nat.log 2 M := by
  classical
  set D := (descentSheaf lists hclosed).dir (patch.dualImageF2 : Submodule F2 (X m)) with hD
  set off := (descentSheaf lists hclosed).offset (patch.dualImageF2 : Submodule F2 (X m)) with hoff
  -- The candidate set is the affine coset `affineCoset off D`.
  have hcoset : (↑((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)) :
      Set (GrassmannAgreement.GrassmannFunctional F2 (X m) patch.dualImageF2)) =
      AffineSheafGluing.affineCoset (K := F2)
        (Z := (patch.dualImageF2 : Submodule F2 (X m))) off D :=
    (descentSheaf_coset_eq_candidates lists hclosed hfiber patch).symm
  -- Card of the candidate finset = `Nat.card (affineCoset off D)` = `2 ^ finrank D`.
  have hcardCoset :
      ((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)).card =
        Nat.card (AffineSheafGluing.affineCoset (K := F2)
          (Z := (patch.dualImageF2 : Submodule F2 (X m))) off D) := by
    rw [← hcoset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hpow : Nat.card (AffineSheafGluing.affineCoset (K := F2)
      (Z := (patch.dualImageF2 : Submodule F2 (X m))) off D) =
      2 ^ Module.finrank F2 D := by
    rw [AffineCoreModel.card_affineCoset
      (Z := (patch.dualImageF2 : Submodule F2 (X m))) off D,
      AffineCoreModel.card_subspace_eq_pow_finrank
        (Z := patch.dualImageF2.carrier) D]
  -- So `2 ^ finrank D ≤ M`.
  have hle : 2 ^ Module.finrank F2 D ≤ M := by
    rw [← hpow, ← hcardCoset]
    exact le_trans Finset.card_image_le (hcard patch)
  -- Conclude `finrank D ≤ ⌊log₂ M⌋`.
  exact Nat.le_log_of_pow_le (by norm_num) hle

/-! ## The descent patch adjacency (mechanical fields + isolated hard residuals). -/

/-- **Inter-pair from two adjacent dual images.**  Given two quotient patches `p, q` whose dual
images are distinct (as Grassmann subspaces) and span an `(r+1)`-dimensional subspace, build the
`FullAtlasInterPair m r` realizing that Grassmann edge, staged through the off-diagonal sampler.  By
construction `leftPatch = p` and `rightPatch = q` definitionally (recorded in the companion lemmas
`interPairOfAdjacent_left`/`interPairOfAdjacent_right`).  This mirrors the construction inside
`AffineProjectionQuotientEdge.lists_eq_empty_of_dualImage_adjacent`. -/
def interPairOfAdjacent {m r : ℕ} {p q : QuotientPatch 2 m r}
    (hne : p.dualImageF2 ≠ q.dualImageF2)
    (hsup :
      Module.finrank F2
        (((p.dualImageF2 : Submodule F2 (X m)) ⊔ (q.dualImageF2 : Submodule F2 (X m))) :
          Submodule F2 (X m)) = r + 1) :
    FullAtlasInterPair m r :=
  let span : GrassmannAgreement.GrassmannSubspace F2 (X m) (r + 1) :=
    { carrier :=
        (p.dualImageF2 : Submodule F2 (X m)) ⊔ (q.dualImageF2 : Submodule F2 (X m))
      finrank_eq := hsup }
  let faceL : GrassmannAgreement.GrassmannFaceUnder F2 (X m) (r := (r + 1) - 1) span :=
    ⟨p.dualImageF2, le_sup_left⟩
  let faceR : GrassmannAgreement.GrassmannFaceUnder F2 (X m) (r := (r + 1) - 1) span :=
    ⟨q.dualImageF2, le_sup_right⟩
  have hfacene : faceL ≠ faceR := by
    intro h
    apply hne
    have := congrArg (fun (f : GrassmannAgreement.GrassmannFaceUnder F2
        (X m) (r := (r + 1) - 1) span) => f.1) h
    simpa [faceL, faceR] using this
  let sampler : RightQuotientPatchOffDiagBase m r :=
    { patch := span
      faces := { left := faceL, right := faceR, distinct := hfacene } }
  ⟨sampler, (⟨p, rfl⟩, ⟨q, rfl⟩)⟩

@[simp]
theorem interPairOfAdjacent_left {m r : ℕ} {p q : QuotientPatch 2 m r}
    (hne : p.dualImageF2 ≠ q.dualImageF2)
    (hsup :
      Module.finrank F2
        (((p.dualImageF2 : Submodule F2 (X m)) ⊔ (q.dualImageF2 : Submodule F2 (X m))) :
          Submodule F2 (X m)) = r + 1) :
    (interPairOfAdjacent hne hsup).leftPatch = p := rfl

@[simp]
theorem interPairOfAdjacent_right {m r : ℕ} {p q : QuotientPatch 2 m r}
    (hne : p.dualImageF2 ≠ q.dualImageF2)
    (hsup :
      Module.finrank F2
        (((p.dualImageF2 : Submodule F2 (X m)) ⊔ (q.dualImageF2 : Submodule F2 (X m))) :
          Submodule F2 (X m)) = r + 1) :
    (interPairOfAdjacent hne hsup).rightPatch = q := rfl

/-- **Transport-pushing for `subRestrict`.**  The target of `subRestrict S W` is `Module.Dual F2 S`,
which does not depend on the source patch `W`.  Hence restricting the transport `e ▸ s` of a coset
along `e : A = W` is the same as restricting `s` from the original `A` (no transport on the result).
This isolates the dependent-cast bookkeeping in the per-edge reconciliation. -/
theorem subRestrict_image_eqRec {m : ℕ} {A W S : Submodule F2 (X m)} (e : A = W) (hSW : S ≤ W)
    (s : Set (Module.Dual F2 A)) :
    (⇑(AffineSheafGluing.subRestrict S W hSW) '' (e ▸ s : Set (Module.Dual F2 W))) =
      ⇑(AffineSheafGluing.subRestrict S A (e ▸ hSW : S ≤ A)) '' s := by
  cases e; rfl

/-- The inter-pair's left restricted label map is exactly `subRestrict` of the patch-label
functional from the left dual image down to the pair intersection (`interInfRestrictMap` and
`subRestrict` are both `dualMap (Submodule.inclusion _)`, and `interPairInf` is the intersection
of the two dual images). -/
theorem interLeftRestrictLabel_eq_subRestrict {m r : ℕ}
    (pr : FullAtlasInterPair m r) (a : SmallLabelSpace 2 r) :
    interLeftRestrictLabel pr a =
      AffineSheafGluing.subRestrict (interPairInf pr)
        (pr.leftPatch.dualImageF2 : Submodule F2 (X m)) (interPairInf_le_left pr)
        (fullAtlasPatchLabelFunctional pr.leftPatch a) := rfl

/-- The inter-pair's right restricted label map as a `subRestrict` (right analogue). -/
theorem interRightRestrictLabel_eq_subRestrict {m r : ℕ}
    (pr : FullAtlasInterPair m r) (b : SmallLabelSpace 2 r) :
    interRightRestrictLabel pr b =
      AffineSheafGluing.subRestrict (interPairInf pr)
        (pr.rightPatch.dualImageF2 : Submodule F2 (X m)) (interPairInf_le_right pr)
        (fullAtlasPatchLabelFunctional pr.rightPatch b) := rfl

/-- **Per-endpoint reconciliation.**  For a patch `p`, the descent coset over `↑p.dualImageF2`,
restricted along any `hSle : S ≤ ↑p.dualImageF2`, equals the finite image of the candidate labels
under `subRestrict S ↑p.dualImageF2 hSle`.  Here `p` is forced to be the descent representative of
its own dual image (the membership is the canonical one), so `descentSheaf_coset_eq_repr` applies
with that representative and the transport collapses via `subRestrict_image_eqRec`.  No fiber
agreement is needed. -/
theorem descentCoset_subRestrict_image {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists)
    {W : Submodule F2 (X m)} (hWfam : W ∈ descentFamily m r)
    {S : Submodule F2 (X m)} (hSle : S ≤ W) :
    ⇑(AffineSheafGluing.subRestrict S W hSle) ''
        AffineSheafGluing.affineCoset (K := F2) (Z := W)
          ((descentSheaf lists hclosed).offset W)
          ((descentSheaf lists hclosed).dir W) =
      (↑((lists (descentRepr hWfam)).image
          (fun a => AffineSheafGluing.subRestrict S
            ((descentRepr hWfam).dualImageF2 : Submodule F2 (X m))
            ((descentRepr_dualImage_eq hWfam).symm ▸ hSle)
            (fullAtlasPatchLabelFunctional (descentRepr hWfam) a))) :
        Set (Module.Dual F2 S)) := by
  classical
  rw [descentSheaf_coset_eq_repr lists hclosed hWfam,
    subRestrict_image_eqRec (descentRepr_dualImage_eq hWfam)]
  rw [Finset.coe_image, Set.image_image, Finset.coe_image]

/-- **Transporting the inter image-equality to the goal intersection.**  Given the exact inter
image-set agreement `himg` (an equality over `Module.Dual F2 (interPairInf pair)`) and any subspace
`S` propositionally equal to `interPairInf pair` with the two containments into the dual images,
the `S`-restricted candidate images agree.  Proved by `subst`ing `S = interPairInf pair`, after
which the restricted maps are definitionally `interLeftRestrictLabel`/`interRightRestrictLabel`. -/
theorem image_subRestrict_eq_of_inf_eq {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (pair : FullAtlasInterPair m r)
    {S : Submodule F2 (X m)} (hS : S = interPairInf pair)
    (hSp : S ≤ (pair.leftPatch.dualImageF2 : Submodule F2 (X m)))
    (hSq : S ≤ (pair.rightPatch.dualImageF2 : Submodule F2 (X m)))
    (himg :
      (lists pair.leftPatch).image (interLeftRestrictLabel pair) =
        (lists pair.rightPatch).image (interRightRestrictLabel pair)) :
    (lists pair.leftPatch).image
        (fun a => AffineSheafGluing.subRestrict S
          (pair.leftPatch.dualImageF2 : Submodule F2 (X m)) hSp
          (fullAtlasPatchLabelFunctional pair.leftPatch a)) =
      (lists pair.rightPatch).image
        (fun b => AffineSheafGluing.subRestrict S
          (pair.rightPatch.dualImageF2 : Submodule F2 (X m)) hSq
          (fullAtlasPatchLabelFunctional pair.rightPatch b)) := by
  subst hS
  exact himg

/-- The descent adjacency relation on family submodules: both are family dual images, distinct, with
an `(r+1)`-dimensional span (Grassmann adjacency of `r`-dimensional dual images). -/
def descentAdj {m r : ℕ} (W W' : Submodule F2 (X m)) : Prop :=
  W ∈ descentFamily m r ∧ W' ∈ descentFamily m r ∧ W ≠ W' ∧
    Module.finrank F2 ((W ⊔ W' : Submodule F2 (X m))) = r + 1

/-! ## Point-link Grassmann connectivity (the `connected` field).

The proof quotients the ambient `X m` by the line `L = ⟨x⟩` spanned by the fixed point, lifts the
unrestricted Grassmann connectivity walk (`Grassmann.Affine.LinFlat.walk_connected_adjacent`) inside
`X m ⧸ L`, and lifts each vertex back along `Submodule.comap (L.mkQ)`.  See `grassman.md`. -/

/-- **L1/L2 core (rank-nullity of a restricted map).**  For a linear map `f : M →ₗ M₂` over a field
and a submodule `K ≤ M`, the image `K.map f` and the relative kernel `comap K.subtype f.ker` satisfy
the rank-nullity relation `finrank (K.map f) + finrank (comap K.subtype f.ker) = finrank K`. -/
theorem finrank_map_add_finrank_comap_ker
    {K' V V₂ : Type*} [Field K'] [AddCommGroup V] [Module K' V] [FiniteDimensional K' V]
    [AddCommGroup V₂] [Module K' V₂] (f : V →ₗ[K'] V₂) (K : Submodule K' V) :
    Module.finrank K' (K.map f) +
        Module.finrank K' (Submodule.comap K.subtype f.ker) = Module.finrank K' K := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict K)
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h

/-- **L1 (quotient dimension drop).**  For `L ≤ W`, the image of `W` under the quotient map `L.mkQ`
has dimension `finrank W - finrank L`. -/
theorem finrank_map_mkQ_of_le
    {K' V : Type*} [Field K'] [AddCommGroup V] [Module K' V] [FiniteDimensional K' V]
    (L W : Submodule K' V) (hLW : L ≤ W) :
    Module.finrank K' (W.map L.mkQ) = Module.finrank K' W - Module.finrank K' L := by
  have hcore := finrank_map_add_finrank_comap_ker L.mkQ W
  rw [Submodule.ker_mkQ] at hcore
  -- `comap W.subtype L` is `L` viewed inside `W`; its finrank is `finrank L` since `L ≤ W`.
  have heq : Module.finrank K' (Submodule.comap W.subtype L) = Module.finrank K' L :=
    (Submodule.comapSubtypeEquivOfLe (p := L) (q := W) hLW).finrank_eq
  rw [heq] at hcore
  omega

/-- **L2 (preimage dimension formula).**  For any submodule `U` of the quotient `V ⧸ L`, the preimage
`U.comap L.mkQ` has dimension `finrank L + finrank U`. -/
theorem finrank_comap_mkQ
    {K' V : Type*} [Field K'] [AddCommGroup V] [Module K' V] [FiniteDimensional K' V]
    (L : Submodule K' V) (U : Submodule K' (V ⧸ L)) :
    Module.finrank K' (U.comap L.mkQ) = Module.finrank K' L + Module.finrank K' U := by
  have hsurj : Function.Surjective L.mkQ := L.mkQ_surjective
  have hcore := finrank_map_add_finrank_comap_ker L.mkQ (U.comap L.mkQ)
  -- `map mkQ (comap mkQ U) = U` (surjectivity).
  rw [Submodule.map_comap_eq_of_surjective hsurj] at hcore
  -- `L = ker mkQ ≤ comap mkQ U`, so the relative kernel is `L`, finrank `finrank L`.
  rw [Submodule.ker_mkQ] at hcore
  have hLle : L ≤ U.comap L.mkQ := by
    intro z hz
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hz]
    exact U.zero_mem
  have heq : Module.finrank K' (Submodule.comap (U.comap L.mkQ).subtype L) =
      Module.finrank K' L :=
    (Submodule.comapSubtypeEquivOfLe (p := L) (q := U.comap L.mkQ) hLle).finrank_eq
  rw [heq] at hcore
  omega

/-- **L4 (preimage preserves sums).**  For a surjective linear map `f` whose kernel is contained in
both preimages (automatic, as `ker f = comap f ⊥ ≤ comap f A`), `comap f (A ⊔ B) = comap f A ⊔
comap f B`.  Stated for the quotient map. -/
theorem comap_sup_mkQ
    {K' V : Type*} [Field K'] [AddCommGroup V] [Module K' V]
    (L : Submodule K' V) (A B : Submodule K' (V ⧸ L)) :
    (A ⊔ B).comap L.mkQ = A.comap L.mkQ ⊔ B.comap L.mkQ := by
  apply le_antisymm
  · -- The nontrivial inclusion uses surjectivity and `L = ker ≤ comap A`.
    intro y hy
    rw [Submodule.mem_comap, Submodule.mem_sup] at hy
    obtain ⟨a₀, ha₀, b₀, hb₀, hsum⟩ := hy
    -- lift `a₀, b₀` along the surjection
    obtain ⟨a, rfl⟩ := L.mkQ_surjective a₀
    obtain ⟨b, rfl⟩ := L.mkQ_surjective b₀
    have ha : a ∈ A.comap L.mkQ := ha₀
    have hb : b ∈ B.comap L.mkQ := hb₀
    -- `y - a - b ∈ ker mkQ = L ≤ comap A`
    have hker : y - a - b ∈ L := by
      rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, map_sub, ← hsum]
      abel
    have hLA : L ≤ A.comap L.mkQ := by
      intro z hz
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hz]
      exact A.zero_mem
    have h1 : y - a - b ∈ A.comap L.mkQ := hLA hker
    have h2 : a ∈ A.comap L.mkQ ⊔ B.comap L.mkQ := Submodule.mem_sup_left ha
    have h3 : b ∈ A.comap L.mkQ ⊔ B.comap L.mkQ := Submodule.mem_sup_right hb
    have h4 : y - a - b ∈ A.comap L.mkQ ⊔ B.comap L.mkQ := Submodule.mem_sup_left h1
    have : y = (y - a - b) + a + b := by abel
    rw [this]
    exact add_mem (add_mem h4 h2) h3
  · exact sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)

/-- **Family membership from finrank.**  Any `r`-dimensional submodule `V ≤ X m` is a patch dual
image, hence lies in `descentFamily m r`.  (Realized via `exists_quotientPatch_dualImageF2_eq`.) -/
theorem mem_descentFamily_of_finrank_eq {m r : ℕ} {V : Submodule F2 (X m)}
    (hV : Module.finrank F2 V = r) :
    V ∈ descentFamily m r := by
  obtain ⟨patch, hpatch⟩ :=
    exists_quotientPatch_dualImageF2_eq (m := m) (r := r)
      ({ carrier := V, finrank_eq := hV } :
        GrassmannAgreement.GrassmannSubspace F2 (X m) r)
  have hWV : (patch.dualImageF2 : Submodule F2 (X m)) = V := by rw [hpatch]
  exact hWV ▸ mem_descentFamily patch

/-- **L3 (quotient correspondence endpoints).**  For `L ≤ W`, the preimage of the image of `W` under
`L.mkQ` is `W` itself. -/
theorem comap_map_mkQ_eq {m : ℕ} {L W : Submodule F2 (X m)} (hLW : L ≤ W) :
    (W.map L.mkQ).comap L.mkQ = W := by
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ]
  exact sup_eq_left.mpr hLW

/-- **L5 (lifted adjacency, finrank form).**  If `A, B` are submodules of `X m ⧸ L` whose sum has
finrank `r`, and `finrank L = 1`, then the sum of their preimages has finrank `r + 1`.  Combines L4
(`comap_sup_mkQ`) with L2 (`finrank_comap_mkQ`). -/
theorem lifted_adjacency_finrank {m r : ℕ} {L : Submodule F2 (X m)}
    (hL : Module.finrank F2 L = 1)
    {A B : Submodule F2 (X m ⧸ L)}
    (hsup : Module.finrank F2 ((A ⊔ B : Submodule F2 (X m ⧸ L))) = r) :
    Module.finrank F2 ((A.comap L.mkQ ⊔ B.comap L.mkQ : Submodule F2 (X m))) = r + 1 := by
  rw [← comap_sup_mkQ, finrank_comap_mkQ, hL, hsup]; omega

/-- **Adjacent `(r-1)`-flats span an `r`-flat** (sup form of `LinFlat.Adjacent`), for `2 ≤ r`. -/
theorem finrank_sup_of_linFlat_adjacent {Q : Type*} [AddCommGroup Q] [Module F2 Q]
    [FiniteDimensional F2 Q] {r : ℕ} (hr2 : 2 ≤ r)
    {Aq Bq : Grassmann.Affine.LinFlat F2 Q (r - 1)}
    (hadj : Grassmann.Affine.LinFlat.Adjacent Aq Bq) :
    Module.finrank F2 ((Aq.carrier ⊔ Bq.carrier : Submodule F2 Q)) = r := by
  have hinf : Module.finrank F2 ((Aq.carrier ⊓ Bq.carrier : Submodule F2 Q)) = (r - 1) - 1 := by
    have := hadj
    unfold Grassmann.Affine.LinFlat.Adjacent at this
    exact this
  have hkey := Submodule.finrank_sup_add_finrank_inf_eq Aq.carrier Bq.carrier
  rw [hinf, Aq.finrank_eq, Bq.finrank_eq] at hkey
  omega

/-- A point of `L` lies in the preimage of any quotient submodule (since `L = ker mkQ`). -/
theorem mem_comap_mkQ_of_mem {m : ℕ} {L : Submodule F2 (X m)} {x : X m} (hxL : x ∈ L)
    {U : Submodule F2 (X m ⧸ L)} :
    x ∈ U.comap L.mkQ := by
  rw [Submodule.mem_comap, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr hxL]
  exact U.zero_mem

/-- Preimages along `mkQ` are injective: `map mkQ (comap mkQ U) = U` (surjective), so equal preimages
force equal originals. -/
theorem comap_mkQ_injective {m : ℕ} (L : Submodule F2 (X m)) :
    Function.Injective (fun U : Submodule F2 (X m ⧸ L) => U.comap L.mkQ) := by
  intro A B h
  have hA := Submodule.map_comap_eq_of_surjective L.mkQ_surjective A
  have hB := Submodule.map_comap_eq_of_surjective L.mkQ_surjective B
  rw [← hA, ← hB]
  exact congrArg (Submodule.map L.mkQ) h

/--
**Point-link Grassmann connectivity walk lift (`x ≠ 0` case).**

For `L = ⟨x⟩` (`x ≠ 0`, so `finrank L = 1`) and `2 ≤ r`, an unrestricted `Adjacent`-walk between two
`(r-1)`-flats `Ā, B̄` of the quotient `X m ⧸ L` lifts (vertex-by-vertex via `comap L.mkQ`) to a
point-link walk between their preimages.  This is `grassman.md` Lemma 6 (Steps 1, 2, 4, 5).
-/
theorem pointLink_walk_lift {m r : ℕ} (hr2 : 2 ≤ r) {x : X m} {L : Submodule F2 (X m)}
    (hxL : x ∈ L) (hL1 : Module.finrank F2 L = 1)
    (Aq Bq : Grassmann.Affine.LinFlat F2 (X m ⧸ L) (r - 1)) :
    Grassmann.Affine.FiniteGraph.Walk (fun A B => descentAdj (r := r) A B ∧ x ∈ A ∧ x ∈ B)
      (Aq.carrier.comap L.mkQ) (Bq.carrier.comap L.mkQ) := by
  classical
  have hr1 : 1 ≤ r - 1 := by omega
  -- The unrestricted walk between the two quotient flats.
  have hwalk := Grassmann.Affine.LinFlat.walk_connected_adjacent Aq Bq
  -- Generic vertex-wise lift along `comap mkQ`.
  have hgen : ∀ A B : Grassmann.Affine.LinFlat F2 (X m ⧸ L) (r - 1),
      Grassmann.Affine.FiniteGraph.Walk Grassmann.Affine.LinFlat.Adjacent A B →
      Grassmann.Affine.FiniteGraph.Walk (fun A B => descentAdj (r := r) A B ∧ x ∈ A ∧ x ∈ B)
        (A.carrier.comap L.mkQ) (B.carrier.comap L.mkQ) := by
    intro A B w
    induction w with
    | nil V => exact Grassmann.Affine.FiniteGraph.Walk.nil _
    | cons hadj _ ih =>
        rename_i u v _ _
        refine Grassmann.Affine.FiniteGraph.Walk.cons ?_ ih
        -- finrank of each preimage is `1 + (r-1) = r`.
        have hPr : Module.finrank F2 (u.carrier.comap L.mkQ) = r := by
          rw [finrank_comap_mkQ, hL1, u.finrank_eq]; omega
        have hQr : Module.finrank F2 (v.carrier.comap L.mkQ) = r := by
          rw [finrank_comap_mkQ, hL1, v.finrank_eq]; omega
        -- sum of the quotient carriers has finrank `r`, so the preimage-sum has finrank `r+1`.
        have hsupQ : Module.finrank F2
            ((u.carrier ⊔ v.carrier : Submodule F2 (X m ⧸ L))) = r :=
          finrank_sup_of_linFlat_adjacent hr2 hadj
        have hsupP : Module.finrank F2
            ((u.carrier.comap L.mkQ ⊔ v.carrier.comap L.mkQ : Submodule F2 (X m))) = r + 1 :=
          lifted_adjacency_finrank hL1 hsupQ
        -- distinctness of the preimages.
        have hPQne : u ≠ v := Grassmann.Affine.LinFlat.ne_of_adjacent (h := r - 1) hr1 hadj
        have hcne : u.carrier.comap L.mkQ ≠ v.carrier.comap L.mkQ := by
          intro h
          apply hPQne
          apply Grassmann.Affine.LinFlat.ext
          exact comap_mkQ_injective L h
        refine ⟨⟨?_, ?_, hcne, hsupP⟩, mem_comap_mkQ_of_mem hxL, mem_comap_mkQ_of_mem hxL⟩
        · exact mem_descentFamily_of_finrank_eq hPr
        · exact mem_descentFamily_of_finrank_eq hQr
  exact hgen Aq Bq hwalk

/--
**Point-link Grassmann connectivity (the `connected` field of `descentPatchAdjacency`).**

For `2 ≤ r ≤ m`, any fixed point `x` and two family `r`-flats `W, W'` both containing `x` are joined
by a `descentAdj`-walk through `r`-flats all containing `x`.  Quotient by `⟨x⟩` and lift the
unrestricted Grassmann walk (`grassman.md`).
-/
theorem pointLink_connected {m r : ℕ} (hr2 : 2 ≤ r)
    (x : X m) (W W' : Submodule F2 (X m))
    (hW : W ∈ descentFamily m r) (hW' : W' ∈ descentFamily m r)
    (hxW : x ∈ W) (hxW' : x ∈ W') :
    Grassmann.Affine.FiniteGraph.Walk
      (fun A B => descentAdj (r := r) A B ∧ x ∈ A ∧ x ∈ B) W W' := by
  classical
  by_cases hx0 : x = 0
  · -- `x = 0`: membership is vacuous; use the unrestricted walk directly.
    subst hx0
    -- finrank of W, W' is r (family membership).
    obtain ⟨p, hp⟩ := hW
    obtain ⟨p', hp'⟩ := hW'
    have hWr : Module.finrank F2 W = r := by rw [← hp]; exact p.dualImageF2.finrank_eq
    have hW'r : Module.finrank F2 W' = r := by rw [← hp']; exact p'.dualImageF2.finrank_eq
    -- Unrestricted Grassmann walk over `X m` directly.
    have hwalk := Grassmann.Affine.LinFlat.walk_connected_adjacent
      ({ carrier := W, finrank_eq := hWr } : Grassmann.Affine.LinFlat F2 (X m) r)
      ({ carrier := W', finrank_eq := hW'r } : Grassmann.Affine.LinFlat F2 (X m) r)
    have hgen : ∀ A B : Grassmann.Affine.LinFlat F2 (X m) r,
        Grassmann.Affine.FiniteGraph.Walk Grassmann.Affine.LinFlat.Adjacent A B →
        Grassmann.Affine.FiniteGraph.Walk
          (fun A B => descentAdj (r := r) A B ∧ (0 : X m) ∈ A ∧ (0 : X m) ∈ B)
          A.carrier B.carrier := by
      intro A B w
      induction w with
      | nil V => exact Grassmann.Affine.FiniteGraph.Walk.nil _
      | cons hadj _ ih =>
          rename_i u v _ _
          refine Grassmann.Affine.FiniteGraph.Walk.cons ?_ ih
          have hsup : Module.finrank F2
              ((u.carrier ⊔ v.carrier : Submodule F2 (X m))) = r + 1 := by
            have hinf : Module.finrank F2
                ((u.carrier ⊓ v.carrier : Submodule F2 (X m))) = r - 1 := hadj
            have hkey := Submodule.finrank_sup_add_finrank_inf_eq u.carrier v.carrier
            rw [hinf, u.finrank_eq, v.finrank_eq] at hkey
            omega
          have hne : u.carrier ≠ v.carrier := by
            intro h
            exact Grassmann.Affine.LinFlat.ne_of_adjacent (h := r) (by omega) hadj
              (Grassmann.Affine.LinFlat.ext h)
          exact ⟨⟨mem_descentFamily_of_finrank_eq u.finrank_eq,
            mem_descentFamily_of_finrank_eq v.finrank_eq, hne, hsup⟩,
            u.carrier.zero_mem, v.carrier.zero_mem⟩
    exact hgen _ _ hwalk
  · -- `x ≠ 0`: quotient by `L = ⟨x⟩`, lift the walk between the projected flats.
    set L : Submodule F2 (X m) := Submodule.span F2 ({x} : Set (X m)) with hLdef
    have hL1 : Module.finrank F2 L = 1 := finrank_span_singleton hx0
    have hLW : L ≤ W := by
      rw [hLdef, Submodule.span_le, Set.singleton_subset_iff]; exact hxW
    have hLW' : L ≤ W' := by
      rw [hLdef, Submodule.span_le, Set.singleton_subset_iff]; exact hxW'
    -- finrank W, W' = r.
    obtain ⟨p, hp⟩ := hW
    obtain ⟨p', hp'⟩ := hW'
    have hWr : Module.finrank F2 W = r := by rw [← hp]; exact p.dualImageF2.finrank_eq
    have hW'r : Module.finrank F2 W' = r := by rw [← hp']; exact p'.dualImageF2.finrank_eq
    -- The projected flats `W.map mkQ`, `W'.map mkQ` are `(r-1)`-dimensional.
    have hWq : Module.finrank F2 (W.map L.mkQ) = r - 1 := by
      rw [finrank_map_mkQ_of_le L W hLW, hWr, hL1]
    have hW'q : Module.finrank F2 (W'.map L.mkQ) = r - 1 := by
      rw [finrank_map_mkQ_of_le L W' hLW', hW'r, hL1]
    have hxL : x ∈ L := by
      rw [hLdef]; exact Submodule.mem_span_singleton_self x
    -- Lift the unrestricted walk between the projected flats.
    have hlift := pointLink_walk_lift hr2 hxL hL1
      ({ carrier := W.map L.mkQ, finrank_eq := hWq } :
        Grassmann.Affine.LinFlat F2 (X m ⧸ L) (r - 1))
      ({ carrier := W'.map L.mkQ, finrank_eq := hW'q } :
        Grassmann.Affine.LinFlat F2 (X m ⧸ L) (r - 1))
    -- The endpoints `comap mkQ (map mkQ W) = W` and similarly `W'`.
    rw [show (W.map L.mkQ).comap L.mkQ = W from comap_map_mkQ_eq hLW,
      show (W'.map L.mkQ).comap L.mkQ = W' from comap_map_mkQ_eq hLW'] at hlift
    exact hlift

/--
**The descent patch adjacency bundle.**

`adj` is Grassmann adjacency of dual images. Exact inter cover agreement, expressed by
`interPairCoverAgree_iff_image_eq`, identifies the candidate-set restrictions on `W ⊓ W'` and
gives the `agree` field. The `connected` field uses `pointLink_connected`: patches containing
a common point are joined by a walk whose patches all contain that point.
-/
def descentPatchAdjacency {m r : ℕ} (hr2 : 2 ≤ r)
    (lists : FullAtlasPatchLists m r)
    (hclosed : AffineClosedHyp lists)
    (hinter : fullAtlasListInterCoverAgreement lists = 1) :
    AffineSheafGluing.PatchAdjacency (descentSheaf lists hclosed) (descentFamily m r) where
  adj := descentAdj
  mem_left h := h.1
  mem_right h := h.2.1
  agree := by
    intro W W' hadj
    obtain ⟨hWfam, hW'fam, hWne, hsupWW'⟩ := hadj
    set p := descentRepr hWfam with hp
    set q := descentRepr hW'fam with hq
    have hpW : (p.dualImageF2 : Submodule F2 (X m)) = W := descentRepr_dualImage_eq hWfam
    have hqW' : (q.dualImageF2 : Submodule F2 (X m)) = W' := descentRepr_dualImage_eq hW'fam
    -- The two dual images are distinct (as Grassmann subspaces).
    have hdualne : p.dualImageF2 ≠ q.dualImageF2 := by
      intro h
      exact hWne (hpW.symm.trans ((congrArg GrassmannAgreement.GrassmannSubspace.carrier h).trans hqW'))
    -- Their span has dimension `r + 1`.
    have hsup :
        Module.finrank F2
          (((p.dualImageF2 : Submodule F2 (X m)) ⊔ (q.dualImageF2 : Submodule F2 (X m))) :
            Submodule F2 (X m)) = r + 1 := by
      rw [hpW, hqW']; exact hsupWW'
    -- The inter pair realizing this Grassmann edge.
    set pair : FullAtlasInterPair m r := interPairOfAdjacent hdualne hsup with hpair
    have hleft : pair.leftPatch = p := interPairOfAdjacent_left hdualne hsup
    have hright : pair.rightPatch = q := interPairOfAdjacent_right hdualne hsup
    -- Exact inter cover-agreement on this pair, as an image-set equality.
    have hcover : fullAtlasListInterPairCoverAgree lists pair :=
      fullAtlasListInterPairCoverAgree_of_coverAgreement_eq_one lists hinter pair
    have himg :
        (lists pair.leftPatch).image (interLeftRestrictLabel pair) =
          (lists pair.rightPatch).image (interRightRestrictLabel pair) :=
      (interPairCoverAgree_iff_image_eq lists pair).mp hcover
    -- The pair intersection is the goal's intersection.
    have hII : interPairInf pair = (W ⊓ W' : Submodule F2 (X m)) := by
      show (pair.leftPatch.dualImageF2 : Submodule F2 (X m)) ⊓
          (pair.rightPatch.dualImageF2 : Submodule F2 (X m)) = W ⊓ W'
      rw [hleft, hright, hpW, hqW']
    -- Both endpoints' descent cosets restrict to their restricted candidate images; the inter
    -- agreement `himg` (transported to the goal intersection) identifies them.
    rw [descentCoset_subRestrict_image lists hclosed hWfam (S := W ⊓ W') inf_le_left,
      descentCoset_subRestrict_image lists hclosed hW'fam (S := W ⊓ W') inf_le_right]
    have hSp : (W ⊓ W' : Submodule F2 (X m)) ≤
        (pair.leftPatch.dualImageF2 : Submodule F2 (X m)) := by
      rw [hleft, hpW]; exact inf_le_left
    have hSq : (W ⊓ W' : Submodule F2 (X m)) ≤
        (pair.rightPatch.dualImageF2 : Submodule F2 (X m)) := by
      rw [hright, hqW']; exact inf_le_right
    have hfin := image_subRestrict_eq_of_inf_eq lists pair hII.symm hSp hSq himg
    exact congrArg
      (fun t : Finset (Module.Dual F2 (W ⊓ W' : Submodule F2 (X m))) =>
        (t : Set (Module.Dual F2 (W ⊓ W' : Submodule F2 (X m))))) hfin
  connected := fun x W W' hW hW' hxW hxW' =>
    pointLink_connected hr2 x W W' hW hW' hxW hxW'

end

end AffineSheafDescent

end UniqueGames.ConstantRegime
