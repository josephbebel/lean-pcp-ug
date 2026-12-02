import UniqueGames.ConstantRegime.CompressedQary.ListCover.Compactness
import Grassmann.Affine.Graph.Adjacency

/-!
# §5.2 connectivity: 0/1 emptiness propagation across the full-atlas graph

Under exact (`= 1`) fiber and inter cover-agreement, emptiness of a single patch list propagates to
every patch list.  This file isolates the connectivity argument used by Lemma 5.2 of the affine
sheaf descent, restricted to the `0/1` emptiness predicate.

The atlas graph on `QuotientPatch 2 m r` has two kinds of edges:

* **fiber edges**: between two patches with the same dual image (`FullAtlasFiberPair`);
* **inter edges**: between two patches whose dual images are *Grassmann-adjacent* — distinct, with an
  `(r+1)`-dimensional span (`FullAtlasInterPair`, staged through the off-diagonal sampler).

Connectivity of this graph is the connectivity of the Grassmann graph on `r`-dimensional subspaces
of the `m`-dimensional dual space (`Grassmann.Affine.LinFlat.walk_connected_adjacent`), together with
the all-fibers-nonempty fact (`quotientPatchDualImageFiber_nonempty`).

Emptiness of `lists patch` depends only on `patch.dualImageF2`, so the propagation factors through
the Grassmann graph.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators Classical

noncomputable section

local instance instFactNatPrimeTwo_emptyProp : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_emptyProp : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {m r : ℕ}

/-! ## Fiber step: emptiness is constant inside one dual-image fiber. -/

/--
Single fiber-edge emptiness propagation.  Two patches sharing a dual image are joined by a fiber
edge; under exact fiber cover-agreement an empty list on one forces an empty list on the other.
-/
theorem lists_eq_empty_of_dualImage_eq
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    {p q : QuotientPatch 2 m r}
    (hdual : p.dualImageF2 = q.dualImageF2)
    (hp : lists p = ∅) :
    lists q = ∅ := by
  classical
  set W : FullAtlasDualPatch m r := p.dualImageF2 with hW
  let pair : FullAtlasFiberPair m r :=
    { W := W
      p1 := ⟨p, rfl⟩
      p2 := ⟨q, hdual.symm⟩ }
  have hcover : fullAtlasListFiberPairCoverAgree lists pair :=
    fullAtlasListFiberPairCoverAgree_of_coverAgreement_eq_one lists hfiber pair
  have hfirst : lists pair.p1.1 = ∅ := hp
  exact fullAtlasListFiberPairCoverAgree_second_eq_empty_of_first_eq_empty hcover hfirst

/-! ## Inter step: emptiness propagates across a Grassmann-adjacent dual-image edge. -/

/--
Single inter-edge emptiness propagation.  Two patches whose distinct dual images span an
`(r+1)`-dimensional subspace are joined by an inter edge; under exact inter cover-agreement an empty
list on one forces an empty list on the other.
-/
theorem lists_eq_empty_of_dualImage_adjacent
    (lists : FullAtlasPatchLists m r)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {p q : QuotientPatch 2 m r}
    (hne : p.dualImageF2 ≠ q.dualImageF2)
    (hsup :
      Module.finrank F2
        (((p.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊔
          (q.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) :
            Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) = r + 1)
    (hp : lists p = ∅) :
    lists q = ∅ := by
  classical
  -- The (r+1)-dimensional span of the two dual images, as a Grassmann subspace.
  set span : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (r + 1) :=
    { carrier :=
        (p.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊔
          (q.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))
      finrank_eq := hsup } with hspan
  -- The two dual images as faces under the span.  Note `(r+1) - 1 = r`.
  have hleftle : GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) p.dualImageF2 span := le_sup_left
  have hrightle : GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) q.dualImageF2 span := le_sup_right
  let faceL : GrassmannAgreement.GrassmannFaceUnder F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (r := (r + 1) - 1) span :=
    ⟨p.dualImageF2, hleftle⟩
  let faceR : GrassmannAgreement.GrassmannFaceUnder F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (r := (r + 1) - 1) span :=
    ⟨q.dualImageF2, hrightle⟩
  have hfacene : faceL ≠ faceR := by
    intro h
    apply hne
    have := congrArg (fun (f : GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := (r + 1) - 1) span) => f.1) h
    simpa [faceL, faceR] using this
  -- The off-diagonal Grassmann sampler.
  let sampler : RightQuotientPatchOffDiagBase m r :=
    { patch := span
      faces := { left := faceL, right := faceR, distinct := hfacene } }
  -- The two concrete patches living in the sampled left/right fibers.
  let key : FullAtlasInterPair m r :=
    ⟨sampler, (⟨p, rfl⟩, ⟨q, rfl⟩)⟩
  have hleftPatch : key.leftPatch = p := rfl
  have hrightPatch : key.rightPatch = q := rfl
  have hcover : fullAtlasListInterPairCoverAgree lists key :=
    fullAtlasListInterPairCoverAgree_of_coverAgreement_eq_one lists hinter key
  have hleftEmpty : lists key.leftPatch = ∅ := by rw [hleftPatch]; exact hp
  have := fullAtlasListInterPairCoverAgree_right_eq_empty_of_left_eq_empty hcover hleftEmpty
  rwa [hrightPatch] at this

/-! ## Grassmann graph connectivity, transported to dual-image subspaces. -/

/-- The dual space of affine labels, the ambient space of all patch dual images. -/
abbrev DualV (m : ℕ) := Module.Dual F2 (AffineLabelSpace 2 m)

/-- Identify Grassmann subspaces with `LinFlat`s of the same dimension. -/
def grassmannEquivLinFlat (k : ℕ) :
    GrassmannAgreement.GrassmannSubspace F2 (DualV m) k ≃
      Grassmann.Affine.LinFlat F2 (DualV m) k where
  toFun W := ⟨W.carrier, W.finrank_eq⟩
  invFun W := ⟨W.carrier, W.finrank_eq⟩
  left_inv W := by cases W; rfl
  right_inv W := by cases W; rfl

@[simp]
theorem grassmannEquivLinFlat_carrier (k : ℕ)
    (W : GrassmannAgreement.GrassmannSubspace F2 (DualV m) k) :
    (grassmannEquivLinFlat (m := m) k W).carrier = W.carrier := rfl

/-- Grassmann adjacency: the dual-image-graph edge relation between two `r`-subspaces. -/
def GAdjacent (W W' : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r) : Prop :=
  Grassmann.Affine.LinFlat.Adjacent
    (grassmannEquivLinFlat (m := m) r W) (grassmannEquivLinFlat (m := m) r W')

/-- Any two dual-image subspaces are connected by a walk of Grassmann-adjacent steps. -/
theorem gAdjacent_walk
    (W W' : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r) :
    Grassmann.Affine.FiniteGraph.Walk (fun X Y => GAdjacent (m := m) (r := r) X Y) W W' := by
  classical
  have hwalk :=
    Grassmann.Affine.LinFlat.walk_connected_adjacent
      (grassmannEquivLinFlat (m := m) r W) (grassmannEquivLinFlat (m := m) r W')
  -- Pull the LinFlat walk back along the equivalence.
  set e := grassmannEquivLinFlat (m := m) r with he
  have hgen :
      ∀ A B : Grassmann.Affine.LinFlat F2 (DualV m) r,
        Grassmann.Affine.FiniteGraph.Walk (fun X Y : Grassmann.Affine.LinFlat F2 (DualV m) r =>
          Grassmann.Affine.LinFlat.Adjacent X Y) A B →
        Grassmann.Affine.FiniteGraph.Walk (fun X Y => GAdjacent (m := m) (r := r) X Y)
          (e.symm A) (e.symm B) := by
    intro A B w
    induction w with
    | nil x => exact Grassmann.Affine.FiniteGraph.Walk.nil _
    | cons hxy _ ih =>
        refine Grassmann.Affine.FiniteGraph.Walk.cons ?_ ih
        unfold GAdjacent
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hxy
  have := hgen _ _ hwalk
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

/-- Distinct `r`-subspaces (`r ≥ 1`) that are Grassmann-adjacent span an `(r+1)`-subspace. -/
theorem finrank_sup_eq_of_gAdjacent
    (hr1 : 1 ≤ r)
    {W W' : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r}
    (hadj : GAdjacent (m := m) (r := r) W W') :
    Module.finrank F2
        (((W.carrier : Submodule F2 (DualV m)) ⊔ W'.carrier) :
          Submodule F2 (DualV m)) = r + 1 := by
  classical
  have hinf : Module.finrank F2
      ((W.carrier ⊓ W'.carrier : Submodule F2 (DualV m))) = r - 1 := by
    have := hadj
    unfold GAdjacent Grassmann.Affine.LinFlat.Adjacent at this
    exact this
  have hkey := Submodule.finrank_sup_add_finrank_inf_eq
    (W.carrier : Submodule F2 (DualV m)) (W'.carrier : Submodule F2 (DualV m))
  rw [hinf, W.finrank_eq, W'.finrank_eq] at hkey
  omega

/-- Grassmann-adjacent `r`-subspaces (`r ≥ 1`) are distinct. -/
theorem ne_of_gAdjacent
    (hr1 : 1 ≤ r)
    {W W' : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r}
    (hadj : GAdjacent (m := m) (r := r) W W') :
    W ≠ W' := by
  intro h
  subst h
  have hne :=
    Grassmann.Affine.LinFlat.ne_of_adjacent (hh := hr1)
      (A := grassmannEquivLinFlat (m := m) r W)
      (B := grassmannEquivLinFlat (m := m) r W) hadj
  exact hne rfl

/-! ## Dual-image emptiness predicate and its propagation along the Grassmann walk. -/

/-- Some patch with dual image `W` has an empty list. -/
def dualEmpty (lists : FullAtlasPatchLists m r)
    (W : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r) : Prop :=
  ∃ p : QuotientPatch 2 m r, p.dualImageF2 = W ∧ lists p = ∅

/--
Under exact fiber cover-agreement, `dualEmpty W` forces *every* patch with dual image `W` to have
an empty list (emptiness is constant inside one dual-image fiber).
-/
theorem lists_eq_empty_of_dualEmpty
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    {W : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r}
    (hW : dualEmpty lists W)
    {q : QuotientPatch 2 m r} (hq : q.dualImageF2 = W) :
    lists q = ∅ := by
  obtain ⟨p, hp, hpe⟩ := hW
  exact lists_eq_empty_of_dualImage_eq lists hfiber (hp.trans hq.symm) hpe

/-- An inter step propagates dual-image emptiness across a Grassmann-adjacent edge. -/
theorem dualEmpty_of_gAdjacent
    (hr1 : 1 ≤ r)
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {W W' : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r}
    (hadj : GAdjacent (m := m) (r := r) W W')
    (hW : dualEmpty lists W) :
    dualEmpty lists W' := by
  classical
  -- Concrete patches with the two dual images.
  obtain ⟨p, hp⟩ := exists_quotientPatch_dualImageF2_eq (m := m) (r := r) W
  obtain ⟨q, hq⟩ := exists_quotientPatch_dualImageF2_eq (m := m) (r := r) W'
  -- `p`'s list is empty by fiber constancy.
  have hpe : lists p = ∅ := lists_eq_empty_of_dualEmpty lists hfiber hW hp
  -- Distinct dual images and the (r+1)-span, ready for the inter step.
  have hWne : W ≠ W' := ne_of_gAdjacent (m := m) (r := r) hr1 hadj
  have hdualne : p.dualImageF2 ≠ q.dualImageF2 := by
    rw [hp, hq]; exact hWne
  have hsup :
      Module.finrank F2
        (((p.dualImageF2 : Submodule F2 (DualV m)) ⊔ q.dualImageF2) :
          Submodule F2 (DualV m)) = r + 1 := by
    rw [hp, hq]
    exact finrank_sup_eq_of_gAdjacent (m := m) (r := r) hr1 hadj
  have hqe : lists q = ∅ :=
    lists_eq_empty_of_dualImage_adjacent lists hinter hdualne hsup hpe
  exact ⟨q, hq, hqe⟩

/-- Dual-image emptiness propagates along any walk of Grassmann-adjacent steps. -/
theorem dualEmpty_of_walk
    (hr1 : 1 ≤ r)
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {W W' : GrassmannAgreement.GrassmannSubspace F2 (DualV m) r}
    (w : Grassmann.Affine.FiniteGraph.Walk
      (fun X Y => GAdjacent (m := m) (r := r) X Y) W W')
    (hW : dualEmpty lists W) :
    dualEmpty lists W' := by
  induction w with
  | nil x => exact hW
  | cons hxy _ ih =>
      exact ih (dualEmpty_of_gAdjacent (m := m) (r := r) hr1 lists hfiber hinter hxy hW)

/-! ## Global all-or-nothing emptiness propagation. -/

/--
All-or-nothing emptiness: under exact fiber and inter cover-agreement, if some patch list is empty
then every patch list is empty.

The Grassmann graph on `r`-dimensional dual images is connected (`gAdjacent_walk`); emptiness is
constant on each dual-image fiber (`lists_eq_empty_of_dualEmpty`) and crosses each Grassmann edge
(`dualEmpty_of_gAdjacent`), so it propagates everywhere.
-/
theorem forall_lists_eq_empty_of_exists
    (hr1 : 1 ≤ r)
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {patch0 : QuotientPatch 2 m r}
    (hempty : lists patch0 = ∅) :
    ∀ patch, lists patch = ∅ := by
  intro patch
  -- `patch0` witnesses `dualEmpty` at its own dual image; walk to `patch`'s dual image.
  have hW0 : dualEmpty lists patch0.dualImageF2 := ⟨patch0, rfl, hempty⟩
  have hwalk := gAdjacent_walk (m := m) (r := r) patch0.dualImageF2 patch.dualImageF2
  have hWtarget : dualEmpty lists patch.dualImageF2 :=
    dualEmpty_of_walk (m := m) (r := r) hr1 lists hfiber hinter hwalk hW0
  exact lists_eq_empty_of_dualEmpty lists hfiber hWtarget rfl

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
