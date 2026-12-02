import UniqueGames.ConstantRegime.CompressedQary.ListCover.Compactness
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Mass
import UniqueGames.ConstantRegime.DHKBridge.ZeroDeficitCover
import UniqueGames.ConstantRegime.DHKBridge.EmptyPropagation
import UniqueGames.AffinePatch.SheafGluing
import UniqueGames.AffinePatch.ProjectionCore
import UniqueGames.AffinePatch.CoreModel
import UniqueGames.ConstantRegime.DHKBridge.AffineSheafDescent

/-!
# The affine-closed full-atlas list cover (note §5–§6)

This module applies the §5 sheaf-gluing result
(`UniqueGames.AffineSheafGluing.exists_global_affine_coset_of_patchAdjacency`) and the abstract
§5.5 projection-core compression (`UniqueGames.ProjectionCore.projectionCore_exists_cover`) into
the concrete full-atlas list-cover statements, producing standalone proofs of:

* `fullAtlasListZeroDeficitApproxCoverAffineClosed_proof` — the §5 affine-closed zero-deficit
  approximate cover (the exact statement of
  `Compactness.fullAtlasListZeroDeficitApproxCoverAffineClosed_F2`);
* `fullAtlasListZeroDeficitApproxCover_proof` — the §6 arbitrary-list version, obtained from the §5
  proof via `AffineProjectionQuotientEdge.cover6_proof`.

The affine gluing and projection-core descent are assembled downstream of `Compactness.lean`
to avoid an import cycle: the gluing modules themselves depend on `Compactness`.

## Affine cores and descent (note §5.4–§5.5)

The cores are `Core := Fin ⌊log₂ M⌋ → U`, sampled from the global direction `U`.
`coreLabels c` consists of ambient labels whose evaluation lies in `f₀ + span(range c)`.
This gives `|coreLabels Γ c| = 2^(finrank span) ≤ 2^⌊log₂ M⌋ ≤ M`
(`coreLabels_card_le`).  Sampling `M` arbitrary ambient labels would instead give the
coupon-collector probability `M!/Mᴹ → 0`, which does not supply the required constant cover.
For `M = 0`, the global list is empty.

`fullAtlasListNoncoverMass_eq_avg` expresses noncover mass as a finite average;
`fullAtlasSpanCover_fraction_ge_quarter` and the span pushforward in `AffineCoreModel`
provide the cover fraction.  `affineClosedCoverGlobalListSize_eq` reconciles the size budget.

`fullAtlasGlobalCoset_exists` glues `AffineSheafDescent.descentSheaf` along
`descentPatchAdjacency`.  The descent uses exact fiber agreement for representative
independence, the per-patch affine-coset description `patchCandidates_eq_affineCoset`, and
the direction bound `descentSheaf_dir_finrank_le`.

Two specific properties of that adjacency are essential: `connected` must join patches
sharing a point by a walk whose every patch contains that point, and `agree` must turn
`hinter = 1` into equality after `subRestrict (W ⊓ W')`.  Unconditional Grassmann
connectivity alone does not supply the first property; the second uses
`interPairCoverAgree_iff_image_eq`.

`fullAtlasTwoPointPatch` places two dual functionals in a common `r`-dimensional patch:
extend `span{x,y}` using `exists_le_finrank_eq`, then realize the subspace as a patch dual
image using `exists_quotientPatch_dualImageF2_eq`, with `r ≤ m = finrank (X m)`.
-/

namespace UniqueGames.ConstantRegime

namespace AffineClosedCover
open Boolean

open scoped BigOperators Classical

noncomputable section

local instance instFactNatPrimeTwo_affineClosedCover : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_affineClosedCover : NeZero 2 :=
  ⟨by decide⟩

open ConstantRegime.AffineProjectionQuotientEdge

/-! ## Plumbing 1: non-cover mass as an average of the noncover indicator. -/

/--
The full-atlas non-cover mass is the uniform average over patches of the noncover indicator.
This is just `fullAtlas_uniformObservationWeight_weightedMass_eq_avg` specialised to the noncover
predicate, exposing the `Probability.avg` form consumed by `ProjectionCore.projectionCore_exists_cover`.
-/
theorem fullAtlasListNoncoverMass_eq_avg
    {m r : ℕ} (lists : FullAtlasPatchLists m r) (Λ : FullAtlasGlobalList m) :
    fullAtlasListNoncoverMass lists Λ =
      Probability.avg (fun patch : QuotientPatch 2 m r =>
        if ¬ fullAtlasGlobalListCoversPatch lists Λ patch then (1 : ℝ) else 0) := by
  classical
  unfold fullAtlasListNoncoverMass
  exact fullAtlas_uniformObservationWeight_weightedMass_eq_avg
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasGlobalListCoversPatch lists Λ patch)

/-! ## Plumbing 2: the size budget coincides definitionally. -/

/-- The §5 size budget is exactly `M * (⌈1/η⌉ + 1)`, matching
`ProjectionCore.projectionCore_exists_cover`'s output budget. -/
theorem affineClosedCoverGlobalListSize_eq
    (r M : ℕ) (η : ℝ) :
    fullAtlasListAffineClosedCoverGlobalListSize r M η = M * (Nat.ceil (1 / η) + 1) := rfl

/-! ## Plumbing 3: monotonicity of patch cover in the global list. -/

/-- Covering a patch is monotone in the global label list: enlarging `Λ` preserves cover. -/
theorem fullAtlasGlobalListCoversPatch_mono
    {m r : ℕ} (lists : FullAtlasPatchLists m r) {Λ₁ Λ₂ : FullAtlasGlobalList m}
    (hsub : Λ₁ ⊆ Λ₂) {patch : QuotientPatch 2 m r}
    (hcov : fullAtlasGlobalListCoversPatch lists Λ₁ patch) :
    fullAtlasGlobalListCoversPatch lists Λ₂ patch := by
  intro a ha
  obtain ⟨lam, hlam, heval⟩ := hcov a ha
  exact ⟨lam, hsub hlam, heval⟩

/-! ## §5.4 + §5.5 faithful affine-core model (note §5.4–§5.5).

The previous draft used `Core := Fin M → AffineLabelSpace 2 m` (arbitrary `M`-tuples of ambient
labels), turning the "≥ 1/4 cover" into a coupon-collector event (`M!/Mᴹ → 0`), which is FALSE.
This section replaces it with the *faithful* affine-core model of note §5.4–§5.5.

The ambient dual side is `X = Module.Dual F2 (AffineLabelSpace 2 m)`.  The §5 sheaf descent
(`AffineSheafGluing.exists_global_affine_coset_of_patchAdjacency`) reconstructs a single global
affine coset `Γ = affineCoset f₀ U ⊆ Module.Dual F2 X = X*` such that for every patch `W`,
`globalRestrict W '' Γ = ` the affine coset of that patch's candidate functionals.  The honest §5.5
sampling model then draws `k = ⌊log₂ M⌋` vectors from the *direction* `U` and forms the local
candidate label set from `f₀ + span` of those draws (via the reflexivity bijection
`AffineCoreModel.dualEvalLinearF2_bijective`), whose cover probability is exactly
`AffineCoreModel.spanPushforward_fraction_ge_quarter`.

We isolate the descent output as the TRUE existence package `FullAtlasGlobalCoset` (its existence,
`fullAtlasGlobalCoset_exists`, internally rests on `PatchAdjacency.connected`, the single
genuinely-hard Grassmann fact), and build the corrected `Core`/`coreLabels` on top of it. -/

/-- The ambient dual side `X = X* = Module.Dual F2 (AffineLabelSpace 2 m)` carrying the patches. -/
abbrev AmbientDual (m : ℕ) := Module.Dual F2 (AffineLabelSpace 2 m)

/-- `X*`, the space of global dual functionals on the ambient dual side. -/
abbrev GlobalFunctional (m : ℕ) := Module.Dual F2 (AmbientDual m)

/--
**Descent output package (note §5.4).**

A single global affine coset `Γ = affineCoset f₀ dir ⊆ X*` whose restriction to every patch's dual
image `W` reproduces the affine coset of that patch's candidate functionals, together with the §5.5
dimension bound `finrank (res_W dir) ≤ k` on the local image direction.

The `k`-budget is `Nat.log 2 M`; over `F₂`, `|lists patch| ≤ M` gives the local image dimension
`≤ ⌊log₂ M⌋`.

Existence is the residual `fullAtlasGlobalCoset_exists`.
-/
structure FullAtlasGlobalCoset (m r M : ℕ) (lists : FullAtlasPatchLists m r) where
  /-- Positivity of the per-core size budget.  At `M = 0` every local list is empty
  (`hcard : card ≤ 0`) and the §5 cover is the trivial empty global list, so the descent package is
  only needed for `M ≥ 1`; carrying `M_pos` keeps the per-core card bound `2^⌊log₂ M⌋ ≤ M` honest. -/
  M_pos : 0 < M
  /-- The global offset functional `f₀ ∈ X*`. -/
  f₀ : GlobalFunctional m
  /-- The global direction subspace `U ≤ X*`. -/
  dir : Submodule F2 (GlobalFunctional m)
  /-- Restriction to each patch's dual image reproduces the candidate-functional affine coset:
  every patch functional `φ_{patch,a}` equals `globalRestrict W g` for some `g ∈ Γ`, and conversely
  every `g ∈ Γ` restricts into the candidate-functional set. -/
  restrict_eq : ∀ patch : QuotientPatch 2 m r,
    (fun g : GlobalFunctional m =>
        GrassmannAgreement.GrassmannFunctional.globalRestrict g patch.dualImageF2) ''
      AffineSheafGluing.affineCoset f₀ dir =
      ((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch) : Set _)
  /-- The local image direction `Q_W = res_W(dir) ≤ Module.Dual F2 W` has dimension at most
  `⌊log₂ M⌋`.  Here `res_W = LinearMap.dualMap W.subtype` is restriction of a global functional. -/
  dir_finrank_le : ∀ patch : QuotientPatch 2 m r,
    Module.finrank F2
      (Submodule.map
        (LinearMap.dualMap
          (Submodule.subtype
            (patch.dualImageF2 : Submodule F2 (AmbientDual m)))) dir) ≤ Nat.log 2 M

/-! ## Two-point-patch geometric input: standard linear-algebra extension. -/

/-- **Subspace extension by one dimension.**  In a finite-dimensional vector space, a proper
subspace `U` can be enlarged by exactly one dimension (adjoin a vector outside `U`). -/
theorem exists_finrank_succ_of_lt {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (U : Submodule K W)
    (hlt : Module.finrank K U < Module.finrank K W) :
    ∃ V : Submodule K W, U ≤ V ∧ Module.finrank K V = Module.finrank K U + 1 := by
  -- A subspace of strictly smaller rank is not everything, so it omits a vector.
  obtain ⟨v, hv⟩ := Submodule.exists_of_finrank_lt U hlt
  have hvU : v ∉ U := by simpa using hv 1 one_ne_zero
  exact ⟨U ⊔ (K ∙ v), le_sup_left, Submodule.finrank_sup_span_singleton hvU⟩

/-- **Subspace extension to a prescribed dimension.**  In a finite-dimensional vector space, any
subspace `U` with `finrank U ≤ r ≤ finrank W` is contained in some subspace of dimension exactly
`r`.  Proved by induction, adjoining one dimension at a time via `exists_finrank_succ_of_lt`. -/
theorem exists_le_finrank_eq {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (U : Submodule K W) (r : ℕ)
    (hUr : Module.finrank K U ≤ r) (hrW : r ≤ Module.finrank K W) :
    ∃ V : Submodule K W, U ≤ V ∧ Module.finrank K V = r := by
  -- Induct on the gap `r - finrank U`.
  obtain ⟨d, hd⟩ := Nat.le.dest hUr
  clear hUr
  induction d generalizing U with
  | zero => exact ⟨U, le_refl _, by omega⟩
  | succ d ih =>
    -- `finrank U < r ≤ finrank W`, so `finrank U < finrank W`; adjoin one dimension.
    have hlt : Module.finrank K U < Module.finrank K W := by omega
    obtain ⟨U', hUU', hU'⟩ := exists_finrank_succ_of_lt U hlt
    obtain ⟨V, hU'V, hV⟩ := ih U' (by omega)
    exact ⟨V, le_trans hUU' hU'V, hV⟩

/-- `finrank F2 (X m) = m`: the ambient dual side is the `F₂`-dual of `Fin m → ZMod 2`. -/
theorem finrank_X_eq (m : ℕ) :
    Module.finrank F2 (AffineSheafDescent.X m) = m := by
  show Module.finrank F2 (Module.Dual F2 (AffineLabelSpace 2 m)) = m
  rw [Subspace.dual_finrank_eq]
  show Module.finrank F2 (Fin m → ZMod 2) = m
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/--
**Two-point-patch geometric input (proven).**

Any two global dual functionals lie in a common `r`-dimensional patch dual image.  For `2 ≤ r ≤ m`
two vectors span a subspace of dimension at most `2 ≤ r`, which extends to an `r`-dimensional
subspace of `X m` (`exists_le_finrank_eq`, since `r ≤ m = finrank (X m)`), realized as a patch dual
image via `exists_quotientPatch_dualImageF2_eq`.  The `2 ≤ r ≤ m` hypotheses are ESSENTIAL: the
statement is FALSE for `r < 2` (independent functionals share no `1`-dim patch).
-/
theorem fullAtlasTwoPointPatch {m r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    AffineSheafGluing.TwoPointPatch (AffineSheafDescent.descentFamily m r) := by
  classical
  intro x y
  -- The span of `{x, y}` has dimension ≤ 2 ≤ r.
  set U : Submodule F2 (AffineSheafDescent.X m) :=
    Submodule.span F2 (({x, y} : Finset (AffineSheafDescent.X m)) : Set _) with hU
  have hUr : Module.finrank F2 U ≤ r := by
    refine le_trans (finrank_span_finset_le_card (R := F2)
      ({x, y} : Finset (AffineSheafDescent.X m))) ?_
    refine le_trans (Finset.card_insert_le _ _) ?_
    simp only [Finset.card_singleton]
    omega
  -- Extend to an `r`-dimensional subspace `V ≤ X m` (since `r ≤ m = finrank (X m)`).
  obtain ⟨V, hUV, hV⟩ := exists_le_finrank_eq U r hUr (by rw [finrank_X_eq]; exact hrm)
  -- Package `V` as a `GrassmannSubspace` and realize it as a patch dual image.
  obtain ⟨patch, hpatch⟩ :=
    exists_quotientPatch_dualImageF2_eq (m := m) (r := r)
      ({ carrier := V, finrank_eq := hV } :
        GrassmannAgreement.GrassmannSubspace F2 (AffineSheafDescent.X m) r)
  -- The realized patch dual image, as a plain submodule, equals `V`.
  have hWV : (patch.dualImageF2 : Submodule F2 (AffineSheafDescent.X m)) = V := by
    rw [hpatch]
  refine ⟨(patch.dualImageF2 : Submodule F2 (AffineSheafDescent.X m)),
    AffineSheafDescent.mem_descentFamily patch, ?_, ?_⟩
  · rw [hWV]
    exact hUV (Submodule.subset_span (by simp))
  · rw [hWV]
    exact hUV (Submodule.subset_span (by simp))

/-- **Direction reconciliation.**  The global annihilator `K.dualAnnihilator`, mapped by
`dualMap W.subtype` (= `globalRestrict W`), equals the descent sheaf's local direction `dir W`.
This is the `image_globalRestrict_affineCoset` + `dir_eq_of_affineCoset_eq` consequence of the gluing
restriction identity. -/
theorem fullAtlasGlobalCoset_dir_eq_descentDir
    {m r : ℕ} (lists : FullAtlasPatchLists m r)
    (hclosedHyp : AffineSheafDescent.AffineClosedHyp lists)
    (G : AffineSheafGluing.GlobalAffineSheafDataOn
      (AffineSheafDescent.descentSheaf lists hclosedHyp)
      (AffineSheafDescent.descentFamily m r))
    (patch : QuotientPatch 2 m r) :
    Submodule.map
        (LinearMap.dualMap
          (Submodule.subtype (patch.dualImageF2 : Submodule F2 (AmbientDual m)))) G.K.dualAnnihilator =
      (AffineSheafDescent.descentSheaf lists hclosedHyp).dir
        (patch.dualImageF2 : Submodule F2 (AmbientDual m)) := by
  set W : Submodule F2 (AmbientDual m) := (patch.dualImageF2 : Submodule F2 (AmbientDual m)) with hW
  have hmem : W ∈ AffineSheafDescent.descentFamily m r := AffineSheafDescent.mem_descentFamily patch
  -- Gluing restriction identity, expanded via `image_globalRestrict_affineCoset`.
  have hglue := AffineSheafGluing.exists_global_affine_coset_on
    (AffineSheafDescent.descentSheaf lists hclosedHyp) G W hmem
  rw [AffineSheafGluing.image_globalRestrict_affineCoset] at hglue
  -- Affine cosets with equal sets have equal directions.
  show Submodule.map (AffineSheafGluing.globalRestrict W) G.K.dualAnnihilator =
    (AffineSheafDescent.descentSheaf lists hclosedHyp).dir W
  exact AffineSheafGluing.dir_eq_of_affineCoset_eq _ _ _ _ hglue

/--
Existence of the global coset descent package under affine-closedness, the local cardinality
bound, and exact fiber and inter cover agreement.

The proof applies affine sheaf gluing to `descentSheaf` using `descentPatchAdjacency` and the
two-point-patch construction. Exact inter agreement gives equal restrictions on intersections;
`pointLink_connected` supplies walks through patches containing a common point. Exact fiber
agreement identifies the resulting restriction with each candidate set, and the bound
`|lists patch| ≤ M` gives the per-patch direction-dimension bound.
-/
theorem fullAtlasGlobalCoset_exists
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m) (hMpos : 0 < M)
    (lists : FullAtlasPatchLists m r)
    (hclosed : FullAtlasPatchListsAffineClosed lists)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1) :
    Nonempty (FullAtlasGlobalCoset m r M lists) := by
  classical
  -- The affine-closure hypothesis in the descent's vocabulary.
  have hclosedHyp : AffineSheafDescent.AffineClosedHyp lists := hclosed
  -- Glue the descent sheaf using patch adjacency and the two-point-patch construction.
  obtain ⟨G⟩ :
      Nonempty (AffineSheafGluing.GlobalAffineSheafDataOn
        (AffineSheafDescent.descentSheaf lists hclosedHyp)
        (AffineSheafDescent.descentFamily m r)) :=
    AffineSheafGluing.exists_globalAffineSheafDataOn_of_patchAdjacency
      (AffineSheafDescent.descentSheaf lists hclosedHyp)
      (fullAtlasTwoPointPatch hr2 hrm)
      (AffineSheafDescent.descentPatchAdjacency hr2 lists hclosedHyp hinter)
  -- Read off the global coset package.
  refine ⟨{
    M_pos := hMpos
    f₀ := G.f₀
    dir := G.K.dualAnnihilator
    restrict_eq := ?_
    dir_finrank_le := ?_ }⟩
  · -- restriction identity: from `descent_restrict_eq` and the `globalRestrict` reconciliation.
    intro patch
    rw [show (fun g : GlobalFunctional m =>
        GrassmannAgreement.GrassmannFunctional.globalRestrict g patch.dualImageF2) =
      (fun g => AffineSheafGluing.globalRestrict
        (patch.dualImageF2 : Submodule F2 (AmbientDual m)) g) from rfl]
    exact AffineSheafDescent.descent_restrict_eq lists hclosedHyp hfiber G patch
  · -- dimension bound: `map (dualMap W.subtype) K.ann = descentSheaf.dir W`, finrank ≤ log₂ M.
    intro patch
    rw [fullAtlasGlobalCoset_dir_eq_descentDir lists hclosedHyp G patch]
    exact AffineSheafDescent.descentSheaf_dir_finrank_le lists hclosedHyp hfiber hcard patch

/-- The cores of the faithful §5.5 model: `⌊log₂ M⌋`-tuples drawn from the global direction `U`. -/
abbrev Core {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) :=
  Fin (Nat.log 2 M) → Γ.dir

/--
The candidate label set contributed by one core `c : Fin k → U`.

It is the set of ambient labels `lam` whose evaluation functional `dualEvalLinearF2 lam ∈ X*` lies in
the affine flat `f₀ + span(range c)`.  By reflexivity (`dualEvalLinearF2` bijective) this is a
size-`2^k ≤ M` affine set of labels realizing exactly the functionals of that flat.
-/
def coreLabels {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (c : Core Γ) : FullAtlasGlobalList m := by
  classical
  exact (Finset.univ : Finset (AffineLabelSpace 2 m)).filter
    (fun lam => GrassmannAgreement.dualEvalLinearF2 lam ∈
      AffineSheafGluing.affineCoset Γ.f₀
        (Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m)))))

/-- The candidate label set of any core has size at most `M` (it is the label image of a
`≤ k`-dimensional affine flat, `2^k ≤ M`). -/
theorem coreLabels_card_le {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (c : Core Γ) :
    (coreLabels Γ c).card ≤ M := by
  classical
  set d : Submodule F2 (GlobalFunctional m) :=
    Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m))) with hd
  -- (1) the filtered label set is in bijection with the coset.
  have hcardCoset :
      (coreLabels Γ c).card = Nat.card (AffineSheafGluing.affineCoset Γ.f₀ d) :=
    AffineCoreModel.card_filter_dualEval_mem (AffineLabelSpace 2 m) Γ.f₀ d
  -- (2) the coset has cardinality `2 ^ finrank d`.
  have hcosetPow :
      Nat.card (AffineSheafGluing.affineCoset Γ.f₀ d) = 2 ^ Module.finrank F2 d := by
    rw [AffineCoreModel.card_affineCoset Γ.f₀ d,
      AffineCoreModel.card_subspace_eq_pow_finrank d]
  -- (3) `finrank d ≤ k = ⌊log₂ M⌋` (it is the span of `k` vectors).
  have hfinrank : Module.finrank F2 d ≤ Nat.log 2 M := by
    rw [hd]
    refine le_trans (finrank_range_le_card (R := F2) _) ?_
    simp [Fintype.card_fin]
  -- (4) `2 ^ finrank d ≤ 2 ^ ⌊log₂ M⌋ ≤ M`.
  rw [hcardCoset, hcosetPow]
  refine le_trans (Nat.pow_le_pow_right (by norm_num) hfinrank) ?_
  exact Nat.pow_log_le_self 2 Γ.M_pos.ne'

/-! ## §5.5 span-cover link: reducing the cover event to a spanning event.

We expose the restriction map `RW := AffineSheafGluing.globalRestrict W` (`W = patch.dualImageF2`)
and reconcile the two `globalRestrict`s, the candidate-functional images, and the cover event with
the spanning event `span (res_W c) = ⊤` over the local image direction `Q_W = RW '' dir`. -/

/-- The patch dual image as a plain submodule of the ambient dual side. -/
abbrev patchW {m r : ℕ} (patch : QuotientPatch 2 m r) :
    Submodule F2 (AmbientDual m) :=
  (patch.dualImageF2 : Submodule F2 (AmbientDual m))

/-- The restriction-of-global-functional map to the patch dual image, as an `F₂`-linear map. -/
abbrev restrictW {m r : ℕ} (patch : QuotientPatch 2 m r) :
    GlobalFunctional m →ₗ[F2] Module.Dual F2 (patchW patch) :=
  AffineSheafGluing.globalRestrict (patchW patch)

/-- **GlobalRestrict reconciliation.**  The `GrassmannFunctional.globalRestrict g W` used in the
descent restriction identity is exactly the `AffineSheafGluing.globalRestrict W g` (both are
`g ∘ W.subtype`). -/
theorem grassmannGlobalRestrict_eq_restrictW {m r : ℕ} (patch : QuotientPatch 2 m r)
    (g : GlobalFunctional m) :
    GrassmannAgreement.GrassmannFunctional.globalRestrict g patch.dualImageF2 =
      restrictW patch g := by
  rfl

/-- The candidate-functional set `(lists patch).image φ_patch` is exactly the `restrictW`-image of
the global coset, by `Γ.restrict_eq` and the `globalRestrict` reconciliation. -/
theorem candidateFunctionals_eq_image {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    ((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch) : Set _) =
      restrictW patch '' AffineSheafGluing.affineCoset Γ.f₀ Γ.dir := by
  rw [← Γ.restrict_eq patch]
  ext h
  simp only [Set.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, (grassmannGlobalRestrict_eq_restrictW patch g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, grassmannGlobalRestrict_eq_restrictW patch g⟩

/-- The local image direction `Q_W = RW '' dir`, a subspace of `Module.Dual F2 W`. -/
abbrev coreImageDir {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    Submodule F2 (Module.Dual F2 (patchW patch)) :=
  Submodule.map (restrictW patch) Γ.dir

/-- The `coreImageDir` matches the subspace whose finrank is bounded by `Γ.dir_finrank_le`. -/
theorem coreImageDir_eq_finrankField {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    coreImageDir Γ patch =
      Submodule.map
        (LinearMap.dualMap
          (Submodule.subtype (patch.dualImageF2 : Submodule F2 (AmbientDual m)))) Γ.dir := by
  rfl

/-- The local image direction has finrank at most `⌊log₂ M⌋` (the `dir_finrank_le` field). -/
theorem coreImageDir_finrank_le {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    Module.finrank F2 (coreImageDir Γ patch) ≤ Nat.log 2 M := by
  rw [coreImageDir_eq_finrankField]
  exact Γ.dir_finrank_le patch

/-- The corestricted restriction map `res : ↥dir →ₗ ↥Q_W`, surjective by construction. -/
abbrev coreRes {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    Γ.dir →ₗ[F2] coreImageDir Γ patch :=
  (restrictW patch).submoduleMap Γ.dir

theorem coreRes_surjective {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    Function.Surjective (coreRes Γ patch) :=
  LinearMap.submoduleMap_surjective _ _

/-- **Step 4 (cover ⟺ direction inclusion).**  For a core `c`, covering `patch` is equivalent to the
inclusion of image directions `Q_W = RW '' dir ⊆ RW '' (span c)`.

The candidate-functional set is `RW '' affineCoset f₀ dir`; cover means every such functional lies in
`RW '' affineCoset f₀ (span c)`.  Since `RW` is linear and both sides are affine cosets with the same
base `RW f₀`, set inclusion of the cosets reduces to inclusion of directions. -/
theorem cover_iff_dir_le {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) (c : Core Γ) :
    fullAtlasGlobalListCoversPatch lists (coreLabels Γ c) patch ↔
      coreImageDir Γ patch ≤
        Submodule.map (restrictW patch)
          (Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m)))) := by
  classical
  set d : Submodule F2 (GlobalFunctional m) :=
    Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m))) with hd
  -- cover ⟺ candidate functionals ⊆ restriction image of the core flat.
  rw [fullAtlasGlobalListCoversPatch_iff_functionalCover]
  -- Membership in `coreLabels` ⟺ `dualEvalLinearF2 lam ∈ affineCoset f₀ d`.
  have hcoreLabels_mem : ∀ lam : AffineLabelSpace 2 m,
      lam ∈ coreLabels Γ c ↔
        GrassmannAgreement.dualEvalLinearF2 lam ∈
          AffineSheafGluing.affineCoset Γ.f₀ d := by
    intro lam
    rw [coreLabels]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]
  -- The cover statement: every candidate functional is `RW (dualEvalLinearF2 lam)` for some
  -- `lam` with `dualEvalLinearF2 lam ∈ affineCoset f₀ d`, i.e. lies in `RW '' affineCoset f₀ d`.
  have hcover_iff :
      (∀ a ∈ lists patch,
        ∃ lam ∈ coreLabels Γ c,
          fullAtlasPatchLabelFunctional (m := m) (r := r) patch a =
            GrassmannAgreement.GrassmannFunctional.globalRestrict
              (GrassmannAgreement.dualEvalLinearF2 lam) patch.dualImageF2) ↔
      ((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch) : Set _) ⊆
        restrictW patch '' AffineSheafGluing.affineCoset Γ.f₀ d := by
    constructor
    · intro hcov h hh
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hh
      obtain ⟨a, ha, rfl⟩ := hh
      obtain ⟨lam, hlam, heq⟩ := hcov a ha
      refine ⟨GrassmannAgreement.dualEvalLinearF2 lam, (hcoreLabels_mem lam).mp hlam, ?_⟩
      rw [← grassmannGlobalRestrict_eq_restrictW patch, ← heq]
    · intro hsub a ha
      have hmem : fullAtlasPatchLabelFunctional (m := m) (r := r) patch a ∈
          ((lists patch).image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch) : Set _) := by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨a, ha, rfl⟩
      obtain ⟨g, hg, heq⟩ := hsub hmem
      obtain ⟨lam, hlam⟩ := (AffineCoreModel.dualEvalLinearF2_bijective
        (AffineLabelSpace 2 m)).surjective g
      refine ⟨lam, (hcoreLabels_mem lam).mpr (hlam ▸ hg), ?_⟩
      rw [grassmannGlobalRestrict_eq_restrictW patch, hlam, heq]
  rw [hcover_iff, candidateFunctionals_eq_image Γ patch]
  -- Now: `RW '' affineCoset f₀ dir ⊆ RW '' affineCoset f₀ d ⟺ Q_W ≤ d.map RW`.
  rw [AffineSheafGluing.image_globalRestrict_affineCoset,
    AffineSheafGluing.image_globalRestrict_affineCoset]
  constructor
  · intro hsub y hy
    have hmem : restrictW patch Γ.f₀ + y ∈
        AffineSheafGluing.affineCoset (K := F2) (Z := patchW patch)
          (restrictW patch Γ.f₀)
          (Submodule.map (restrictW patch) Γ.dir) := by
      rw [AffineSheafGluing.mem_affineCoset]; simpa using hy
    have := hsub hmem
    rw [AffineSheafGluing.mem_affineCoset] at this
    simpa using this
  · intro hle h hh
    rw [AffineSheafGluing.mem_affineCoset] at hh ⊢
    exact hle hh

/-- The image of the core flat-direction always lands inside the local image direction `Q_W`
(since `range c↑ ⊆ dir`). -/
theorem map_span_le_coreImageDir {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) (c : Core Γ) :
    Submodule.map (restrictW patch)
        (Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m)))) ≤
      coreImageDir Γ patch := by
  apply Submodule.map_mono
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (c i).2

/-- Pushing the spanning set of `coreRes ∘ c` back to the ambient dual recovers
`map RW (span (range c↑))`. -/
theorem map_subtype_span_coreRes {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) (c : Core Γ) :
    Submodule.map (coreImageDir Γ patch).subtype
        (Submodule.span F2 (Set.range (coreRes Γ patch ∘ c))) =
      Submodule.map (restrictW patch)
        (Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m)))) := by
  rw [Submodule.map_span, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨c i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨coreRes Γ patch (c i), ⟨i, rfl⟩, rfl⟩

/-- **Step 5 (cover ⟺ spanning).**  The cover event at `c` is equivalent to the spanning event
`span (range (coreRes ∘ c)) = ⊤` over the local image direction `Q_W`. -/
theorem cover_iff_span_top {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) (c : Core Γ) :
    fullAtlasGlobalListCoversPatch lists (coreLabels Γ c) patch ↔
      Submodule.span F2 (Set.range (coreRes Γ patch ∘ c)) = ⊤ := by
  classical
  rw [cover_iff_dir_le Γ patch c]
  set Q := coreImageDir Γ patch with hQ
  set d : Submodule F2 (GlobalFunctional m) :=
    Submodule.span F2 (Set.range (fun i => (c i : GlobalFunctional m))) with hd
  constructor
  · intro hle
    -- `Q ≤ map RW d` and `map RW d ≤ Q` give `map RW d = Q`; map the span back to `⊤`.
    have heq : Submodule.map (restrictW patch) d = Q :=
      le_antisymm (map_span_le_coreImageDir Γ patch c) hle
    have hmap := map_subtype_span_coreRes Γ patch c
    rw [heq] at hmap
    -- `map Q.subtype (span (coreRes∘c)) = Q = map Q.subtype ⊤`; subtype injective ⟹ `span = ⊤`.
    apply Submodule.map_injective_of_injective Q.subtype_injective
    rw [hmap, Submodule.map_subtype_top]
  · intro htop
    -- spanning ⟹ `map RW d = Q`, in particular `Q ≤ map RW d`.
    have hmap := map_subtype_span_coreRes Γ patch c
    rw [htop, Submodule.map_subtype_top] at hmap
    rw [← hmap]

/-- **Step 6 (avg = spanPushforward).**  The cover-indicator average over cores equals the
spanning pushforward fraction of `coreRes`. -/
theorem avg_cover_eq_spanPushforward {m r M : ℕ} {lists : FullAtlasPatchLists m r}
    (Γ : FullAtlasGlobalCoset m r M lists) (patch : QuotientPatch 2 m r) :
    Probability.avg (fun c : Core Γ =>
        if fullAtlasGlobalListCoversPatch lists (coreLabels Γ c) patch then (1 : ℝ) else 0) =
      AffineCoreModel.spanPushforward (U := Γ.dir) (Q := coreImageDir Γ patch)
        (coreRes Γ patch)
        (Nat.log 2 M) := by
  classical
  -- The two filters coincide.
  have hfilter :
      (Finset.univ.filter
        (fun c : Core Γ => fullAtlasGlobalListCoversPatch lists (coreLabels Γ c) patch)) =
      (Finset.univ.filter
        (fun c : Core Γ => Submodule.span F2 (Set.range (coreRes Γ patch ∘ c)) = ⊤)) := by
    apply Finset.filter_congr
    intro c _
    exact cover_iff_span_top Γ patch c
  -- The two cardinalities of the domain coincide.
  have hcard : (Fintype.card (Core Γ) : ℝ) = (Fintype.card Γ.dir : ℝ) ^ Nat.log 2 M := by
    have : Fintype.card (Core Γ) = (Fintype.card Γ.dir) ^ Nat.log 2 M := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [this]
    push_cast
    ring
  rw [Probability.avg, AffineCoreModel.spanPushforward, Finset.sum_boole, hfilter, hcard]

theorem fullAtlasSpanCover_fraction_ge_quarter
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (lists : FullAtlasPatchLists m r)
    (Γ : FullAtlasGlobalCoset m r M lists)
    (patch : QuotientPatch 2 m r) :
    (1 : ℝ) / 4 ≤
      Probability.avg (fun c : Core Γ =>
        if fullAtlasGlobalListCoversPatch lists (coreLabels Γ c) patch then (1 : ℝ) else 0) := by
  let : Finite (coreImageDir Γ patch) :=
    Finite.of_surjective (coreRes Γ patch) (coreRes_surjective Γ patch)
  let : Fintype (coreImageDir Γ patch) := Fintype.ofFinite _
  let : DecidableEq (coreImageDir Γ patch) := Classical.decEq _
  rw [avg_cover_eq_spanPushforward Γ patch]
  rw [AffineCoreModel.spanPushforward_eq_spanFraction
    (U := Γ.dir) (Q := coreImageDir Γ patch)
    (coreRes Γ patch) (coreRes_surjective Γ patch) (Nat.log 2 M)]
  exact ProjectionCore.spanFraction_ge_quarter
    (coreImageDir Γ patch) (coreImageDir_finrank_le Γ patch)

/-! ## The §5 affine-closed cover: standalone proof target. -/

/--
**§5 affine-closed zero-deficit approximate full-atlas list cover over `F₂`** (standalone proof).

This has the exact statement of
`Compactness.fullAtlasListZeroDeficitApproxCoverAffineClosed_F2`, but is proven here (where the
abstract §5/§5.5 modules are importable).
-/
theorem fullAtlasListZeroDeficitApproxCoverAffineClosed_proof
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (lists : FullAtlasPatchLists m r)
    (hclosed : FullAtlasPatchListsAffineClosed lists)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ fullAtlasListAffineClosedCoverGlobalListSize r M η ∧
      fullAtlasListNoncoverMass lists Λ ≤ η := by
  classical
  -- M = 0 forces every local list empty: the empty global list covers everything.
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    refine ⟨∅, by simp, ?_⟩
    have hcover : ∀ patch, fullAtlasGlobalListCoversPatch lists ∅ patch := by
      intro patch
      have : lists patch = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard patch))
      exact fullAtlasGlobalListCoversPatch_of_eq_empty this
    rw [fullAtlasListNoncoverMass_eq_avg]
    have : (fun patch : QuotientPatch 2 m r =>
        if ¬ fullAtlasGlobalListCoversPatch lists ∅ patch then (1 : ℝ) else 0) =
        fun _ => 0 := by
      funext patch; rw [ite_eq_right (by simp [hcover patch])]
    rw [this, show Probability.avg (fun _ : QuotientPatch 2 m r => (0 : ℝ)) = 0 by simp [Probability.avg]]
    exact le_of_lt hη
  -- Run the §5 sheaf descent to obtain the global affine coset package `Γ = (f₀, U)`.
  obtain ⟨Γ⟩ := fullAtlasGlobalCoset_exists hr2 hrm hMpos lists hclosed hcard hfiber hinter
  have : Nonempty (Core Γ) := ⟨fun _ => 0⟩
  -- Apply abstract projection-core compression with the faithful affine cores `Fin ⌊log₂ M⌋ → U`.
  obtain ⟨Λ, hΛcard, hΛmiss⟩ :=
    ProjectionCore.projectionCore_exists_cover
      (ι := QuotientPatch 2 m r) (Core := Core Γ) (Label := AffineLabelSpace 2 m)
      (coreLabels Γ) M
      (fun c => coreLabels_card_le Γ c)
      (fun Λ patch => fullAtlasGlobalListCoversPatch lists Λ patch)
      (fun {Λ₁ Λ₂} hsub patch hcov =>
        fullAtlasGlobalListCoversPatch_mono lists hsub hcov)
      (fun patch =>
        fullAtlasSpanCover_fraction_ge_quarter lists Γ patch)
      hη
  refine ⟨Λ, ?_, ?_⟩
  · -- size budget coincides definitionally.
    rw [affineClosedCoverGlobalListSize_eq]
    exact hΛcard
  · -- non-cover mass = the projection-core noncover average.
    rw [fullAtlasListNoncoverMass_eq_avg]
    exact hΛmiss

/-! ## §6 from §5: arbitrary-list cover via affine closure. -/

/--
**§6 arbitrary-list zero-deficit approximate full-atlas list cover over `F₂`** (standalone proof),
obtained from the §5 proof via `cover6_proof`.
-/
theorem fullAtlasListZeroDeficitApproxCover_proof
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (hr2 : 2 ≤ r) (hrm : r ≤ m)
    (lists : FullAtlasPatchLists m r)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ fullAtlasListCoverGlobalListSize r M η ∧
      fullAtlasListNoncoverMass lists Λ ≤ η :=
  cover6_proof
    (fun {_m _r _M} _ hr2 hrm lists hclosed hcard hfiber hinter {_η} hη =>
      fullAtlasListZeroDeficitApproxCoverAffineClosed_proof hr2 hrm lists hclosed hcard
        hfiber hinter hη)
    hr2 hrm lists hcard hfiber hinter hη

end

end AffineClosedCover

end UniqueGames.ConstantRegime
