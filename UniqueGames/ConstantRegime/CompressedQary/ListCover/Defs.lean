import UniqueGames.ConstantRegime.CompressedQary.FullAtlas.Robust

/-!
# List-valued robust surface for the full binary quotient-patch atlas

Pair-list local decoding should feed a list-valued full-atlas theorem, not an
unproved singleton selection theorem.  This file defines the list-valued
full-atlas events and packages the exact theorem surface needed downstream.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_fullQuotientPatchAtlasListRobust : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fullQuotientPatchAtlasListRobust : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

/-- Local candidate lists on the full quotient-patch atlas. -/
abbrev FullAtlasPatchLists (m r : ℕ) :=
  QuotientPatch 2 m r → Finset (SmallLabelSpace 2 r)

/-- A finite list of ambient affine labels for the full quotient-patch atlas. -/
abbrev FullAtlasGlobalList (m : ℕ) :=
  Finset (AffineLabelSpace 2 m)

variable {m r : ℕ}

/-- The functional induced by a candidate local label at one quotient patch. -/
def fullAtlasPatchLabelFunctional
    (patch : QuotientPatch 2 m r) (a : SmallLabelSpace 2 r) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) patch.dualImageF2 :=
  patch.observationFunctionalF2 a

/-- The linear part of the local label-to-functional map at one quotient patch. -/
def fullAtlasPatchLabelFunctionalLinearPart
    (patch : QuotientPatch 2 m r) :
    SmallLabelSpace 2 r →ₗ[F2]
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) patch.dualImageF2 :=
  let e := LinearEquiv.ofInjective patch.linearPartF2.dualMap
    (LinearMap.dualMap_injective_of_surjective patch.linearPartF2_surjective)
  {
    toFun := fun a => (QuotientPatch.smallDualEvalF2 a).comp e.symm.toLinearMap
    map_add' := by
      intro a b
      ext ψ
      simp [QuotientPatch.smallDualEvalF2]
      rfl
    map_smul' := by
      intro c a
      ext ψ
      simp [QuotientPatch.smallDualEvalF2]
      rfl
  }

/--
The patch local label-to-functional map is affine: it is the linear evaluation map translated by
the patch shift.
-/
theorem fullAtlasPatchLabelFunctional_eq_linearPart_add_shift
    (patch : QuotientPatch 2 m r) (a : SmallLabelSpace 2 r) :
    fullAtlasPatchLabelFunctional (m := m) (r := r) patch a =
      fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) patch a +
        (-fullAtlasPatchLabelFunctionalLinearPart (m := m) (r := r) patch patch.data.shift) := by
  ext ψ
  simp [fullAtlasPatchLabelFunctional, fullAtlasPatchLabelFunctionalLinearPart,
    QuotientPatch.observationFunctionalF2, QuotientPatch.smallDualEvalF2, sub_eq_add_neg]
  rfl

/--
The local label-to-functional map of a quotient patch is injective.

This is the formal Step A1 fact from the full-atlas cover audit: two local labels inducing the
same functional on the patch dual image are equal, because small-space linear functionals
separate points.
-/
theorem fullAtlasPatchLabelFunctional_injective
    (patch : QuotientPatch 2 m r) :
    Function.Injective (fullAtlasPatchLabelFunctional (m := m) (r := r) patch) := by
  intro a b hab
  have hshift : a - patch.data.shift = b - patch.data.shift := by
    apply QuotientPatch.smallLabel_eq_of_dual_apply_eq
    intro ψ
    have h := LinearMap.congr_fun hab
      ⟨patch.linearPartF2.dualMap ψ, patch.mem_dualImageF2_dualMap ψ⟩
    simpa [fullAtlasPatchLabelFunctional,
      patch.observationFunctionalF2_apply_dualMap] using h
  have h := congrArg (fun x : SmallLabelSpace 2 r => x + patch.data.shift) hshift
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Passing a finite local candidate list to patch functionals preserves cardinality. -/
theorem fullAtlasPatchLabelFunctional_image_card
    (patch : QuotientPatch 2 m r) (s : Finset (SmallLabelSpace 2 r)) :
    (s.image (fullAtlasPatchLabelFunctional (m := m) (r := r) patch)).card = s.card := by
  exact Finset.card_image_of_injective s
    (fullAtlasPatchLabelFunctional_injective (m := m) (r := r) patch)

/-- A global label hits a list-valued full-atlas quotient patch. -/
def fullAtlasListPatchHit
    (lists : FullAtlasPatchLists m r)
    (lam : AffineLabelSpace 2 m) (patch : QuotientPatch 2 m r) : Prop :=
  patch.eval lam ∈ lists patch

/-- A finite global label list hits a patch when one of its labels hits that patch's local list. -/
def fullAtlasGlobalListHitsPatch
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) (patch : QuotientPatch 2 m r) : Prop :=
  ∃ lam ∈ Λ, fullAtlasListPatchHit lists lam patch

/--
A finite global label list covers a patch when every local candidate on that patch is realized by
some global label.

This stronger event is the one needed for projection composition: if an edge has a compatible
local value in both endpoint candidate lists, endpoint cover lets the outer lists pick labels
realizing that same local value.
-/
def fullAtlasGlobalListCoversPatch
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) (patch : QuotientPatch 2 m r) : Prop :=
  ∀ a ∈ lists patch, ∃ lam ∈ Λ, patch.eval lam = a

/--
Patch cover is equivalent to functional cover by global evaluation restrictions.

This is the Step A5 translation used after affine sheaf gluing: realizing every local value
`a` by some global label `lam` is the same as realizing every patch functional
`φ_{patch,a}` as the restriction of `dualEvalLinearF2 lam` to the patch dual image.
-/
theorem fullAtlasGlobalListCoversPatch_iff_functionalCover
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) (patch : QuotientPatch 2 m r) :
    fullAtlasGlobalListCoversPatch lists Λ patch ↔
      ∀ a ∈ lists patch,
        ∃ lam ∈ Λ,
          fullAtlasPatchLabelFunctional (m := m) (r := r) patch a =
            GrassmannAgreement.GrassmannFunctional.globalRestrict
              (GrassmannAgreement.dualEvalLinearF2 lam) patch.dualImageF2 := by
  constructor
  · intro hcover a ha
    rcases hcover a ha with ⟨lam, hlam, hlam_eval⟩
    exact ⟨lam, hlam,
      ((patch.eval_iff_observationFunctionalF2_eq_globalRestrict a lam).1 hlam_eval)⟩
  · intro hcover a ha
    rcases hcover a ha with ⟨lam, hlam, hlam_fun⟩
    exact ⟨lam, hlam,
      ((patch.eval_iff_observationFunctionalF2_eq_globalRestrict a lam).2 hlam_fun)⟩

/-- Covering a larger local list also covers any pointwise sublist. -/
theorem fullAtlasGlobalListCoversPatch_of_subset
    {lists lists' : FullAtlasPatchLists m r}
    {Λ : FullAtlasGlobalList m} {patch : QuotientPatch 2 m r}
    (hsubset : lists patch ⊆ lists' patch)
    (hcover : fullAtlasGlobalListCoversPatch lists' Λ patch) :
    fullAtlasGlobalListCoversPatch lists Λ patch := by
  intro a ha
  exact hcover a (hsubset ha)

/-- The empty local list is covered by every global list. -/
theorem fullAtlasGlobalListCoversPatch_of_eq_empty
    {lists : FullAtlasPatchLists m r}
    {Λ : FullAtlasGlobalList m} {patch : QuotientPatch 2 m r}
    (hempty : lists patch = ∅) :
    fullAtlasGlobalListCoversPatch lists Λ patch := by
  intro a ha
  simp [hempty] at ha

/-- Uniform patch hit mass of a global label list against list-valued full-atlas observations. -/
def fullAtlasListHitMass
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fullAtlasGlobalListHitsPatch lists Λ)

/-- Uniform patch miss mass of a global label list against list-valued full-atlas observations. -/
def fullAtlasListMissMass
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasGlobalListHitsPatch lists Λ patch)

/-- Uniform patch cover mass of a global label list against list-valued full-atlas observations. -/
def fullAtlasListCoverMass
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fullAtlasGlobalListCoversPatch lists Λ)

/-- Uniform patch non-cover mass of a global label list against list-valued observations. -/
def fullAtlasListNoncoverMass
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasGlobalListCoversPatch lists Λ patch)

theorem fullAtlasListHitMass_nonneg
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) :
    0 ≤ fullAtlasListHitMass lists Λ := by
  classical
  unfold fullAtlasListHitMass
  exact CompatibleEdgeMass.weightedMass_nonneg
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fullAtlasGlobalListHitsPatch lists Λ)

theorem fullAtlasListMissMass_nonneg
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) :
    0 ≤ fullAtlasListMissMass lists Λ := by
  classical
  unfold fullAtlasListMissMass
  exact CompatibleEdgeMass.weightedMass_nonneg
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasGlobalListHitsPatch lists Λ patch)

theorem fullAtlasListCoverMass_nonneg
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) :
    0 ≤ fullAtlasListCoverMass lists Λ := by
  classical
  unfold fullAtlasListCoverMass
  exact CompatibleEdgeMass.weightedMass_nonneg
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fullAtlasGlobalListCoversPatch lists Λ)

theorem fullAtlasListNoncoverMass_nonneg
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) :
    0 ≤ fullAtlasListNoncoverMass lists Λ := by
  classical
  unfold fullAtlasListNoncoverMass
  exact CompatibleEdgeMass.weightedMass_nonneg
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fun patch : QuotientPatch 2 m r => ¬ fullAtlasGlobalListCoversPatch lists Λ patch)

theorem fullAtlasGlobalListHitsPatch_of_coversPatch
    {lists : FullAtlasPatchLists m r}
    {Λ : FullAtlasGlobalList m} {patch : QuotientPatch 2 m r}
    (hlist : (lists patch).Nonempty)
    (hcover : fullAtlasGlobalListCoversPatch lists Λ patch) :
    fullAtlasGlobalListHitsPatch lists Λ patch := by
  rcases hlist with ⟨a, ha⟩
  rcases hcover a ha with ⟨lam, hlam, hlam_eval⟩
  exact ⟨lam, hlam, by
    unfold fullAtlasListPatchHit
    rw [hlam_eval]
    exact ha⟩

/-- List-valued inter agreement for one full-atlas inter pair. -/
def fullAtlasListInterPairAgree
    (lists : FullAtlasPatchLists m r)
    (pair : FullAtlasInterPair m r) : Prop :=
  ∃ a ∈ lists pair.leftPatch,
  ∃ b ∈ lists pair.rightPatch,
    GrassmannAgreement.GrassmannFunctional.AgreeOnInf
      (fullAtlasPatchLabelFunctional pair.leftPatch a)
      (fullAtlasPatchLabelFunctional pair.rightPatch b)

/-- Uniform list-valued inter agreement for the full quotient-patch atlas. -/
def fullAtlasListInterPairAgreement
    (lists : FullAtlasPatchLists m r) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fullAtlasListInterPairAgree lists)

/--
Cover-style list-valued inter agreement for one full-atlas inter pair.

Unlike `fullAtlasListInterPairAgree`, this is not existential.  Every candidate on either patch
must have an overlap-compatible candidate on the other patch.  This is the Hausdorff-style
agreement needed by cover-mass decoding.
-/
def fullAtlasListInterPairCoverAgree
    (lists : FullAtlasPatchLists m r)
    (pair : FullAtlasInterPair m r) : Prop :=
  (∀ a ∈ lists pair.leftPatch,
    ∃ b ∈ lists pair.rightPatch,
      GrassmannAgreement.GrassmannFunctional.AgreeOnInf
        (fullAtlasPatchLabelFunctional pair.leftPatch a)
        (fullAtlasPatchLabelFunctional pair.rightPatch b)) ∧
  (∀ b ∈ lists pair.rightPatch,
    ∃ a ∈ lists pair.leftPatch,
      GrassmannAgreement.GrassmannFunctional.AgreeOnInf
        (fullAtlasPatchLabelFunctional pair.leftPatch a)
        (fullAtlasPatchLabelFunctional pair.rightPatch b))

/-- In a cover-agree inter pair, an empty left list forces the right list to be empty. -/
theorem fullAtlasListInterPairCoverAgree_right_eq_empty_of_left_eq_empty
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasInterPair m r}
    (hcover : fullAtlasListInterPairCoverAgree lists pair)
    (hleft : lists pair.leftPatch = ∅) :
    lists pair.rightPatch = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  rcases hcover.2 b hb with ⟨a, ha, _hab⟩
  simp [hleft] at ha

/-- In a cover-agree inter pair, an empty right list forces the left list to be empty. -/
theorem fullAtlasListInterPairCoverAgree_left_eq_empty_of_right_eq_empty
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasInterPair m r}
    (hcover : fullAtlasListInterPairCoverAgree lists pair)
    (hright : lists pair.rightPatch = ∅) :
    lists pair.leftPatch = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases hcover.1 a ha with ⟨b, hb, _hab⟩
  simp [hright] at hb

/-- Uniform cover-style list inter agreement for the full quotient-patch atlas. -/
def fullAtlasListInterCoverAgreement
    (lists : FullAtlasPatchLists m r) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fullAtlasListInterPairCoverAgree lists)

/-- Cover-style inter agreement implies existential inter agreement for nonempty left lists. -/
theorem fullAtlasListInterPairAgree_of_coverAgree
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasInterPair m r}
    (hleft : (lists pair.leftPatch).Nonempty)
    (hcover : fullAtlasListInterPairCoverAgree lists pair) :
    fullAtlasListInterPairAgree lists pair := by
  rcases hleft with ⟨a, ha⟩
  rcases hcover.1 a ha with ⟨b, hb, hab⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Cover-style inter agreement implies existential inter agreement in averaged form. -/
theorem fullAtlasListInterCoverAgreement_le_pairAgreement
    {lists : FullAtlasPatchLists m r}
    (hnonempty : ∀ patch, (lists patch).Nonempty) :
    fullAtlasListInterCoverAgreement lists ≤ fullAtlasListInterPairAgreement lists := by
  classical
  unfold fullAtlasListInterCoverAgreement fullAtlasListInterPairAgreement
  unfold CompatibleEdgeMass.weightedMass
  exact CompatibleEdgeMass.weightedValue_le_of_pointwise
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (by
      intro pair
      by_cases hcover : fullAtlasListInterPairCoverAgree lists pair
      · have hagree :
          fullAtlasListInterPairAgree lists pair :=
          fullAtlasListInterPairAgree_of_coverAgree (hnonempty pair.leftPatch) hcover
        simp [hcover, hagree]
      · by_cases hagree : fullAtlasListInterPairAgree lists pair <;> simp [hcover, hagree])

/-- A candidate local label in a same-dual fiber, transported to the fiber's dual image. -/
def fullAtlasFiberLabelFunctional
    {W : FullAtlasDualPatch m r}
    (patch : QuotientPatchFiberByDual m r W)
    (a : SmallLabelSpace 2 r) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) W :=
  Eq.ndrec
    (motive := fun W' =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W')
    (fullAtlasPatchLabelFunctional patch.1 a) patch.2

/-- Candidate functionals transported from one concrete patch to its dual-image fiber. -/
def fullAtlasFiberCandidateFunctionalSet
    {W : FullAtlasDualPatch m r}
    (lists : FullAtlasPatchLists m r)
    (patch : QuotientPatchFiberByDual m r W) :
    Finset
      (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W) :=
  (lists patch.1).image (fullAtlasFiberLabelFunctional (m := m) (r := r) patch)

/-- Transporting a bounded local list to candidate functionals preserves the cardinal bound. -/
theorem fullAtlasFiberCandidateFunctionalSet_card_le
    {W : FullAtlasDualPatch m r}
    (lists : FullAtlasPatchLists m r)
    (patch : QuotientPatchFiberByDual m r W)
    {M : ℕ}
    (hcard : (lists patch.1).card ≤ M) :
    (fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists patch).card ≤ M :=
  le_trans Finset.card_image_le hcard

/-- List-valued same-dual fiber agreement for one full-atlas fiber pair. -/
def fullAtlasListFiberPairAgree
    (lists : FullAtlasPatchLists m r)
    (pair : FullAtlasFiberPair m r) : Prop :=
  ∃ a ∈ lists pair.p1.1,
  ∃ b ∈ lists pair.p2.1,
    fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p1 a =
      fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p2 b

/-- Uniform list-valued same-dual fiber agreement for the full quotient-patch atlas. -/
def fullAtlasListFiberPairAgreement
    (lists : FullAtlasPatchLists m r) : ℝ := by
  classical
  exact Probability.avg (fun pair : FullAtlasFiberPair m r =>
    if fullAtlasListFiberPairAgree lists pair then (1 : ℝ) else 0)

/--
Cover-style list-valued same-dual fiber agreement for one full-atlas fiber pair.

Every candidate functional on either patch must be represented by a candidate on the other patch.
This rules out the spurious-candidate obstruction that existential list agreement misses.
-/
def fullAtlasListFiberPairCoverAgree
    (lists : FullAtlasPatchLists m r)
    (pair : FullAtlasFiberPair m r) : Prop :=
  (∀ a ∈ lists pair.p1.1,
    ∃ b ∈ lists pair.p2.1,
      fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p1 a =
        fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p2 b) ∧
  (∀ b ∈ lists pair.p2.1,
    ∃ a ∈ lists pair.p1.1,
      fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p1 a =
        fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p2 b)

/-- In a cover-agree fiber pair, an empty first list forces the second list to be empty. -/
theorem fullAtlasListFiberPairCoverAgree_second_eq_empty_of_first_eq_empty
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasFiberPair m r}
    (hcover : fullAtlasListFiberPairCoverAgree lists pair)
    (hfirst : lists pair.p1.1 = ∅) :
    lists pair.p2.1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  rcases hcover.2 b hb with ⟨a, ha, _hab⟩
  simp [hfirst] at ha

/-- In a cover-agree fiber pair, an empty second list forces the first list to be empty. -/
theorem fullAtlasListFiberPairCoverAgree_first_eq_empty_of_second_eq_empty
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasFiberPair m r}
    (hcover : fullAtlasListFiberPairCoverAgree lists pair)
    (hsecond : lists pair.p2.1 = ∅) :
    lists pair.p1.1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases hcover.1 a ha with ⟨b, hb, _hab⟩
  simp [hsecond] at hb

/--
A single cover-agree same-dual fiber pair has the same transported candidate-functional set on
both representatives.
-/
theorem fullAtlasFiberLabelFunctional_mem_iff_of_pair_coverAgree
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasFiberPair m r}
    (hcover : fullAtlasListFiberPairCoverAgree lists pair)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) pair.W) :
    (∃ a ∈ lists pair.p1.1,
        fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p1 a = φ) ↔
      ∃ b ∈ lists pair.p2.1,
        fullAtlasFiberLabelFunctional (m := m) (r := r) pair.p2 b = φ := by
  constructor
  · rintro ⟨a, ha, haφ⟩
    rcases hcover.1 a ha with ⟨b, hb, hab⟩
    refine ⟨b, hb, ?_⟩
    rw [← haφ]
    exact hab.symm
  · rintro ⟨b, hb, hbφ⟩
    rcases hcover.2 b hb with ⟨a, ha, hab⟩
    refine ⟨a, ha, ?_⟩
    rw [← hbφ]
    exact hab

/-- Candidate-functional sets are equal on a single cover-agree same-dual fiber pair. -/
theorem fullAtlasFiberCandidateFunctionalSet_eq_of_pair_coverAgree
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasFiberPair m r}
    (hcover : fullAtlasListFiberPairCoverAgree lists pair) :
    fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists pair.p1 =
      fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists pair.p2 := by
  classical
  ext φ
  simp [fullAtlasFiberCandidateFunctionalSet,
    fullAtlasFiberLabelFunctional_mem_iff_of_pair_coverAgree hcover φ]

/-- Uniform cover-style list same-dual fiber agreement for the full quotient-patch atlas. -/
def fullAtlasListFiberCoverAgreement
    (lists : FullAtlasPatchLists m r) : ℝ := by
  classical
  exact Probability.avg (fun pair : FullAtlasFiberPair m r =>
    if fullAtlasListFiberPairCoverAgree lists pair then (1 : ℝ) else 0)

/-- Cover-style fiber agreement implies existential fiber agreement for nonempty first lists. -/
theorem fullAtlasListFiberPairAgree_of_coverAgree
    {lists : FullAtlasPatchLists m r}
    {pair : FullAtlasFiberPair m r}
    (hleft : (lists pair.p1.1).Nonempty)
    (hcover : fullAtlasListFiberPairCoverAgree lists pair) :
    fullAtlasListFiberPairAgree lists pair := by
  rcases hleft with ⟨a, ha⟩
  rcases hcover.1 a ha with ⟨b, hb, hab⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Cover-style same-dual fiber agreement implies existential fiber agreement in averaged form. -/
theorem fullAtlasListFiberCoverAgreement_le_pairAgreement
    {lists : FullAtlasPatchLists m r}
    (hnonempty : ∀ patch, (lists patch).Nonempty) :
    fullAtlasListFiberCoverAgreement lists ≤ fullAtlasListFiberPairAgreement lists := by
  classical
  unfold fullAtlasListFiberCoverAgreement fullAtlasListFiberPairAgreement
  unfold Probability.avg
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro pair _
    by_cases hcover : fullAtlasListFiberPairCoverAgree lists pair
    · have hagree :
        fullAtlasListFiberPairAgree lists pair :=
        fullAtlasListFiberPairAgree_of_coverAgree (hnonempty pair.p1.1) hcover
      simp [hcover, hagree]
    · by_cases hagree : fullAtlasListFiberPairAgree lists pair <;> simp [hcover, hagree]
  · positivity

/-- Bounded nonempty candidate lists on every full-atlas patch. -/
structure FullAtlasPatchCandidateLists (m r M : ℕ) where
  lists : FullAtlasPatchLists m r
  M_pos : 0 < M
  nonempty : ∀ patch, (lists patch).Nonempty
  card_le : ∀ patch, (lists patch).card ≤ M

/--
Bounded nonempty candidate lists together with lower bounds `1 - ξ` and `1 - ζ` on
existential inter-pair and same-dual fiber agreement, respectively.
-/
structure FullAtlasListAgreementInput (m r M : ℕ) where
  candidates : FullAtlasPatchCandidateLists m r M
  ξ : ℝ
  ζ : ℝ
  inter_agreement :
    1 - ξ ≤ fullAtlasListInterPairAgreement candidates.lists
  fiber_agreement :
    1 - ζ ≤ fullAtlasListFiberPairAgreement candidates.lists

/--
Cover-style list agreement hypotheses for the full-atlas robust cover theorem.

This is intentionally separate from `FullAtlasListAgreementInput`: existential list agreement is
useful for hit decoding but is too weak to prove cover mass.
-/
structure FullAtlasListCoverAgreementInput (m r M : ℕ) where
  candidates : FullAtlasPatchCandidateLists m r M
  ξ : ℝ
  ζ : ℝ
  inter_cover_agreement :
    1 - ξ ≤ fullAtlasListInterCoverAgreement candidates.lists
  fiber_cover_agreement :
    1 - ζ ≤ fullAtlasListFiberCoverAgreement candidates.lists

/--
Forget cover-style agreement to the weaker existential agreement surface.

This is the valid direction: Hausdorff/cover-style agreement rules out spurious candidates and
therefore implies ordinary existential pair-list agreement on nonempty lists.  The converse is
false and is intentionally not provided.
-/
def FullAtlasListCoverAgreementInput.toAgreementInput
    {m r M : ℕ}
    (input : FullAtlasListCoverAgreementInput m r M) :
    FullAtlasListAgreementInput m r M where
  candidates := input.candidates
  ξ := input.ξ
  ζ := input.ζ
  inter_agreement :=
    le_trans input.inter_cover_agreement
      (fullAtlasListInterCoverAgreement_le_pairAgreement input.candidates.nonempty)
  fiber_agreement :=
    le_trans input.fiber_cover_agreement
      (fullAtlasListFiberCoverAgreement_le_pairAgreement input.candidates.nonempty)

/-- A finite set of binary local labels is an affine coset of a linear subspace. -/
def finsetIsAffineCosetF2
    {r : ℕ}
    (s : Finset (SmallLabelSpace 2 r)) : Prop :=
  ∃ base : SmallLabelSpace 2 r,
  ∃ U : Submodule F2 (SmallLabelSpace 2 r),
    ∀ x, x ∈ s ↔ x - base ∈ U

/-- Every local candidate list in the full atlas is affine-closed. -/
def FullAtlasPatchListsAffineClosed
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r) : Prop :=
  ∀ patch, finsetIsAffineCosetF2 (lists patch)

/-- Named finite constant for the full-atlas list-cover theorem.

The exact compactness/gluing theorem may choose a sharper value.  The important API point is that
the constant is allowed to depend on the ambient full-atlas dimension `m`; only the decoded list
size is required to avoid growth in the number of patches.
-/
def fullAtlasListCoverConstantF2 (m r M : ℕ) : ℝ :=
  ((m + 1) * (r + 1) * (M + 1) : ℕ)

/-- Sharp target global-list size when each local list is already affine-closed. -/
def fullAtlasListAffineClosedCoverGlobalListSize (_r M : ℕ) (η : ℝ) : ℕ :=
  M * (Nat.ceil (1 / η) + 1)

/--
Public target global-list size for arbitrary local lists.

For arbitrary finite lists of size at most `M`, the honest route first closes each list under
affine span.  Over `F₂` this gives the safe uniform bound `2^M`, avoiding the bad `2^r` factor
while no longer claiming the sharp affine-closed budget for arbitrary score-threshold lists.
-/
def fullAtlasListCoverGlobalListSize (_r M : ℕ) (η : ℝ) : ℕ :=
  2 ^ M * (Nat.ceil (1 / η) + 1)

/-- Linear error model for full-atlas list-cover decoding. -/
def fullAtlasListCoverError (m r M : ℕ) (ξ ζ : ℝ) : ℝ :=
  fullAtlasListCoverConstantF2 m r M * (ξ + ζ)

/-- Parameter functions for a list-valued full-atlas robust theorem. -/
structure FullAtlasListRobustParameters where
  globalListSize : ℕ → ℕ → ℝ → ℕ
  error : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ

/-- Standard parameter package for full-atlas list-cover decoding. -/
def fullAtlasListCoverParams : FullAtlasListRobustParameters where
  globalListSize := fullAtlasListCoverGlobalListSize
  error := fullAtlasListCoverError

/--
The theorem surface replacing the obsolete list-to-singleton extraction target.

An implementation of this interface is the remaining mathematical full-atlas list theorem:
bounded local candidate lists plus high list-valued inter/fiber agreement produce a bounded
global label list that hits almost all patch candidate lists.  This hit-mass surface is weaker
than the cover-mass theorem used by projection composition below.
-/
structure FullAtlasListRobustDecodeTheorem where
  params : FullAtlasListRobustParameters
  decode :
    ∀ {m r M : ℕ},
      [Nonempty (QuotientPatch 2 m r)] →
      2 ≤ r →
      r ≤ m →
      (input : FullAtlasListAgreementInput m r M) →
      ∀ {η : ℝ}, 0 < η →
        ∃ Λ : FullAtlasGlobalList m,
          Λ.card ≤ params.globalListSize r M η ∧
          1 - η - params.error m r M input.ξ input.ζ ≤
            fullAtlasListHitMass input.candidates.lists Λ

/--
Stronger theorem surface needed by projection composition.

The hit-mass theorem is enough to say that some candidate is explained at most patches.  Projection
composition needs a common compatible candidate value at both endpoints, so the final list route
should target cover mass, not just hit mass.
-/
structure FullAtlasListRobustCoverTheorem where
  params : FullAtlasListRobustParameters
  decode :
    ∀ {m r M : ℕ},
      [Nonempty (QuotientPatch 2 m r)] →
      2 ≤ r →
      r ≤ m →
      (input : FullAtlasListCoverAgreementInput m r M) →
      ∀ {η : ℝ}, 0 < η →
        ∃ Λ : FullAtlasGlobalList m,
          Λ.card ≤ params.globalListSize r M η ∧
          1 - η - params.error m r M input.ξ input.ζ ≤
            fullAtlasListCoverMass input.candidates.lists Λ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
