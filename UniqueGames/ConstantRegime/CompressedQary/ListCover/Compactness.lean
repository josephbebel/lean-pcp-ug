import ForMathlib.Algebra.Order.FiniteDeficit
import UniqueGames.ConstantRegime.CompressedQary.ListCover.Mass
import UniqueGames.ConstantRegime.CompressedQary.ListCover.AffineClosure

/-!
# Conditional exact and compactness surfaces for full-atlas list cover

This file records a conditional compactness route: if a bounded list system has exact
all-patch cover gluing, then finite robustification supplies the downstream
`FullAtlasListRobustCoverTheorem` interface in non-cover form.

Exact all-patch gluing is stronger than the approximate global cover required for arbitrary
list systems. Full local lists satisfy exact cover-style
inter/fiber agreement but generally need an approximate global cover budget, not an exact `M`-label
cover everywhere.  The sharp zero-deficit theorem has budget `M * (ceil (1 / η) + 1)` for
affine-closed local lists.  For arbitrary finite lists, the public route first closes each list
under affine span and uses the safe budget `2^M * (ceil (1 / η) + 1)`, followed by finite
robustification.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_fullQuotientPatchAtlasListRobustCompactness :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fullQuotientPatchAtlasListRobustCompactness : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

/-- A bounded global list covers every candidate of every quotient patch. -/
def fullAtlasListExactCoverable
    {m r : ℕ}
    (M : ℕ)
    (lists : FullAtlasPatchLists m r) : Prop :=
  ∃ Λ : FullAtlasGlobalList m,
    Λ.card ≤ M ∧
    ∀ patch, fullAtlasGlobalListCoversPatch lists Λ patch

/-- If every local list is empty, the empty global list is an exact cover. -/
theorem fullAtlasListExactCoverable_of_forall_eq_empty
    {m r M : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hempty : ∀ patch, lists patch = ∅) :
    fullAtlasListExactCoverable M lists := by
  refine ⟨∅, by simp, ?_⟩
  intro patch
  exact fullAtlasGlobalListCoversPatch_of_eq_empty (hempty patch)

/-- If every patch is covered, the uniform non-cover mass is zero. -/
theorem fullAtlasListNoncoverMass_eq_zero_of_cover_all
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m)
    (hcover : ∀ patch, fullAtlasGlobalListCoversPatch lists Λ patch) :
    fullAtlasListNoncoverMass lists Λ = 0 := by
  classical
  unfold fullAtlasListNoncoverMass
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  calc
    Probability.avg (fun patch : QuotientPatch 2 m r =>
        if ¬ fullAtlasGlobalListCoversPatch lists Λ patch then (1 : ℝ) else 0)
        =
      Probability.avg (fun _patch : QuotientPatch 2 m r => (0 : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro patch
        simp [hcover patch]
    _ = 0 := by
        simp [Probability.avg]

/--
Raw finite obstruction to exact list-cover gluing.

For fixed `m,r,M`, a bad exact system is a bounded local list system with exact
cover-style fiber/inter agreement but no global cover list of size `M`.
-/
def FullAtlasListBadExactSystemF2 (m r M : ℕ) : Type :=
  { lists : FullAtlasPatchLists m r //
    (∀ patch, (lists patch).card ≤ M) ∧
    fullAtlasListFiberCoverAgreement lists = 1 ∧
    fullAtlasListInterCoverAgreement lists = 1 ∧
    ¬ fullAtlasListExactCoverable M lists }

instance instFintypeFullAtlasListBadExactSystemF2
    (m r M : ℕ) :
    Fintype (FullAtlasListBadExactSystemF2 m r M) := by
  classical
  unfold FullAtlasListBadExactSystemF2
  infer_instance

instance instDecidableEqFullAtlasListBadExactSystemF2
    (m r M : ℕ) :
    DecidableEq (FullAtlasListBadExactSystemF2 m r M) := by
  classical
  infer_instance

/--
Conditional exact full-atlas list-cover gluing over `F₂`.

This is useful as a strong input for special list systems: bounded candidate lists with exact
cover-style inter and fiber agreement are covered everywhere by at most `M` global labels.
It is stronger than the unconditional robust list-cover theorem needed downstream.
-/
structure FullAtlasListExactCoverGluingF2 (m r M : ℕ) where
  exact_cover :
    ∀ lists : FullAtlasPatchLists m r,
      (∀ patch, (lists patch).card ≤ M) →
      fullAtlasListFiberCoverAgreement lists = 1 →
      fullAtlasListInterCoverAgreement lists = 1 →
        ∃ Λ : FullAtlasGlobalList m,
          Λ.card ≤ M ∧
          ∀ patch, fullAtlasGlobalListCoversPatch lists Λ patch

/-- Exact gluing implies exact coverability of any exact bounded list system. -/
theorem fullAtlasListExactCoverable_of_exactCoverGluing
    {m r M : ℕ}
    (H : FullAtlasListExactCoverGluingF2 m r M)
    (lists : FullAtlasPatchLists m r)
    (hcard : ∀ patch, (lists patch).card ≤ M)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (hinter : fullAtlasListInterCoverAgreement lists = 1) :
    fullAtlasListExactCoverable M lists := by
  exact H.exact_cover lists hcard hfiber hinter

/-- Exact gluing rules out finite bad exact systems. -/
theorem isEmpty_fullAtlasListBadExactSystemF2_of_exactCoverGluing
    {m r M : ℕ}
    (H : FullAtlasListExactCoverGluingF2 m r M) :
    IsEmpty (FullAtlasListBadExactSystemF2 m r M) where
  false bad := by
    rcases bad with ⟨lists, hcard, hfiber, hinter, hnot⟩
    exact hnot
      (fullAtlasListExactCoverable_of_exactCoverGluing
        (m := m) (r := r) (M := M) H lists hcard hfiber hinter)

/-- Emptiness of the finite bad-exact obstruction is equivalent to exact cover gluing. -/
theorem FullAtlasListExactCoverGluingF2.of_isEmpty_badExact
    {m r M : ℕ}
    (hbad : IsEmpty (FullAtlasListBadExactSystemF2 m r M)) :
    FullAtlasListExactCoverGluingF2 m r M where
  exact_cover := by
    intro lists hcard hfiber hinter
    by_contra hnot
    exact hbad.false
      ⟨lists, hcard, hfiber, hinter, hnot⟩

/-- Exact coverability supplies a bounded global list with zero non-cover mass. -/
theorem exists_fullAtlasListNoncoverMass_zero_of_exactCoverable
    {m r M : ℕ}
    {lists : FullAtlasPatchLists m r}
    (hcoverable : fullAtlasListExactCoverable M lists) :
    ∃ Λ : FullAtlasGlobalList m,
      Λ.card ≤ M ∧
      fullAtlasListNoncoverMass lists Λ = 0 := by
  rcases hcoverable with ⟨Λ, hcard, hcover⟩
  exact ⟨Λ, hcard, fullAtlasListNoncoverMass_eq_zero_of_cover_all lists Λ hcover⟩

/-- Uniform list non-cover mass is always at most one. -/
theorem fullAtlasListNoncoverMass_le_one
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (lists : FullAtlasPatchLists m r)
    (Λ : FullAtlasGlobalList m) :
    fullAtlasListNoncoverMass lists Λ ≤ 1 := by
  rw [fullAtlasListNoncoverMass_eq_one_sub_coverMass lists Λ]
  have hcover_nonneg := fullAtlasListCoverMass_nonneg lists Λ
  linarith

/-- Actual cover-agreement deficit is bounded by the bundled input deficits. -/
theorem fullAtlasListCoverAgreementDeficit_le_inputDeficit
    {m r M : ℕ}
    (input : FullAtlasListCoverAgreementInput m r M) :
    (1 - fullAtlasListInterCoverAgreement input.candidates.lists) +
        (1 - fullAtlasListFiberCoverAgreement input.candidates.lists)
      ≤ input.ξ + input.ζ := by
  linarith [input.inter_cover_agreement, input.fiber_cover_agreement]

/-- Bounded full-atlas list systems, used as the finite compactness space. -/
def FullAtlasBoundedListSystemF2 (m r M : ℕ) : Type :=
  { lists : FullAtlasPatchLists m r //
    ∀ patch, (lists patch).card ≤ M }

instance instFintypeFullAtlasBoundedListSystemF2
    (m r M : ℕ) :
    Fintype (FullAtlasBoundedListSystemF2 m r M) := by
  classical
  unfold FullAtlasBoundedListSystemF2
  infer_instance

instance instDecidableEqFullAtlasBoundedListSystemF2
    (m r M : ℕ) :
    DecidableEq (FullAtlasBoundedListSystemF2 m r M) := by
  classical
  infer_instance

/-- Agreement deficit attached to a bounded list system. -/
def FullAtlasBoundedListSystemF2.coverDeficit
    {m r M : ℕ}
    (system : FullAtlasBoundedListSystemF2 m r M) : ℝ :=
  (1 - fullAtlasListInterCoverAgreement system.1) +
    (1 - fullAtlasListFiberCoverAgreement system.1)

/-- Uniform averages of indicator functions are at most one, with the repository empty convention. -/
theorem finiteAvg_indicator_le_one
    {α : Type*} [Fintype α] (pred : α → Prop) [DecidablePred pred] :
    Probability.avg (fun a : α => if pred a then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hα : Nonempty α
  · have hcard_pos : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr hα)
    have hsum_le :
        (∑ a : α, if pred a then (1 : ℝ) else 0) ≤
          ∑ _a : α, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : pred a <;> simp [ha]
    unfold Probability.avg
    rw [div_le_iff₀ hcard_pos]
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

/-- A finite `0/1` average is exactly one iff the predicate holds everywhere. -/
theorem finiteAvg_indicator_eq_one_iff
    {α : Type*} [Fintype α] [Nonempty α] (pred : α → Prop) [DecidablePred pred] :
    Probability.avg (fun a : α => if pred a then (1 : ℝ) else 0) = 1 ↔ ∀ a, pred a := by
  classical
  constructor
  · intro havg a
    have hsum :
        (∑ x : α, if pred x then (1 : ℝ) else 0) =
          ((Finset.univ.filter pred).card : ℝ) := by
      simp
    have hcard_pos : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty α))
    have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hfilter_card_real :
        ((Finset.univ.filter pred).card : ℝ) = (Fintype.card α : ℝ) := by
      unfold Probability.avg at havg
      rw [hsum] at havg
      exact (div_eq_one_iff_eq hcard_ne).mp havg
    have hfilter_card :
        (Finset.univ.filter pred).card = Fintype.card α := by
      exact_mod_cast hfilter_card_real
    have hfilter_eq :
        Finset.univ.filter pred = (Finset.univ : Finset α) := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.filter_subset pred Finset.univ
      · simp [hfilter_card]
    have ha : a ∈ Finset.univ.filter pred := by
      rw [hfilter_eq]
      simp
    simpa using (Finset.mem_filter.mp ha).2
  · intro hpred
    calc
      Probability.avg (fun a : α => if pred a then (1 : ℝ) else 0) =
          Probability.avg (fun _a : α => (1 : ℝ)) := by
            apply Probability.avg_eq_of_const
            intro a
            simp [hpred a]
      _ = 1 := by
          simpa using (avg_const (α := α) (1 : ℝ))

/-- Exact inter cover agreement is pointwise on every full-atlas inter pair. -/
theorem fullAtlasListInterPairCoverAgree_of_coverAgreement_eq_one
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hinter : fullAtlasListInterCoverAgreement lists = 1)
    (pair : FullAtlasInterPair m r) :
    fullAtlasListInterPairCoverAgree lists pair := by
  classical
  have : Nonempty (FullAtlasInterPair m r) := ⟨pair⟩
  have havg :
      Probability.avg (fun pair : FullAtlasInterPair m r =>
        if fullAtlasListInterPairCoverAgree lists pair then (1 : ℝ) else 0) = 1 := by
    unfold fullAtlasListInterCoverAgreement at hinter
    rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg] at hinter
    exact hinter
  exact
    (finiteAvg_indicator_eq_one_iff
      (fun pair : FullAtlasInterPair m r =>
        fullAtlasListInterPairCoverAgree lists pair)).mp havg pair

/-- Exact fiber cover agreement is pointwise on every same-dual full-atlas fiber pair. -/
theorem fullAtlasListFiberPairCoverAgree_of_coverAgreement_eq_one
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (pair : FullAtlasFiberPair m r) :
    fullAtlasListFiberPairCoverAgree lists pair := by
  classical
  have : Nonempty (FullAtlasFiberPair m r) := ⟨pair⟩
  have havg :
      Probability.avg (fun pair : FullAtlasFiberPair m r =>
        if fullAtlasListFiberPairCoverAgree lists pair then (1 : ℝ) else 0) = 1 := by
    simpa [fullAtlasListFiberCoverAgreement] using hfiber
  exact
    (finiteAvg_indicator_eq_one_iff
      (fun pair : FullAtlasFiberPair m r =>
        fullAtlasListFiberPairCoverAgree lists pair)).mp havg pair

/--
Exact same-dual fiber cover agreement identifies the transported candidate-functional sets for
any two concrete patches in the same dual-image fiber.
-/
theorem fullAtlasFiberLabelFunctional_mem_iff_of_coverAgreement_eq_one
    {m r : ℕ} {W : FullAtlasDualPatch m r}
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (p1 p2 : QuotientPatchFiberByDual m r W)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W) :
    (∃ a ∈ lists p1.1,
        fullAtlasFiberLabelFunctional (m := m) (r := r) p1 a = φ) ↔
      ∃ b ∈ lists p2.1,
        fullAtlasFiberLabelFunctional (m := m) (r := r) p2 b = φ := by
  classical
  let pair : FullAtlasFiberPair m r := ⟨W, p1, p2⟩
  have hcover :
      fullAtlasListFiberPairCoverAgree lists pair :=
    fullAtlasListFiberPairCoverAgree_of_coverAgreement_eq_one lists hfiber pair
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

/-- Exact same-dual fiber cover agreement makes transported candidate sets representative-free. -/
theorem fullAtlasFiberCandidateFunctionalSet_eq_of_coverAgreement_eq_one
    {m r : ℕ} {W : FullAtlasDualPatch m r}
    (lists : FullAtlasPatchLists m r)
    (hfiber : fullAtlasListFiberCoverAgreement lists = 1)
    (p1 p2 : QuotientPatchFiberByDual m r W) :
    fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists p1 =
      fullAtlasFiberCandidateFunctionalSet (m := m) (r := r) lists p2 := by
  classical
  ext φ
  simp [fullAtlasFiberCandidateFunctionalSet,
    fullAtlasFiberLabelFunctional_mem_iff_of_coverAgreement_eq_one lists hfiber p1 p2 φ]

/-- Cover-style inter agreement is an indicator average, hence at most one. -/
theorem fullAtlasListInterCoverAgreement_le_one
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r) :
    fullAtlasListInterCoverAgreement lists ≤ 1 := by
  classical
  unfold fullAtlasListInterCoverAgreement
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  exact finiteAvg_indicator_le_one (fullAtlasListInterPairCoverAgree lists)

/-- Cover-style fiber agreement is an indicator average, hence at most one. -/
theorem fullAtlasListFiberCoverAgreement_le_one
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r) :
    fullAtlasListFiberCoverAgreement lists ≤ 1 := by
  classical
  unfold fullAtlasListFiberCoverAgreement
  exact finiteAvg_indicator_le_one (fullAtlasListFiberPairCoverAgree lists)

/-- The actual cover-style agreement deficit is nonnegative. -/
theorem fullAtlasListCoverAgreementDeficit_nonneg
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r) :
    0 ≤
      (1 - fullAtlasListInterCoverAgreement lists) +
        (1 - fullAtlasListFiberCoverAgreement lists) := by
  linarith [fullAtlasListInterCoverAgreement_le_one lists,
    fullAtlasListFiberCoverAgreement_le_one lists]

/-- Zero cover-style deficit is exact cover-style inter and fiber agreement. -/
theorem fullAtlasListCoverAgreement_exact_of_deficit_eq_zero
    {m r : ℕ}
    (lists : FullAtlasPatchLists m r)
    (hdef :
      (1 - fullAtlasListInterCoverAgreement lists) +
          (1 - fullAtlasListFiberCoverAgreement lists) = 0) :
    fullAtlasListFiberCoverAgreement lists = 1 ∧
      fullAtlasListInterCoverAgreement lists = 1 := by
  have hinter_le := fullAtlasListInterCoverAgreement_le_one lists
  have hfiber_le := fullAtlasListFiberCoverAgreement_le_one lists
  have hinter_nonneg : 0 ≤ 1 - fullAtlasListInterCoverAgreement lists := by
    linarith
  have hfiber_nonneg : 0 ≤ 1 - fullAtlasListFiberCoverAgreement lists := by
    linarith
  constructor <;> linarith

/-- A finite family of monotone local bounds has one uniform nonnegative constant. -/
theorem exists_uniform_constant_of_finite
    {α : Type*} [Fintype α]
    (property : ℝ → α → Prop)
    (hlocal : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ property C a)
    (hmono : ∀ {C C' : ℝ}, C ≤ C' → ∀ a, property C a → property C' a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, property C a := by
  classical
  have hmain :
      ∀ s : Finset α, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ s, property C a := by
    intro s
    refine Finset.induction_on s ?base ?step
    · exact ⟨0, by norm_num, by simp⟩
    · intro a s has ih
      rcases hlocal a with ⟨Ca, hCa0, hPa⟩
      rcases ih with ⟨Cs, hCs0, hPs⟩
      refine ⟨Ca + Cs, by linarith, ?_⟩
      intro b hb
      rw [Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · exact hmono (by linarith) _ hPa
      · exact hmono (by linarith) _ (hPs b hb)
  rcases hmain (Finset.univ : Finset α) with ⟨C, hC0, hC⟩
  exact ⟨C, hC0, fun a => hC a (Finset.mem_univ a)⟩

/--
For one bounded list system, exact gluing gives either zero miss at zero deficit or a crude
`1 / deficit` bound away from zero deficit.
-/
theorem exists_local_robust_constant_of_exactCoverGluing
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (H : FullAtlasListExactCoverGluingF2 m r M)
    (system : FullAtlasBoundedListSystemF2 m r M) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∃ Λ : FullAtlasGlobalList m,
        Λ.card ≤ M ∧
        fullAtlasListNoncoverMass system.1 Λ ≤
          C * system.coverDeficit := by
  classical
  by_cases hdef : system.coverDeficit = 0
  · rcases fullAtlasListCoverAgreement_exact_of_deficit_eq_zero system.1 hdef with
      ⟨hfiber, hinter⟩
    rcases H.exact_cover system.1 system.2 hfiber hinter with ⟨Λ, hcard, hcover⟩
    refine ⟨0, by norm_num, Λ, hcard, ?_⟩
    rw [fullAtlasListNoncoverMass_eq_zero_of_cover_all system.1 Λ hcover]
    simp
  · have hdef_nonneg :
        0 ≤ system.coverDeficit :=
      fullAtlasListCoverAgreementDeficit_nonneg system.1
    have hdef_pos : 0 < system.coverDeficit := by
      exact lt_of_not_ge (by
        intro hle
        exact hdef (le_antisymm hle hdef_nonneg))
    refine ⟨1 / system.coverDeficit, by positivity, ∅, by simp, ?_⟩
    have hmiss := fullAtlasListNoncoverMass_le_one system.1 (∅ : FullAtlasGlobalList m)
    have hscale :
        (1 / system.coverDeficit) * system.coverDeficit = 1 := by
      field_simp [ne_of_gt hdef_pos]
    rwa [hscale]

/-- Fixed-parameter finite compactness robustification from exact list-cover gluing. -/
theorem fullAtlasListRobustCover_of_exactCompactness
    {m r M : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (H : FullAtlasListExactCoverGluingF2 m r M) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∀ input : FullAtlasListCoverAgreementInput m r M,
        ∃ Λ : FullAtlasGlobalList m,
          Λ.card ≤ M ∧
          fullAtlasListNoncoverMass input.candidates.lists Λ
            ≤ C * (input.ξ + input.ζ) := by
  classical
  obtain ⟨C, hC, hpenalty⟩ := ForMathlib.exists_le_mul_of_pos_on_finite
    (fun s : FullAtlasBoundedListSystemF2 m r M => s.coverDeficit)
    (fun s => fullAtlasListCoverAgreementDeficit_nonneg s.1) (B := 1) zero_le_one
  refine ⟨C, hC, fun input => ?_⟩
  let system : FullAtlasBoundedListSystemF2 m r M :=
    ⟨input.candidates.lists, input.candidates.card_le⟩
  have hbound : C * system.coverDeficit ≤ C * (input.ξ + input.ζ) :=
    mul_le_mul_of_nonneg_left (fullAtlasListCoverAgreementDeficit_le_inputDeficit input) hC
  have hdef : 0 ≤ system.coverDeficit := fullAtlasListCoverAgreementDeficit_nonneg system.1
  rcases hdef.eq_or_lt with heq | hpos
  · obtain ⟨hfiber, hinter⟩ := fullAtlasListCoverAgreement_exact_of_deficit_eq_zero
      system.1 heq.symm
    obtain ⟨Λ, hcard, hcover⟩ := H.exact_cover system.1 system.2 hfiber hinter
    refine ⟨Λ, hcard, ?_⟩
    rw [fullAtlasListNoncoverMass_eq_zero_of_cover_all system.1 Λ hcover]
    simpa only [heq.symm, mul_zero] using hbound
  · refine ⟨∅, by simp, ?_⟩
    exact (fullAtlasListNoncoverMass_le_one system.1 ∅).trans
      ((hpenalty system hpos).trans hbound)

/--
Family version of the exact full-atlas list-cover gluing input.

The exact theorem is allowed to use the same rank hypotheses as the public robust theorem.
Compactness then chooses a finite constant separately for each fixed `m,r,M`.
-/
structure FullAtlasListExactCoverGluingFamilyF2 where
  exact_cover :
    ∀ {m r M : ℕ},
      [Nonempty (QuotientPatch 2 m r)] →
      2 ≤ r →
      r ≤ m →
        FullAtlasListExactCoverGluingF2 m r M

/--
Robust finite compactness family for the full-atlas list-cover theorem.

The compactness constant is deliberately part of the family.  It may depend on the ambient
dimension `m`, patch rank `r`, and local list bound `M`, while the decoded global-list size remains
independent of the quotient-space size `2^r`.
-/
structure FullAtlasListRobustCoverCompactnessFamilyF2 where
  constant : ℕ → ℕ → ℕ → ℝ
  constant_nonneg : ∀ m r M, 0 ≤ constant m r M
  robust_noncover :
    ∀ {m r M : ℕ},
      [Nonempty (QuotientPatch 2 m r)] →
      2 ≤ r →
      r ≤ m →
      (input : FullAtlasListCoverAgreementInput m r M) →
        ∃ Λ : FullAtlasGlobalList m,
          Λ.card ≤ M ∧
          fullAtlasListNoncoverMass input.candidates.lists Λ ≤
            constant m r M * (input.ξ + input.ζ)

/--
Compactness constant chosen from an exact gluing family.

Outside the rank/nonemptiness range consumed by `FullAtlasListRobustCoverTheorem`, the value is
irrelevant and is set to zero.
-/
noncomputable def fullAtlasListRobustCoverConstantOfExactFamily
    (H : FullAtlasListExactCoverGluingFamilyF2) (m r M : ℕ) : ℝ :=
  if hpatch : Nonempty (QuotientPatch 2 m r) then
    if hr2 : 2 ≤ r then
      if hrm : r ≤ m then
        letI : Nonempty (QuotientPatch 2 m r) := hpatch
        Classical.choose
          (fullAtlasListRobustCover_of_exactCompactness
            (H.exact_cover (m := m) (r := r) (M := M) hr2 hrm))
      else 0
    else 0
  else 0

/-- The compactness constant chosen from exact gluing is nonnegative. -/
theorem fullAtlasListRobustCoverConstantOfExactFamily_nonneg
    (H : FullAtlasListExactCoverGluingFamilyF2) (m r M : ℕ) :
    0 ≤ fullAtlasListRobustCoverConstantOfExactFamily H m r M := by
  classical
  unfold fullAtlasListRobustCoverConstantOfExactFamily
  by_cases hpatch : Nonempty (QuotientPatch 2 m r)
  · let : Nonempty (QuotientPatch 2 m r) := hpatch
    by_cases hr2 : 2 ≤ r
    · by_cases hrm : r ≤ m
      · have hspec :=
          Classical.choose_spec
            (fullAtlasListRobustCover_of_exactCompactness
              (H.exact_cover (m := m) (r := r) (M := M) hr2 hrm))
        simp [hpatch, hr2, hrm, hspec.1]
      · simp [hpatch, hr2, hrm]
    · simp [hpatch, hr2]
  · simp [hpatch]

/-- Exact gluing plus finite compactness supplies the robust compactness family. -/
def FullAtlasListExactCoverGluingFamilyF2.toRobustCompactnessFamily
    (H : FullAtlasListExactCoverGluingFamilyF2) :
    FullAtlasListRobustCoverCompactnessFamilyF2 where
  constant := fullAtlasListRobustCoverConstantOfExactFamily H
  constant_nonneg := fullAtlasListRobustCoverConstantOfExactFamily_nonneg H
  robust_noncover := by
    intro m r M hpatch hr2 hrm input
    let : Nonempty (QuotientPatch 2 m r) := hpatch
    have hspec :=
      Classical.choose_spec
        (fullAtlasListRobustCover_of_exactCompactness
          (H.exact_cover (m := m) (r := r) (M := M) hr2 hrm))
    simpa [fullAtlasListRobustCoverConstantOfExactFamily, hpatch, hr2, hrm]
      using hspec.2 input

/-- Parameter package induced by a robust compactness family. -/
def FullAtlasListRobustCoverCompactnessFamilyF2.params
    (H : FullAtlasListRobustCoverCompactnessFamilyF2) :
    FullAtlasListRobustParameters where
  globalListSize := fullAtlasListCoverGlobalListSize
  error := fun m r M ξ ζ => H.constant m r M * (ξ + ζ)

/-- The compactness list-size budget always contains the exact-gluing list size `M`. -/
theorem fullAtlasListCoverGlobalListSize_ge_M
    (r M : ℕ) (η : ℝ) :
    M ≤ fullAtlasListCoverGlobalListSize r M η := by
  unfold fullAtlasListCoverGlobalListSize
  have hpow : M ≤ 2 ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ M :=
          Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 2))
        nlinarith
  have hfactor : 1 ≤ Nat.ceil (1 / η) + 1 :=
    Nat.succ_le_succ (Nat.zero_le _)
  calc
    M ≤ 2 ^ M := hpow
    _ = 2 ^ M * 1 := by simp
    _ ≤ 2 ^ M * (Nat.ceil (1 / η) + 1) :=
      Nat.mul_le_mul_left (2 ^ M) hfactor

/--
A robust compactness family supplies the downstream full-atlas list-cover theorem.

The compactness theorem is stated in non-cover form because that is what projection composition
uses.  This adapter converts it to the cover-mass lower bound expected by the public theorem
surface.
-/
def FullAtlasListRobustCoverCompactnessFamilyF2.toCoverTheorem
    (H : FullAtlasListRobustCoverCompactnessFamilyF2) :
    FullAtlasListRobustCoverTheorem where
  params := H.params
  decode := by
    intro m r M hpatch hr2 hrm input η hη
    let : Nonempty (QuotientPatch 2 m r) := hpatch
    rcases H.robust_noncover hr2 hrm input with ⟨Λ, hcard, hnoncover⟩
    refine ⟨Λ, le_trans hcard (fullAtlasListCoverGlobalListSize_ge_M r M η), ?_⟩
    rw [fullAtlasListNoncoverMass_eq_one_sub_coverMass input.candidates.lists Λ] at hnoncover
    dsimp [FullAtlasListRobustCoverCompactnessFamilyF2.params]
    linarith

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
