import UniqueGames.KMS.BiasedLongCode.FriedgutRounding
import Boolean.PBiased.ExtendedJunta
import UniqueGames.KMS.BiasedLongCode.Transport
import UniqueGames.KMS.BiasedLongCode.PBiasedFriedgutRounding
import Mathlib.Tactic

/-!
# KMS: consistent colours in extended juntas

This file proves the appendix lemma of Khot–Minzer–Safra on consistent colours in extended
juntas (`exists_consistent_pair_of_monotone_twoToTwo`): for two monotone families over 2-to-1
projections whose members always share a projected coordinate, the extended juntas of the two
families contain coordinates with the same projection.

The proof is by contradiction. If the projected extended juntas were disjoint, fixing the junta
traces and deleting the saturated sets `paperDLeft`, `paperDRight` leaves two residual families
of `(1 - 1/√2)`-biased weight greater than `1/2` on the restricted 2-to-1 maps, and
`aux_2_of_restricted_twoToOne` then produces members whose supports have disjoint projections,
contradicting the hypothesis on `F₁, F₂`. The source
coordinates are kept split into the old, middle and tail blocks of `FriedgutRounding` until that
lemma is applied.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace ConstraintAssembly
open Boolean

open FriedgutRounding
open RussoMargulis
open KMS.BiasedLongCode

noncomputable section

/-! ### The paper's saturated source sets -/

/-- The full preimage of the projected trace of `J`. -/
def paperP {n t : ℕ} (π : Fin n → Fin t) (J : Finset (Fin n)) : Finset (Fin n) :=
  fiberPreimage π (Finset.image π J)

/-- The left source deletion, saturated over both projected traces. -/
def paperDLeft {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) : Finset (Fin n₁) :=
  paperP π₁ J₁ ∪ fiberPreimage π₁ (Finset.image π₂ J₂)

/-- The right source deletion, saturated over both projected traces. -/
def paperDRight {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) : Finset (Fin n₂) :=
  paperP π₂ J₂ ∪ fiberPreimage π₂ (Finset.image π₁ J₁)

/-- The common target set removed by the two restricted maps. -/
def paperH {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) : Finset (Fin t) :=
  Finset.image π₁ J₁ ∪ Finset.image π₂ J₂

@[simp] lemma mem_fiberPreimage_iff
    {S T : Type*} [Fintype S] [DecidableEq T]
    (π : S → T) (H : Finset T) (s : S) :
    s ∈ fiberPreimage π H ↔ π s ∈ H := by
  simp [fiberPreimage]

lemma subset_paperP
    {n t : ℕ} (π : Fin n → Fin t) (J : Finset (Fin n)) :
    J ⊆ paperP π J := by
  intro s hs
  change s ∈ fiberPreimage π (Finset.image π J)
  rw [mem_fiberPreimage_iff]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

lemma paperP_image
    {n t : ℕ} (π : Fin n → Fin t) (J : Finset (Fin n)) :
    Finset.image π (paperP π J) = Finset.image π J := by
  apply Finset.Subset.antisymm
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact (mem_fiberPreimage_iff π (Finset.image π J) s).mp hs
  · exact Finset.image_subset_image (subset_paperP π J)

lemma card_fiberPreimage_image_le_two_mul
    {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (π : S → T)
    (hπ : ∀ g, (Finset.univ.filter (fun s => π s = g)).card = 2)
    (J : Finset S) :
    (fiberPreimage π (Finset.image π J)).card ≤ 2 * J.card := by
  let fibers : Finset T := Finset.image π J
  let fiber : T → Finset S :=
    fun g => Finset.univ.filter (fun s => π s = g)
  have hsubset :
      fiberPreimage π (Finset.image π J) ⊆ fibers.biUnion fiber := by
    intro s hs
    have hπs : π s ∈ fibers := by
      exact (by simpa [fibers] using
        (show π s ∈ Finset.image π J from
          (Finset.mem_filter.mp hs).2))
    apply Finset.mem_biUnion.mpr
    exact ⟨π s, hπs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    (fiberPreimage π (Finset.image π J)).card ≤
        (fibers.biUnion fiber).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ g ∈ fibers, (fiber g).card :=
      Finset.card_biUnion_le
    _ = ∑ g ∈ fibers, 2 := by
      apply Finset.sum_congr rfl
      intro g hg
      exact hπ g
    _ = 2 * fibers.card := by simp [Nat.mul_comm]
    _ ≤ 2 * J.card := by
      exact Nat.mul_le_mul_left 2 (Finset.card_image_le)

lemma card_fiberPreimage_le_two_mul
    {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (π : S → T)
    (hπ : ∀ g, (Finset.univ.filter (fun s => π s = g)).card = 2)
    (H : Finset T) :
    (fiberPreimage π H).card ≤ 2 * H.card := by
  let fiber : T → Finset S :=
    fun g => Finset.univ.filter (fun s => π s = g)
  have hsubset : fiberPreimage π H ⊆ H.biUnion fiber := by
    intro s hs
    have hπs : π s ∈ H := (Finset.mem_filter.mp hs).2
    apply Finset.mem_biUnion.mpr
    exact ⟨π s, hπs,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    (fiberPreimage π H).card ≤ (H.biUnion fiber).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ g ∈ H, (fiber g).card := Finset.card_biUnion_le
    _ = ∑ g ∈ H, 2 := by
      apply Finset.sum_congr rfl
      intro g hg
      exact hπ g
    _ = 2 * H.card := by simp [Nat.mul_comm]

lemma card_outsideMiddle_left_le_cross
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) :
    Fintype.card
        (outsideMiddle n₁ J₁ (paperP π₁ J₁)
          (paperDLeft π₁ π₂ J₁ J₂)) ≤
      (fiberPreimage π₁ (Finset.image π₂ J₂)).card := by
  let C : Finset (Fin n₁) :=
    fiberPreimage π₁ (Finset.image π₂ J₂)
  let f :
      outsideMiddle n₁ J₁ (paperP π₁ J₁)
          (paperDLeft π₁ π₂ J₁ J₂) →
        {s : Fin n₁ // s ∈ C} :=
    fun x => ⟨x.1.1.1, by
      have hxD : x.1.1.1 ∈ paperDLeft π₁ π₂ J₁ J₂ := by
        exact x.2
      have hxnotP : x.1.1.1 ∉ paperP π₁ J₁ := by
        exact x.1.2
      have hxunion : x.1.1.1 ∈ paperP π₁ J₁ ∪ C := by
        simpa [C, paperDLeft] using hxD
      rcases Finset.mem_union.mp hxunion with hxP | hxC
      · exact False.elim (hxnotP hxP)
      · exact hxC⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [f] using congrArg (fun z : {s : Fin n₁ // s ∈ C} => z.1) hxy
  calc
    Fintype.card
        (outsideMiddle n₁ J₁ (paperP π₁ J₁)
          (paperDLeft π₁ π₂ J₁ J₂)) ≤
        Fintype.card {s : Fin n₁ // s ∈ C} :=
      Fintype.card_le_of_injective f hf
    _ = C.card := by simp [Fintype.card_subtype]
    _ = (fiberPreimage π₁ (Finset.image π₂ J₂)).card := by rfl

lemma card_outsideMiddle_right_le_cross
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) :
    Fintype.card
        (outsideMiddle n₂ J₂ (paperP π₂ J₂)
          (paperDRight π₁ π₂ J₁ J₂)) ≤
      (fiberPreimage π₂ (Finset.image π₁ J₁)).card := by
  let C : Finset (Fin n₂) :=
    fiberPreimage π₂ (Finset.image π₁ J₁)
  let f :
      outsideMiddle n₂ J₂ (paperP π₂ J₂)
          (paperDRight π₁ π₂ J₁ J₂) →
        {s : Fin n₂ // s ∈ C} :=
    fun x => ⟨x.1.1.1, by
      have hxD : x.1.1.1 ∈ paperDRight π₁ π₂ J₁ J₂ := by
        exact x.2
      have hxnotP : x.1.1.1 ∉ paperP π₂ J₂ := by
        exact x.1.2
      have hxunion : x.1.1.1 ∈ paperP π₂ J₂ ∪ C := by
        simpa [C, paperDRight] using hxD
      rcases Finset.mem_union.mp hxunion with hxP | hxC
      · exact False.elim (hxnotP hxP)
      · exact hxC⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [f] using congrArg (fun z : {s : Fin n₂ // s ∈ C} => z.1) hxy
  calc
    Fintype.card
        (outsideMiddle n₂ J₂ (paperP π₂ J₂)
          (paperDRight π₁ π₂ J₁ J₂)) ≤
        Fintype.card {s : Fin n₂ // s ∈ C} :=
      Fintype.card_le_of_injective f hf
    _ = C.card := by simp [Fintype.card_subtype]
    _ = (fiberPreimage π₂ (Finset.image π₁ J₁)).card := by rfl

lemma card_outsideMiddle_left_le_two_mul
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₁ : ∀ g, (Finset.univ.filter (fun s => π₁ s = g)).card = 2)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) :
    Fintype.card
        (outsideMiddle n₁ J₁ (paperP π₁ J₁)
          (paperDLeft π₁ π₂ J₁ J₂)) ≤ 2 * J₂.card := by
  calc
    Fintype.card
        (outsideMiddle n₁ J₁ (paperP π₁ J₁)
          (paperDLeft π₁ π₂ J₁ J₂)) ≤
        (fiberPreimage π₁ (Finset.image π₂ J₂)).card :=
      card_outsideMiddle_left_le_cross π₁ π₂ J₁ J₂
    _ ≤ 2 * (Finset.image π₂ J₂).card :=
      card_fiberPreimage_le_two_mul π₁ hπ₁ _
    _ ≤ 2 * J₂.card :=
      Nat.mul_le_mul_left 2 (Finset.card_image_le)

lemma card_outsideMiddle_right_le_two_mul
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₂ : ∀ g, (Finset.univ.filter (fun s => π₂ s = g)).card = 2)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) :
    Fintype.card
        (outsideMiddle n₂ J₂ (paperP π₂ J₂)
          (paperDRight π₁ π₂ J₁ J₂)) ≤ 2 * J₁.card := by
  calc
    Fintype.card
        (outsideMiddle n₂ J₂ (paperP π₂ J₂)
          (paperDRight π₁ π₂ J₁ J₂)) ≤
        (fiberPreimage π₂ (Finset.image π₁ J₁)).card :=
      card_outsideMiddle_right_le_cross π₁ π₂ J₁ J₂
    _ ≤ 2 * (Finset.image π₁ J₁).card :=
      card_fiberPreimage_le_two_mul π₂ hπ₂ _
    _ ≤ 2 * J₁.card :=
      Nat.mul_le_mul_left 2 (Finset.card_image_le)

lemma paperDLeft_mem_iff
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) (s : Fin n₁) :
    s ∈ paperDLeft π₁ π₂ J₁ J₂ ↔
      π₁ s ∈ paperH π₁ π₂ J₁ J₂ := by
  simp [paperDLeft, paperH, paperP, mem_fiberPreimage_iff]

lemma paperDRight_mem_iff
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) (s : Fin n₂) :
    s ∈ paperDRight π₁ π₂ J₁ J₂ ↔
      π₂ s ∈ paperH π₁ π₂ J₁ J₂ := by
  simp [paperDRight, paperH, paperP, mem_fiberPreimage_iff, or_comm]

lemma image_paperDLeft_eq_paperH
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₁ : ∀ g, (Finset.univ.filter (fun s => π₁ s = g)).card = 2)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) :
    Finset.image π₁ (paperDLeft π₁ π₂ J₁ J₂) =
      paperH π₁ π₂ J₁ J₂ := by
  apply Finset.Subset.antisymm
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact (paperDLeft_mem_iff π₁ π₂ J₁ J₂ s).mp hs
  · intro g hg
    rcases Finset.mem_union.mp hg with hg₁ | hg₂
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg₁
      apply Finset.mem_image.mpr
      exact ⟨s, Finset.mem_union.mpr (Or.inl (subset_paperP π₁ J₁ hs)), rfl⟩
    · have hpos : 0 <
          (Finset.univ.filter (fun s => π₁ s = g)).card := by
        rw [hπ₁]
        norm_num
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      apply Finset.mem_image.mpr
      refine ⟨s, Finset.mem_union.mpr (Or.inr ?_),
        (Finset.mem_filter.mp hs).2⟩
      apply (mem_fiberPreimage_iff π₁ (Finset.image π₂ J₂) s).2
      rw [(Finset.mem_filter.mp hs).2]
      exact hg₂

lemma image_paperDRight_eq_paperH
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₂ : ∀ g, (Finset.univ.filter (fun s => π₂ s = g)).card = 2)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) :
    Finset.image π₂ (paperDRight π₁ π₂ J₁ J₂) =
      paperH π₁ π₂ J₁ J₂ := by
  apply Finset.Subset.antisymm
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact (paperDRight_mem_iff π₁ π₂ J₁ J₂ s).mp hs
  · intro g hg
    rcases Finset.mem_union.mp hg with hg₁ | hg₂
    · have hpos : 0 <
          (Finset.univ.filter (fun s => π₂ s = g)).card := by
        rw [hπ₂]
        norm_num
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      apply Finset.mem_image.mpr
      refine ⟨s, Finset.mem_union.mpr (Or.inr ?_),
        (Finset.mem_filter.mp hs).2⟩
      apply (mem_fiberPreimage_iff π₂ (Finset.image π₁ J₁) s).2
      rw [(Finset.mem_filter.mp hs).2]
      exact hg₁
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg₂
      apply Finset.mem_image.mpr
      exact ⟨s, Finset.mem_union.mpr (Or.inl (subset_paperP π₂ J₂ hs)), rfl⟩

lemma fullThree_productFocusSet_eq
    (n : ℕ) (jSet pSet dSet : Finset (Fin n))
    (hJP : jSet ⊆ pSet) (hPD : pSet ⊆ dSet) :
    productFocusSet (fullThreeFinEquivOnOutside n jSet pSet dSet hJP) = dSet := by
  let e := fullThreeFinEquivOnOutside n jSet pSet dSet hJP
  ext i
  constructor
  · intro hi
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hi).2
    cases hblock : u with
    | inl old =>
        have hi_eq : i = e.symm (Sum.inl (Sum.inl old)) := by
          apply e.injective
          rw [hu, hblock, e.apply_symm_apply]
        rw [hi_eq]
        exact hPD (fullThreeFinEquivOnOutside_old_mem
          n jSet pSet dSet hJP old)
    | inr middle =>
        have hi_eq : i = e.symm (Sum.inl (Sum.inr middle)) := by
          apply e.injective
          rw [hu, hblock, e.apply_symm_apply]
        rw [hi_eq]
        exact fullThreeFinEquivOnOutside_middle_mem n jSet pSet dSet hJP middle
  · intro hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hblock : e i with
    | inl u => exact ⟨u, rfl⟩
    | inr tail =>
        have hi_eq : i = e.symm (Sum.inr tail) := by
          apply e.injective
          rw [hblock, e.apply_symm_apply]
        exact False.elim (fullThreeFinEquivOnOutside_tail_not_mem_d
          n jSet pSet dSet hJP tail (by rw [← hi_eq]; exact hi))

/-- The coordinates of `J` set to `true` by the trace assignment `aJ`. -/
def traceSupport {n : ℕ} (J : Finset (Fin n))
    (aJ : cubeInsideIndex n J → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i =>
    ∃ hi : i ∈ J, aJ ⟨i, Finset.mem_coe.mpr hi⟩ = true)

lemma traceSupport_subset
    {n : ℕ} (J : Finset (Fin n))
    (aJ : cubeInsideIndex n J → Bool) :
    traceSupport J aJ ⊆ J := by
  intro i hi
  exact (Finset.mem_filter.mp hi).2.choose

lemma card_finsetMember_eq_card
    {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card (finsetMember n s) = s.card := by
  simp [Fintype.card_subtype]

/-- The support `{s | f s = true}` of a Boolean assignment. -/
def assignmentSupport {S : Type*} [Fintype S]
    (f : S → Bool) : Finset S :=
  Finset.univ.filter (fun s => f s = true)

@[simp] lemma mem_assignmentSupport_iff
    {S : Type*} [Fintype S] (f : S → Bool) (s : S) :
    s ∈ assignmentSupport f ↔ f s = true := by
  simp [assignmentSupport]

lemma fullFixedAssignment_true_mem_focusEnlargement
    {n t : ℕ} (π : Fin n → Fin t) (J dSet : Finset (Fin n))
    (hJP : J ⊆ paperP π J) (aJ : cubeInsideIndex n J → Bool)
    (i : Fin n)
    (hi : productFixedAssignment
        (fullThreeFinEquivOnOutside n J (paperP π J) dSet hJP)
        (fullOldAssignment n J (paperP π J) dSet hJP aJ)
        (fun _ => false) i = true) :
    i ∈ focusEnlargement π J (traceSupport J aJ) := by
  let e := fullThreeFinEquivOnOutside n J (paperP π J) dSet hJP
  have hi_eq : i = e.symm (e i) := (e.symm_apply_apply i).symm
  rw [hi_eq] at hi ⊢
  cases hblock : e i with
  | inl u =>
      cases hu : u with
      | inl old =>
          rw [hblock, hu] at hi
          have hP : e.symm (Sum.inl (Sum.inl old)) ∈ paperP π J :=
            fullThreeFinEquivOnOutside_old_mem n J (paperP π J) dSet hJP old
          have hfix :
              fullOldAssignment n J (paperP π J) dSet hJP aJ old = true := by
            simpa [e, productFixedAssignment,
              productAssignmentEquiv_symm_apply_old]
              using hi
          unfold fullOldAssignment at hfix
          unfold focusEnlargement
          by_cases hJ : e.symm (Sum.inl (Sum.inl old)) ∈ J
          · apply Finset.mem_union.mpr
            left
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            have hJ' :
                (fullThreeFinEquivOnOutside n J (paperP π J) dSet hJP).symm
                    (Sum.inl (Sum.inl old)) ∈ J := by
              simpa [e] using hJ
            refine ⟨hJ', ?_⟩
            simpa [e, hJ'] using hfix
          · apply Finset.mem_union.mpr
            right
            exact Finset.mem_sdiff.mpr ⟨hP, hJ⟩
      | inr middle =>
          rw [hblock, hu] at hi
          have hfalse : False := by
            simp only [productFixedAssignment] at hi
            change (productAssignmentEquiv e).symm
              ((fullOldAssignment n J (paperP π J) dSet hJP aJ,
                  fun _ => false), fun _ => false)
              (middleCoordinate e middle) = true at hi
            rw [productAssignmentEquiv_symm_apply_middle] at hi
            simp at hi
          exact False.elim hfalse
  | inr tail =>
      rw [hblock] at hi
      have hfalse : False := by
        simp [e, productFixedAssignment,
          productAssignmentEquiv_symm_apply_tail] at hi
      exact False.elim hfalse

lemma fullFixedAssignment_support_subset_focusEnlargement
    {n t : ℕ} (π : Fin n → Fin t) (J dSet : Finset (Fin n))
    (hJP : J ⊆ paperP π J) (aJ : cubeInsideIndex n J → Bool)
    (b : Fin (Fintype.card (finsetMember n (paperP π J))) → Bool)
    (hB : b = fullOldAssignment n J (paperP π J) dSet hJP aJ) :
    assignmentSupport
        (productFixedAssignment
          (fullThreeFinEquivOnOutside n J (paperP π J) dSet hJP)
          b (fun _ => false)) ⊆
      focusEnlargement π J (traceSupport J aJ) := by
  intro i hi
  apply fullFixedAssignment_true_mem_focusEnlargement π J dSet hJP aJ i
  simpa [hB] using (mem_assignmentSupport_iff _ i).mp hi

lemma fixedAssignment_support_disjoint
    {n₁ n₂ t : ℕ}
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂))
    (EJ₁ : Finset (Fin n₁)) (EJ₂ : Finset (Fin n₂))
    (hJ₁ : J₁ ⊆ EJ₁) (hJ₂ : J₂ ⊆ EJ₂)
    (hdisj : Disjoint
      (Finset.image π₁ EJ₁) (Finset.image π₂ EJ₂))
    (aJ₁ : cubeInsideIndex n₁ J₁ → Bool)
    (aJ₂ : cubeInsideIndex n₂ J₂ → Bool)
    (dSet₁ : Finset (Fin n₁)) (dSet₂ : Finset (Fin n₂))
    (hJP₁ : J₁ ⊆ paperP π₁ J₁) (hJP₂ : J₂ ⊆ paperP π₂ J₂)
    (b₁ : Fin (Fintype.card (finsetMember n₁ (paperP π₁ J₁))) → Bool)
    (b₂ : Fin (Fintype.card (finsetMember n₂ (paperP π₂ J₂))) → Bool)
    (hb₁ : b₁ = fullOldAssignment n₁ J₁ (paperP π₁ J₁) dSet₁ hJP₁ aJ₁)
    (hb₂ : b₂ = fullOldAssignment n₂ J₂ (paperP π₂ J₂) dSet₂ hJP₂ aJ₂) :
    Disjoint
      (Finset.image π₁
        (assignmentSupport
          (productFixedAssignment
            (fullThreeFinEquivOnOutside n₁ J₁ (paperP π₁ J₁) dSet₁ hJP₁)
            b₁ (fun _ => false))))
      (Finset.image π₂
        (assignmentSupport
          (productFixedAssignment
            (fullThreeFinEquivOnOutside n₂ J₂ (paperP π₂ J₂) dSet₂ hJP₂)
            b₂ (fun _ => false)))) := by
  have hleft : Disjoint (Finset.image π₁ EJ₁) (Finset.image π₂ J₂) := by
    apply Finset.disjoint_left.2
    intro g hg₁ hg₂
    exact Finset.disjoint_left.1 hdisj hg₁
      ((Finset.image_subset_image hJ₂) hg₂)
  apply Finset.disjoint_left.2
  intro g hg₁ hg₂
  have hfocus₁ := fullFixedAssignment_support_subset_focusEnlargement
    π₁ J₁ dSet₁ hJP₁ aJ₁ b₁ hb₁
  have hfocus₂ := fullFixedAssignment_support_subset_focusEnlargement
    π₂ J₂ dSet₂ hJP₂ aJ₂ b₂ hb₂
  have hBdisj : Disjoint
      (Finset.image π₁ (focusEnlargement π₁ J₁ (traceSupport J₁ aJ₁)))
      (Finset.image π₂ (focusEnlargement π₂ J₂ (traceSupport J₂ aJ₂))) :=
    disjoint_image_focusEnlargements π₁ π₂ J₁ (traceSupport J₁ aJ₁)
      J₂ (traceSupport J₂ aJ₂) EJ₁
      (traceSupport_subset J₁ aJ₁) (traceSupport_subset J₂ aJ₂)
      hJ₁ hleft
  apply Finset.disjoint_left.1 hBdisj
  · exact (Finset.image_subset_image hfocus₁) hg₁
  · exact (Finset.image_subset_image hfocus₂) hg₂

lemma residual_support_disjoint_of_restricted
    {S U T : Type*} [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] [DecidableEq U] [DecidableEq T]
    (π₁ : S → T) (π₂ : U → T)
    (D₁ : Finset S) (D₂ : Finset U) (H : Finset T)
    (hD₁ : ∀ s, s ∈ D₁ ↔ π₁ s ∈ H)
    (hD₂ : ∀ u, u ∈ D₂ ↔ π₂ u ∈ H)
    (b₁ : S → Bool) (b₂ : U → Bool)
    (f₁ : {s : S // s ∉ D₁} → Bool)
    (f₂ : {u : U // u ∉ D₂} → Bool)
    (hfixed : Disjoint (Finset.image π₁ (assignmentSupport b₁))
      (Finset.image π₂ (assignmentSupport b₂)))
    (hproj : ∀ g : {t : T // t ∉ H},
      (∃ s, restrictedTwoToOneMap π₁ D₁ H hD₁ s = g ∧ f₁ s = true) →
        ¬ ∃ u, restrictedTwoToOneMap π₂ D₂ H hD₂ u = g ∧ f₂ u = true) :
    Disjoint
      (Finset.image π₁
        (assignmentSupport (residualAssignment D₁ b₁ f₁)))
      (Finset.image π₂
        (assignmentSupport (residualAssignment D₂ b₂ f₂))) := by
  apply Finset.disjoint_left.2
  intro g hg₁ hg₂
  obtain ⟨s, hs, hπ₁s⟩ := Finset.mem_image.mp hg₁
  obtain ⟨u, hu, hπ₂u⟩ := Finset.mem_image.mp hg₂
  have hsvalue : residualAssignment D₁ b₁ f₁ s = true :=
    (mem_assignmentSupport_iff _ s).mp hs
  have huvalue : residualAssignment D₂ b₂ f₂ u = true :=
    (mem_assignmentSupport_iff _ u).mp hu
  by_cases hgH : g ∈ H
  · have hsD : s ∈ D₁ := by
      apply (hD₁ s).2
      rw [hπ₁s]
      exact hgH
    have huD : u ∈ D₂ := by
      apply (hD₂ u).2
      rw [hπ₂u]
      exact hgH
    have hbs : b₁ s = true := by
      simpa [residualAssignment, hsD] using hsvalue
    have hbu : b₂ u = true := by
      simpa [residualAssignment, huD] using huvalue
    apply Finset.disjoint_left.1 hfixed
    · exact Finset.mem_image.mpr ⟨s,
        (mem_assignmentSupport_iff _ s).2 hbs, hπ₁s⟩
    · exact Finset.mem_image.mpr ⟨u,
        (mem_assignmentSupport_iff _ u).2 hbu, hπ₂u⟩
  · have hsnotD : s ∉ D₁ := by
      intro hsD
      apply hgH
      rw [← hπ₁s]
      exact (hD₁ s).mp hsD
    have hunotD : u ∉ D₂ := by
      intro huD
      apply hgH
      rw [← hπ₂u]
      exact (hD₂ u).mp huD
    have hfs : f₁ ⟨s, hsnotD⟩ = true := by
      simpa [residualAssignment, hsnotD] using hsvalue
    have hfu : f₂ ⟨u, hunotD⟩ = true := by
      simpa [residualAssignment, hunotD] using huvalue
    let hg0 : {t : T // t ∉ H} := ⟨g, hgH⟩
    have hcontra := hproj hg0
      ⟨⟨s, hsnotD⟩, by
          apply Subtype.ext
          simpa [restrictedTwoToOneMap] using
            hπ₁s.trans (show g = (hg0 : T) from rfl), hfs⟩
    exact hcontra ⟨⟨u, hunotD⟩, by
      apply Subtype.ext
      simpa [restrictedTwoToOneMap] using
        hπ₂u.trans (show g = (hg0 : T) from rfl), hfu⟩

lemma one_sub_inv_sqrt_two_nonneg :
    0 ≤ 1 - 1 / Real.sqrt 2 := by
  have hs : 1 ≤ Real.sqrt 2 := by
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
      exact Real.sq_sqrt (by norm_num)
    nlinarith
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hinv : 1 / Real.sqrt 2 ≤ (1 : ℝ) :=
    by simpa using (one_div_le_one_div_of_le (by norm_num) hs)
  linarith

lemma one_sub_inv_sqrt_two_le_half :
    1 - 1 / Real.sqrt 2 ≤ (1 : ℝ) / 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
      exact Real.sq_sqrt (by norm_num)
    nlinarith
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hinv : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le hspos hs
  linarith

lemma one_sub_inv_sqrt_two_le_one :
    1 - 1 / Real.sqrt 2 ≤ (1 : ℝ) := by
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hinv : 0 < 1 / Real.sqrt 2 := by positivity
  linarith

/-! ### The middle block avoids the extended junta -/

lemma left_middle_coordinate_influence_lt
    {n₁ n₂ t : ℕ} (q τ : ℝ)
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (F₁ : Finset (Boolean.BooleanCube n₁))
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂))
    (hdisj : Disjoint
      (Finset.image π₁ (extendedJunta n₁ q F₁ J₁ τ))
      (Finset.image π₂ J₂))
    (i : Fin (Fintype.card
      (outsideMiddle n₁ J₁ (paperP π₁ J₁)
        (paperDLeft π₁ π₂ J₁ J₂)))) :
    coordinateInfluence n₁ q F₁
      (middleCoordinate
        (fullThreeFinEquivOnOutside n₁ J₁ (paperP π₁ J₁)
          (paperDLeft π₁ π₂ J₁ J₂) (subset_paperP π₁ J₁)) i) < τ := by
  let hJP : J₁ ⊆ paperP π₁ J₁ := subset_paperP π₁ J₁
  let x : Fin n₁ := middleCoordinate
    (fullThreeFinEquivOnOutside n₁ J₁ (paperP π₁ J₁)
      (paperDLeft π₁ π₂ J₁ J₂) hJP) i
  have hxnotP : x ∉ paperP π₁ J₁ := by
    exact fullThreeFinEquivOnOutside_middle_not_mem n₁ J₁
      (paperP π₁ J₁) (paperDLeft π₁ π₂ J₁ J₂) hJP i
  have hxD : x ∈ paperDLeft π₁ π₂ J₁ J₂ := by
    exact fullThreeFinEquivOnOutside_middle_mem n₁ J₁
      (paperP π₁ J₁) (paperDLeft π₁ π₂ J₁ J₂) hJP i
  have hxcross : π₁ x ∈ Finset.image π₂ J₂ := by
    have hxunion : x ∈ paperP π₁ J₁ ∪
        fiberPreimage π₁ (Finset.image π₂ J₂) := by
      simpa [paperDLeft] using hxD
    rcases Finset.mem_union.mp hxunion with hxP | hxother
    · exact False.elim (hxnotP hxP)
    · exact (mem_fiberPreimage_iff π₁ (Finset.image π₂ J₂) x).mp hxother
  have hxnotEJ : x ∉ extendedJunta n₁ q F₁ J₁ τ := by
    intro hxEJ
    apply Finset.disjoint_left.1 hdisj
    · exact Finset.mem_image.mpr ⟨x, hxEJ, rfl⟩
    · exact hxcross
  have hxnotHigh : ¬ τ ≤ coordinateInfluence n₁ q F₁ x := by
    intro hxHigh
    apply hxnotEJ
    simp only [extendedJunta, Finset.mem_union]
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxHigh⟩)
  exact lt_of_not_ge hxnotHigh

lemma right_middle_coordinate_influence_lt
    {n₁ n₂ t : ℕ} (q τ : ℝ)
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (F₂ : Finset (Boolean.BooleanCube n₂))
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂))
    (hdisj : Disjoint
      (Finset.image π₁ J₁)
      (Finset.image π₂ (extendedJunta n₂ q F₂ J₂ τ)))
    (i : Fin (Fintype.card
      (outsideMiddle n₂ J₂ (paperP π₂ J₂)
        (paperDRight π₁ π₂ J₁ J₂)))) :
    coordinateInfluence n₂ q F₂
      (middleCoordinate
        (fullThreeFinEquivOnOutside n₂ J₂ (paperP π₂ J₂)
          (paperDRight π₁ π₂ J₁ J₂) (subset_paperP π₂ J₂)) i) < τ := by
  let hJP : J₂ ⊆ paperP π₂ J₂ := subset_paperP π₂ J₂
  let x : Fin n₂ := middleCoordinate
    (fullThreeFinEquivOnOutside n₂ J₂ (paperP π₂ J₂)
      (paperDRight π₁ π₂ J₁ J₂) hJP) i
  have hxnotP : x ∉ paperP π₂ J₂ := by
    exact fullThreeFinEquivOnOutside_middle_not_mem n₂ J₂
      (paperP π₂ J₂) (paperDRight π₁ π₂ J₁ J₂) hJP i
  have hxD : x ∈ paperDRight π₁ π₂ J₁ J₂ := by
    exact fullThreeFinEquivOnOutside_middle_mem n₂ J₂
      (paperP π₂ J₂) (paperDRight π₁ π₂ J₁ J₂) hJP i
  have hxcross : π₂ x ∈ Finset.image π₁ J₁ := by
    have hxunion : x ∈ paperP π₂ J₂ ∪
        fiberPreimage π₂ (Finset.image π₁ J₁) := by
      simpa [paperDRight] using hxD
    rcases Finset.mem_union.mp hxunion with hxP | hxother
    · exact False.elim (hxnotP hxP)
    · exact (mem_fiberPreimage_iff π₂ (Finset.image π₁ J₁) x).mp hxother
  have hxnotEJ : x ∉ extendedJunta n₂ q F₂ J₂ τ := by
    intro hxEJ
    apply Finset.disjoint_left.1 hdisj
    · exact hxcross
    · exact Finset.mem_image.mpr ⟨x, hxEJ, rfl⟩
  have hxnotHigh : ¬ τ ≤ coordinateInfluence n₂ q F₂ x := by
    intro hxHigh
    apply hxnotEJ
    simp only [extendedJunta, Finset.mem_union]
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxHigh⟩)
  exact lt_of_not_ge hxnotHigh

lemma left_residualFamily_mass_gt_half
    {n₁ n₂ t k : ℕ} (q : ℝ)
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₁ : ∀ g, (Finset.univ.filter (fun s => π₁ s = g)).card = 2)
    (F₁ : Finset (Boolean.BooleanCube n₁))
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂))
    (aJ₁ : cubeInsideIndex n₁ J₁ → Bool)
    (hJ₁card : J₁.card ≤ k) (hJ₂card : J₂.card ≤ k)
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ 1 - 1 / Real.sqrt 2)
    (hk : 2 ≤ k) (hmono : RussoMargulis.monotoneFamily F₁)
    (hsource : (3 : ℝ) / 4 ≤
      extensionMass (cubeOutsideWeight n₁ J₁ q)
        (cubeSplitFamily n₁ J₁ F₁) aJ₁)
    (hdisj : Disjoint
      (Finset.image π₁
        (extendedJunta n₁ q F₁ J₁ ((2 : ℝ) ^ (10 * k))⁻¹))
      (Finset.image π₂ J₂)) :
    (1 : ℝ) / 2 <
      generalFamilyWeight (1 - 1 / Real.sqrt 2)
        (residualFamily (paperDLeft π₁ π₂ J₁ J₂)
          (productFixedAssignment
            (fullThreeFinEquivOnOutside n₁ J₁
              (paperP π₁ J₁) (paperDLeft π₁ π₂ J₁ J₂)
              (subset_paperP π₁ J₁))
            (fullOldAssignment n₁ J₁
              (paperP π₁ J₁) (paperDLeft π₁ π₂ J₁ J₂)
              (subset_paperP π₁ J₁) aJ₁)
            (fun _ => false)) F₁) := by
  let pSet : Finset (Fin n₁) := paperP π₁ J₁
  let dSet : Finset (Fin n₁) := paperDLeft π₁ π₂ J₁ J₂
  let hJP : J₁ ⊆ pSet := by
    simpa [pSet] using subset_paperP π₁ J₁
  have hPD : pSet ⊆ dSet := by
    intro s hs
    exact Finset.mem_union.mpr (Or.inl hs)
  have hp_card : pSet.card ≤ 2 * J₁.card := by
    simpa [pSet, paperP] using
      card_fiberPreimage_image_le_two_mul π₁ hπ₁ J₁
  have hr : Fintype.card (finsetMember n₁ pSet) ≤ 2 * k := by
    rw [card_finsetMember_eq_card]
    exact (hp_card.trans (Nat.mul_le_mul_left 2 hJ₁card))
  have hm0 : Fintype.card (outsideMiddle n₁ J₁ pSet dSet) ≤
      2 * J₂.card := by
    simpa [pSet, dSet] using
      card_outsideMiddle_left_le_two_mul π₁ π₂ hπ₁ J₁ J₂
  have hm : Fintype.card (outsideMiddle n₁ J₁ pSet dSet) ≤ 2 * k :=
    hm0.trans (Nat.mul_le_mul_left 2 hJ₂card)
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 :=
    hq_upper.trans one_sub_inv_sqrt_two_le_one
  have hInfl : ∀ i : Fin (Fintype.card (outsideMiddle n₁ J₁ pSet dSet)),
      coordinateInfluence n₁ q F₁
        (middleCoordinate
          (fullThreeFinEquivOnOutside n₁ J₁ pSet dSet hJP) i) <
        ((2 : ℝ) ^ (10 * k))⁻¹ := by
    intro i
    simpa [pSet, dSet] using
      left_middle_coordinate_influence_lt q ((2 : ℝ) ^ (10 * k))⁻¹
        π₁ π₂ F₁ J₁ J₂ hdisj i
  let e := fullThreeFinEquivOnOutside n₁ J₁ pSet dSet hJP
  let aOld := fullOldAssignment n₁ J₁ pSet dSet hJP aJ₁
  have hthree : (3 : ℝ) / 4 ≤
      ∑ z : Fin (Fintype.card (outsideMiddle n₁ J₁ pSet dSet)) → Bool,
        Boolean.MultilinearPoly.cubeWeight
            (Fintype.card (outsideMiddle n₁ J₁ pSet dSet)) q z *
          extensionMass
            (fun c : Fin (Fintype.card (outsideTail n₁ J₁ pSet dSet)) → Bool =>
              Boolean.MultilinearPoly.cubeWeight
                (Fintype.card (outsideTail n₁ J₁ pSet dSet)) q c)
            (productFamilyOfGlobal e F₁) (aOld, z) := by
    simpa [e, aOld] using
      extensionMass_block_ge_three_quarter_of_focus_enlargement
        q F₁ J₁ pSet dSet hJP aJ₁ hq0 hq1 hsource hmono
  have hq_half : q ≤ (1 : ℝ) / 2 :=
    hq_upper.trans one_sub_inv_sqrt_two_le_half
  have hres := residualFamily_ge_five_eighths_of_three_quarter
    e q F₁ aOld k hr hm hq_lower hq_half hk hInfl hmono hthree
  have hfocus : productFocusSet e = dSet := by
    simpa [e] using fullThree_productFocusSet_eq n₁ J₁ pSet dSet hJP hPD
  rw [hfocus] at hres
  let b := productFixedAssignment e aOld (fun _ => false)
  change (5 : ℝ) / 8 ≤ generalFamilyWeight q
    (residualFamily dSet b F₁) at hres
  have hresmono := residualFamily_monotone dSet b F₁ hmono
  have hqmem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hq1⟩
  have hqstar_mem : (1 - 1 / Real.sqrt 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨one_sub_inv_sqrt_two_nonneg, one_sub_inv_sqrt_two_le_one⟩
  have hmass_mono := monotoneOnGeneralFamilyWeight
    (residualFamily dSet b F₁) hresmono hqmem hqstar_mem hq_upper
  have hmass_star : (5 : ℝ) / 8 ≤
      generalFamilyWeight (1 - 1 / Real.sqrt 2)
        (residualFamily dSet b F₁) := hres.trans hmass_mono
  have hhalf_star : (1 : ℝ) / 2 <
      generalFamilyWeight (1 - 1 / Real.sqrt 2)
        (residualFamily dSet b F₁) := by
    exact (by norm_num : (1 : ℝ) / 2 < 5 / 8).trans_le hmass_star
  simpa [pSet, dSet, e, aOld, b] using hhalf_star

lemma right_residualFamily_mass_gt_half
    {n₁ n₂ t k : ℕ} (q : ℝ)
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₂ : ∀ g, (Finset.univ.filter (fun s => π₂ s = g)).card = 2)
    (F₂ : Finset (Boolean.BooleanCube n₂))
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂))
    (aJ₂ : cubeInsideIndex n₂ J₂ → Bool)
    (hJ₁card : J₁.card ≤ k) (hJ₂card : J₂.card ≤ k)
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ 1 - 1 / Real.sqrt 2)
    (hk : 2 ≤ k) (hmono : RussoMargulis.monotoneFamily F₂)
    (hsource : (3 : ℝ) / 4 ≤
      extensionMass (cubeOutsideWeight n₂ J₂ q)
        (cubeSplitFamily n₂ J₂ F₂) aJ₂)
    (hdisj : Disjoint
      (Finset.image π₁ J₁)
      (Finset.image π₂
        (extendedJunta n₂ q F₂ J₂ ((2 : ℝ) ^ (10 * k))⁻¹))) :
    (1 : ℝ) / 2 <
      generalFamilyWeight (1 - 1 / Real.sqrt 2)
        (residualFamily (paperDRight π₁ π₂ J₁ J₂)
          (productFixedAssignment
            (fullThreeFinEquivOnOutside n₂ J₂
              (paperP π₂ J₂) (paperDRight π₁ π₂ J₁ J₂)
              (subset_paperP π₂ J₂))
            (fullOldAssignment n₂ J₂
              (paperP π₂ J₂) (paperDRight π₁ π₂ J₁ J₂)
              (subset_paperP π₂ J₂) aJ₂)
            (fun _ => false)) F₂) := by
  let pSet : Finset (Fin n₂) := paperP π₂ J₂
  let dSet : Finset (Fin n₂) := paperDRight π₁ π₂ J₁ J₂
  let hJP : J₂ ⊆ pSet := by
    simpa [pSet] using subset_paperP π₂ J₂
  have hPD : pSet ⊆ dSet := by
    intro s hs
    exact Finset.mem_union.mpr (Or.inl hs)
  have hp_card : pSet.card ≤ 2 * J₂.card := by
    simpa [pSet, paperP] using
      card_fiberPreimage_image_le_two_mul π₂ hπ₂ J₂
  have hr : Fintype.card (finsetMember n₂ pSet) ≤ 2 * k := by
    rw [card_finsetMember_eq_card]
    exact (hp_card.trans (Nat.mul_le_mul_left 2 hJ₂card))
  have hm0 : Fintype.card (outsideMiddle n₂ J₂ pSet dSet) ≤
      2 * J₁.card := by
    simpa [pSet, dSet] using
      card_outsideMiddle_right_le_two_mul π₁ π₂ hπ₂ J₁ J₂
  have hm : Fintype.card (outsideMiddle n₂ J₂ pSet dSet) ≤ 2 * k :=
    hm0.trans (Nat.mul_le_mul_left 2 hJ₁card)
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 :=
    hq_upper.trans one_sub_inv_sqrt_two_le_one
  have hInfl : ∀ i : Fin (Fintype.card (outsideMiddle n₂ J₂ pSet dSet)),
      coordinateInfluence n₂ q F₂
        (middleCoordinate
          (fullThreeFinEquivOnOutside n₂ J₂ pSet dSet hJP) i) <
        ((2 : ℝ) ^ (10 * k))⁻¹ := by
    intro i
    simpa [pSet, dSet] using
      right_middle_coordinate_influence_lt q ((2 : ℝ) ^ (10 * k))⁻¹
        π₁ π₂ F₂ J₁ J₂ hdisj i
  let e := fullThreeFinEquivOnOutside n₂ J₂ pSet dSet hJP
  let aOld := fullOldAssignment n₂ J₂ pSet dSet hJP aJ₂
  have hthree : (3 : ℝ) / 4 ≤
      ∑ z : Fin (Fintype.card (outsideMiddle n₂ J₂ pSet dSet)) → Bool,
        Boolean.MultilinearPoly.cubeWeight
            (Fintype.card (outsideMiddle n₂ J₂ pSet dSet)) q z *
          extensionMass
            (fun c : Fin (Fintype.card (outsideTail n₂ J₂ pSet dSet)) → Bool =>
              Boolean.MultilinearPoly.cubeWeight
                (Fintype.card (outsideTail n₂ J₂ pSet dSet)) q c)
            (productFamilyOfGlobal e F₂) (aOld, z) := by
    simpa [e, aOld] using
      extensionMass_block_ge_three_quarter_of_focus_enlargement
        q F₂ J₂ pSet dSet hJP aJ₂ hq0 hq1 hsource hmono
  have hq_half : q ≤ (1 : ℝ) / 2 :=
    hq_upper.trans one_sub_inv_sqrt_two_le_half
  have hres := residualFamily_ge_five_eighths_of_three_quarter
    e q F₂ aOld k hr hm hq_lower hq_half hk hInfl hmono hthree
  have hfocus : productFocusSet e = dSet := by
    simpa [e] using fullThree_productFocusSet_eq n₂ J₂ pSet dSet hJP hPD
  rw [hfocus] at hres
  let b := productFixedAssignment e aOld (fun _ => false)
  change (5 : ℝ) / 8 ≤ generalFamilyWeight q
    (residualFamily dSet b F₂) at hres
  have hresmono := residualFamily_monotone dSet b F₂ hmono
  have hqmem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hq1⟩
  have hqstar_mem : (1 - 1 / Real.sqrt 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨one_sub_inv_sqrt_two_nonneg, one_sub_inv_sqrt_two_le_one⟩
  have hmass_mono := monotoneOnGeneralFamilyWeight
    (residualFamily dSet b F₂) hresmono hqmem hqstar_mem hq_upper
  have hmass_star : (5 : ℝ) / 8 ≤
      generalFamilyWeight (1 - 1 / Real.sqrt 2)
        (residualFamily dSet b F₂) := hres.trans hmass_mono
  have hhalf_star : (1 : ℝ) / 2 <
      generalFamilyWeight (1 - 1 / Real.sqrt 2)
        (residualFamily dSet b F₂) := by
    exact (by norm_num : (1 : ℝ) / 2 < 5 / 8).trans_le hmass_star
  simpa [pSet, dSet, e, aOld, b] using hhalf_star

/-- Consistent colours in extended juntas (appendix of Khot–Minzer–Safra). Let `π₁, π₂` be
2-to-1 maps onto `Fin t`, and `F₁, F₂` monotone families such that any `f₁ ∈ F₁`, `f₂ ∈ F₂`
have `true` coordinates `s₁, s₂` with `π₁ s₁ = π₂ s₂`. If `|Jᵢ| ≤ k` with `2 ≤ k`,
`1/4 ≤ q ≤ 1 - 1/√2`, and each threshold family `cubeThresholdFamily nᵢ Jᵢ q Fᵢ (3/4)` is
nonempty, then the extended juntas `extendedJunta nᵢ q Fᵢ Jᵢ 2^(-10k)` contain coordinates
`s₁, s₂` with `π₁ s₁ = π₂ s₂`. -/
theorem exists_consistent_pair_of_monotone_twoToTwo
    {n₁ n₂ t k : ℕ} (q : ℝ)
    (π₁ : Fin n₁ → Fin t) (π₂ : Fin n₂ → Fin t)
    (hπ₁ : ∀ g, (Finset.univ.filter (fun s => π₁ s = g)).card = 2)
    (hπ₂ : ∀ g, (Finset.univ.filter (fun s => π₂ s = g)).card = 2)
    (F₁ : Finset (Boolean.BooleanCube n₁))
    (F₂ : Finset (Boolean.BooleanCube n₂))
    (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂))
    (hJ₁card : J₁.card ≤ k) (hJ₂card : J₂.card ≤ k)
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ 1 - 1 / Real.sqrt 2)
    (hk : 2 ≤ k)
    (hmono₁ : RussoMargulis.monotoneFamily F₁)
    (hmono₂ : RussoMargulis.monotoneFamily F₂)
    (hthreshold₁ :
      (cubeThresholdFamily n₁ J₁ q F₁ (3 / 4 : ℝ)).Nonempty)
    (hthreshold₂ :
      (cubeThresholdFamily n₂ J₂ q F₂ (3 / 4 : ℝ)).Nonempty)
    (hcross : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂,
      ∃ s₁, f₁ s₁ = true ∧ ∃ s₂, f₂ s₂ = true ∧ π₁ s₁ = π₂ s₂) :
    ∃ s₁ ∈ extendedJunta n₁ q F₁ J₁ ((2 : ℝ) ^ (10 * k))⁻¹,
      ∃ s₂ ∈ extendedJunta n₂ q F₂ J₂ ((2 : ℝ) ^ (10 * k))⁻¹,
        π₁ s₁ = π₂ s₂ := by
  classical
  have hcrossSupport : ∀ f₁ ∈ F₁, ∀ f₂ ∈ F₂,
      ¬ Disjoint (Finset.image π₁ (assignmentSupport f₁))
        (Finset.image π₂ (assignmentSupport f₂)) := by
    intro f₁ hf₁ f₂ hf₂ hdisj
    obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ := hcross f₁ hf₁ f₂ hf₂
    apply Finset.disjoint_left.1 hdisj
    · exact Finset.mem_image.mpr ⟨s₁,
        (mem_assignmentSupport_iff f₁ s₁).2 hs₁, rfl⟩
    · exact Finset.mem_image.mpr ⟨s₂,
        (mem_assignmentSupport_iff f₂ s₂).2 hs₂, heq.symm⟩
  by_contra hnot
  have hdisj : Disjoint
      (Finset.image π₁
        (extendedJunta n₁ q F₁ J₁ ((2 : ℝ) ^ (10 * k))⁻¹))
      (Finset.image π₂
        (extendedJunta n₂ q F₂ J₂ ((2 : ℝ) ^ (10 * k))⁻¹)) := by
    apply Finset.disjoint_left.2
    intro g hg₁ hg₂
    obtain ⟨s₁, hs₁, hπ₁s₁⟩ := Finset.mem_image.mp hg₁
    obtain ⟨s₂, hs₂, hπ₂s₂⟩ := Finset.mem_image.mp hg₂
    apply hnot
    exact ⟨s₁, hs₁, s₂, hs₂, hπ₁s₁.trans hπ₂s₂.symm⟩
  have hJ₁EJ₁ : J₁ ⊆
      extendedJunta n₁ q F₁ J₁ ((2 : ℝ) ^ (10 * k))⁻¹ := by
    intro s hs
    exact Finset.mem_union.mpr (Or.inl hs)
  have hJ₂EJ₂ : J₂ ⊆
      extendedJunta n₂ q F₂ J₂ ((2 : ℝ) ^ (10 * k))⁻¹ := by
    intro s hs
    exact Finset.mem_union.mpr (Or.inl hs)
  obtain ⟨aJ₁, hsource₁⟩ :=
    exists_thresholdTrace_extensionMass_ge_three_quarter n₁ J₁ q F₁
      hthreshold₁
  obtain ⟨aJ₂, hsource₂⟩ :=
    exists_thresholdTrace_extensionMass_ge_three_quarter n₂ J₂ q F₂
      hthreshold₂
  have hleft : Disjoint
      (Finset.image π₁
        (extendedJunta n₁ q F₁ J₁ ((2 : ℝ) ^ (10 * k))⁻¹))
      (Finset.image π₂ J₂) := by
    apply Finset.disjoint_left.2
    intro g hg₁ hg₂
    exact Finset.disjoint_left.1 hdisj hg₁
      ((Finset.image_subset_image hJ₂EJ₂) hg₂)
  have hright : Disjoint
      (Finset.image π₁ J₁)
      (Finset.image π₂
        (extendedJunta n₂ q F₂ J₂ ((2 : ℝ) ^ (10 * k))⁻¹)) := by
    apply Finset.disjoint_left.2
    intro g hg₁ hg₂
    exact Finset.disjoint_left.1 hdisj
      ((Finset.image_subset_image hJ₁EJ₁) hg₁) hg₂
  have hmass₁ := left_residualFamily_mass_gt_half q π₁ π₂ hπ₁ F₁
    J₁ J₂ aJ₁ hJ₁card hJ₂card hq_lower hq_upper hk hmono₁ hsource₁ hleft
  have hmass₂ := right_residualFamily_mass_gt_half q π₁ π₂ hπ₂ F₂
    J₁ J₂ aJ₂ hJ₁card hJ₂card hq_lower hq_upper hk hmono₂ hsource₂ hright
  let pSet₁ : Finset (Fin n₁) := paperP π₁ J₁
  let pSet₂ : Finset (Fin n₂) := paperP π₂ J₂
  let dSet₁ : Finset (Fin n₁) := paperDLeft π₁ π₂ J₁ J₂
  let dSet₂ : Finset (Fin n₂) := paperDRight π₁ π₂ J₁ J₂
  let hJP₁ : J₁ ⊆ pSet₁ := by
    simpa [pSet₁] using subset_paperP π₁ J₁
  let hJP₂ : J₂ ⊆ pSet₂ := by
    simpa [pSet₂] using subset_paperP π₂ J₂
  let H : Finset (Fin t) := paperH π₁ π₂ J₁ J₂
  let e₁ := fullThreeFinEquivOnOutside n₁ J₁ pSet₁ dSet₁ hJP₁
  let e₂ := fullThreeFinEquivOnOutside n₂ J₂ pSet₂ dSet₂ hJP₂
  let aOld₁ := fullOldAssignment n₁ J₁ pSet₁ dSet₁ hJP₁ aJ₁
  let aOld₂ := fullOldAssignment n₂ J₂ pSet₂ dSet₂ hJP₂ aJ₂
  let b₁ := productFixedAssignment e₁ aOld₁ (fun _ => false)
  let b₂ := productFixedAssignment e₂ aOld₂ (fun _ => false)
  let R₁ := residualFamily dSet₁ b₁ F₁
  let R₂ := residualFamily dSet₂ b₂ F₂
  have hD₁ : ∀ s, s ∈ dSet₁ ↔ π₁ s ∈ H := by
    simpa [dSet₁, H] using paperDLeft_mem_iff π₁ π₂ J₁ J₂
  have hD₂ : ∀ s, s ∈ dSet₂ ↔ π₂ s ∈ H := by
    simpa [dSet₂, H] using paperDRight_mem_iff π₁ π₂ J₁ J₂
  have hmass₁' : (1 : ℝ) / 2 <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) R₁ := by
    simpa [R₁, dSet₁, b₁, e₁, aOld₁, pSet₁] using hmass₁
  have hmass₂' : (1 : ℝ) / 2 <
      generalFamilyWeight (1 - 1 / Real.sqrt 2) R₂ := by
    simpa [R₂, dSet₂, b₂, e₂, aOld₂, pSet₂] using hmass₂
  obtain ⟨f₁, hf₁, f₂, hf₂, hproj⟩ :=
    aux_2_of_restricted_twoToOne π₁ π₂ hπ₁ hπ₂ dSet₁ dSet₂ H
      hD₁ hD₂ R₁ R₂ hmass₁' hmass₂'
  have hfixed := fixedAssignment_support_disjoint π₁ π₂ J₁ J₂
    (extendedJunta n₁ q F₁ J₁ ((2 : ℝ) ^ (10 * k))⁻¹)
    (extendedJunta n₂ q F₂ J₂ ((2 : ℝ) ^ (10 * k))⁻¹)
    hJ₁EJ₁ hJ₂EJ₂ hdisj aJ₁ aJ₂ dSet₁ dSet₂ hJP₁ hJP₂ aOld₁ aOld₂
    (by simp [aOld₁, pSet₁, dSet₁])
    (by simp [aOld₂, pSet₂, dSet₂])
  have hresdisj := residual_support_disjoint_of_restricted
    π₁ π₂ dSet₁ dSet₂ H hD₁ hD₂ b₁ b₂ f₁ f₂ hfixed hproj
  have hfull₁ : residualAssignment dSet₁ b₁ f₁ ∈ F₁ := by
    have hf : f₁ ∈ residualFamily dSet₁ b₁ F₁ := by
      simpa [R₁] using hf₁
    exact (Finset.mem_filter.mp hf).2
  have hfull₂ : residualAssignment dSet₂ b₂ f₂ ∈ F₂ := by
    have hf : f₂ ∈ residualFamily dSet₂ b₂ F₂ := by
      simpa [R₂] using hf₂
    exact (Finset.mem_filter.mp hf).2
  exact hcrossSupport _ hfull₁ _ hfull₂ hresdisj

end
end ConstraintAssembly
end UniqueGames.KMS
