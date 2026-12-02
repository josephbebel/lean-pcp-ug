import Invariance.FKMW.Applications.Dichotomy
import Slice.Harmonic.Extension.Filtration
import Slice.Johnson.Spectrum

/-!
# Restriction of slice functions to a cylinder `{S : S ∩ J = x}`

For `J ⊆ [n]` and `x ⊆ J`, the cylinder `{S ∈ ([n] choose r) : S ∩ J = x}` is in bijection with the
slice `([n] \ J choose r - |x|)`, and `([n] \ J)` is identified with `Fin (n - |J|)` by a fixed
embedding `compEmb J`.  The restriction `restrictFn J x f` is the function `g_x` of the proof of
Theorem 8.5 (Kindler–Safra on the slice) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle
on the slice*. The file compares norms and pairwise influences of `g_x` with those of `f`
(`normSq_restrict_le`, `pairwise_restrict_le`) and shows that restriction preserves degree at most
`k` (`hasDegreeAtMost_restrict`).
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

section Restrict

variable {n r : ℕ}

lemma card_compl_subtype (J : Finset (Fin n)) :
    Fintype.card {i : Fin n // i ∉ J} = n - J.card := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- The embedding of `Fin (n - |J|)` onto the complement of `J`. -/
def compEmb (J : Finset (Fin n)) : Fin (n - J.card) ↪ Fin n :=
  ((Fintype.equivFinOfCardEq (card_compl_subtype J)).symm.toEmbedding).trans
    (Function.Embedding.subtype _)

lemma compEmb_not_mem (J : Finset (Fin n)) (i : Fin (n - J.card)) : compEmb J i ∉ J := by
  classical
  exact ((Fintype.equivFinOfCardEq (card_compl_subtype J)).symm i).2

lemma exists_compEmb_eq (J : Finset (Fin n)) (a : Fin n) (ha : a ∉ J) :
    ∃ i, compEmb J i = a := by
  classical
  refine ⟨Fintype.equivFinOfCardEq (card_compl_subtype J) ⟨a, ha⟩, ?_⟩
  simp [compEmb]

/-- The lift of `T ⊆ [n - |J|]` to `x ∪ e(T) ⊆ [n]`. -/
def liftFinset (J x : Finset (Fin n)) (T : Finset (Fin (n - J.card))) : Finset (Fin n) :=
  x ∪ T.map (compEmb J)

lemma liftFinset_inter (J x : Finset (Fin n)) (hx : x ⊆ J) (T : Finset (Fin (n - J.card))) :
    liftFinset J x T ∩ J = x := by
  classical
  have h1 : T.map (compEmb J) ∩ J = ∅ := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_map, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, _, rfl⟩
    exact compEmb_not_mem J i
  rw [liftFinset, Finset.union_inter_distrib_right, h1, Finset.inter_eq_left.2 hx,
    Finset.union_empty]

lemma card_liftFinset (J x : Finset (Fin n)) (hx : x ⊆ J) (T : Finset (Fin (n - J.card))) :
    (liftFinset J x T).card = x.card + T.card := by
  classical
  have h1 : Disjoint x (T.map (compEmb J)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hb
    exact compEmb_not_mem J i (hx ha)
  rw [liftFinset, Finset.card_union_of_disjoint h1, Finset.card_map]

/-- The cylinder `{S : S ∩ J = x}`. -/
def fiber (r : ℕ) (J x : Finset (Fin n)) : Finset (Slice n r) :=
  Finset.univ.filter fun S => S.1 ∩ J = x

/-- Lift of a subslice to the cylinder. -/
def cylLift (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (T : Slice (n - J.card) (r - x.card)) : Slice n r :=
  ⟨liftFinset J x T.1, by rw [card_liftFinset J x hx, T.2]; omega⟩

/-- Restriction of `f` to the cylinder, as a function on the subslice. -/
def restrictFn (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r) (f : Slice n r → ℝ) :
    Slice (n - J.card) (r - x.card) → ℝ :=
  fun T => f (cylLift J x hx hxr T)

lemma liftSlice_mem_fiber (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (T : Slice (n - J.card) (r - x.card)) : cylLift J x hx hxr T ∈ fiber r J x := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, cylLift]
  exact liftFinset_inter J x hx _

/-- Sums over the cylinder are sums over the subslice. -/
lemma sum_lift (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r) (q : Slice n r → ℝ) :
    ∑ T : Slice (n - J.card) (r - x.card), q (cylLift J x hx hxr T) =
      ∑ S ∈ fiber r J x, q S := by
  classical
  refine Finset.sum_bij (fun T _ => cylLift J x hx hxr T)
    (fun T _ => liftSlice_mem_fiber J x hx hxr T) ?_ ?_ (fun T _ => rfl)
  · intro T1 _ T2 _ h
    have h1 : liftFinset J x T1.1 = liftFinset J x T2.1 := congrArg Subtype.val h
    have key : ∀ T : Finset (Fin (n - J.card)),
        T.map (compEmb J) = liftFinset J x T \ J := by
      intro T
      ext a
      simp only [liftFinset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Or.inr ⟨i, hi, rfl⟩, compEmb_not_mem J i⟩
      · rintro ⟨h | h, hJ⟩
        · exact absurd (hx h) hJ
        · exact h
    apply Subtype.ext
    apply Finset.map_injective (compEmb J)
    rw [key, key, h1]
  · intro S hS
    have hS' : S.1 ∩ J = x := by simpa [fiber] using hS
    set T0 : Finset (Fin (n - J.card)) := Finset.univ.filter fun a => compEmb J a ∈ S.1 with hT0
    have hlift : liftFinset J x T0 = S.1 := by
      ext a
      simp only [liftFinset, Finset.mem_union, Finset.mem_map, hT0, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨i, hi, rfl⟩)
        · have : a ∈ S.1 ∩ J := by rw [hS']; exact h
          exact (Finset.mem_inter.1 this).1
        · exact hi
      · intro ha
        by_cases haJ : a ∈ J
        · left
          rw [← hS']
          exact Finset.mem_inter.2 ⟨ha, haJ⟩
        · right
          obtain ⟨i, hi⟩ := exists_compEmb_eq J a haJ
          exact ⟨i, by rw [hi]; exact ha, hi⟩
    have hcard : T0.card = r - x.card := by
      have := card_liftFinset J x hx T0
      rw [hlift, S.2] at this
      omega
    refine ⟨⟨T0, hcard⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    exact hlift

lemma card_fiber (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r) :
    ((fiber r J x).card : ℝ) = (Nat.choose (n - J.card) (r - x.card) : ℝ) := by
  have := sum_lift J x hx hxr (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Slice.card] at this
  exact this.symm

lemma lift_swap (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (i j : Fin (n - J.card)) (T : Slice (n - J.card) (r - x.card)) :
    cylLift J x hx hxr ((Equiv.swap i j) • T) =
      (Equiv.swap (compEmb J i) (compEmb J j)) • cylLift J x hx hxr T := by
  classical
  apply Subtype.ext
  ext a
  simp only [smul_eq_permOnSlice, cylLift, liftFinset, Finset.mem_union, Finset.mem_map,
    permOnSlice_mem, Equiv.swap_inv]
  by_cases haJ : a ∈ J
  · have hfix : Equiv.swap (compEmb J i) (compEmb J j) a = a := by
      apply Equiv.swap_apply_of_ne_of_ne
      · rintro rfl; exact compEmb_not_mem J i haJ
      · rintro rfl; exact compEmb_not_mem J j haJ
    rw [hfix]
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact absurd haJ (compEmb_not_mem J b)
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact absurd haJ (compEmb_not_mem J b)
  · obtain ⟨c, rfl⟩ := exists_compEmb_eq J a haJ
    have hsw : Equiv.swap (compEmb J i) (compEmb J j) (compEmb J c) =
        compEmb J (Equiv.swap i j c) :=
      (compEmb J).injective.swap_apply i j c
    rw [hsw]
    constructor
    · rintro (h | ⟨b, hb, hbc⟩)
      · exact absurd (hx h) haJ
      · have : b = c := (compEmb J).injective hbc
        subst this
        exact Or.inr ⟨_, hb, rfl⟩
    · rintro (h | ⟨b, hb, hbc⟩)
      · exact absurd (hx h) (compEmb_not_mem J _)
      · have : b = Equiv.swap i j c := (compEmb J).injective hbc
        subst this
        exact Or.inr ⟨c, hb, rfl⟩

lemma card_mul_avg {α : Type*} [Fintype α] (q : α → ℝ) :
    (Fintype.card α : ℝ) * avg q = ∑ a, q a := by
  classical
  unfold avg
  by_cases h : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.1 h
    simp
  · have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

lemma card_slice_real (n r : ℕ) : (Fintype.card (Slice n r) : ℝ) = (Nat.choose n r : ℝ) := by
  rw [Slice.card]

lemma sum_fiber_le_sum (J x : Finset (Fin n)) (q : Slice n r → ℝ) (hq : ∀ S, 0 ≤ q S) :
    ∑ S ∈ fiber r J x, q S ≤ ∑ S, q S :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun S _ _ => hq S)

/-- Pairwise influences of a restriction, weighted by slice sizes:
`C(n-|J|, r-|x|) · Inf_{ij}[g_x] ≤ C(n,r) · Inf_{e(i) e(j)}[f]`, with `e = compEmb J`. -/
lemma pairwise_restrict_le (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (f : Slice n r → ℝ) (i j : Fin (n - J.card)) :
    (Nat.choose (n - J.card) (r - x.card) : ℝ) *
        pairwiseSliceInfluence (restrictFn J x hx hxr f) i j ≤
      (Nat.choose n r : ℝ) * pairwiseSliceInfluence f (compEmb J i) (compEmb J j) := by
  classical
  rw [pairwise_eq_permDiff, pairwise_eq_permDiff, permDiff, permDiff,
    ← card_slice_real, ← card_slice_real n r, card_mul_avg, card_mul_avg]
  have h1 : ∑ T : Slice (n - J.card) (r - x.card),
      ((restrictFn J x hx hxr f) T - (restrictFn J x hx hxr f) ((Equiv.swap i j) • T)) ^ 2 =
      ∑ S ∈ fiber r J x,
        (f S - f ((Equiv.swap (compEmb J i) (compEmb J j)) • S)) ^ 2 := by
    rw [← sum_lift J x hx hxr (fun S => (f S - f ((Equiv.swap (compEmb J i) (compEmb J j)) • S)) ^ 2)]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [restrictFn, lift_swap]
  rw [h1]
  exact sum_fiber_le_sum J x _ fun S => sq_nonneg _

/-- Norms of a restriction, weighted by slice sizes:
`C(n-|J|, r-|x|) · ‖g_x‖² ≤ C(n,r) · ‖q‖²`, where `g_x` is the restriction
`restrictFn J x hx hxr q`. -/
lemma normSq_restrict_le (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (q : Slice n r → ℝ) :
    (Nat.choose (n - J.card) (r - x.card) : ℝ) * sliceNormSq (restrictFn J x hx hxr q) ≤
      (Nat.choose n r : ℝ) * sliceNormSq q := by
  classical
  rw [sliceNormSq, sliceNormSq, ← card_slice_real, ← card_slice_real n r, card_mul_avg, card_mul_avg]
  have h1 : ∑ T : Slice (n - J.card) (r - x.card), (restrictFn J x hx hxr q T) ^ 2 =
      ∑ S ∈ fiber r J x, (q S) ^ 2 :=
    sum_lift J x hx hxr (fun S => (q S) ^ 2)
  rw [h1]
  exact sum_fiber_le_sum J x _ fun S => sq_nonneg _

/-! ### Degree is preserved by restriction -/

/-- Pull back a set along `compEmb J`. -/
def compPre (J : Finset (Fin n)) (I : Finset (Fin n)) : Finset (Fin (n - J.card)) :=
  Finset.univ.filter fun c => compEmb J c ∈ I

lemma card_compPre_le (J I : Finset (Fin n)) : (compPre J I).card ≤ I.card := by
  classical
  calc (compPre J I).card = ((compPre J I).map (compEmb J)).card := (Finset.card_map _).symm
    _ ≤ I.card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simpa [compPre] using hc

lemma restrict_indicatorMonomial (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (I : Finset (Fin n)) :
    restrictFn J x hx hxr (indicatorMonomial (m := n) (k := r) I) =
      (if I ∩ J ⊆ x then (1 : ℝ) else 0) •
        indicatorMonomial (m := n - J.card) (k := r - x.card) (compPre J I) := by
  classical
  funext T
  simp only [restrictFn, indicatorMonomial, cylLift, liftFinset, Pi.smul_apply, smul_eq_mul]
  have hiff : I ⊆ x ∪ T.1.map (compEmb J) ↔ (I ∩ J ⊆ x ∧ compPre J I ⊆ T.1) := by
    constructor
    · intro h
      constructor
      · intro i hi
        have hiI := (Finset.mem_inter.1 hi).1
        have hiJ := (Finset.mem_inter.1 hi).2
        rcases Finset.mem_union.1 (h hiI) with h1 | h1
        · exact h1
        · obtain ⟨c, _, rfl⟩ := Finset.mem_map.1 h1
          exact absurd hiJ (compEmb_not_mem J c)
      · intro c hc
        have hcI : compEmb J c ∈ I := by simpa [compPre] using hc
        rcases Finset.mem_union.1 (h hcI) with h1 | h1
        · exact absurd (hx h1) (compEmb_not_mem J c)
        · obtain ⟨c', hc', hcc⟩ := Finset.mem_map.1 h1
          have : c' = c := (compEmb J).injective hcc
          subst this
          exact hc'
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiJ : i ∈ J
      · exact Finset.mem_union_left _ (h1 (Finset.mem_inter.2 ⟨hi, hiJ⟩))
      · obtain ⟨c, rfl⟩ := exists_compEmb_eq J i hiJ
        exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨c, h2 (by simpa [compPre] using hi), rfl⟩)
  by_cases h1 : I ∩ J ⊆ x
  · by_cases h2 : compPre J I ⊆ T.1
    · simp [hiff, h1, h2]
    · simp [hiff, h1, h2]
  · simp [hiff, h1]

/-- Restriction as a linear map. -/
def restrictLin (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r) :
    (Slice n r → ℝ) →ₗ[ℝ] (Slice (n - J.card) (r - x.card) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (cylLift J x hx hxr)

lemma restrictLin_apply (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (f : Slice n r → ℝ) : restrictLin J x hx hxr f = restrictFn J x hx hxr f := rfl

lemma restrict_mem_polyFilt (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r) (d : ℕ)
    (F : Slice n r → ℝ) (hF : F ∈ _root_.Slice.Fourier.polyFilt n r d) :
    restrictFn J x hx hxr F ∈ _root_.Slice.Fourier.polyFilt (n - J.card) (r - x.card) d := by
  classical
  rw [_root_.Slice.polyFilt_eq_indicatorSpanLe] at hF ⊢
  have hmap : Submodule.map (restrictLin J x hx hxr) (indicatorSpanLe n r d) ≤
      indicatorSpanLe (n - J.card) (r - x.card) d := by
    rw [_root_.Slice.indicatorSpanLe, Submodule.map_span, Submodule.span_le]
    rintro g ⟨f, ⟨I, hI, rfl⟩, rfl⟩
    rw [restrictLin_apply, restrict_indicatorMonomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨compPre J I, ?_, rfl⟩)
    exact (card_compPre_le J I).trans hI
  exact hmap ⟨F, hF, rfl⟩

lemma mem_polyFilt_of_hasDegreeAtMost (hr : 0 < r) (hrn : r < n) {k : ℕ} {F : Slice n r → ℝ}
    (hF : HasDegreeAtMost k F) : F ∈ _root_.Slice.Fourier.polyFilt n r k := by
  classical
  haveI : Nonempty (Slice n r) := by
    obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := r) (by simp; omega)
    exact ⟨⟨t, ht⟩⟩
  have hdec := degreeProj_sum_eq (n := n) (r := r) hr hrn F
  have hmem : ∀ d ∈ Finset.range (maxDeg n r + 1),
      degreeProj (m := n) (k := r) d F ∈ _root_.Slice.Fourier.polyFilt n r k := by
    intro d hd
    by_cases hdk : d ≤ k
    · have hdm : d ≤ maxDeg n r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      have h1 := degreeProj_mem_Edeg hr hrn d hdm F
      rw [Edeg_eq_polyLayer n r d hr hrn hdm] at h1
      exact (_root_.Slice.Fourier.polyFilt_le_of_le n r hdk) (polyLayer_le_polyFilt n r d h1)
    · rw [hF d (by omega)]
      exact Submodule.zero_mem _
  have hsum : F = ∑ d ∈ Finset.range (maxDeg n r + 1), degreeProj (m := n) (k := r) d F := by
    funext S
    rw [Finset.sum_apply]
    exact (congrFun hdec S).symm
  rw [hsum]
  exact Submodule.sum_mem _ hmem

/-- A degree-`≤ k` function restricts to a degree-`≤ k` function on the subslice. -/
lemma hasDegreeAtMost_restrict (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (hr : 0 < r) (hrn : r < n) (hr' : 0 < r - x.card) (hrn' : r - x.card < n - J.card)
    {k : ℕ} {F : Slice n r → ℝ} (hF : HasDegreeAtMost k F) :
    HasDegreeAtMost k (restrictFn J x hx hxr F) := by
  intro s hs
  exact degreeProj_eq_zero_of_mem_polyFilt_of_gt hr' hrn' _
    (restrict_mem_polyFilt J x hx hxr k F (mem_polyFilt_of_hasDegreeAtMost hr hrn hF)) hs

end Restrict

end

end Applications

end

end Invariance.FKMW
