import Slice.Fourier.Monomial.IndicatorEval

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Lexicographic order on fixed-size subsets

The lexicographic order `finsetLexLt` on finsets (compare the increasingly sorted lists), for
triangular arguments about functions on the slice. The file proves that
it is a well-founded strict order, that a `d`-subset `I` is the lex-least `d`-subset of any slice
`I ∪ extras` whose extras all exceed `I` (`lex_min_of_large_extra`) and the lex-greatest when the
extras all lie below `I` (`lex_max_of_small_extra`), and constructs such slices
(`exists_slice_with_large_extra`, `exists_slice_with_large_extra_numbered`,
`sliceWithLargestExtras`).
-/

/-- Lexicographic order on finsets: `I <_lex J` iff the increasingly sorted list of `I` is
lexicographically smaller than that of `J`. -/
def finsetLexLt {α : Type*} [LinearOrder α] (I J : Finset α) : Prop :=
  List.Lex (· < ·) (I.sort (· ≤ ·)) (J.sort (· ≤ ·))

/-- Given `List.Lex (· < ·) l₁ l₂` for equal-length lists, extract the first differing position. -/
lemma List.Lex.exists_first_diff_of_eq_length {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, List.Lex (· < ·) l₁ l₂ → l₁.length = l₂.length →
    ∃ p, p < l₁.length ∧ p < l₂.length ∧
      (∀ q, q < p → l₁[q]? = l₂[q]?) ∧
      l₁[p]? < l₂[p]?
  | [], _, .nil, hlen => by simp at hlen
  | a₁ :: l₁', a₂ :: l₂', .rel hab, _ => by
    refine ⟨0, by simp, by simp, ?_, ?_⟩
    · intro q hq; omega
    · simp [hab]
  | a :: l₁', .(a) :: l₂', .cons htail, hlen => by
    have hlen' : l₁'.length = l₂'.length := by simp at hlen; exact hlen
    obtain ⟨p, hp₁, hp₂, h_agree, h_diff⟩ := List.Lex.exists_first_diff_of_eq_length htail hlen'
    refine ⟨p + 1, by simp; omega, by simp; omega, ?_, ?_⟩
    · intro q hq_lt
      cases q with
      | zero => rfl
      | succ q' =>
        simp only [List.getElem?_cons_succ]
        exact h_agree q' (by omega)
    · simp only [List.getElem?_cons_succ]
      exact h_diff

/-- If every element of `I` is `≤ m-k+d-1`, some slice `S ⊇ I` has all elements of `S \ I`
above every element of `I`: there are `m - 1 - max I ≥ k - d` elements above `max I`. -/
lemma exists_slice_with_large_extra (m k d : ℕ) (_hk : 0 < k) (hkm : k < m) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d)
    (hI_max_small : ∀ x ∈ I, x.val ≤ m - k + d - 1) :
    ∃ S : Slice m k, I ⊆ S.val ∧ (∀ x ∈ S.val \ I, ∀ y ∈ I, y < x) := by
  classical
  -- `d = 0`: any slice works.
  by_cases hd0 : d = 0
  · subst hd0
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI
    have h_bound : k ≤ Fintype.card (Fin m) := by simp; omega
    obtain ⟨S_val, _, hS_card⟩ := Finset.exists_subset_card_eq h_bound
    refine ⟨⟨S_val, hS_card⟩, ?_, ?_⟩
    · simp [hI_empty]
    · intro x _ y hy; simp [hI_empty] at hy

  -- `d ≥ 1`: take `k - d` elements above `max I`.
  push Not at hd0
  have hI_nonempty : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h_empty
    rw [h_empty, Finset.card_empty] at hI
    exact hd0 hI.symm

  let maxI := I.max' hI_nonempty

  have h_maxI_bound : maxI.val ≤ m - k + d - 1 := hI_max_small maxI (I.max'_mem hI_nonempty)

  let above_maxI := (Finset.univ : Finset (Fin m)).filter (fun x => maxI < x)

  have h_above_card : above_maxI.card = m - 1 - maxI.val := by
    have h_eq : above_maxI = Finset.Ioi maxI := by
      ext x
      simp only [above_maxI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    rw [h_eq, Fin.card_Ioi]

  -- There are `m - 1 - max I ≥ k - d` elements above `max I`.
  have h_enough : k - d ≤ above_maxI.card := by
    rw [h_above_card]
    omega

  obtain ⟨extra, h_extra_sub, h_extra_card⟩ := Finset.exists_subset_card_eq h_enough

  let S_val := I ∪ extra

  have h_disj : Disjoint I extra := by
    rw [Finset.disjoint_left]
    intro a ha ha_extra
    have h_a_above : a ∈ above_maxI := h_extra_sub ha_extra
    simp only [above_maxI, Finset.mem_filter] at h_a_above
    have h_a_gt : maxI < a := h_a_above.2
    have h_a_le : a ≤ maxI := I.le_max' a ha
    exact not_lt.mpr h_a_le h_a_gt

  have hS_card : S_val.card = k := by
    rw [Finset.card_union_of_disjoint h_disj, hI, h_extra_card]
    omega

  let S : Slice m k := ⟨S_val, hS_card⟩

  refine ⟨S, ?_, ?_⟩
  · exact Finset.subset_union_left
  · intro x hx y hy
    simp only [Finset.mem_sdiff] at hx
    obtain ⟨hx_in, hx_not_I⟩ := hx
    have hx_union : x ∈ I ∪ extra := hx_in
    rw [Finset.mem_union] at hx_union
    rcases hx_union with hx_I | hx_extra
    · exact (hx_not_I hx_I).elim
    · have h_x_above : x ∈ above_maxI := h_extra_sub hx_extra
      simp only [above_maxI, Finset.mem_filter] at h_x_above
      have h_x_gt_maxI : maxI < x := h_x_above.2
      have h_y_le_maxI : y ≤ maxI := I.le_max' y hy
      exact lt_of_le_of_lt h_y_le_maxI h_x_gt_maxI

/-- If every element of `I` is `≤ m-k+d-1`, the slice `S = I ∪ {m-k+d, ..., m-1}` contains `I`
and every element of `S \ I` is `≥ m-k+d`. -/
lemma exists_slice_with_large_extra_numbered (m k d : ℕ) (_hk : 0 < k) (hkm : k < m) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d)
    (hI_max_small : ∀ x ∈ I, x.val ≤ m - k + d - 1) :
    ∃ S : Slice m k, I ⊆ S.val ∧ (∀ x ∈ S.val, x ∉ I → x.val ≥ m - k + d) := by
  classical
  -- `d = k`: the slice is `I`.
  by_cases hdk : d = k
  · have hI_slice : I.card = k := by rw [hI, hdk]
    refine ⟨⟨I, hI_slice⟩, Finset.Subset.refl I, ?_⟩
    intro x hx hx_not_I
    exact (hx_not_I hx).elim

  have hd_lt_k : d < k := Nat.lt_of_le_of_ne hd hdk

  -- The extras are `{m-k+d, ..., m-1}`, a set of `k - d` elements disjoint from `I`.
  let extra := (Finset.univ : Finset (Fin m)).filter (fun x => x.val ≥ m - k + d)

  have h_extra_card : extra.card = k - d := by
    have h_bound : m - k + d < m := by omega
    have h_eq : extra = Finset.Ici ⟨m - k + d, h_bound⟩ := by
      ext x
      simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      constructor
      · intro hx
        exact Fin.mk_le_mk.mpr hx
      · intro hx
        exact Fin.mk_le_mk.mp hx
    rw [h_eq, Fin.card_Ici]
    simp only
    omega

  have h_disj : Disjoint I extra := by
    rw [Finset.disjoint_left]
    intro a ha ha_extra
    simp only [extra, Finset.mem_filter] at ha_extra
    have h_a_ge := ha_extra.2
    have h_a_le := hI_max_small a ha
    omega

  let S_val := I ∪ extra

  have hS_card : S_val.card = k := by
    rw [Finset.card_union_of_disjoint h_disj, hI, h_extra_card]
    omega

  let S : Slice m k := ⟨S_val, hS_card⟩

  refine ⟨S, ?_, ?_⟩
  · exact Finset.subset_union_left
  · intro x hx hx_not_I
    have hx_union : x ∈ I ∪ extra := hx
    rw [Finset.mem_union] at hx_union
    rcases hx_union with hx_I | hx_extra
    · exact (hx_not_I hx_I).elim
    · simp only [extra, Finset.mem_filter] at hx_extra
      exact hx_extra.2


/-- If `S ⊇ I, J` is a slice whose elements outside `I` all exceed every element of `I`, and
`J ≠ I` has the same size as `I`, then `I <_lex J`. So `I` is the lex-least `d`-subset of `S`. -/
lemma lex_min_of_large_extra {m k d : ℕ} (I J : Finset (Fin m))
    (S : Slice m k)
    (hI_card : I.card = d) (hJ_card : J.card = d)
    (_hI_sub : I ⊆ S.val) (hJ_sub : J ⊆ S.val)
    (h_extra_large : ∀ x ∈ S.val \ I, ∀ y ∈ I, y < x)
    (hIJ : I ≠ J) :
    finsetLexLt I J := by

  have hJ_diff : ∃ j, j ∈ J ∧ j ∉ I := by
    by_contra h
    push Not at h
    have : J ⊆ I := h
    have h_eq := Finset.eq_of_subset_of_card_le this (by simp [hI_card, hJ_card])
    exact hIJ h_eq.symm

  obtain ⟨j, hj_in_J, hj_not_in_I⟩ := hJ_diff

  have hj_in_extra : j ∈ S.val \ I := Finset.mem_sdiff.mpr ⟨hJ_sub hj_in_J, hj_not_in_I⟩

  have hj_large : ∀ y ∈ I, y < j := fun y hy => h_extra_large j hj_in_extra y hy

  unfold finsetLexLt


  let Is := I.sort (· ≤ ·)
  let Js := J.sort (· ≤ ·)

  have hIs_len : Is.length = d := by simp [Is, Finset.length_sort, hI_card]
  have hJs_len : Js.length = d := by simp [Js, Finset.length_sort, hJ_card]

  have hIJ_lists : Is ≠ Js := by
    intro h_eq
    have h_mem : ∀ a, a ∈ I ↔ a ∈ J := by
      intro a
      simp only [← Finset.mem_sort (α := Fin m) (r := (· ≤ ·))]
      simp only [Is, Js] at h_eq
      rw [h_eq]
    have : I = J := Finset.ext fun a => h_mem a
    exact hIJ this

  -- Suppose instead `J <_lex I`, and let `p` be the first position where the sorted lists differ,
  -- with entries `j' < i'`. Then `j' ∉ I`, so `j'` is an extra and exceeds `i' ∈ I`, a
  -- contradiction.
  by_contra h_not_lex


  have h_trichotomy := lt_trichotomy Is Js
  rcases h_trichotomy with h_lt | h_eq | h_gt
  · simp only [Is, Js] at h_lt
    exact h_not_lex h_lt
  · simp only [Is, Js] at h_eq
    exact hIJ_lists h_eq
  · simp only [Is, Js] at h_gt

    exfalso

    have hlen_eq : Js.length = Is.length := by simp [Is, Js, hIs_len, hJs_len]
    obtain ⟨p, hp_Js, hp_Is, h_agree_opt, h_diff_opt⟩ :=
      List.Lex.exists_first_diff_of_eq_length h_gt hlen_eq

    have hJs_p : Js[p]? = some (Js[p]'hp_Js) := List.getElem?_eq_getElem hp_Js
    have hIs_p : Is[p]? = some (Is[p]'hp_Is) := List.getElem?_eq_getElem hp_Is
    rw [hJs_p, hIs_p] at h_diff_opt
    simp only [Option.some_lt_some] at h_diff_opt

    let j' := Js[p]'hp_Js
    let i' := Is[p]'hp_Is

    have hj'_lt_i' : j' < i' := h_diff_opt

    have hj'_in_J : j' ∈ J := by
      have : j' ∈ Js := List.getElem_mem hp_Js
      simp only [Js] at this
      exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mp this

    have hi'_in_I : i' ∈ I := by
      have : i' ∈ Is := List.getElem_mem hp_Is
      simp only [Is] at this
      exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mp this

    -- `j' ∉ I`: otherwise it occurs in `I`'s list before position `p`, where the lists agree, and
    have hj'_not_in_I : j' ∉ I := by
      intro hj'_in_I
      -- `J`'s list would contain it twice.
      have hj'_in_Is : j' ∈ Is := by
        simp only [Is]
        exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mpr hj'_in_I
      obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hj'_in_Is
      have h_Is_q : Is[q] = j' := hq_eq

      have hq_lt_p : q < p := by
        by_contra h_not
        push Not at h_not
        have h_sorted := Finset.pairwise_sort (α := Fin m) (r := (· ≤ ·)) I
        have h_ge : Is.get ⟨p, hp_Is⟩ ≤ Is.get ⟨q, hq_lt⟩ :=
          List.Pairwise.rel_get_of_le h_sorted h_not
        simp only [List.get_eq_getElem, h_Is_q] at h_ge
        exact not_lt.mpr h_ge hj'_lt_i'

      have h_eq_q_opt := h_agree_opt q hq_lt_p
      have hq_lt_Js : q < Js.length := by omega
      have hJs_q : Js[q]? = some Js[q] := List.getElem?_eq_getElem hq_lt_Js
      have hIs_q : Is[q]? = some Is[q] := List.getElem?_eq_getElem hq_lt
      rw [hJs_q, hIs_q] at h_eq_q_opt
      simp only [Option.some.injEq] at h_eq_q_opt
      rw [h_Is_q] at h_eq_q_opt
      have h_Js_q_eq_p : Js[q] = Js[p] := h_eq_q_opt

      have h_Js_nodup : Js.Nodup := Finset.sort_nodup (α := Fin m) (r := (· ≤ ·)) J

      have hqp : q ≠ p := by omega

      have h_q_eq_p : q = p := h_Js_nodup.getElem_inj_iff.mp h_Js_q_eq_p
      exact hqp h_q_eq_p

    -- So `j'` is an extra and exceeds `i' ∈ I`.
    have hj'_in_extra : j' ∈ S.val \ I := Finset.mem_sdiff.mpr ⟨hJ_sub hj'_in_J, hj'_not_in_I⟩

    have hj'_gt_all_I : ∀ y ∈ I, y < j' := fun y hy => h_extra_large j' hj'_in_extra y hy

    have hj'_gt_i' : i' < j' := hj'_gt_all_I i' hi'_in_I

    exact not_lt.mpr (le_of_lt hj'_gt_i') hj'_lt_i'

/-- If `S ⊇ I, J` is a slice whose elements outside `I` all lie below every element of `I`, and
`J ≠ I` has the same size as `I`, then `J <_lex I`. So `I` is the lex-greatest `d`-subset of `S`;
this is the dual of `lex_min_of_large_extra`. -/
lemma lex_max_of_small_extra {m k d : ℕ} (I J : Finset (Fin m))
    (S : Slice m k)
    (hI_card : I.card = d) (hJ_card : J.card = d)
    (_hI_sub : I ⊆ S.val) (hJ_sub : J ⊆ S.val)
    (h_extra_small : ∀ x ∈ S.val \ I, ∀ y ∈ I, x < y)
    (hIJ : I ≠ J) :
    finsetLexLt J I := by

  have hJ_diff : ∃ j, j ∈ J ∧ j ∉ I := by
    by_contra h
    push Not at h
    have : J ⊆ I := h
    have h_eq := Finset.eq_of_subset_of_card_le this (by simp [hI_card, hJ_card])
    exact hIJ h_eq.symm

  obtain ⟨j, hj_in_J, hj_not_in_I⟩ := hJ_diff

  have hj_in_extra : j ∈ S.val \ I := Finset.mem_sdiff.mpr ⟨hJ_sub hj_in_J, hj_not_in_I⟩

  have hj_small : ∀ y ∈ I, j < y := fun y hy => h_extra_small j hj_in_extra y hy

  unfold finsetLexLt

  let Is := I.sort (· ≤ ·)
  let Js := J.sort (· ≤ ·)

  have hIs_len : Is.length = d := by simp [Is, Finset.length_sort, hI_card]
  have hJs_len : Js.length = d := by simp [Js, Finset.length_sort, hJ_card]

  have hIJ_lists : Is ≠ Js := by
    intro h_eq
    have h_mem : ∀ a, a ∈ I ↔ a ∈ J := by
      intro a
      simp only [← Finset.mem_sort (α := Fin m) (r := (· ≤ ·))]
      simp only [Is, Js] at h_eq
      rw [h_eq]
    have : I = J := Finset.ext fun a => h_mem a
    exact hIJ this

  -- Suppose instead `I <_lex J`, with first differing position `p` and entries `i' < j'`.
  by_contra h_not_lex

  have h_trichotomy := lt_trichotomy Js Is
  rcases h_trichotomy with h_lt | h_eq | h_gt
  · simp only [Is, Js] at h_lt
    exact h_not_lex h_lt
  · simp only [Is, Js] at h_eq
    exact hIJ_lists h_eq.symm
  · simp only [Is, Js] at h_gt

    exfalso

    have hlen_eq : Is.length = Js.length := by simp [Is, Js, hIs_len, hJs_len]
    obtain ⟨p, hp_Is, hp_Js, h_agree_opt, h_diff_opt⟩ :=
      List.Lex.exists_first_diff_of_eq_length h_gt hlen_eq

    have hIs_p : Is[p]? = some (Is[p]'hp_Is) := List.getElem?_eq_getElem hp_Is
    have hJs_p : Js[p]? = some (Js[p]'hp_Js) := List.getElem?_eq_getElem hp_Js
    rw [hIs_p, hJs_p] at h_diff_opt
    simp only [Option.some_lt_some] at h_diff_opt

    let i' := Is[p]'hp_Is
    let j' := Js[p]'hp_Js

    have hi'_lt_j' : i' < j' := h_diff_opt

    have hi'_in_I : i' ∈ I := by
      have : i' ∈ Is := List.getElem_mem hp_Is
      simp only [Is] at this
      exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mp this

    have hj'_in_J : j' ∈ J := by
      have : j' ∈ Js := List.getElem_mem hp_Js
      simp only [Js] at this
      exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mp this

    have hi'_not_in_J : i' ∉ J := by
      intro hi'_in_J
      have hi'_in_Js : i' ∈ Js := by
        simp only [Js]
        exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mpr hi'_in_J
      obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hi'_in_Js
      have h_Js_q : Js[q] = i' := hq_eq

      have hq_lt_p : q < p := by
        by_contra h_not
        push Not at h_not
        have h_sorted_pw : Js.Pairwise (· ≤ ·) := Finset.pairwise_sort (α := Fin m) (r := (· ≤ ·)) J
        have h_ge : Js.get ⟨p, hp_Js⟩ ≤ Js.get ⟨q, hq_lt⟩ :=
          List.Pairwise.rel_get_of_le h_sorted_pw h_not
        simp only [List.get_eq_getElem, h_Js_q] at h_ge
        exact not_lt.mpr h_ge hi'_lt_j'

      have h_eq_q_opt := h_agree_opt q hq_lt_p
      have hq_lt_Is : q < Is.length := by omega
      have hIs_q : Is[q]? = some Is[q] := List.getElem?_eq_getElem hq_lt_Is
      have hJs_q' : Js[q]? = some Js[q] := List.getElem?_eq_getElem hq_lt
      rw [hIs_q, hJs_q'] at h_eq_q_opt
      simp only [Option.some.injEq] at h_eq_q_opt
      rw [h_Js_q] at h_eq_q_opt
      have h_Is_q_eq_p : Is[q] = Is[p] := h_eq_q_opt

      have h_Is_nodup : Is.Nodup := Finset.sort_nodup (α := Fin m) (r := (· ≤ ·)) I
      have hqp : q ≠ p := by omega
      have h_q_eq_p : q = p := h_Is_nodup.getElem_inj_iff.mp h_Is_q_eq_p
      exact hqp h_q_eq_p


    -- An element `j ∈ J \ I` lies below every element of `I`. It cannot occur in `J`'s list before
    obtain ⟨q_j, hq_j_lt, hq_j_eq⟩ := List.getElem_of_mem (by
      simp only [Js]
      exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mpr hj_in_J : j ∈ Js)

    -- position `p`, where the lists agree with `I`'s, so `j ≥ j' > i' > j`.
    have hj_lt_i' : j < i' := hj_small i' hi'_in_I

    have hq_j_ge_p : q_j ≥ p := by
      by_contra h_not
      push Not at h_not
      have h_eq := h_agree_opt q_j h_not
      have hq_j_lt_Is : q_j < Is.length := by omega
      have hIs_qj : Is[q_j]? = some Is[q_j] := List.getElem?_eq_getElem hq_j_lt_Is
      have hJs_qj : Js[q_j]? = some Js[q_j] := List.getElem?_eq_getElem hq_j_lt
      rw [hIs_qj, hJs_qj] at h_eq
      simp only [Option.some.injEq] at h_eq
      have hIs_qj_in_I : Is[q_j] ∈ I := by
        have : Is[q_j] ∈ Is := List.getElem_mem hq_j_lt_Is
        simp only [Is] at this
        exact (Finset.mem_sort (α := Fin m) (r := (· ≤ ·))).mp this
      rw [h_eq, hq_j_eq] at hIs_qj_in_I
      exact hj_not_in_I hIs_qj_in_I

    have h_sorted_Js_pw : Js.Pairwise (· ≤ ·) := Finset.pairwise_sort (α := Fin m) (r := (· ≤ ·)) J
    have hj_ge_j' : j' ≤ j := by
      have h_le : Js.get ⟨p, hp_Js⟩ ≤ Js.get ⟨q_j, hq_j_lt⟩ :=
        List.Pairwise.rel_get_of_le h_sorted_Js_pw hq_j_ge_p
      simp only [List.get_eq_getElem, hq_j_eq] at h_le
      exact h_le

    have : j < j := lt_of_lt_of_le (lt_trans hj_lt_i' hi'_lt_j') hj_ge_j'
    exact lt_irrefl j this

/-! ### Properties of finsetLexLt

These lemmas establish that `finsetLexLt` behaves like a strict order on Finsets,
which is needed for the triangular matrix arguments in linear independence proofs. -/

/-- finsetLexLt is irreflexive: no Finset is lex-less than itself. -/
lemma finsetLexLt_irrefl {α : Type*} [LinearOrder α] (I : Finset α) : ¬finsetLexLt I I := by
  unfold finsetLexLt
  exact List.lt_irrefl _

/-- finsetLexLt is asymmetric: if I <_lex J then not J <_lex I. -/
lemma finsetLexLt_asymm {α : Type*} [LinearOrder α] {I J : Finset α}
    (h : finsetLexLt I J) : ¬finsetLexLt J I := by
  unfold finsetLexLt at h ⊢
  exact List.lt_asymm h

/-- finsetLexLt is transitive. -/
lemma finsetLexLt_trans {α : Type*} [LinearOrder α] {I J K : Finset α}
    (h1 : finsetLexLt I J) (h2 : finsetLexLt J K) : finsetLexLt I K := by
  unfold finsetLexLt at h1 h2 ⊢
  exact List.lt_trans h1 h2

/-- Trichotomy for `finsetLexLt`: `I <_lex J`, `I = J`, or `J <_lex I`. -/
lemma finsetLexLt_trichotomous {α : Type*} [LinearOrder α] (I J : Finset α) :
    finsetLexLt I J ∨ I = J ∨ finsetLexLt J I := by
  unfold finsetLexLt
  rcases lt_trichotomy (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) with h | h | h
  · exact Or.inl h
  · have hI : ↑(I.sort (· ≤ ·)) = I.val := I.sort_eq (· ≤ ·)
    have hJ : ↑(J.sort (· ≤ ·)) = J.val := J.sort_eq (· ≤ ·)
    rw [h] at hI
    have : I.val = J.val := by rw [← hI, hJ]
    exact Or.inr (Or.inl (Finset.val_inj.mp this))
  · exact Or.inr (Or.inr h)

/-- Distinct finsets are comparable: `I <_lex J` or `J <_lex I`. -/
lemma finsetLexLt_or_gt_of_ne {α : Type*} [LinearOrder α] {I J : Finset α}
    (hne : I ≠ J) : finsetLexLt I J ∨ finsetLexLt J I := by
  rcases finsetLexLt_trichotomous I J with h | h | h
  · exact Or.inl h
  · exact (hne h).elim
  · exact Or.inr h

/-- If `I <_lex J` for `d`-subsets `I, J`, some `i ∈ I \ J` is smaller than every element of
`J \ I`: take the entry of `I`'s sorted list at the first position where the lists differ. -/
lemma finsetLexLt_witness {m d : ℕ} {I J : Finset (Fin m)} (hI : I.card = d) (hJ : J.card = d)
    (hIJ : finsetLexLt I J) :
    ∃ i, i ∈ I ∧ i ∉ J ∧ (∀ j ∈ J \ I, i < j) := by
  have h_len : (I.sort (· ≤ ·)).length = (J.sort (· ≤ ·)).length := by
    simp [Finset.length_sort, hI, hJ]
  unfold finsetLexLt at hIJ
  obtain ⟨p, hp_lt_I, hp_lt_J, h_agree, h_diff⟩ :=
    List.Lex.exists_first_diff_of_eq_length hIJ h_len
  have hI_p : (I.sort (· ≤ ·))[p]? = some ((I.sort (· ≤ ·))[p]) :=
    List.getElem?_eq_getElem hp_lt_I
  have hJ_p : (J.sort (· ≤ ·))[p]? = some ((J.sort (· ≤ ·))[p]) :=
    List.getElem?_eq_getElem hp_lt_J
  let i := (I.sort (· ≤ ·))[p]
  let j := (J.sort (· ≤ ·))[p]
  have h_i_lt_j : i < j := by
    rw [hI_p, hJ_p] at h_diff
    exact h_diff
  have hi_in_I : i ∈ I := by
    have h := List.getElem_mem (l := I.sort (· ≤ ·)) hp_lt_I
    rw [← Finset.mem_sort (α := Fin m) (r := (· ≤ ·))]
    exact h
  -- `i ∉ J`: it would occur in `J`'s list before position `p`, where the lists agree, so `I`'s
  -- list would contain `i` twice.
  have hi_not_in_J : i ∉ J := by
    intro hi_in_J
    have h_sort_J := Finset.mem_sort (s := J) (r := (· ≤ ·)) (a := i)
    rw [← h_sort_J] at hi_in_J
    obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hi_in_J
    have hq_lt_p : q < p := by
      by_contra h_ge
      push Not at h_ge
      have h_mono := Finset.pairwise_sort J (· ≤ ·)
      have : j ≤ (J.sort (· ≤ ·))[q] := List.Pairwise.rel_get_of_le h_mono (by omega)
      rw [hq_eq] at this
      exact not_lt.mpr this h_i_lt_j
    have h_q_agree := h_agree q hq_lt_p
    have hJ_q : (J.sort (· ≤ ·))[q]? = some (J.sort (· ≤ ·))[q] :=
      List.getElem?_eq_getElem hq_lt
    rw [hJ_q, hq_eq] at h_q_agree
    have hq_lt_I : q < (I.sort (· ≤ ·)).length := Nat.lt_trans hq_lt_p hp_lt_I
    have hI_q : (I.sort (· ≤ ·))[q]? = some (I.sort (· ≤ ·))[q] :=
      List.getElem?_eq_getElem hq_lt_I
    rw [hI_q] at h_q_agree
    simp only [Option.some.injEq] at h_q_agree
    have h_I_sorted := Finset.pairwise_sort I (· ≤ ·)
    have h_q_le_p : (I.sort (· ≤ ·))[q] ≤ (I.sort (· ≤ ·))[p] :=
      List.Pairwise.rel_get_of_lt h_I_sorted hq_lt_p
    rw [h_q_agree] at h_q_le_p
    have h_strict : (I.sort (· ≤ ·))[q] < (I.sort (· ≤ ·))[p] := by
      have h_nodup := Finset.sort_nodup I (· ≤ ·)
      have h_strict_sorted := (h_I_sorted.sortedLE.sortedLT_of_nodup h_nodup).pairwise
      exact h_strict_sorted.rel_get_of_lt hq_lt_p
    rw [h_q_agree] at h_strict
    exact lt_irrefl i h_strict
  -- Every `j' ∈ J \ I` occurs at a position `≥ p` in `J`'s list, so `j' ≥ j > i`.
  have hi_small : ∀ j' ∈ J \ I, i < j' := by
    intro j' hj'
    rw [Finset.mem_sdiff] at hj'
    obtain ⟨hj'_in_J, hj'_not_in_I⟩ := hj'
    have h_sort_J := Finset.mem_sort (s := J) (r := (· ≤ ·)) (a := j')
    rw [← h_sort_J] at hj'_in_J
    obtain ⟨q', hq'_lt, hq'_eq⟩ := List.getElem_of_mem hj'_in_J
    have hq'_ge_p : q' ≥ p := by
      by_contra h_lt
      push Not at h_lt
      have h_agree_q' := h_agree q' h_lt
      have hq'_lt_I : q' < (I.sort (· ≤ ·)).length := Nat.lt_trans h_lt hp_lt_I
      have hI_q' : (I.sort (· ≤ ·))[q']? = some (I.sort (· ≤ ·))[q'] :=
        List.getElem?_eq_getElem hq'_lt_I
      have hJ_q' : (J.sort (· ≤ ·))[q']? = some (J.sort (· ≤ ·))[q'] :=
        List.getElem?_eq_getElem hq'_lt
      rw [hI_q', hJ_q', hq'_eq] at h_agree_q'
      simp only [Option.some.injEq] at h_agree_q'
      have hj'_in_I : j' ∈ I := by
        have hmem := List.getElem_mem (l := I.sort (· ≤ ·)) hq'_lt_I
        rw [h_agree_q'] at hmem
        rw [Finset.mem_sort] at hmem
        exact hmem
      exact hj'_not_in_I hj'_in_I
    have h_J_sorted := Finset.pairwise_sort J (· ≤ ·)
    have hj_le_j' : j ≤ j' := by
      rw [← hq'_eq]
      exact List.Pairwise.rel_get_of_le h_J_sorted hq'_ge_p
    exact lt_of_lt_of_le h_i_lt_j hj_le_j'
  exact ⟨i, hi_in_I, hi_not_in_J, hi_small⟩

/-- The slice obtained from a `d`-subset `I` (`d ≤ k ≤ m`) by adding the `k - d` largest elements
of `Fin m` not in `I`. -/
noncomputable def sliceWithLargestExtras (m k d : ℕ) (I : Finset (Fin m)) (hI : I.card = d)
    (hdk : d ≤ k) (hkm : k ≤ m) : Slice m k :=
  let complement := (Finset.univ : Finset (Fin m)).filter (· ∉ I)
  let h_comp_card : complement.card = m - d := by
    simp only [complement, Finset.filter_not]
    have h_eq : Finset.univ \ Finset.filter (Membership.mem I) Finset.univ = Finset.univ \ I := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [h_eq]
    have h_sub : I ⊆ Finset.univ := Finset.subset_univ I
    rw [Finset.card_sdiff_of_subset h_sub, Finset.card_univ, Fintype.card_fin, hI]
  let h_need : k - d ≤ complement.card := by omega
  -- Take the largest k-d elements from the complement
  let comp_sorted := complement.sort (· ≤ ·)
  let extras_list := comp_sorted.drop (comp_sorted.length - (k - d))
  let extras := extras_list.toFinset
  let h_extras_sub : extras ⊆ complement := by
    intro x hx
    simp only [extras, extras_list, List.mem_toFinset] at hx
    have : x ∈ comp_sorted := List.mem_of_mem_drop hx
    rw [Finset.mem_sort] at this
    exact this
  let h_extras_card : extras.card = k - d := by
    simp only [extras, extras_list]
    rw [List.toFinset_card_of_nodup]
    · rw [List.length_drop]
      simp only [comp_sorted, Finset.length_sort, h_comp_card]
      omega
    · exact (Finset.sort_nodup _ _).sublist (List.drop_sublist _ _)
  let h_disj : Disjoint I extras := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [← hab] at hb
    have hb' := h_extras_sub hb
    simp only [complement, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
    exact hb' ha
  let h_card : (I ∪ extras).card = k := by
    rw [Finset.card_union_of_disjoint h_disj, hI, h_extras_card]; omega
  ⟨I ∪ extras, h_card⟩

/-- `finsetLexLt` is well-founded on finsets of a finite linear order: it is an irreflexive
transitive relation on a finite type. -/
lemma finsetLexLt_wf {α : Type*} [LinearOrder α] [Finite α] :
    WellFounded (finsetLexLt : Finset α → Finset α → Prop) := by
  have : Fintype α := Fintype.ofFinite α
  have : Finite (Finset α) := Finite.of_fintype _
  have : Std.Irrefl (finsetLexLt : Finset α → Finset α → Prop) :=
    ⟨fun I => finsetLexLt_irrefl I⟩
  have : IsTrans (Finset α) finsetLexLt :=
    ⟨fun _ _ _ => finsetLexLt_trans⟩
  exact Finite.wellFounded_of_trans_of_irrefl (finsetLexLt : Finset α → Finset α → Prop)


end Slice.Fourier
