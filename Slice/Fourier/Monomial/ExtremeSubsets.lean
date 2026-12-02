import Slice.Fourier.Monomial.Coefficients

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Extreme subsets

Combinatorics of `d`-subsets of `Fin m` for triangular (lexicographic) arguments about
monomials on the slice `Slice m k`.

A `d`-subset `I` can be placed in a slice in two ways that make it extremal in lexicographic
order:
- **Large extras**: if every element of `I` is `≤ m-k+d-1`, then `I` is the lex-least
  `d`-subset of the slice `I ∪ {large extras}`.
- **Small extras**: if `min I ≥ k-d`, then `I` is the lex-greatest `d`-subset of the slice
  `I ∪ {small extras}`.

A `d`-subset is *extreme* (`isExtremeSubset`) if neither condition holds, i.e. it has an element
`< k-d` and an element `≥ m-k+d`. This file proves basic facts about extreme subsets, splits a
subset into its small, middle and large parts (`smallPart`, `middlePart`, `largePart`), and
defines the well-founded order `extremeSignatureOrder` on `d`-subsets.
-/

/-- A `d`-subset `I` is extreme if it satisfies neither the large-extras nor the small-extras
condition: it has an element `≥ m-k+d` and its minimum is `< k-d`. -/
def isExtremeSubset (m k d : ℕ) (I : Finset (Fin m)) : Prop :=
  ¬satisfiesLargeExtras m k d I ∧ ¬satisfiesSmallExtras m k d I

/-! ### Small and large elements of extreme subsets

An extreme subset contains an element of the small range `{0, ..., k-d-1}` and an element of the
large range `{m-k+d, ..., m-1}`.
-/

/-- An extreme subset has an element `x > m-k+d-1`, i.e. `x ≥ m-k+d`. -/
lemma extreme_has_large_element {m k d : ℕ} {I : Finset (Fin m)}
    (hI_extreme : isExtremeSubset m k d I) :
    ∃ x ∈ I, x.val > m - k + d - 1 := by
  unfold isExtremeSubset satisfiesLargeExtras at hI_extreme
  push Not at hI_extreme
  exact hI_extreme.1

/-- An extreme subset fails the small extras condition. -/
lemma extreme_fails_small_extras {m k d : ℕ} {I : Finset (Fin m)}
    (hI_extreme : isExtremeSubset m k d I) :
    ¬satisfiesSmallExtras m k d I :=
  hI_extreme.2

/-- A nonempty extreme subset has minimum element `< k-d`. -/
lemma extreme_has_small_element {m k d : ℕ} {I : Finset (Fin m)}
    (hI_extreme : isExtremeSubset m k d I) (hI_nonempty : I.Nonempty) :
    (I.min' hI_nonempty).val < k - d := by
  have h_not_small := extreme_fails_small_extras hI_extreme
  unfold satisfiesSmallExtras at h_not_small
  push Not at h_not_small
  obtain ⟨_, h_lt⟩ := h_not_small
  exact h_lt

/-- A middle subset is not extreme: it satisfies both the large- and small-extras conditions. -/
lemma middle_not_extreme {m k d : ℕ} {I : Finset (Fin m)}
    (hI_middle : isMiddleSubset m k d I) : ¬isExtremeSubset m k d I := by
  intro hI_extreme
  have h_large := middle_satisfies_large hI_middle
  exact hI_extreme.1 h_large

/-- If `m ≥ 2k - d`, there is a `d`-subset contained in the middle range
`{k-d, ..., m-k+d-1}`, namely `{k-d, ..., k-1}`. -/
lemma exists_nonextreme_when_middle_large {m k d : ℕ} (hkm : k < m)
    (hd : d ≤ min k (m - k)) (h_middle_large : m ≥ 2 * k - d) :
    ∃ I : Finset (Fin m), I.card = d ∧ isMiddleSubset m k d I := by
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  have hdmk : d ≤ m - k := le_trans hd (Nat.min_le_right k (m - k))


  -- `I = {k-d, ..., k-1}`.
  let I : Finset (Fin m) := Finset.filter (fun x : Fin m => k - d ≤ x.val ∧ x.val < k) Finset.univ

  have hI_card : I.card = d := by
    have h_bij : I.card = (Finset.Ico (k - d) k).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_Ico.mpr hx
      · intro x₁ _ x₂ _ heq
        exact Fin.ext heq
      · intro y hy
        rw [Finset.mem_Ico] at hy
        have hy_lt : y < m := by omega
        refine ⟨⟨y, hy_lt⟩, ?_, rfl⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hy
    rw [h_bij, Nat.card_Ico]
    omega

  have hI_middle : isMiddleSubset m k d I := by
    intro x hx
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    constructor
    · exact hx.1
    · -- x < k ≤ m - k + d - 1 + 1 = m - k + d, so x ≤ m - k + d - 1
      omega

  exact ⟨I, hI_card, hI_middle⟩

/-- If `m ≥ 2k - d`, some `d`-subset of `Fin m` is not extreme. -/
lemma not_all_extreme {m k d : ℕ} (hkm : k < m) (hd : d ≤ min k (m - k))
    (h_middle_large : m ≥ 2 * k - d) :
    ∃ I : Finset (Fin m), I.card = d ∧ ¬isExtremeSubset m k d I := by
  obtain ⟨I, hI_card, hI_middle⟩ := exists_nonextreme_when_middle_large hkm hd h_middle_large
  exact ⟨I, hI_card, middle_not_extreme hI_middle⟩

/-- A nonempty extreme subset is not contained in a slice whose elements all lie in the middle
range `{k-d, ..., m-k+d-1}`, since its minimum is `< k-d`. -/
lemma extreme_not_in_pure_middle_slice {m k d : ℕ}
    (S : Slice m k) (hS_middle : ∀ x ∈ S.val, k - d ≤ x.val ∧ x.val ≤ m - k + d - 1)
    (J : Finset (Fin m)) (hJ_extreme : isExtremeSubset m k d J)
    (hJ_nonempty : J.Nonempty) :
    ¬(J ⊆ S.val) := by
  intro hJ_sub
  have hJ_small := extreme_has_small_element hJ_extreme hJ_nonempty
  have hmin_in_S := hJ_sub (J.min'_mem hJ_nonempty)
  have hmin_middle := hS_middle _ hmin_in_S
  omega

/-- For distinct `d`-subsets `I ≠ J` with `d ≤ min(k, m-k)`, some slice `S` contains `I` but not
`J`.

Pick `j ∈ J \ I`. If `m - k ≥ 2`, `exists_slice_extending_subset` gives a slice containing `I`
and avoiding `j`; if `m - k = 1`, take `S = Fin m \ {j}`. -/
lemma can_exclude_one_element {m k d : ℕ} (hk : 0 < k) (hkm : k < m) (hd : d ≤ min k (m - k))
    (I J : {I : Finset (Fin m) // I.card = d}) (hIJ : I ≠ J) :
    ∃ S : Slice m k, I.val ⊆ S.val ∧ ¬(J.val ⊆ S.val) := by
  classical
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  have hdmk : d ≤ m - k := le_trans hd (Nat.min_le_right k (m - k))

  -- Since I ≠ J and |I| = |J| = d, ∃ j ∈ J \ I
  have h_exists_diff : ∃ j, j ∈ J.val ∧ j ∉ I.val := by
    by_contra h_all
    push Not at h_all
    have hJI_sub : J.val ⊆ I.val := h_all
    have hJI_eq : J.val = I.val := Finset.eq_of_subset_of_card_le hJI_sub (by simp [J.prop, I.prop])
    exact hIJ (Subtype.ext hJI_eq.symm)

  obtain ⟨j, hj_in_J, hj_not_in_I⟩ := h_exists_diff

  by_cases hmk : m - k ≥ 2
  · -- `m - k ≥ 2`: avoid the set `{j}`.
    let bad : Finset (Fin m) := {j}
    have h_bad_card : bad.card < m - k := by
      simp only [bad, Finset.card_singleton]
      omega
    have h_bad_disj : Disjoint I.val bad := by
      rw [Finset.disjoint_singleton_right]
      exact hj_not_in_I

    obtain ⟨S, hI_sub, hS_bad⟩ := exists_slice_extending_subset m k d hk hkm hdk
      I.val I.prop bad h_bad_card h_bad_disj

    refine ⟨S, hI_sub, ?_⟩
    intro hJ_sub
    have hj_in_S := hJ_sub hj_in_J
    have hj_in_bad : j ∈ bad := Finset.mem_singleton_self j
    exact Finset.disjoint_left.mp hS_bad hj_in_S hj_in_bad

  · -- `m - k = 1`: take `S = Fin m \ {j}`, which contains `I` and not `J`.
    push Not at hmk
    have hmk_eq : m - k = 1 := by omega
    have hk_eq : k = m - 1 := by omega

    let S_set : Finset (Fin m) := Finset.univ.erase j
    have hS_card : S_set.card = k := by
      simp only [S_set, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega

    let S : Slice m k := ⟨S_set, hS_card⟩
    refine ⟨S, ?_, ?_⟩
    · -- I ⊆ S: since j ∉ I, all elements of I are in Finset.univ \ {j}
      intro x hx
      simp only [S, S_set, Finset.mem_erase, Finset.mem_univ, and_true]
      intro hxj
      rw [hxj] at hx
      exact hj_not_in_I hx
    · -- J ⊄ S: since j ∈ J but j ∉ S
      intro hJ_sub
      have hj_in_S := hJ_sub hj_in_J
      simp only [S, S_set, Finset.mem_erase, ne_eq, not_true_eq_false, Finset.mem_univ,
        and_true] at hj_in_S

/-- If `min I ≥ k - d`, some slice `S ⊇ I` has all its other elements below `min I`, so that
`I` is the lex-greatest `d`-subset of `S`. This is `exists_slice_with_small_extra`. -/
lemma exists_slice_lex_max_for_positive_min {m k d : ℕ} (hk : 0 < k) (hkm : k < m)
    (hd : d ≤ min k (m - k))
    (I : Finset (Fin m)) (hI_card : I.card = d)
    (hI_nonempty : I.Nonempty)
    (_h_min_pos : (I.min' hI_nonempty).val > 0)
    (h_min_large : (I.min' hI_nonempty).val ≥ k - d) :
    ∃ S : Slice m k, I ⊆ S.val ∧ (∀ x ∈ S.val \ I, x < I.min' hI_nonempty) := by
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  obtain ⟨S, hI_sub, h_extra⟩ := exists_slice_with_small_extra m k d hk hkm hdk I hI_card
    (fun _ => h_min_large)
  refine ⟨S, hI_sub, fun x hx => ?_⟩
  have h_min_mem : I.min' hI_nonempty ∈ I := Finset.min'_mem I hI_nonempty
  exact h_extra x hx (I.min' hI_nonempty) h_min_mem

/-! ### Small, middle and large parts

A `d`-subset `K` splits into three disjoint parts:
- `K_S = K ∩ [0, k-d-1]` (small elements), nonempty when `K` is extreme,
- `K_M = K ∩ [k-d, m-k+d-1]` (middle elements),
- `K_L = K ∩ [m-k+d, m-1]` (large elements), nonempty when `K` is extreme.

The order `extremeSignatureOrder` compares `|K_L|`, then `|K_S|`, then `K` lexicographically.
-/

/-- The small part of `I`: its elements `< k - d`. -/
def smallPart (m k d : ℕ) (I : Finset (Fin m)) : Finset (Fin m) :=
  I.filter (fun x => x.val < k - d)

/-- The large part of `I`: its elements `≥ m - k + d`. -/
def largePart (m k d : ℕ) (I : Finset (Fin m)) : Finset (Fin m) :=
  I.filter (fun x => x.val ≥ m - k + d)

/-- The middle part of `I`: its elements `x` with `k - d ≤ x < m - k + d`. -/
def middlePart (m k d : ℕ) (I : Finset (Fin m)) : Finset (Fin m) :=
  I.filter (fun x => k - d ≤ x.val ∧ x.val < m - k + d)

/-- An extreme subset has nonempty small part; `extreme_has_large_part` gives the large part. -/
lemma extreme_has_small_part {m k d : ℕ} (I : Finset (Fin m))
    (hI_extreme : isExtremeSubset m k d I) :
    (smallPart m k d I).Nonempty := by
  simp only [isExtremeSubset, satisfiesSmallExtras, not_forall, not_le] at hI_extreme
  obtain ⟨hI_nonempty, hI_min_small⟩ := hI_extreme.2
  refine ⟨I.min' hI_nonempty, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, hI_min_small⟩⟩

lemma extreme_has_large_part {m k d : ℕ} (I : Finset (Fin m))
    (hI_extreme : isExtremeSubset m k d I) :
    (largePart m k d I).Nonempty := by
  simp only [isExtremeSubset, satisfiesLargeExtras, not_forall, not_le] at hI_extreme
  obtain ⟨x, hx_in_I, hx_large⟩ := hI_extreme.1
  refine ⟨x, Finset.mem_filter.mpr ⟨hx_in_I, ?_⟩⟩
  omega

/-- A subset is the disjoint union of its small, middle, and large parts. -/
lemma subset_eq_union_parts {m k d : ℕ} (I : Finset (Fin m)) :
    I = smallPart m k d I ∪ middlePart m k d I ∪ largePart m k d I := by
  ext x
  simp only [Finset.mem_union, smallPart, middlePart, largePart, Finset.mem_filter]
  constructor
  · intro hx
    by_cases h1 : x.val < k - d
    · left; left; exact ⟨hx, h1⟩
    · by_cases h2 : x.val < m - k + d
      · left; right; exact ⟨hx, ⟨Nat.not_lt.mp h1, h2⟩⟩
      · right; exact ⟨hx, Nat.not_lt.mp h2⟩
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-- The small, middle, and large parts are pairwise disjoint. The hypothesis
`h_sep : k - d ≤ m - k + d` makes the small range `[0, k-d)` and the large range `[m-k+d, m)`
disjoint. -/
lemma parts_disjoint {m k d : ℕ} (h_sep : k - d ≤ m - k + d)
    (I : Finset (Fin m)) :
    Disjoint (smallPart m k d I) (middlePart m k d I) ∧
    Disjoint (smallPart m k d I) (largePart m k d I) ∧
    Disjoint (middlePart m k d I) (largePart m k d I) := by
  refine ⟨?_, ?_, ?_⟩
  · -- small ∩ middle = ∅
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [smallPart, middlePart, Finset.mem_filter] at hx1 hx2
    have h1 : x.val < k - d := hx1.2
    have h2 : k - d ≤ x.val := hx2.2.1
    omega
  · -- small ∩ large = ∅
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [smallPart, largePart, Finset.mem_filter] at hx1 hx2
    have h1 : x.val < k - d := hx1.2
    have h2 : x.val ≥ m - k + d := hx2.2
    omega
  · -- middle ∩ large = ∅
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [middlePart, largePart, Finset.mem_filter] at hx1 hx2
    have h1 : x.val < m - k + d := hx1.2.2
    have h2 : x.val ≥ m - k + d := hx2.2
    omega

/-- For `d = 2`, an extreme subset has empty middle part and small and large parts of size `1`. -/
lemma extreme_d2_no_middle {m k : ℕ} (hd2 : 2 ≤ min k (m - k)) (h_sep : k - 2 ≤ m - k + 2)
    (I : Finset (Fin m)) (hI_card : I.card = 2) (hI_extreme : isExtremeSubset m k 2 I) :
    middlePart m k 2 I = ∅ ∧
    (smallPart m k 2 I).card = 1 ∧
    (largePart m k 2 I).card = 1 := by
  have hdk : 2 ≤ k := le_trans hd2 (Nat.min_le_left k (m - k))
  have hdmk : 2 ≤ m - k := le_trans hd2 (Nat.min_le_right k (m - k))

  -- I = I_S ∪ I_M ∪ I_L with |I| = 2
  have h_union := subset_eq_union_parts (m := m) (k := k) (d := 2) I
  have h_disj := parts_disjoint h_sep I

  -- I_S and I_L are nonempty
  have hS_ne := extreme_has_small_part I hI_extreme
  have hL_ne := extreme_has_large_part I hI_extreme

  have hS_card_pos : 0 < (smallPart m k 2 I).card := Finset.card_pos.mpr hS_ne
  have hL_card_pos : 0 < (largePart m k 2 I).card := Finset.card_pos.mpr hL_ne

  -- |I| = |I_S| + |I_M| + |I_L| = 2
  have h_card_sum : (smallPart m k 2 I).card + (middlePart m k 2 I).card +
      (largePart m k 2 I).card = 2 := by
    have h1 : Disjoint (smallPart m k 2 I ∪ middlePart m k 2 I) (largePart m k 2 I) := by
      rw [Finset.disjoint_union_left]
      exact ⟨h_disj.2.1, h_disj.2.2⟩
    calc (smallPart m k 2 I).card + (middlePart m k 2 I).card + (largePart m k 2 I).card
        = (smallPart m k 2 I ∪ middlePart m k 2 I).card + (largePart m k 2 I).card := by
          rw [Finset.card_union_of_disjoint h_disj.1]
      _ = (smallPart m k 2 I ∪ middlePart m k 2 I ∪ largePart m k 2 I).card := by
          rw [Finset.card_union_of_disjoint h1]
      _ = I.card := by rw [← h_union]
      _ = 2 := hI_card

  -- Since |I_S| ≥ 1 and |I_L| ≥ 1 and sum = 2, we have |I_S| = |I_L| = 1 and |I_M| = 0
  have hS_card : (smallPart m k 2 I).card = 1 := by omega
  have hL_card : (largePart m k 2 I).card = 1 := by omega
  have hM_card : (middlePart m k 2 I).card = 0 := by omega

  exact ⟨Finset.card_eq_zero.mp hM_card, hS_card, hL_card⟩

/-- For d = 2, if two extreme subsets have the same small and large parts, they are equal. -/
lemma extreme_d2_eq_of_parts_eq {m k : ℕ} (hd2 : 2 ≤ min k (m - k)) (h_sep : k - 2 ≤ m - k + 2)
    (I J : Finset (Fin m)) (hI_card : I.card = 2) (hJ_card : J.card = 2)
    (hI_extreme : isExtremeSubset m k 2 I) (hJ_extreme : isExtremeSubset m k 2 J)
    (hS_eq : smallPart m k 2 I = smallPart m k 2 J)
    (hL_eq : largePart m k 2 I = largePart m k 2 J) :
    I = J := by
  have ⟨hI_M_empty, _, _⟩ := extreme_d2_no_middle hd2 h_sep I hI_card hI_extreme
  have ⟨hJ_M_empty, _, _⟩ := extreme_d2_no_middle hd2 h_sep J hJ_card hJ_extreme
  have hI_union := subset_eq_union_parts (m := m) (k := k) (d := 2) I
  have hJ_union := subset_eq_union_parts (m := m) (k := k) (d := 2) J
  conv at hI_union => rhs; rw [hI_M_empty]; simp only [Finset.union_empty]
  conv at hJ_union => rhs; rw [hJ_M_empty]; simp only [Finset.union_empty]
  rw [hI_union, hJ_union, hS_eq, hL_eq]

/-- The signature order on `d`-subsets: `K < J` if `|K_L| < |J_L|`, or `|K_L| = |J_L|` and
`|K_S| < |J_S|`, or both sizes agree and `K` is lexicographically smaller than `J`
(`finsetLexLt`). -/
def extremeSignatureOrder (m k d : ℕ) : {K : Finset (Fin m) // K.card = d} →
    {K : Finset (Fin m) // K.card = d} → Prop :=
  fun K J =>
    let K_L := largePart m k d K.val
    let K_S := smallPart m k d K.val
    let J_L := largePart m k d J.val
    let J_S := smallPart m k d J.val
    (K_L.card < J_L.card) ∨
    (K_L.card = J_L.card ∧ K_S.card < J_S.card) ∨
    (K_L.card = J_L.card ∧ K_S.card = J_S.card ∧ finsetLexLt K.val J.val)

/-- The signature order is well-founded: it is contained in the pullback of the lexicographic
order on `(|K_L|, |K_S|, K)`. -/
lemma extremeSignatureOrder_wf (m k d : ℕ) :
    WellFounded (extremeSignatureOrder m k d) := by

  have h_nat_wf : WellFounded (fun n m : ℕ => n < m) := Nat.lt_wfRel.wf
  have h_finset_wf : WellFounded (finsetLexLt : Finset (Fin m) → Finset (Fin m) → Prop) :=
    finsetLexLt_wf

  -- The nested `Prod.Lex` order on `ℕ × ℕ × Finset (Fin m)`.
  let innerRel : (ℕ × Finset (Fin m)) → (ℕ × Finset (Fin m)) → Prop :=
    Prod.Lex (fun n m => n < m) finsetLexLt
  let outerRel : (ℕ × ℕ × Finset (Fin m)) → (ℕ × ℕ × Finset (Fin m)) → Prop :=
    Prod.Lex (fun n m => n < m) innerRel

  have h_inner_wf : WellFounded innerRel := WellFounded.prod_lex h_nat_wf h_finset_wf
  have h_outer_wf : WellFounded outerRel := WellFounded.prod_lex h_nat_wf h_inner_wf

  let measure := fun (K : {K : Finset (Fin m) // K.card = d}) =>
    ((largePart m k d K.val).card, (smallPart m k d K.val).card, K.val)

  have h_sub : ∀ K J, extremeSignatureOrder m k d K J → outerRel (measure K) (measure J) := by
    intro K J h
    simp only [extremeSignatureOrder] at h
    rcases h with hL | ⟨hL, hS⟩ | ⟨hL, hS, hLex⟩
    · exact Prod.Lex.left _ _ hL
    · simp only [outerRel, innerRel, measure]
      rw [← hL]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ hS)
    · simp only [outerRel, innerRel, measure]
      rw [← hL]
      refine Prod.Lex.right _ ?_
      rw [← hS]
      exact Prod.Lex.right _ hLex

  exact Subrelation.wf (fun {x y} => h_sub x y) (InvImage.wf measure h_outer_wf)

/-- Let `I` be a middle `d`-subset and `S ⊇ I` a slice whose other elements are all
`≥ m-k+d`. Then no `d`-subset `J` with an element `< k-d` is contained in `S`. -/
lemma extreme_not_in_middle_slice {m k d : ℕ}
    (hd : d ≤ min k (m - k))
    (I : Finset (Fin m)) (hI_card : I.card = d) (hI_middle : isMiddleSubset m k d I)
    (J : Finset (Fin m)) (hJ_card : J.card = d)
    (hJ_small : ∃ x ∈ J, x.val < k - d)
    (S : Slice m k)
    (hS_extras_large : ∀ x ∈ S.val \ I, x.val ≥ m - k + d) :
    ¬(J ⊆ S.val) := by
  intro hJ_sub
  obtain ⟨x, hx_in_J, hx_small⟩ := hJ_small
  have hx_in_S := hJ_sub hx_in_J
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  have hdmk : d ≤ m - k := le_trans hd (Nat.min_le_right k (m - k))
  by_cases hx_in_I : x ∈ I
  · -- `x ∈ I` is impossible, since `I` is middle and `x < k - d`.
    have := (hI_middle x hx_in_I).1
    omega
  · -- Otherwise `x ∈ S \ I`, so `x ≥ m - k + d`.
    have hx_in_diff : x ∈ S.val \ I := Finset.mem_sdiff.mpr ⟨hx_in_S, hx_in_I⟩
    have hx_large := hS_extras_large x hx_in_diff
    -- This contradicts `x < k - d` when the middle range `[k-d, m-k+d-1]` containing `I` is
    -- nonempty; if `I = ∅` then `d = 0`, which `x ∈ J` rules out.
    have h_middle_size : m - k + d - 1 ≥ k - d ∨ I.card = 0 := by
      by_cases hI_ne : I.Nonempty
      · left
        obtain ⟨y, hy⟩ := hI_ne
        have hy_bounds := hI_middle y hy
        omega
      · right
        simp only [Finset.not_nonempty_iff_eq_empty] at hI_ne
        simp [hI_ne]
    cases h_middle_size with
    | inl h_range =>
      omega
    | inr h_empty =>
      rw [h_empty] at hI_card
      have hJ_ne : J.Nonempty := ⟨x, hx_in_J⟩
      have hd_pos : d ≥ 1 := by
        have := Finset.card_pos.mpr hJ_ne
        omega
      omega

/-- For distinct `d`-subsets `I ≠ J`, some `i ∈ I` is not in `J`. -/
lemma indicatorMonomial_not_in_different_monomial {m d : ℕ}
    (I J : {I : Finset (Fin m) // I.card = d}) (hIJ : I ≠ J) :
    ∃ i ∈ I.val, i ∉ J.val := by
  by_contra h_all
  push Not at h_all
  have hIJ_sub : I.val ⊆ J.val := h_all
  have hIJ_eq : I.val = J.val := Finset.eq_of_subset_of_card_le hIJ_sub (by simp [I.prop, J.prop])
  exact hIJ (Subtype.ext hIJ_eq)


end Slice.Fourier
