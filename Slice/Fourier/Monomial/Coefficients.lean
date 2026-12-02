import Slice.Fourier.Monomial.SmallExtra

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Expansion of slice monomials in indicator monomials

On the slice `Slice m k`, the centred monomial `monomial J S = ∏_{i ∈ J} (1_{i ∈ S} - k/m)`
expands in the indicator monomials `indicatorMonomial K S = 1_{K ⊆ S}` as

  monomial J = ∑_{K ⊆ J} (-k/m)^{|J|-|K|} · indicatorMonomial K,

obtained by expanding the product:
  ∏_{i ∈ J} (1_{i ∈ S} - k/m)
    = ∑_{K ⊆ J} ∏_{i ∈ K} 1_{i ∈ S} · ∏_{i ∈ J\K} (-k/m)
    = ∑_{K ⊆ J} (-k/m)^{|J\K|} · 1_{K ⊆ S}.

So `monomial J` involves only `indicatorMonomial K` for `K ⊆ J`, with coefficient `1` at
`K = J`. The expansion is used to identify the span of the monomials of degree `≤ d` with that
of the indicator monomials (`Slice.polyFilt_le_indicatorSpanLe`).
The file also contains order-theoretic and slice-construction facts for triangular arguments of
this kind: comparison of sorted lists in lexicographic order (`sorted_lex_of_sdiff_lt`,
`finsetLexLt_of_diff_in_larger`), slices containing a given set and avoiding a few others
(`exists_slice_extending`, `exists_slice_isolating_indicator`), and the "large extras" and
"small extras" conditions on `d`-subsets.
-/

/-- The coefficient of `indicatorMonomial K` in the expansion of `monomial J`:
`(-k/m)^{|J|-|K|}` when `K ⊆ J`, and `0` otherwise. -/
noncomputable def monomialIndicatorCoeff (m k : ℕ) (J K : Finset (Fin m)) : ℝ :=
  if K ⊆ J then (-(k : ℝ) / m) ^ (J.card - K.card) else 0

/-- The coefficient of `indicatorMonomial J` in `monomial J` is `1`. -/
lemma monomialIndicatorCoeff_self (m k : ℕ) (J : Finset (Fin m)) :
    monomialIndicatorCoeff m k J J = 1 := by
  simp [monomialIndicatorCoeff]

/-- The coefficient is zero when `K ⊄ J`. -/
lemma monomialIndicatorCoeff_zero_of_not_subset (m k : ℕ) (J K : Finset (Fin m))
    (h : ¬(K ⊆ J)) :
    monomialIndicatorCoeff m k J K = 0 := by
  simp [monomialIndicatorCoeff, h]

/-- The coefficient is nonzero when `K ⊆ J` and `0 < k < m`. -/
lemma monomialIndicatorCoeff_ne_zero_of_subset {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    (J K : Finset (Fin m)) (h : K ⊆ J) :
    monomialIndicatorCoeff m k J K ≠ 0 := by
  simp only [monomialIndicatorCoeff, h, ↓reduceIte]
  apply pow_ne_zero
  simp only [ne_eq, div_eq_zero_iff, neg_eq_zero, Nat.cast_eq_zero, not_or]
  constructor <;> omega

/-- Expansion of a monomial in indicator monomials:
`monomial J = ∑_{K ⊆ J} monomialIndicatorCoeff m k J K • indicatorMonomial K`, obtained by
expanding `∏_{i ∈ J} (1_{i ∈ S} - k/m)` with `Finset.prod_add`. -/
lemma monomial_eq_sum_indicatorMonomials {m k : ℕ}
    (J : Finset (Fin m))  :
    (monomial J : Slice m k → ℝ) =
      fun S => ∑ K ∈ J.powerset, monomialIndicatorCoeff m k J K * indicatorMonomial K S := by
  ext S
  simp only [monomial, centeredCoordIndicator]
  -- `∏_{i ∈ J} (f i + g i) = ∑_{K ⊆ J} (∏_{i ∈ K} f i) (∏_{i ∈ J\K} g i)` with
  -- `f i = 1_{i ∈ S}` and `g i = -k/m`.
  have h_expand := Finset.prod_add (fun i => coordIndicator i S) (fun _ => -((k : ℝ) / (m : ℝ))) J
  simp only [sub_eq_add_neg] at h_expand ⊢
  rw [h_expand]
  apply Finset.sum_congr rfl
  intro K hK
  have hK_sub : K ⊆ J := Finset.mem_powerset.mp hK
  rw [mul_comm]
  congr 1
  · -- `∏_{i ∈ J \ K} (-k/m) = (-k/m)^{|J| - |K|}`
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hK_sub]
    simp only [monomialIndicatorCoeff, hK_sub, ↓reduceIte, neg_div]
  · -- `∏_{i ∈ K} coordIndicator i S = indicatorMonomial K S`
    simp only [indicatorMonomial]
    by_cases h : K ⊆ S.val
    · -- K ⊆ S: product is 1
      simp only [h, ↓reduceIte]
      rw [Finset.prod_eq_one]
      intro i hi
      simp only [coordIndicator]
      have : i ∈ S.val := h hi
      simp only [this, ↓reduceIte]
    · -- K ⊄ S: product is 0 (at least one term is 0)
      simp only [h, ↓reduceIte]
      rw [Finset.not_subset] at h
      obtain ⟨i, hi_K, hi_notS⟩ := h
      apply Finset.prod_eq_zero hi_K
      simp only [coordIndicator, hi_notS, ↓reduceIte]

/-- For `K ⊄ J`, `indicatorMonomial K` has coefficient `0` in the expansion of `monomial J`. -/
lemma indicatorMonomial_not_in_monomial_expansion {m k : ℕ}
    (J K : Finset (Fin m)) (h_not_sub : ¬(K ⊆ J)) :
    monomialIndicatorCoeff m k J K = 0 :=
  monomialIndicatorCoeff_zero_of_not_subset m k J K h_not_sub

/-- A subset `K ⊆ J` with `|K| = |J|` equals `J`. -/
lemma indicatorMonomial_eq_of_same_card_in_expansion {m : ℕ} (J K : Finset (Fin m))
    (hJK_card : J.card = K.card) (hK_sub_J : K ⊆ J) : K = J := by
  exact Finset.eq_of_subset_of_card_le hK_sub_J (by omega)

/-- Distinct subsets `I ≠ J` of the same size each have an element outside the other:
some `i ∈ I \ J` and some `j ∈ J \ I`. -/
lemma exists_sdiff_of_same_card_ne {α : Type*} [DecidableEq α] {I J : Finset α}
    (h_card : I.card = J.card) (h_ne : I ≠ J) :
    (∃ i, i ∈ I ∧ i ∉ J) ∧ (∃ j, j ∈ J ∧ j ∉ I) := by
  constructor
  · exact Finset.not_subset.mp (not_subset_of_card_eq_ne h_card h_ne)
  · exact Finset.not_subset.mp (not_subset_of_card_eq_ne h_card.symm h_ne.symm)

/-! ### Lex-minimum property for triangular arguments -/

/-- The sorted list of a finset is empty iff the finset is empty. -/
lemma sort_eq_nil_iff {α : Type*} [LinearOrder α] {s : Finset α} :
    s.sort (· ≤ ·) = [] ↔ s = ∅ := by
  constructor
  · intro h
    rw [← Finset.card_eq_zero, ← Finset.length_sort (r := (· ≤ ·))]
    simp [h]
  · intro h
    simp [h, Finset.sort_empty]

/-- If the sorted list of `s` is `a :: t`, then `t` is the sorted list of `s.erase a`. -/
lemma sort_tail_eq_erase_sort {α : Type*} [DecidableEq α] [LinearOrder α]
    {s : Finset α} {a : α} {t : List α} (hs : s.sort (· ≤ ·) = a :: t)
    (_hne : s.Nonempty) (ha_mem : a ∈ s) :
    t = (s.erase a).sort (· ≤ ·) := by
  -- Both t and (s.erase a).sort are sorted lists that are permutations of s.erase a
  have hsorted_pw : (a :: t).Pairwise (· ≤ ·) := by rw [← hs]; exact Finset.pairwise_sort _ _
  have hsorted : (a :: t).SortedLE := hsorted_pw.sortedLE
  have hnodup : (a :: t).Nodup := by rw [← hs]; exact Finset.sort_nodup _ _
  have ht_sorted_pw := hsorted_pw.tail
  have ht_sorted : t.SortedLE := ht_sorted_pw.sortedLE
  have ht_nodup : t.Nodup := List.Nodup.of_cons hnodup
  -- `t` and `(s.erase a).sort` have the same elements
  have hmem : ∀ x, x ∈ t ↔ x ∈ (s.erase a).sort (· ≤ ·) := by
    intro x
    rw [Finset.mem_sort]
    constructor
    · intro hx
      have hx_in_sort : x ∈ a :: t := List.mem_cons_of_mem a hx
      rw [← hs, Finset.mem_sort] at hx_in_sort
      have hx_ne_a : x ≠ a := by
        intro heq
        subst heq
        have := hnodup
        simp only [List.nodup_cons] at this
        exact this.1 hx
      exact Finset.mem_erase.mpr ⟨hx_ne_a, hx_in_sort⟩
    · intro hx
      have hx_s := Finset.mem_of_mem_erase hx
      have hx_ne := Finset.ne_of_mem_erase hx
      have hx_in_sort : x ∈ s.sort (· ≤ ·) := by rw [Finset.mem_sort]; exact hx_s
      rw [hs] at hx_in_sort
      cases hx_in_sort with
      | head => exact (hx_ne rfl).elim
      | tail _ h => exact h
  have hlen : t.length = ((s.erase a).sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.card_erase_of_mem ha_mem]
    have : (a :: t).length = s.card := by rw [← hs, Finset.length_sort]
    simp at this
    omega
  -- Two sorted nodup lists with same membership are equal
  have hperm : t.Perm ((s.erase a).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup ht_nodup (Finset.sort_nodup _ _)]
    exact hmem
  exact List.Perm.eq_of_pairwise' ht_sorted_pw (Finset.pairwise_sort _ _) hperm

/-- If `S₁ ≠ S₂` have the same size and every element of `S₁ \ S₂` is less than every
element of `S₂ \ S₁`, then the sorted list of `S₁` is lexicographically smaller than that of
`S₂`.

The proof is by induction on `|S₁|`, comparing the minima `a₁` of `S₁` and `a₂` of `S₂`: if
`a₁ = a₂` both are erased and the induction hypothesis applies, and `a₂ < a₁` is impossible
because then `a₂ ∈ S₂ \ S₁` would lie below the minimum of `S₁ \ S₂`. -/
lemma sorted_lex_of_sdiff_lt {α : Type*} [DecidableEq α] [LinearOrder α] (S₁ S₂ : Finset α)
    (h_card : S₁.card = S₂.card) (h_ne : S₁ ≠ S₂)
    (h_sdiff_lt : ∀ x ∈ S₁, x ∉ S₂ → ∀ y ∈ S₂, y ∉ S₁ → x < y) :
    List.Lex (· < ·) (S₁.sort (· ≤ ·)) (S₂.sort (· ≤ ·)) := by
  induction h : S₁.card using Nat.strong_induction_on generalizing S₁ S₂ with
  | _ n ih =>
    -- Case n = 0: S₁ = ∅, contradicts h_ne (since S₂ = ∅ too)
    match n with
    | 0 =>
      simp only [Finset.card_eq_zero] at h
      subst h
      have hS₂_empty : S₂ = ∅ := Finset.card_eq_zero.mp (h_card.symm.trans rfl)
      exact (h_ne hS₂_empty.symm).elim
    | n + 1 =>
      -- both sets are nonempty; take their minima
      have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
      have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by rw [← h_card]; omega)

      obtain ⟨a₁, t₁, hl₁⟩ := List.exists_cons_of_ne_nil (mt sort_eq_nil_iff.mp hS₁_ne.ne_empty)
      obtain ⟨a₂, t₂, hl₂⟩ := List.exists_cons_of_ne_nil (mt sort_eq_nil_iff.mp hS₂_ne.ne_empty)

      -- a₁ = min S₁ (head of sorted list is minimum)
      have ha₁_mem : a₁ ∈ S₁ := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hl₁]
        exact List.mem_cons_self
      have ha₁_min : a₁ = S₁.min' hS₁_ne := by
        apply le_antisymm
        · apply Finset.le_min'
          intro x hx
          have hx_sort : x ∈ S₁.sort (· ≤ ·) := by rw [Finset.mem_sort]; exact hx
          rw [hl₁] at hx_sort
          cases hx_sort with
          | head => exact le_refl a₁
          | tail _ hx_t =>
            have hsorted_pw : (a₁ :: t₁).Pairwise (· ≤ ·) := by rw [← hl₁]; exact Finset.pairwise_sort _ _
            exact (List.pairwise_cons.1 hsorted_pw).1 x hx_t
        · exact Finset.min'_le S₁ a₁ ha₁_mem

      -- a₂ = min S₂
      have ha₂_mem : a₂ ∈ S₂ := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hl₂]
        exact List.mem_cons_self
      have ha₂_min : a₂ = S₂.min' hS₂_ne := by
        apply le_antisymm
        · apply Finset.le_min'
          intro x hx
          have hx_sort : x ∈ S₂.sort (· ≤ ·) := by rw [Finset.mem_sort]; exact hx
          rw [hl₂] at hx_sort
          cases hx_sort with
          | head => exact le_refl a₂
          | tail _ hx_t =>
            have hsorted_pw : (a₂ :: t₂).Pairwise (· ≤ ·) := by rw [← hl₂]; exact Finset.pairwise_sort _ _
            exact (List.pairwise_cons.1 hsorted_pw).1 x hx_t
        · exact Finset.min'_le S₂ a₂ ha₂_mem

      rw [hl₁, hl₂]

      -- compare the minima `a₁` and `a₂`
      rcases lt_trichotomy a₁ a₂ with ha_lt | ha_eq | ha_gt

      -- Case a₁ < a₂: immediate by List.Lex.rel
      · exact List.Lex.rel ha_lt

      -- Case a₁ = a₂: recurse on erased sets
      · subst ha_eq
        apply List.Lex.cons

        have ht₁ : t₁ = (S₁.erase a₁).sort (· ≤ ·) := sort_tail_eq_erase_sort hl₁ hS₁_ne ha₁_mem
        have ht₂ : t₂ = (S₂.erase a₁).sort (· ≤ ·) := sort_tail_eq_erase_sort hl₂ hS₂_ne ha₂_mem
        rw [ht₁, ht₂]

        apply ih n (by omega)

        · rw [Finset.card_erase_of_mem ha₁_mem, Finset.card_erase_of_mem ha₂_mem, h_card]

        · intro heq
          apply h_ne
          ext x
          by_cases hxa : x = a₁
          · simp [hxa, ha₁_mem, ha₂_mem]
          · constructor
            · intro hx
              have : x ∈ S₁.erase a₁ := Finset.mem_erase.mpr ⟨hxa, hx⟩
              rw [heq] at this
              exact Finset.mem_of_mem_erase this
            · intro hx
              have : x ∈ S₂.erase a₁ := Finset.mem_erase.mpr ⟨hxa, hx⟩
              rw [← heq] at this
              exact Finset.mem_of_mem_erase this

        · intro x hx hx' y hy hy'
          apply h_sdiff_lt x (Finset.mem_of_mem_erase hx)
          · intro hx_S₂
            exact hx' (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, hx_S₂⟩)
          · exact Finset.mem_of_mem_erase hy
          · intro hy_S₁
            exact hy' (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy, hy_S₁⟩)

        · rw [Finset.card_erase_of_mem ha₁_mem, h]; omega

      -- Case a₁ > a₂ (i.e., a₂ < a₁): derive contradiction
      · exfalso
        by_cases ha₂_S₁ : a₂ ∈ S₁
        · -- a₂ ∈ S₁: then a₂ ≥ min S₁ = a₁, contradicting a₂ < a₁
          have : a₁ ≤ a₂ := by rw [ha₁_min]; exact Finset.min'_le _ _ ha₂_S₁
          exact not_lt.mpr this ha_gt
        ·
          -- `S₁ \ S₂` and `S₂ \ S₁` are nonempty, since `S₁ ≠ S₂` have the same size
          have h_sdiff₁_ne : (S₁ \ S₂).Nonempty :=
            Finset.sdiff_nonempty.mpr (not_subset_of_card_eq_ne h_card h_ne)
          have h_sdiff₂_ne : (S₂ \ S₁).Nonempty :=
            Finset.sdiff_nonempty.mpr (not_subset_of_card_eq_ne h_card.symm h_ne.symm)
          let min₁ := (S₁ \ S₂).min' h_sdiff₁_ne
          let min₂ := (S₂ \ S₁).min' h_sdiff₂_ne

          -- By h_sdiff_lt: min₁ < min₂
          have hmin₁_in : min₁ ∈ S₁ \ S₂ := Finset.min'_mem _ _
          have hmin₂_in : min₂ ∈ S₂ \ S₁ := Finset.min'_mem _ _
          have hmin_lt : min₁ < min₂ := h_sdiff_lt min₁
            (Finset.mem_sdiff.mp hmin₁_in).1
            (Finset.mem_sdiff.mp hmin₁_in).2
            min₂
            (Finset.mem_sdiff.mp hmin₂_in).1
            (Finset.mem_sdiff.mp hmin₂_in).2

          -- a₁ ≤ min₁ (since a₁ = min S₁ and min₁ ∈ S₁)
          have ha₁_le : a₁ ≤ min₁ := by
            rw [ha₁_min]
            exact Finset.min'_le _ _ (Finset.mem_sdiff.mp hmin₁_in).1

          -- min₂ ≤ a₂ (since a₂ ∈ S₂ \ S₁)
          have hmin₂_le : min₂ ≤ a₂ := Finset.min'_le _ _
            (Finset.mem_sdiff.mpr ⟨ha₂_mem, ha₂_S₁⟩)

          -- Chain: a₁ ≤ min₁ < min₂ ≤ a₂ implies a₁ < a₂, contradicts a₂ < a₁
          have : a₁ < a₂ := lt_of_le_of_lt ha₁_le (lt_of_lt_of_le hmin_lt hmin₂_le)
          exact not_lt.mpr (le_of_lt ha_gt) this

/-- If `I` and `J ≠ I` are `d`-subsets with `J ⊆ I ∪ extra`, where every element of `extra`
exceeds every element of `I`, then `I` is lexicographically smaller than `J`. So for a slice
`S = I ∪ extra` with large extras, `I` is the lex-least `d`-subset of `S`. -/
lemma finsetLexLt_of_diff_in_larger {m d : ℕ} (I J extra : Finset (Fin m))
    (hI_card : I.card = d) (hJ_card : J.card = d) (hJne : J ≠ I)
    (hJ_sub : J ⊆ I ∪ extra) (h_larger : ∀ i ∈ I, ∀ e ∈ extra, i < e) :
    finsetLexLt I J := by
  unfold finsetLexLt
  apply sorted_lex_of_sdiff_lt I J (by omega) hJne.symm
  intro x hx_I hx_not_J y hy_J hy_not_I
  -- `y ∈ J \ I` and `J ⊆ I ∪ extra`, so `y ∈ extra`.
  have hy_extra : y ∈ extra := by
    have := hJ_sub hy_J
    rw [Finset.mem_union] at this
    exact this.resolve_left hy_not_I
  exact h_larger x hx_I y hy_extra

/-- For `|I| = d ≤ k < m`, some slice `S ∈ Slice m k` contains `I`. -/
lemma exists_slice_extending {m k d : ℕ}  (hkm : k < m) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d) :
    ∃ (S : Slice m k), I ⊆ S.val := by
  -- Add `k - d` elements of the complement of `I`.
  let complement := (Finset.univ : Finset (Fin m)) \ I
  have h_comp_card : complement.card = m - d := by
    simp only [complement, Finset.card_sdiff, Finset.inter_univ,
               Finset.card_univ, Fintype.card_fin, hI]
  have h_need : k - d ≤ complement.card := by rw [h_comp_card]; omega
  obtain ⟨extra, h_extra_sub, h_extra_card⟩ := Finset.exists_subset_card_eq h_need
  let S_val := I ∪ extra
  have h_disj : Disjoint I extra := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rw [← hab] at hb
    have hb_comp := h_extra_sub hb
    rw [Finset.mem_sdiff] at hb_comp
    exact hb_comp.2 ha
  have hS_card : S_val.card = k := by
    rw [Finset.card_union_of_disjoint h_disj, hI, h_extra_card]
    omega
  exact ⟨⟨S_val, hS_card⟩, Finset.subset_union_left⟩

/-- For `I₀ ∈ s` and `n ≥ 2`, some `t ⊆ s` contains `I₀` and has fewer than `n` elements
(`s` itself if `|s| < n`, otherwise `{I₀}`). -/
lemma exists_small_subset_containing {α : Type*} [DecidableEq α]
    (s : Finset α) (I₀ : α) (hI₀ : I₀ ∈ s) (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : Finset α, t ⊆ s ∧ I₀ ∈ t ∧ t.card < n := by
  by_cases h : s.card < n
  · exact ⟨s, Finset.Subset.refl s, hI₀, h⟩
  · push Not at h
    refine ⟨{I₀}, ?_, Finset.mem_singleton_self I₀, ?_⟩
    · exact Finset.singleton_subset_iff.mpr hI₀
    · simp only [Finset.card_singleton]; omega

/-- Given a `d`-subset `I` and a family `t` of `d`-subsets with `|t| < m - k`, where
`d ≤ min(k, m - k)`, some slice `S` contains `I` and contains no `J ∈ t` with `J ≠ I`.

Pick one element of `J \ I` for each `J ≠ I` in `t`; these fewer than `m - k` elements can be
avoided by `exists_slice_extending_subset`. -/
lemma exists_slice_isolating_indicator (m k d : ℕ) (hk : 0 < k) (hkm : k < m)
    (hd : d ≤ min k (m - k))
    (I : {I : Finset (Fin m) // I.card = d})
    (t : Finset {I : Finset (Fin m) // I.card = d})
    (ht_card : t.card < m - k) :
    ∃ S : Slice m k,
      I.val ⊆ S.val ∧
      ∀ J ∈ t, J ≠ I → ¬(J.val ⊆ S.val) := by
  have hdk : d ≤ k := le_trans hd (Nat.min_le_left k (m - k))
  -- For each `J ≠ I` in `t`, a witness `j ∈ J \ I`.
  have h_exists_diff : ∀ J : {J : Finset (Fin m) // J.card = d}, J ≠ I →
      ∃ j, j ∈ J.val ∧ j ∉ I.val := by
    intro J hJI
    by_contra h_all
    push Not at h_all
    have hJI_sub : J.val ⊆ I.val := h_all
    have hJI_eq : J.val = I.val := Finset.eq_of_subset_of_card_le hJI_sub (by simp [J.prop, I.prop])
    exact hJI (Subtype.ext hJI_eq)
  let pick : (J : {J : Finset (Fin m) // J.card = d}) → J ≠ I → Fin m :=
    fun J hJ => (h_exists_diff J hJ).choose
  have h_pick_mem : ∀ J hJ, pick J hJ ∈ J.val ∧ pick J hJ ∉ I.val :=
    fun J hJ => (h_exists_diff J hJ).choose_spec
  -- The set of witnesses to avoid.
  let bad : Finset (Fin m) := t.biUnion (fun J =>
    if hJI : J = I then ∅ else {pick J hJI})
  have h_bad_disj : Disjoint I.val bad := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [bad, Finset.mem_biUnion] at hb
    obtain ⟨J, _, hb'⟩ := hb
    split_ifs at hb' with hJI
    · exact (Finset.notMem_empty b hb').elim
    · rw [Finset.mem_singleton] at hb'
      rw [hb']
      exact fun heq => (h_pick_mem J hJI).2 (heq ▸ ha)
  have h_bad_card : bad.card < m - k := by
    have h1 : bad.card ≤ t.card := by
      calc bad.card
          ≤ t.card * 1 := Finset.card_biUnion_le_card_mul t _ 1 (fun J _ => by split_ifs <;> simp)
        _ = t.card := Nat.mul_one _
    exact Nat.lt_of_le_of_lt h1 ht_card
  obtain ⟨S, hI_sub, hS_bad⟩ := exists_slice_extending_subset m k d hk hkm hdk
    I.val I.prop bad h_bad_card h_bad_disj
  refine ⟨S, hI_sub, ?_⟩
  intro J hJ hJne h_sub
  have h_pick_in_J := (h_pick_mem J hJne).1
  have h_pick_in_S := h_sub h_pick_in_J
  have h_pick_in_bad : pick J hJne ∈ bad := by
    rw [Finset.mem_biUnion]
    refine ⟨J, hJ, ?_⟩
    simp only [dite_eq_right hJne, Finset.mem_singleton]
  exact Finset.disjoint_left.mp hS_bad h_pick_in_S h_pick_in_bad

/-! ### Indicator coefficient extraction

A subset of `J` of size `|J|` is `J` itself. So among the expansions of the size-`d` monomials,
only that of `monomial(I)` contains `indicatorMonomial(I)` (`|I| = d`), with coefficient 1. -/

/-- A subset `K ⊆ J` with `|K| = |J|` equals `J`. -/
lemma eq_of_subset_of_card_eq {α : Type*} [DecidableEq α] (K J : Finset α)
    (h_sub : K ⊆ J) (h_card : K.card = J.card) : K = J :=
  Finset.eq_of_subset_of_card_le h_sub (le_of_eq h_card.symm)

/-! ### Supporting facts for monomial independence

The expansion `monomial_eq_sum_indicatorMonomials` has coefficient `1` on
`indicatorMonomial J`; all other terms have index properly contained in `J`. The declarations
below are subset, counting, and large/small-extras facts for a triangular coefficient-extraction
argument; the linear independence of the monomials is not proved in this file.
-/

/-- Every element of `sliceWithLargestExtras` outside `I` lies in its set difference with `I`. -/
lemma sliceWithLargestExtras_extras_disjoint (m k d : ℕ) (I : Finset (Fin m)) (hI : I.card = d)
    (hdk : d ≤ k) (hkm : k ≤ m) :
    ∀ x ∈ (sliceWithLargestExtras m k d I hI hdk hkm).val, x ∉ I → x ∈ (sliceWithLargestExtras m k d I hI hdk hkm).val \ I := by
  intro x hx hxI
  exact Finset.mem_sdiff.mpr ⟨hx, hxI⟩

/-- `I` is contained in `sliceWithLargestExtras m k d I`. -/
lemma sliceWithLargestExtras_contains_I (m k d : ℕ) (I : Finset (Fin m)) (hI : I.card = d)
    (hdk : d ≤ k) (hkm : k ≤ m) :
    I ⊆ (sliceWithLargestExtras m k d I hI hdk hkm).val := by
  intro x hx
  simp only [sliceWithLargestExtras, Finset.mem_union]
  left
  exact hx

/-- `Fin m` has `m - 1 - j` elements greater than `j`. -/
lemma Fin_card_gt (m : ℕ) (j : Fin m) :
    (Finset.univ.filter (fun x : Fin m => j < x)).card = m - 1 - j.val := by
  have h_eq : Finset.univ.filter (fun x : Fin m => j < x) = Finset.Ioi j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  rw [h_eq, Fin.card_Ioi]

/-- The elements of `Fin m` greater than `j` split into those in `I` and those not in `I`. -/
lemma partition_elements_gt (m : ℕ) (I : Finset (Fin m)) (j : Fin m) :
    (Finset.univ.filter (fun x : Fin m => j < x)).card =
    (I.filter (fun x => j < x)).card +
    ((Finset.univ.filter (· ∉ I)).filter (fun x => j < x)).card := by
  have h_complement : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by
    ext x; simp [Finset.mem_sdiff]
  rw [h_complement]
  have h_union := filter_partition_by_mem I (fun x : Fin m => j < x)
  have h_disj := disjoint_filter_partition_mem I (fun x : Fin m => j < x)
  rw [h_union, Finset.card_union_of_disjoint h_disj]

/-- A `d`-subset `I` satisfies the large-extras condition if all its elements are
`≤ m - k + d - 1`. Then the `k - d` largest elements of `Fin m` lie above `I`, and the slice
`I ∪ {large extras}` has `I` as its lex-least `d`-subset. -/
def satisfiesLargeExtras (m k d : ℕ) (I : Finset (Fin m)) : Prop :=
  ∀ x ∈ I, x.val ≤ m - k + d - 1

/-- A `d`-subset `I` satisfies the small-extras condition if its minimum element (when `I` is
nonempty) is `≥ k - d`. Then the `k - d` smallest elements of `Fin m` lie below `I`, and the
slice `I ∪ {small extras}` has `I` as its lex-greatest `d`-subset. -/
def satisfiesSmallExtras (m k d : ℕ) (I : Finset (Fin m)) : Prop :=
  ∀ (hne : I.Nonempty), (I.min' hne).val ≥ k - d

/-- A `d`-subset `I` is a middle subset if it is contained in `{k-d, ..., m-k+d-1}`. Middle
subsets satisfy both the large-extras and the small-extras conditions. -/
def isMiddleSubset (m k d : ℕ) (I : Finset (Fin m)) : Prop :=
  ∀ x ∈ I, k - d ≤ x.val ∧ x.val ≤ m - k + d - 1

/-- Middle subsets satisfy `satisfiesLargeExtras`. -/
lemma middle_satisfies_large {m k d : ℕ} {I : Finset (Fin m)}
    (h : isMiddleSubset m k d I) : satisfiesLargeExtras m k d I := by
  intro x hx
  exact (h x hx).2

/-- Middle subsets satisfy `satisfiesSmallExtras`. -/
lemma middle_satisfies_small {m k d : ℕ} {I : Finset (Fin m)}
    (h : isMiddleSubset m k d I) : satisfiesSmallExtras m k d I := by
  intro hne
  have hmin := I.min'_mem hne
  exact (h _ hmin).1


end Slice.Fourier
