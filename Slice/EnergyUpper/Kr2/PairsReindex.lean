import Slice.EnergyUpper.Kr2.InnerCountPiecewise

/-!
# Reindexing the overlap-`(r - 2)` sum by triples

`kr2_pairs_reindex_bijection` rewrites a sum of `innerCount U F₁ F₂` over ordered pairs of
fibers with `|F₁ ∩ F₂| = r - 2` as a sum over triples `(K, a, b)` with `F₁ = K ∪ {a}`,
`F₂ = K ∪ {b}`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

set_option maxHeartbeats 800000
/-- For `2 < r`, the sum of `innerCount F₁ F₂` over ordered pairs of fibers with `F₁ ≠ F₂` and
`|F₁ ∩ F₂| = r - 2` equals the sum of `innerCount (K ∪ {a}) (K ∪ {b})` over the triples
`(K, a, b)` with `|K| = r - 2`, `a, b ∉ K` and `a ≠ b`.

The bijection sends `(F₁, F₂)` to `K = F₁ ∩ F₂` and the unique elements `a`, `b` of `F₁ \ K` and
`F₂ \ K`.
-/
lemma _root_.Slice.UniqueTester.kr2_pairs_reindex_bijection
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r)
    (U : Finset (Slice n r)) :
    ∑ F₁ : Slice n (r - 1),
    ∑ F₂ ∈ (Finset.univ : Finset (Slice n (r - 1))).filter (fun F₂ =>
      F₁ ≠ F₂ ∧ (F₁.val ∩ F₂.val).card = r - 2),
    (innerCount (by omega : 1 < r) U F₁ F₂) =
    ∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
    if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
      let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
        omega⟩
      let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
        omega⟩
      innerCount (by omega : 1 < r) U F₁ F₂
    else 0 := by
  classical
  -- Reindex `(F₁, F₂) ↔ (K, a, b)`
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

  let lhs_pairs := Finset.univ.sigma (fun F₁ : Slice n (r - 1) =>
    (Finset.univ : Finset (Slice n (r - 1))).filter (fun F₂ => F₁ ≠ F₂ ∧ (F₁.val ∩ F₂.val).card = r - 2))

  let rhs_triples := Finset.univ.sigma (fun K : Finset (Fin n) =>
    Finset.univ.sigma (fun a : Fin n =>
      (Finset.univ : Finset (Fin n)).filter (fun b => K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b)))

  have lhs_eq : (∑ F₁ : Slice n (r - 1), ∑ F₂ ∈ (Finset.univ : Finset (Slice n (r - 1))).filter
        (fun F₂ => F₁ ≠ F₂ ∧ (F₁.val ∩ F₂.val).card = r - 2),
        innerCount (by omega : 1 < r) U F₁ F₂) =
      ∑ p ∈ lhs_pairs, innerCount (by omega : 1 < r) U p.1 p.2 := by
      simp only [lhs_pairs, Finset.sum_sigma]

  have rhs_eq : (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
        let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]; omega⟩
        let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]; omega⟩
        innerCount (by omega : 1 < r) U F₁ F₂
      else 0) =
    ∑ p ∈ rhs_triples,
      if h : p.1.card = r - 2 ∧ p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 then
        innerCount (by omega : 1 < r) U
          ⟨p.1 ∪ {p.2.1}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
            omega⟩
          ⟨p.1 ∪ {p.2.2}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
            omega⟩
      else 0 := by
    simp only [rhs_triples, Finset.sum_sigma]
    congr 1
    ext K
    congr 1
    ext a
    rw [Finset.sum_filter]
    congr 1
    ext b
    split_ifs with h
    · congr 1
    · rfl

  -- The two index sets are in bijection and the summands match
  rw [lhs_eq, rhs_eq]

  -- Forward map: `(F₁, F₂) ↦ (K, a, b)` with `K = F₁ ∩ F₂`
  let fwd : ∀ (p : Σ F₁ : Slice n (r - 1), Slice n (r - 1)), p ∈ lhs_pairs →
      Σ K : Finset (Fin n), Σ a : Fin n, Fin n :=
    fun ⟨F₁, F₂⟩ hp => by
      let K := F₁.val ∩ F₂.val
      have hK : K.card = r - 2 := by
        simp only [lhs_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.2
      have hF₁_diff_card : (F₁.val \ K).card = 1 := by
        have h_subset : K ⊆ F₁.val := Finset.inter_subset_left
        have h_inter : F₁.val ∩ K = K := Finset.inter_eq_right.mpr h_subset
        have : (F₁.val ∩ K).card + (F₁.val \ K).card = F₁.val.card :=
          Finset.card_inter_add_card_sdiff F₁.val K
        rw [h_inter] at this
        have hF₁_card : F₁.val.card = r - 1 := F₁.property
        omega
      have hF₂_diff_card : (F₂.val \ K).card = 1 := by
        have h_subset : K ⊆ F₂.val := Finset.inter_subset_right
        have h_inter : F₂.val ∩ K = K := Finset.inter_eq_right.mpr h_subset
        have : (F₂.val ∩ K).card + (F₂.val \ K).card = F₂.val.card :=
          Finset.card_inter_add_card_sdiff F₂.val K
        rw [h_inter] at this
        have hF₂_card : F₂.val.card = r - 1 := F₂.property
        omega
      have hF₁_diff_nonempty : (F₁.val \ K).Nonempty := by
        rw [← Finset.card_pos, hF₁_diff_card]; norm_num
      have hF₂_diff_nonempty : (F₂.val \ K).Nonempty := by
        rw [← Finset.card_pos, hF₂_diff_card]; norm_num
      let a := (F₁.val \ K).min' hF₁_diff_nonempty
      let b := (F₂.val \ K).min' hF₂_diff_nonempty
      exact ⟨K, a, b⟩

  -- The slice `K ∪ {a}`
  let mkSlice (K : Finset (Fin n)) (a : Fin n) (hK : K.card = r - 2) (ha : a ∉ K) : Slice n (r - 1) :=
    ⟨K ∪ {a}, by rw [Finset.card_union_of_disjoint]; simp; omega; simp [Finset.disjoint_singleton_right, ha]⟩

  -- Backward map: `(K, a, b) ↦ (K ∪ {a}, K ∪ {b})`
  let bwd : ∀ (x : Σ K : Finset (Fin n), Σ a : Fin n, Fin n), x ∈ rhs_triples →
      Σ F₁ : Slice n (r - 1), Slice n (r - 1) :=
    fun ⟨K, a, b⟩ h_triple =>
      have hK_card : K.card = r - 2 := by
        simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
        exact h_triple.1
      have ha_notin : a ∉ K := by
        simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
        exact h_triple.2.1
      have hb_notin : b ∉ K := by
        simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
        exact h_triple.2.2.1
      ⟨mkSlice K a hK_card ha_notin, mkSlice K b hK_card hb_notin⟩

  -- The forward map lands in the triples
  have hi : ∀ (p : Σ F₁ : Slice n (r - 1), Slice n (r - 1)) (hp : p ∈ lhs_pairs),
      fwd p hp ∈ rhs_triples := by
    intro ⟨F₁, F₂⟩ hp
    simp only [lhs_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, fwd]
    let K := F₁.val ∩ F₂.val
    have hK : K.card = r - 2 := hp.2
    have hF₁_diff_nonempty : (F₁.val \ K).Nonempty := by
      have hF₁_diff_card : (F₁.val \ K).card = 1 := by
        have h_subset : K ⊆ F₁.val := Finset.inter_subset_left
        have h_inter : F₁.val ∩ K = K := Finset.inter_eq_right.mpr h_subset
        have : (F₁.val ∩ K).card + (F₁.val \ K).card = F₁.val.card :=
          Finset.card_inter_add_card_sdiff F₁.val K
        rw [h_inter] at this
        have hF₁_card : F₁.val.card = r - 1 := F₁.property
        omega
      rw [← Finset.card_pos, hF₁_diff_card]
      norm_num
    have hF₂_diff_nonempty : (F₂.val \ K).Nonempty := by
      have hF₂_diff_card : (F₂.val \ K).card = 1 := by
        have h_subset : K ⊆ F₂.val := Finset.inter_subset_right
        have h_inter : F₂.val ∩ K = K := Finset.inter_eq_right.mpr h_subset
        have : (F₂.val ∩ K).card + (F₂.val \ K).card = F₂.val.card :=
          Finset.card_inter_add_card_sdiff F₂.val K
        rw [h_inter] at this
        have hF₂_card : F₂.val.card = r - 1 := F₂.property
        omega
      rw [← Finset.card_pos, hF₂_diff_card]
      norm_num
    -- `a ∉ K` and `b ∉ K`
    have ha_notin : (F₁.val \ K).min' hF₁_diff_nonempty ∉ K := by
      intro h_in_K
      have h_in_diff : (F₁.val \ K).min' hF₁_diff_nonempty ∈ F₁.val \ K := Finset.min'_mem _ _
      have : (F₁.val \ K).min' hF₁_diff_nonempty ∉ K := (Finset.mem_sdiff.mp h_in_diff).2
      contradiction
    have hb_notin : (F₂.val \ K).min' hF₂_diff_nonempty ∉ K := by
      intro h_in_K
      have h_in_diff : (F₂.val \ K).min' hF₂_diff_nonempty ∈ F₂.val \ K := Finset.min'_mem _ _
      have : (F₂.val \ K).min' hF₂_diff_nonempty ∉ K := (Finset.mem_sdiff.mp h_in_diff).2
      contradiction
    -- `a ≠ b`
    have hab_ne : (F₁.val \ K).min' hF₁_diff_nonempty ≠ (F₂.val \ K).min' hF₂_diff_nonempty := by
      intro hab_eq
      -- If `a = b`, then `b ∈ F₁ ∩ F₂ = K`, contradicting `b ∉ K`
      have ha_in_diff₁ : (F₁.val \ K).min' hF₁_diff_nonempty ∈ F₁.val \ K := Finset.min'_mem _ _
      have hb_in_diff₂ : (F₂.val \ K).min' hF₂_diff_nonempty ∈ F₂.val \ K := Finset.min'_mem _ _
      rw [hab_eq] at ha_in_diff₁
      have hb_in_F₁ : (F₂.val \ K).min' hF₂_diff_nonempty ∈ F₁.val := (Finset.mem_sdiff.mp ha_in_diff₁).1
      have hb_in_F₂ : (F₂.val \ K).min' hF₂_diff_nonempty ∈ F₂.val := (Finset.mem_sdiff.mp hb_in_diff₂).1
      have hb_notin_K : (F₂.val \ K).min' hF₂_diff_nonempty ∉ K := (Finset.mem_sdiff.mp hb_in_diff₂).2
      have hb_in_K : (F₂.val \ K).min' hF₂_diff_nonempty ∈ K := Finset.mem_inter.mpr ⟨hb_in_F₁, hb_in_F₂⟩
      contradiction
    exact ⟨hK, ha_notin, hb_notin, hab_ne⟩

  -- The backward map lands in the pairs
  have hj : ∀ (x : Σ K : Finset (Fin n), Σ a : Fin n, Fin n) (hx : x ∈ rhs_triples),
      bwd x hx ∈ lhs_pairs := by
    intro ⟨K, a, b⟩ h_triple
    have hK_card : K.card = r - 2 := by
      simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
      exact h_triple.1
    have ha_notin : a ∉ K := by
      simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
      exact h_triple.2.1
    have hb_notin : b ∉ K := by
      simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
      exact h_triple.2.2.1
    simp only [lhs_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [bwd, mkSlice]
    constructor
    · -- `F₁ ≠ F₂`
      intro h_eq
      have h_val_eq : (K ∪ {a} : Finset (Fin n)) = K ∪ {b} := congr_arg Subtype.val h_eq
      have : a = b := by
        have ha : a ∈ (K ∪ {a} : Finset (Fin n)) := Finset.mem_union_right K (Finset.mem_singleton_self a)
        rw [h_val_eq] at ha
        simp only [Finset.mem_union, Finset.mem_singleton] at ha
        cases ha with
        | inl h => exact absurd h ha_notin
        | inr h => exact h
      simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
      exact h_triple.2.2.2 this
    · -- `|(K ∪ {a}) ∩ (K ∪ {b})| = r - 2`
      have h_inter : (K ∪ {a}) ∩ (K ∪ {b}) = K := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨h₁, h₂⟩
          cases h₁ with
          | inl hx => exact hx
          | inr hx =>
            cases h₂ with
            | inl hy => rw [hx] at hy; contradiction
            | inr hy =>
              have hab_ne : a ≠ b := by
                simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
                exact h_triple.2.2.2
              have : a = b := hx.symm.trans hy
              contradiction
        · intro hx; constructor <;> left <;> exact hx
      rw [h_inter, hK_card]

  -- Backward after forward is the identity
  have left_inv : ∀ (p : Σ F₁ : Slice n (r - 1), Slice n (r - 1)) (hp : p ∈ lhs_pairs),
      bwd (fwd p hp) (hi p hp) = p := by
    intro ⟨F₁, F₂⟩ hp
    simp only [lhs_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let K := F₁.val ∩ F₂.val
    have hK : K.card = r - 2 := hp.2
    have hF₁_diff_card : (F₁.val \ K).card = 1 := by
      have h_subset : K ⊆ F₁.val := Finset.inter_subset_left
      have h_inter : F₁.val ∩ K = K := Finset.inter_eq_right.mpr h_subset
      have : (F₁.val ∩ K).card + (F₁.val \ K).card = F₁.val.card :=
        Finset.card_inter_add_card_sdiff F₁.val K
      rw [h_inter] at this
      have hF₁_card : F₁.val.card = r - 1 := F₁.property
      omega
    have hF₂_diff_card : (F₂.val \ K).card = 1 := by
      have h_subset : K ⊆ F₂.val := Finset.inter_subset_right
      have h_inter : F₂.val ∩ K = K := Finset.inter_eq_right.mpr h_subset
      have : (F₂.val ∩ K).card + (F₂.val \ K).card = F₂.val.card :=
        Finset.card_inter_add_card_sdiff F₂.val K
      rw [h_inter] at this
      have hF₂_card : F₂.val.card = r - 1 := F₂.property
      omega
    have hF₁_diff_nonempty : (F₁.val \ K).Nonempty := by
      rw [← Finset.card_pos, hF₁_diff_card]
      norm_num
    have hF₂_diff_nonempty : (F₂.val \ K).Nonempty := by
      rw [← Finset.card_pos, hF₂_diff_card]
      norm_num
    -- `min'` of a singleton is its element
    have hF₁_min_unique : ∀ x ∈ F₁.val \ K, x = (F₁.val \ K).min' hF₁_diff_nonempty := by
      intro x hx
      have h_singleton := Finset.card_eq_one.mp hF₁_diff_card
      obtain ⟨a, ha⟩ := h_singleton
      have hx_in_singleton : x ∈ ({a} : Finset (Fin n)) := by rw [← ha]; exact hx
      have hmin_in_singleton : (F₁.val \ K).min' hF₁_diff_nonempty ∈ ({a} : Finset (Fin n)) := by
        rw [← ha]; exact Finset.min'_mem _ _
      simp only [Finset.mem_singleton] at *
      exact hx_in_singleton.trans hmin_in_singleton.symm
    have hF₂_min_unique : ∀ x ∈ F₂.val \ K, x = (F₂.val \ K).min' hF₂_diff_nonempty := by
      intro x hx
      have h_singleton := Finset.card_eq_one.mp hF₂_diff_card
      obtain ⟨a, ha⟩ := h_singleton
      have hx_in_singleton : x ∈ ({a} : Finset (Fin n)) := by rw [← ha]; exact hx
      have hmin_in_singleton : (F₂.val \ K).min' hF₂_diff_nonempty ∈ ({a} : Finset (Fin n)) := by
        rw [← ha]; exact Finset.min'_mem _ _
      simp only [Finset.mem_singleton] at *
      exact hx_in_singleton.trans hmin_in_singleton.symm
    have hF₁_diff_eq : F₁.val \ K = {(F₁.val \ K).min' hF₁_diff_nonempty} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨hF₁_min_unique x, fun h => by rw [h]; exact Finset.min'_mem _ _⟩
    have hF₂_diff_eq : F₂.val \ K = {(F₂.val \ K).min' hF₂_diff_nonempty} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨hF₂_min_unique x, fun h => by rw [h]; exact Finset.min'_mem _ _⟩
    -- Hence `F₁ = K ∪ {a}`
    have hF₁_eq : F₁.val = K ∪ {(F₁.val \ K).min' hF₁_diff_nonempty} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_union]
        by_cases h : x ∈ K
        · left; exact h
        · right
          rw [Finset.mem_singleton]
          have : x ∈ F₁.val \ K := Finset.mem_sdiff.mpr ⟨hx, h⟩
          rw [hF₁_diff_eq] at this
          exact Finset.mem_singleton.mp this
      · intro hx
        rw [Finset.mem_union] at hx
        cases hx with
        | inl h => exact Finset.inter_subset_left h
        | inr h =>
          have h_mem : (F₁.val \ K).min' hF₁_diff_nonempty ∈ F₁.val \ K := Finset.min'_mem _ _
          rw [Finset.mem_singleton] at h
          rw [h]
          exact (Finset.mem_sdiff.mp h_mem).1
    have hF₂_eq : F₂.val = K ∪ {(F₂.val \ K).min' hF₂_diff_nonempty} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_union]
        by_cases h : x ∈ K
        · left; exact h
        · right
          rw [Finset.mem_singleton]
          have : x ∈ F₂.val \ K := Finset.mem_sdiff.mpr ⟨hx, h⟩
          rw [hF₂_diff_eq] at this
          exact Finset.mem_singleton.mp this
      · intro hx
        rw [Finset.mem_union] at hx
        cases hx with
        | inl h => exact Finset.inter_subset_right h
        | inr h =>
          have h_mem : (F₂.val \ K).min' hF₂_diff_nonempty ∈ F₂.val \ K := Finset.min'_mem _ _
          rw [Finset.mem_singleton] at h
          rw [h]
          exact (Finset.mem_sdiff.mp h_mem).1
    simp only [bwd, mkSlice, fwd]
    congr 1
    · exact Subtype.ext hF₁_eq.symm
    · exact Subtype.ext hF₂_eq.symm

  -- Forward after backward is the identity
  have right_inv : ∀ (x : Σ K : Finset (Fin n), Σ a : Fin n, Fin n) (hx : x ∈ rhs_triples),
      fwd (bwd x hx) (hj x hx) = x := by
    intro ⟨K, a, b⟩ h_triple
    simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_triple
    obtain ⟨hK_card, ha_notin, hb_notin, hab_ne⟩ := h_triple
    -- `(K ∪ {a}) \ K = {a}` and `(K ∪ {b}) \ K = {b}`
    have hF₁_diff : (K ∪ {a}) \ K = {a} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro ⟨h₁, h₂⟩
        cases h₁ with
        | inl hx => contradiction
        | inr hx => exact hx
      · intro hx
        constructor
        · right; exact hx
        · rw [hx]; exact ha_notin
    have hF₂_diff : (K ∪ {b}) \ K = {b} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro ⟨h₁, h₂⟩
        cases h₁ with
        | inl hx => contradiction
        | inr hx => exact hx
      · intro hx
        constructor
        · right; exact hx
        · rw [hx]; exact hb_notin
    -- `(K ∪ {a}) ∩ (K ∪ {b}) = K`
    have hK_inter : (K ∪ {a}) ∩ (K ∪ {b}) = K := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro ⟨h₁, h₂⟩
        cases h₁ with
        | inl hx => exact hx
        | inr hx =>
          cases h₂ with
          | inl hy => rw [hx] at hy; contradiction
          | inr hy =>
            have : a = b := hx.symm.trans hy
            contradiction
      · intro hx; constructor <;> left <;> exact hx
    simp only [fwd, bwd, mkSlice]
    apply Sigma.ext
    · exact hK_inter
    -- The elements `a`, `b` are recovered
    · simp only [heq_eq_eq]
      have hne1 : ((K ∪ {a}) \ ((K ∪ {a}) ∩ (K ∪ {b}))).Nonempty := by
        rw [hK_inter, hF₁_diff]
        exact Finset.singleton_nonempty _
      have hne2 : ((K ∪ {b}) \ ((K ∪ {a}) ∩ (K ∪ {b}))).Nonempty := by
        rw [hK_inter, hF₂_diff]
        exact Finset.singleton_nonempty _
      have h1 : ((K ∪ {a}) \ ((K ∪ {a}) ∩ (K ∪ {b}))).min' hne1 = a := by
        simp only [hK_inter, hF₁_diff, Finset.min'_singleton]
      have h2 : ((K ∪ {b}) \ ((K ∪ {a}) ∩ (K ∪ {b}))).min' hne2 = b := by
        simp only [hK_inter, hF₂_diff, Finset.min'_singleton]
      rw [h1, h2]

  -- The summands match
  have h_preserve : ∀ (p : Σ F₁ : Slice n (r - 1), Slice n (r - 1)) (hp : p ∈ lhs_pairs),
      innerCount (by omega : 1 < r) U p.1 p.2 =
      if h : (fwd p hp).1.card = r - 2 ∧ (fwd p hp).2.1 ∉ (fwd p hp).1 ∧ (fwd p hp).2.2 ∉ (fwd p hp).1 ∧ (fwd p hp).2.1 ≠ (fwd p hp).2.2 then
        innerCount (by omega : 1 < r) U
          (⟨(fwd p hp).1 ∪ {(fwd p hp).2.1}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
            omega⟩)
          (⟨(fwd p hp).1 ∪ {(fwd p hp).2.2}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
            omega⟩)
      else 0 := by
    intro ⟨F₁, F₂⟩ hp
    have hfwd : fwd ⟨F₁, F₂⟩ hp ∈ rhs_triples := hi ⟨F₁, F₂⟩ hp
    simp only [rhs_triples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hfwd
    split_ifs
    · have h_eq := left_inv ⟨F₁, F₂⟩ hp
      simp only [bwd, mkSlice] at h_eq
      have hF₁_eq : (fwd ⟨F₁, F₂⟩ hp).1 ∪ {(fwd ⟨F₁, F₂⟩ hp).2.1} = F₁.val := by
        have := congr_arg Sigma.fst h_eq
        simp only at this
        have := congr_arg Subtype.val this
        exact this
      have hF₂_eq : (fwd ⟨F₁, F₂⟩ hp).1 ∪ {(fwd ⟨F₁, F₂⟩ hp).2.2} = F₂.val := by
        have := congr_arg Sigma.snd h_eq
        simp only at this
        have := congr_arg Subtype.val this
        exact this
      have : (⟨(fwd ⟨F₁, F₂⟩ hp).1 ∪ {(fwd ⟨F₁, F₂⟩ hp).2.1}, by rw [hF₁_eq]; exact F₁.property⟩ : Slice n (r - 1)) = F₁ := by
        ext1
        exact hF₁_eq
      rw [this]
      have : (⟨(fwd ⟨F₁, F₂⟩ hp).1 ∪ {(fwd ⟨F₁, F₂⟩ hp).2.2}, by rw [hF₂_eq]; exact F₂.property⟩ : Slice n (r - 1)) = F₂ := by
        ext1
        exact hF₂_eq
      rw [this]

  exact Finset.sum_bij' fwd bwd hi hj left_inv right_inv h_preserve

end
end Slice
