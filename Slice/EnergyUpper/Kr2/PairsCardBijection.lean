import Slice.EnergyUpper.Kr2.MaxOverlapStructure

/-!
# Overlap-`(r - 2)` fiber pairs as triples

`kr2_pairs_card_bijection`: the ordered pairs `(F₁, F₂)` of `(r - 1)`-fibers with
`|F₁ ∩ F₂| = r - 2` are as many as the triples `⟨K, (a, b)⟩` with `|K| = r - 2`, `a, b ∉ K`,
`a ≠ b`.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

set_option maxHeartbeats 400000
set_option linter.unusedVariables false
/--
For `2 < r`, the ordered pairs `(F₁, F₂)` of `(r - 1)`-fibers with `|F₁ ∩ F₂| = r - 2` are as many
as the triples `⟨K, (a, b)⟩` with `|K| = r - 2`, `a ∉ K`, `b ∉ K` and `a ≠ b`.

The bijection is
- forward: `(F₁, F₂) ↦ ⟨K, (a, b)⟩` with `K = F₁ ∩ F₂`, where `a` and `b` are the unique elements
  of the singletons `F₁ \ K` and `F₂ \ K` (taken as their `min'`);
- backward: `⟨K, (a, b)⟩ ↦ (K ∪ {a}, K ∪ {b})`.
-/
lemma _root_.Slice.UniqueTester.kr2_pairs_card_bijection (n r : ℕ) (hr : 2 < r) :
    (Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      (p.1.val ∩ p.2.val).card = r - 2)).card =
    (Finset.univ.filter (fun x : Σ K : Finset (Fin n), Fin n × Fin n =>
      x.1.card = r - 2 ∧ x.2.1 ∉ x.1 ∧ x.2.2 ∉ x.1 ∧ x.2.1 ≠ x.2.2)).card := by
  classical
  let lhs_set := Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
    (p.1.val ∩ p.2.val).card = r - 2)
  let rhs_sigma : Finset (Σ K : Finset (Fin n), Fin n × Fin n) :=
    Finset.univ.filter (fun ⟨K, ab⟩ => K.card = r - 2 ∧ ab.1 ∉ K ∧ ab.2 ∉ K ∧ ab.1 ≠ ab.2)

  -- Bijection `(F₁, F₂) ↔ ⟨K, (a, b)⟩` with `K = F₁ ∩ F₂`, `F₁ \ K = {a}`, `F₂ \ K = {b}`

  -- Forward map
  let fwd : ∀ (p : Slice n (r - 1) × Slice n (r - 1)), p ∈ lhs_set → Σ K : Finset (Fin n), Fin n × Fin n :=
    fun ⟨F₁, F₂⟩ hp => by
      let K := F₁.val ∩ F₂.val
      have hK : K.card = r - 2 := by
        simp only [lhs_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp
      -- `F₁ \ K` and `F₂ \ K` are singletons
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
      -- The unique elements, taken as `min'` of the singletons
      have hF₁_diff_nonempty : (F₁.val \ K).Nonempty := by
        rw [← Finset.card_pos]
        rw [hF₁_diff_card]
        norm_num
      have hF₂_diff_nonempty : (F₂.val \ K).Nonempty := by
        rw [← Finset.card_pos]
        rw [hF₂_diff_card]
        norm_num
      let a := (F₁.val \ K).min' hF₁_diff_nonempty
      let b := (F₂.val \ K).min' hF₂_diff_nonempty
      exact ⟨K, (a, b)⟩

  -- The slice `K ∪ {a}`
  let mkSlice (K : Finset (Fin n)) (a : Fin n) (hK : K.card = r - 2) (ha : a ∉ K) : Slice n (r - 1) :=
    have hcard : (K ∪ {a}).card = r - 1 := by
      rw [Finset.card_union_of_disjoint]; simp; omega
      simp [Finset.disjoint_singleton_right, ha]
    ⟨K ∪ {a}, hcard⟩

  -- Backward map
  let bwd : ∀ (x : Σ K : Finset (Fin n), Fin n × Fin n), x ∈ rhs_sigma → Slice n (r - 1) × Slice n (r - 1) :=
    fun ⟨K, ab⟩ h_sigma =>
      have hK_card : K.card = r - 2 := by
        simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
        exact h_sigma.1
      have ha_notin : ab.1 ∉ K := by
        simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
        exact h_sigma.2.1
      have hb_notin : ab.2 ∉ K := by
        simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
        exact h_sigma.2.2.1
      (mkSlice K ab.1 hK_card ha_notin, mkSlice K ab.2 hK_card hb_notin)

  -- The forward map lands in the triples
  have hi : ∀ (p : Slice n (r - 1) × Slice n (r - 1)) (hp : p ∈ lhs_set), fwd p hp ∈ rhs_sigma := by
    intro ⟨F₁, F₂⟩ hp
    simp only [lhs_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and, fwd]
    let K := F₁.val ∩ F₂.val
    have hK : K.card = r - 2 := hp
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
    -- `a ∉ K` and `b ∉ K`, since `a ∈ F₁ \ K` and `b ∈ F₂ \ K`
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
  have hj : ∀ (x : Σ K : Finset (Fin n), Fin n × Fin n) (hx : x ∈ rhs_sigma), bwd x hx ∈ lhs_set := by
    intro ⟨K, ab⟩ h_sigma
    have hK_card : K.card = r - 2 := by
      simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
      exact h_sigma.1
    have ha_notin : ab.1 ∉ K := by
      simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
      exact h_sigma.2.1
    have hb_notin : ab.2 ∉ K := by
      simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
      exact h_sigma.2.2.1
    simp only [lhs_set, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [bwd, mkSlice]
    -- `(K ∪ {a}) ∩ (K ∪ {b}) = K`
    have h_inter : (K ∪ {ab.1}) ∩ (K ∪ {ab.2}) = K := by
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
            have hab_ne : ab.1 ≠ ab.2 := by
              simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
              exact h_sigma.2.2.2
            have : ab.1 = ab.2 := hx.symm.trans hy
            contradiction
      · intro hx; constructor <;> left <;> exact hx
    rw [h_inter, hK_card]

  -- Backward after forward is the identity
  have left_inv : ∀ (p : Slice n (r - 1) × Slice n (r - 1)) (hp : p ∈ lhs_set),
      bwd (fwd p hp) (hi p hp) = p := by
    intro ⟨F₁, F₂⟩ hp
    simp only [lhs_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let K := F₁.val ∩ F₂.val
    have hK : K.card = r - 2 := hp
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
    ext1
    · ext1
      exact hF₁_eq.symm
    · ext1
      exact hF₂_eq.symm

  -- Forward after backward is the identity
  have right_inv : ∀ (x : Σ K : Finset (Fin n), Fin n × Fin n) (hx : x ∈ rhs_sigma),
      fwd (bwd x hx) (hj x hx) = x := by
    intro ⟨K, ab⟩ h_sigma
    simp only [rhs_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h_sigma
    obtain ⟨hK_card, ha_notin, hb_notin, hab_ne⟩ := h_sigma
    -- `(K ∪ {a}) \ K = {a}` and `(K ∪ {b}) \ K = {b}`
    have hF₁_diff : (K ∪ {ab.1}) \ K = {ab.1} := by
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
    have hF₂_diff : (K ∪ {ab.2}) \ K = {ab.2} := by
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
    have hK_inter : (K ∪ {ab.1}) ∩ (K ∪ {ab.2}) = K := by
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
            have : ab.1 = ab.2 := hx.symm.trans hy
            contradiction
      · intro hx; constructor <;> left <;> exact hx
    simp only [fwd, bwd, mkSlice]
    apply Sigma.ext
    · exact hK_inter
    -- The elements `a`, `b` are recovered
    · simp only [heq_eq_eq]
      have hne1 : ((K ∪ {ab.1}) \ ((K ∪ {ab.1}) ∩ (K ∪ {ab.2}))).Nonempty := by
        rw [hK_inter, hF₁_diff]
        exact Finset.singleton_nonempty _
      have hne2 : ((K ∪ {ab.2}) \ ((K ∪ {ab.1}) ∩ (K ∪ {ab.2}))).Nonempty := by
        rw [hK_inter, hF₂_diff]
        exact Finset.singleton_nonempty _
      have h1 : ((K ∪ {ab.1}) \ ((K ∪ {ab.1}) ∩ (K ∪ {ab.2}))).min' hne1 = ab.1 := by
        simp only [hK_inter, hF₁_diff, Finset.min'_singleton]
      have h2 : ((K ∪ {ab.2}) \ ((K ∪ {ab.1}) ∩ (K ∪ {ab.2}))).min' hne2 = ab.2 := by
        simp only [hK_inter, hF₂_diff, Finset.min'_singleton]
      rw [h1, h2]

  exact Finset.card_bij' fwd bwd hi hj left_inv right_inv

end
end Slice
