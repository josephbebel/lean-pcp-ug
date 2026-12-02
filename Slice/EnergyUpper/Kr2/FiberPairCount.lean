import Slice.EnergyUpper.Kr2.FiberOverlap

/-!
# Overlap-`(r - 2)` neighbours of a fiber

`fiber_kr2_pair_count`: a fiber `F : Slice n (r - 1)` has exactly `(r - 1) · N` fibers `F'` with
`|F ∩ F'| = r - 2`, where `N = n - r + 1`.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- A fiber `F : Slice n (r - 1)` has exactly `(r - 1) · N` fibers `F' ≠ F` with
`|F ∩ F'| = r - 2`, where `N = n - r + 1` (for `1 < r < n`).

Such an `F'` is `(F \ {a}) ∪ {b}` for a unique `a ∈ F` (`r - 1` choices) and `b ∉ F` (`N` choices,
the size of the complement of `F`). The proof is a bijection with `F × Fᶜ`.
-/
lemma _root_.Slice.UniqueTester.fiber_kr2_pair_count
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (F : Slice n (r - 1)) :
    let N := n - r + 1
    (Finset.univ.filter (fun F' : Slice n (r - 1) =>
      F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2)).card = (r - 1) * N := by
  intro N
  -- Bijection `F' ↦ (a, b)` with `F \ F' = {a}` and `F' \ F = {b}`, onto `F × Fᶜ`

  -- The complement of F has exactly N elements
  have h_compl_card : (Finset.univ \ F.val).card = N := by
    have h_card_F : F.val.card = r - 1 := F.property
    calc (Finset.univ \ F.val).card
        = Finset.card (Finset.univ : Finset (Fin n)) - (F.val ∩ Finset.univ).card := by
            apply Finset.card_sdiff
      _ = n - (F.val ∩ Finset.univ).card := by
            rw [Finset.card_univ, Fintype.card_fin]
      _ = n - F.val.card := by
            simp only [Finset.inter_eq_left.mpr (Finset.subset_univ F.val)]
      _ = n - (r - 1) := by rw [h_card_F]
      _ = N := by omega



  -- If `|F ∩ F'| = r - 2` and `|F| = |F'| = r - 1`, then `|F \ F'| = 1` and `|F' \ F| = 1`
  have h_diff_size : ∀ F' : Slice n (r - 1),
      F ≠ F' → (F.val ∩ F'.val).card = r - 2 →
      (F.val \ F'.val).card = 1 ∧ (F'.val \ F.val).card = 1 := by
    intro F' h_ne h_overlap
    have h_F_card : F.val.card = r - 1 := F.property
    have h_F'_card : F'.val.card = r - 1 := F'.property
    -- `|F \ F'| + |F ∩ F'| = |F|`
    constructor
    · have h_union_card : (F.val \ F'.val ∪ (F.val ∩ F'.val)).card = F.val.card := by
        rw [Finset.sdiff_union_inter]
      have h_disj : Disjoint (F.val \ F'.val) (F.val ∩ F'.val) := by
        exact Finset.disjoint_sdiff_inter F.val F'.val
      rw [Finset.card_union_of_disjoint h_disj, h_overlap, h_F_card] at h_union_card
      omega
    · have h_union_card : (F'.val \ F.val ∪ (F'.val ∩ F.val)).card = F'.val.card := by
        rw [Finset.sdiff_union_inter]
      have h_disj : Disjoint (F'.val \ F.val) (F'.val ∩ F.val) := by
        exact Finset.disjoint_sdiff_inter F'.val F.val
      have h_inter_comm : (F'.val ∩ F.val).card = (F.val ∩ F'.val).card := by
        rw [Finset.inter_comm]
      rw [Finset.card_union_of_disjoint h_disj, h_inter_comm, h_overlap, h_F'_card] at h_union_card
      omega

  -- For each partner `F'`, `F \ F'` is a singleton `{a}`
  have h_unique_elem_F : ∀ F' : Slice n (r - 1),
      F ≠ F' → (F.val ∩ F'.val).card = r - 2 →
      ∃ a, F.val \ F'.val = {a} := by
    intro F' h_ne h_overlap
    have h_card := (h_diff_size F' h_ne h_overlap).1
    exact Finset.card_eq_one.mp h_card

  have h_unique_elem_F' : ∀ F' : Slice n (r - 1),
      F ≠ F' → (F.val ∩ F'.val).card = r - 2 →
      ∃ b, F'.val \ F.val = {b} := by
    intro F' h_ne h_overlap
    have h_card := (h_diff_size F' h_ne h_overlap).2
    exact Finset.card_eq_one.mp h_card

  let forward : {F' : Slice n (r - 1) // F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2} →
                {ab : Fin n × Fin n // ab.1 ∈ F.val ∧ ab.2 ∉ F.val} :=
    fun ⟨F', h_ne, h_overlap⟩ =>
      let a := (h_unique_elem_F F' h_ne h_overlap).choose
      let b := (h_unique_elem_F' F' h_ne h_overlap).choose
      have ha_eq : F.val \ F'.val = {a} := (h_unique_elem_F F' h_ne h_overlap).choose_spec
      have hb_eq : F'.val \ F.val = {b} := (h_unique_elem_F' F' h_ne h_overlap).choose_spec
      have ha_mem : a ∈ F.val \ F'.val := by rw [ha_eq]; exact Finset.mem_singleton_self a
      have hb_mem : b ∈ F'.val \ F.val := by rw [hb_eq]; exact Finset.mem_singleton_self b
      have ha : a ∈ F.val := (Finset.mem_sdiff.mp ha_mem).1
      have hb : b ∉ F.val := (Finset.mem_sdiff.mp hb_mem).2
      ⟨(a, b), ⟨ha, hb⟩⟩

  -- The codomain `F × Fᶜ` has size `(r - 1) · N`
  have h_codomain_size :
      (Finset.univ.filter (fun ab : Fin n × Fin n => ab.1 ∈ F.val ∧ ab.2 ∉ F.val)).card
      = (r - 1) * N := by
    -- `|F × Fᶜ| = |F| · |Fᶜ|`
    have h_product :
        (Finset.univ.filter (fun ab : Fin n × Fin n => ab.1 ∈ F.val ∧ ab.2 ∉ F.val))
        = F.val ×ˢ (Finset.univ \ F.val) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
                 Finset.mem_sdiff]
    rw [h_product, Finset.card_product]
    have h_F_card : F.val.card = r - 1 := F.property
    rw [h_F_card, h_compl_card]


  have h_F_card : F.val.card = r - 1 := F.property


  -- The target set `F × Fᶜ`
  let target := F.val ×ˢ (Finset.univ \ F.val)

  -- `F'` is a partner of `F` iff `F' = (F \ {a}) ∪ {b}` with `a ∈ F`, `b ∉ F`
  have h_bij : ∀ (F' : Slice n (r - 1)),
      F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2 ↔
      ∃ (a b : Fin n), a ∈ F.val ∧ b ∉ F.val ∧
        F'.val = (F.val \ {a}) ∪ {b} := by
    intro F'
    constructor
    · -- Forward: a partner `F'` gives `(a, b)`
      intro ⟨h_ne, h_overlap⟩
      obtain ⟨a, ha_eq⟩ := h_unique_elem_F F' h_ne h_overlap
      obtain ⟨b, hb_eq⟩ := h_unique_elem_F' F' h_ne h_overlap
      use a, b
      have ha : a ∈ F.val := by
        have : a ∈ F.val \ F'.val := by rw [ha_eq]; exact Finset.mem_singleton_self a
        exact (Finset.mem_sdiff.mp this).1
      have hb : b ∉ F.val := by
        have : b ∈ F'.val \ F.val := by rw [hb_eq]; exact Finset.mem_singleton_self b
        exact (Finset.mem_sdiff.mp this).2
      refine ⟨ha, hb, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h_in_F : x ∈ F.val
        · left
          refine ⟨h_in_F, ?_⟩
          intro hxa
          have ha_in_diff : a ∈ F.val \ F'.val := by rw [ha_eq]; exact Finset.mem_singleton_self a
          have : a ∉ F'.val := (Finset.mem_sdiff.mp ha_in_diff).2
          rw [hxa] at hx
          exact this hx
        · right
          have : x ∈ F'.val \ F.val := Finset.mem_sdiff.mpr ⟨hx, h_in_F⟩
          rw [hb_eq] at this
          exact Finset.mem_singleton.mp this
      · intro hx
        cases hx with
        | inl h =>
          have ⟨hxF, hxa⟩ := h
          have : x ∉ F.val \ F'.val := by
            intro h_contra
            have hx_singleton : x ∈ ({a} : Finset (Fin n)) := by rw [← ha_eq]; exact h_contra
            exact hxa (Finset.mem_singleton.mp hx_singleton)
          by_contra hxF'
          exact this (Finset.mem_sdiff.mpr ⟨hxF, hxF'⟩)
        | inr h =>
          have hb_in_diff : b ∈ F'.val \ F.val := by rw [hb_eq]; exact Finset.mem_singleton_self b
          have : b ∈ F'.val := (Finset.mem_sdiff.mp hb_in_diff).1
          rw [h]
          exact this
    · -- Backward: `(a, b)` gives a partner
      intro ⟨a, b, ha, hb, hF'_eq⟩
      constructor
      · intro h_eq
        have : F.val = F'.val := congrArg Subtype.val h_eq
        rw [hF'_eq] at this
        have ha_mem : a ∈ (F.val \ {a}) ∪ {b} := by rw [← this]; exact ha
        rw [Finset.mem_union] at ha_mem
        cases ha_mem with
        | inl h =>
            have : a ∈ ({a} : Finset (Fin n)) := Finset.mem_singleton_self a
            have : a ∉ ({a} : Finset (Fin n)) := (Finset.mem_sdiff.mp h).2
            contradiction
        | inr h =>
            have : a = b := Finset.mem_singleton.mp h
            rw [this] at ha
            exact hb ha
      · -- `|F ∩ F'| = r - 2`
        rw [hF'_eq]
        -- `F ∩ ((F \ {a}) ∪ {b}) = F \ {a}`, since `b ∉ F`
        have h_inter : F.val ∩ ((F.val \ {a}) ∪ {b}) = F.val \ {a} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · intro ⟨hxF, hx⟩
            refine ⟨hxF, ?_⟩
            cases hx with
            | inl h => exact h.2
            | inr h =>
                rw [h] at hxF
                exfalso
                exact hb hxF
          · intro ⟨hxF, hxa⟩
            exact ⟨hxF, Or.inl ⟨hxF, hxa⟩⟩
        rw [h_inter]
        -- `|F \ {a}| = r - 2`
        have h_erase_eq : F.val.erase a = F.val \ {a} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
          tauto
        rw [← h_erase_eq, Finset.card_erase_of_mem ha, h_F_card]
        omega

  have h_card_eq : (Finset.univ.filter (fun F' : Slice n (r - 1) =>
          F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2)).card = target.card := by
    classical
    let lhs_set := Finset.univ.filter (fun F' : Slice n (r - 1) =>
      F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2)

    -- The pair `(min' (F \ F'), min' (F' \ F))`
    let mkPair (F' : Slice n (r - 1)) (ha : (F.val \ F'.val).Nonempty)
               (hb : (F'.val \ F.val).Nonempty) : Fin n × Fin n :=
      ((F.val \ F'.val).min' ha, (F'.val \ F.val).min' hb)

    let fwd (F' : Slice n (r - 1)) (hp : F' ∈ lhs_set) : Fin n × Fin n :=
      mkPair F'
        (Finset.card_pos.mp (by
          have ⟨h_ne, h_overlap⟩ := (Finset.mem_filter.mp hp).2
          have ⟨h_diff_a, _⟩ := h_diff_size F' h_ne h_overlap
          rw [h_diff_a]; norm_num : 0 < (F.val \ F'.val).card))
        (Finset.card_pos.mp (by
          have ⟨h_ne, h_overlap⟩ := (Finset.mem_filter.mp hp).2
          have ⟨_, h_diff_b⟩ := h_diff_size F' h_ne h_overlap
          rw [h_diff_b]; norm_num : 0 < (F'.val \ F.val).card))

    -- The fiber `(F \ {a}) ∪ {b}`
    let mkSlice (a b : Fin n) (ha : a ∈ F.val) (hb : b ∉ F.val) : Slice n (r - 1) :=
      have hcard : ((F.val \ {a}) ∪ {b}).card = r - 1 := by
        have h_disj : Disjoint (F.val \ {a}) {b} := by
          rw [Finset.disjoint_singleton_right]
          intro h_contra
          exact hb ((Finset.mem_sdiff.mp h_contra).1)
        rw [Finset.card_union_of_disjoint h_disj]
        have h_card_erase : (F.val \ {a}).card = F.val.card - 1 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha]
        rw [h_card_erase, h_F_card, Finset.card_singleton]
        omega
      ⟨(F.val \ {a}) ∪ {b}, hcard⟩

    let bwd : ∀ (ab : Fin n × Fin n), ab ∈ target → Slice n (r - 1) :=
      fun ⟨a, b⟩ hab =>
        have ha_in : a ∈ F.val := by
          simp only [target, Finset.mem_product, Finset.mem_sdiff,
                     Finset.mem_univ, true_and] at hab
          exact hab.1
        have hb_notin : b ∉ F.val := by
          simp only [target, Finset.mem_product, Finset.mem_sdiff,
                     Finset.mem_univ, true_and] at hab
          exact hab.2
        mkSlice a b ha_in hb_notin

    have hi : ∀ (F' : Slice n (r - 1)) (hp : F' ∈ lhs_set), fwd F' hp ∈ target := by
      intro F' hp
      have ⟨h_ne, h_overlap⟩ := (Finset.mem_filter.mp hp).2
      have ⟨h_diff_a, h_diff_b⟩ := h_diff_size F' h_ne h_overlap
      simp only [target, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
      show (fwd F' hp).1 ∈ F.val ∧ (fwd F' hp).2 ∉ F.val
      have ha_nonempty : (F.val \ F'.val).Nonempty :=
        Finset.card_pos.mp (by rw [h_diff_a]; norm_num)
      have hb_nonempty : (F'.val \ F.val).Nonempty :=
        Finset.card_pos.mp (by rw [h_diff_b]; norm_num)
      simp only [fwd, mkPair]
      constructor
      · exact (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1
      · exact (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

    have hj : ∀ (ab : Fin n × Fin n) (hab : ab ∈ target), bwd ab hab ∈ lhs_set := by
      intro ⟨a, b⟩ hab
      simp only [target, Finset.mem_product, Finset.mem_sdiff,
                 Finset.mem_univ, true_and] at hab
      simp only [lhs_set, Finset.mem_filter, Finset.mem_univ, true_and, bwd]
      exact (h_bij (mkSlice a b hab.1 hab.2)).mpr ⟨a, b, hab.1, hab.2, rfl⟩

    -- Left inverse
    have left_inv : ∀ (F' : Slice n (r - 1)) (hp : F' ∈ lhs_set),
        bwd (fwd F' hp) (hi F' hp) = F' := by
      intro F' hp
      have ⟨h_ne, h_overlap⟩ := (Finset.mem_filter.mp hp).2
      have ⟨h_diff_a, h_diff_b⟩ := h_diff_size F' h_ne h_overlap
      have ⟨a, b, ha_mem, hb_nmem, hF'_eq⟩ := (h_bij F').mp ⟨h_ne, h_overlap⟩

      have ha_nonempty : (F.val \ F'.val).Nonempty := by
        rw [← Finset.card_pos, h_diff_a]; norm_num
      have hb_nonempty : (F'.val \ F.val).Nonempty := by
        rw [← Finset.card_pos, h_diff_b]; norm_num

      have h_diff_a_singleton : F.val \ F'.val = {a} := by
        rw [hF'_eq]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨hxF, hx⟩
          by_cases hxa : x = a
          · exact hxa
          · exfalso; apply hx; left; exact ⟨hxF, hxa⟩
        · intro hx; rw [hx]
          refine ⟨ha_mem, ?_⟩
          intro h; cases h with
          | inl h => exact h.2 rfl
          | inr h => exact hb_nmem (h ▸ ha_mem)

      have h_diff_b_singleton : F'.val \ F.val = {b} := by
        rw [hF'_eq]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨hx, hxF⟩
          cases hx with
          | inl h => exfalso; exact hxF h.1
          | inr h => exact h
        · intro hx; rw [hx]; exact ⟨Or.inr rfl, hb_nmem⟩

      -- `min'` of a singleton is its element
      have ha_min : ∀ h, (F.val \ F'.val).min' h = a := by
        intro h
        simp only [h_diff_a_singleton, Finset.min'_singleton]

      have hb_min : ∀ h, (F'.val \ F.val).min' h = b := by
        intro h
        simp only [h_diff_b_singleton, Finset.min'_singleton]

      simp only [fwd, bwd, mkPair, mkSlice]
      ext1
      simp only
      rw [ha_min, hb_min, hF'_eq]

    -- Right inverse
    have right_inv : ∀ (ab : Fin n × Fin n) (hab : ab ∈ target),
        fwd (bwd ab hab) (hj ab hab) = ab := by
      intro ⟨a, b⟩ hab
      simp only [target, Finset.mem_product, Finset.mem_sdiff,
                 Finset.mem_univ, true_and] at hab

      have h_diff_a_singleton : F.val \ ((F.val \ {a}) ∪ {b}) = {a} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨hxF, hx⟩
          by_cases hxa : x = a
          · exact hxa
          · exfalso; apply hx; left; exact ⟨hxF, hxa⟩
        · intro hx; rw [hx]
          refine ⟨hab.1, ?_⟩
          intro h; cases h with
          | inl h => exact h.2 rfl
          | inr h => exact hab.2 (h ▸ hab.1)

      have h_diff_b_singleton : ((F.val \ {a}) ∪ {b}) \ F.val = {b} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨hx, hxF⟩
          cases hx with
          | inl h => exfalso; exact hxF h.1
          | inr h => exact h
        · intro hx; rw [hx]; exact ⟨Or.inr rfl, hab.2⟩

      simp only [fwd, bwd, mkPair, mkSlice]

      have h_diff_a_eq : F.val \ ((F.val \ {a}) ∪ {b}) = {a} := h_diff_a_singleton
      have h_diff_b_eq : ((F.val \ {a}) ∪ {b}) \ F.val = {b} := h_diff_b_singleton

      ext
      · simp only [h_diff_a_eq, Finset.min'_singleton]
      · simp only [h_diff_b_eq, Finset.min'_singleton]

    exact Finset.card_bij' fwd bwd hi hj left_inv right_inv

  calc (Finset.univ.filter (fun F' : Slice n (r - 1) =>
          F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2)).card
      = target.card := h_card_eq
    _ = (F.val ×ˢ (Finset.univ \ F.val)).card := rfl
    _ = F.val.card * (Finset.univ \ F.val).card := Finset.card_product _ _
    _ = (r - 1) * N := by rw [h_F_card, h_compl_card]

end
end Slice
