import Slice.EnergyUpper.Kr2.CompK

/-!
# Position uniformity for overlap-`(r - 2)` pairs

`kr2_position_uniformity`: for `2 < r < n`, `N = n - r + 1` and every pair of distinct positions
`(p_a, p_b)` in `{1, …, N + 1}`, exactly `C(n, r - 2)` triples `(K, a, b)` place `a` at position
`p_a` and `b` at position `p_b` in the sorted complement of `K`, one for each `K`. The file also
restates the triple count `kr2_pairs_count` with the bounds taken from a `SliceContext`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The number of triples `(K, a, b)` with `|K| = r - 2`, `a, b ∉ K` and `a ≠ b` is
`C(n, r - 2) · (N + 1) · N` (`kr2_pairs_count`, with the bounds taken from a `SliceContext`). -/
lemma _root_.Slice.UniqueTester.kr2_pairs_count'
    {n r : ℕ} [DecidableEq (Fin n)]
    (ctx : SliceContext n r) :
    let N := n - r + 1
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then (1 : ℝ) else 0)
    = (Nat.choose n (r - 2) : ℝ) * ((N + 1) * N : ℝ) := by
  exact kr2_pairs_count ctx.hr ctx.hrn

/-- Position uniformity for the overlap-`(r - 2)` triples.

For `2 < r < n`, `N = n - r + 1`, and positions `p_a ≠ p_b` in `{1, …, N + 1}`, there are exactly
`C(n, r - 2)` triples `(K, a, b)` with `|K| = r - 2`, `a, b ∉ K`, `a ≠ b`, such that `a` has
position `p_a` and `b` has position `p_b` in the sorted complement of `K`: one for each `K`, since
the position function is a bijection from `Kᶜ` onto `{1, …, N + 1}`.
-/
lemma _root_.Slice.UniqueTester.kr2_position_uniformity
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n) :
    let N := n - r + 1
    ∀ (p_a p_b : ℕ), p_a ≠ p_b → 1 ≤ p_a → p_a ≤ N+1 → 1 ≤ p_b → p_b ≤ N+1 →
      (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        if K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          if pos a = p_a ∧ pos b = p_b then (1 : ℝ) else 0
        else 0)
      = (Nat.choose n (r - 2) : ℝ) := by
  intro N p_a p_b h_ne h_pa_lo h_pa_hi h_pb_lo h_pb_hi
  classical

  -- For each `K`, exactly one pair `(a, b)` has positions `(p_a, p_b)`; then count the `K`.

  -- The complement of `K` has `N + 1` elements
  have h_compK_card : ∀ K : Finset (Fin n), K.card = r - 2 →
      (Finset.univ \ K).card = N + 1 := by
    intro K hK
    show (Finset.univ \ K).card = N + 1
    convert kr2_compK_card hr hrn hK

  -- The position function is a bijection from `Kᶜ` onto `{1, …, N + 1}`
  have pos_bij : ∀ K : Finset (Fin n), K.card = r - 2 →
      ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
        ∃! i : Fin n, i ∈ (Finset.univ \ K) ∧
          ((Finset.univ \ K).filter (fun j => j < i)).card + 1 = k := by
    intro K hK k hk_lo hk_hi
    let compK := Finset.univ \ K
    have hcompK_card : compK.card = N + 1 := h_compK_card K hK

    -- Some `i ∈ compK` has exactly `k - 1` elements of `compK` below it, so `pos i = k`
    have h_exists : ∃ i ∈ compK, (compK.filter (fun j => j < i)).card = k - 1 := by
      let count := fun i : {x // x ∈ compK} => (compK.filter (fun j => j < i.val)).card

      -- `count` is injective (strictly monotone)
      have h_inj : Function.Injective count := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ h_eq
        obtain hlt | heq | hgt := lt_trichotomy i j
        · -- `i < j` gives `count i < count j`
          have : count ⟨i, hi⟩ < count ⟨j, hj⟩ := by
            simp only [count]
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            constructor
            · intro z hz
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, lt_trans hz.2 hlt⟩
            · intro heq_filter
              have hi_in : i ∈ compK.filter (fun z => z < j) := by
                simp [Finset.mem_filter, hi, hlt]
              have hi_notin : i ∉ compK.filter (fun z => z < i) := by
                simp [Finset.mem_filter]
              rw [← heq_filter] at hi_in
              exact hi_notin hi_in
          omega
        · exact Subtype.ext heq
        · -- `j < i`: symmetric
          have : count ⟨j, hj⟩ < count ⟨i, hi⟩ := by
            simp only [count]
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            constructor
            · intro z hz
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, lt_trans hz.2 hgt⟩
            · intro heq_filter
              have hj_in : j ∈ compK.filter (fun z => z < i) := by
                simp [Finset.mem_filter, hj, hgt]
              have hj_notin : j ∉ compK.filter (fun z => z < j) := by
                simp [Finset.mem_filter]
              have : j ∈ compK.filter (fun z => z < j) := heq_filter ▸ hj_in
              exact hj_notin this
          omega

      -- The image of `count` has `N + 1` elements
      have h_image_card : (Finset.univ.image count).card = N + 1 := by
        rw [Finset.card_image_of_injective _ h_inj]
        have hcard_coe : Fintype.card { x // x ∈ compK } = compK.card := Fintype.card_coe compK
        exact hcard_coe.trans hcompK_card

      -- and lies in `range (N + 1)`
      have h_image_subset : Finset.univ.image count ⊆ Finset.range (N + 1) := by
        intro x hx
        obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hx
        simp only [count, Finset.mem_range]
        have : (compK.filter (fun j => j < i)).card < compK.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · exact Finset.filter_subset _ _
          · intro h_eq
            have : i ∈ compK.filter (fun j => j < i) := by rw [h_eq]; exact hi
            simp [Finset.mem_filter] at this
        rw [hcompK_card] at this
        omega

      -- so it is `range (N + 1)`
      have h_image_eq : Finset.univ.image count = Finset.range (N + 1) := by
        apply Finset.eq_of_subset_of_card_le h_image_subset
        rw [h_image_card, Finset.card_range]

      have : k - 1 ∈ Finset.univ.image count := by
        rw [h_image_eq]
        exact Finset.mem_range.mpr (by omega : k - 1 < N + 1)

      obtain ⟨⟨i, hi⟩, _, h_eq⟩ := Finset.mem_image.mp this
      simp only [count] at h_eq
      exact ⟨i, hi, h_eq⟩

    obtain ⟨i, hi_compK, hi_card⟩ := h_exists
    use i
    constructor
    · constructor
      · exact hi_compK
      · rw [hi_card]; omega
    · intro j ⟨hj_compK, hj_pos⟩
      have hj_in_compK : j ∈ compK := hj_compK
      have hi_eq : (compK.filter (fun z => z < i)).card + 1 = k := by rw [hi_card]; omega
      have hj_eq : (compK.filter (fun z => z < j)).card + 1 = k := hj_pos
      have h_counts_eq : (compK.filter (fun z => z < i)).card = (compK.filter (fun z => z < j)).card := by
        omega

      obtain hlt | heq | hgt := lt_trichotomy i j
      · -- `i < j` contradicts equal counts
        have : (compK.filter (fun z => z < i)).card < (compK.filter (fun z => z < j)).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro z hz
            simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hlt⟩
          · intro heq_filter
            have hi_in : i ∈ compK.filter (fun z => z < j) := by
              simp only [Finset.mem_filter]
              exact ⟨hi_compK, hlt⟩
            rw [← heq_filter] at hi_in
            simp only [Finset.mem_filter] at hi_in
            exact absurd hi_in.2 (lt_irrefl i)
        omega
      · exact heq.symm
      · -- `j < i`: symmetric
        have : (compK.filter (fun z => z < j)).card < (compK.filter (fun z => z < i)).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro z hz
            simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hgt⟩
          · intro heq_filter
            have hj_in : j ∈ compK.filter (fun z => z < i) := by
              simp only [Finset.mem_filter]
              exact ⟨hj_in_compK, hgt⟩
            rw [← heq_filter] at hj_in
            simp only [Finset.mem_filter] at hj_in
            exact absurd hj_in.2 (lt_irrefl j)
        omega

  -- For each `K` with `|K| = r - 2`, exactly one pair `(a, b)` has positions `(p_a, p_b)`
  have h_one_pair_per_K : ∀ K : Finset (Fin n), K.card = r - 2 →
      (∑ a : Fin n, ∑ b : Fin n,
        if a ∉ K ∧ b ∉ K ∧ a ≠ b then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          if pos a = p_a ∧ pos b = p_b then (1 : ℝ) else 0
        else 0) = 1 := by
    intro K hK
    -- The unique `a` with `pos a = p_a`
    obtain ⟨a_uniq, ⟨ha_compK, ha_pos⟩, ha_unique⟩ := pos_bij K hK p_a h_pa_lo h_pa_hi
    -- The unique `b` with `pos b = p_b`
    obtain ⟨b_uniq, ⟨hb_compK, hb_pos⟩, hb_unique⟩ := pos_bij K hK p_b h_pb_lo h_pb_hi
    -- `a ≠ b`, since `p_a ≠ p_b`
    have hab_ne : a_uniq ≠ b_uniq := by
      intro heq
      rw [heq] at ha_pos
      rw [ha_pos] at hb_pos
      exact absurd hb_pos.symm (Ne.symm h_ne)
    let compK := Finset.univ \ K
    let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1

    have ha_not_in_K : a_uniq ∉ K := by
      simp only [Finset.mem_sdiff] at ha_compK; exact ha_compK.2
    have hb_not_in_K : b_uniq ∉ K := by
      simp only [Finset.mem_sdiff] at hb_compK; exact hb_compK.2

    -- Only the term `(a, b)` contributes
    trans (∑ b : Fin n, if a_uniq ∉ K ∧ b ∉ K ∧ a_uniq ≠ b then
        if pos a_uniq = p_a ∧ pos b = p_b then (1 : ℝ) else 0 else 0)
    · apply Finset.sum_eq_single a_uniq
      · intro a _ ha_ne
        rw [Finset.sum_eq_zero]
        intro b _
        by_cases h_cond : a ∉ K ∧ b ∉ K ∧ a ≠ b
        · by_cases h_pos : pos a = p_a ∧ pos b = p_b
          · -- Another `a` with position `p_a` contradicts uniqueness
            have ha_mem : a ∈ compK := by
              simp only [compK, Finset.mem_sdiff]
              exact ⟨Finset.mem_univ _, h_cond.1⟩
            have : a = a_uniq := ha_unique a ⟨ha_mem, h_pos.1⟩
            exact absurd this ha_ne
          · rw [ite_eq_left h_cond, ite_eq_right h_pos]
        · rw [ite_eq_right h_cond]
      · intro h; exact absurd (Finset.mem_univ a_uniq) h
    trans (if a_uniq ∉ K ∧ b_uniq ∉ K ∧ a_uniq ≠ b_uniq then
        if pos a_uniq = p_a ∧ pos b_uniq = p_b then (1 : ℝ) else 0 else 0)
    · apply Finset.sum_eq_single b_uniq
      · intro b _ hb_ne
        by_cases h_cond : a_uniq ∉ K ∧ b ∉ K ∧ a_uniq ≠ b
        · by_cases h_pos : pos a_uniq = p_a ∧ pos b = p_b
          · -- Another `b` with position `p_b` contradicts uniqueness
            have hb_mem : b ∈ compK := by
              simp only [compK, Finset.mem_sdiff]
              exact ⟨Finset.mem_univ _, h_cond.2.1⟩
            have : b = b_uniq := hb_unique b ⟨hb_mem, h_pos.2⟩
            exact absurd this hb_ne
          · rw [ite_eq_left h_cond, ite_eq_right h_pos]
        · rw [ite_eq_right h_cond]
      · intro h; exact absurd (Finset.mem_univ b_uniq) h
    have h_cond : a_uniq ∉ K ∧ b_uniq ∉ K ∧ a_uniq ≠ b_uniq := ⟨ha_not_in_K, hb_not_in_K, hab_ne⟩
    have h_pos : pos a_uniq = p_a ∧ pos b_uniq = p_b := ⟨ha_pos, hb_pos⟩
    simp only [ite_eq_left h_cond, ite_eq_left h_pos]

  -- Pull the sum over `K` out and count the sets `K` with `|K| = r - 2`
  have h_rearrange : (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        if K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          if pos a = p_a ∧ pos b = p_b then (1 : ℝ) else 0
        else 0) =
      ∑ K : Finset (Fin n), if K.card = r - 2 then
        (∑ a : Fin n, ∑ b : Fin n,
          if a ∉ K ∧ b ∉ K ∧ a ≠ b then
            let compK := Finset.univ \ K
            let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
            if pos a = p_a ∧ pos b = p_b then (1 : ℝ) else 0
          else 0)
      else 0 := by
    congr 1; ext K
    by_cases hK : K.card = r - 2
    · rw [ite_eq_left hK]
      congr 1; ext a; congr 1; ext b
      by_cases hab : a ∉ K ∧ b ∉ K ∧ a ≠ b
      · rw [ite_eq_left (And.intro hK hab), ite_eq_left hab]
      · have h_not : ¬(K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b) := fun h => hab h.2
        rw [ite_eq_right h_not, ite_eq_right hab]
    · rw [ite_eq_right hK]
      trans (∑ a : Fin n, ∑ b : Fin n, (0 : ℝ))
      · congr 1; ext a; congr 1; ext b
        have h_not : ¬(K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b) := fun h => hK h.1
        rw [ite_eq_right h_not]
      · simp only [Finset.sum_const_zero]

  calc _ = ∑ K : Finset (Fin n), if K.card = r - 2 then
            (∑ a : Fin n, ∑ b : Fin n,
              if a ∉ K ∧ b ∉ K ∧ a ≠ b then
                let compK := Finset.univ \ K
                let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
                if pos a = p_a ∧ pos b = p_b then (1 : ℝ) else 0
              else 0)
          else 0 := h_rearrange
    _ = ∑ K : Finset (Fin n), if K.card = r - 2 then 1 else 0 := by
      congr 1; ext K
      split_ifs with hK
      · exact h_one_pair_per_K K hK
      · rfl
    _ = Nat.choose n (r - 2) := by
      -- The number of sets `K` with `|K| = r - 2` is `C(n, r - 2)`
      trans (↑(Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)).card)
      · rw [← Finset.sum_boole]
      · simp only [Nat.cast_inj]
        have h_eq : (Finset.univ.filter (fun K : Finset (Fin n) => K.card = r - 2)) =
                     (Finset.univ : Finset { s : Finset (Fin n) // s.card = r - 2 }).map
                       (Function.Embedding.subtype _) := by
          ext K
          rw [Finset.mem_filter, Finset.mem_map]
          constructor
          · rintro ⟨_, hK⟩
            exact ⟨⟨K, hK⟩, Finset.mem_univ _, rfl⟩
          · rintro ⟨S, _, hSK⟩
            exact ⟨Finset.mem_univ _,
              (congrArg Finset.card hSK).symm.trans S.property⟩
        rw [h_eq, Finset.card_map]
        have h_card := Fintype.card_finset_len (r - 2) (α := Fin n)
        simp only [Fintype.card_fin] at h_card
        rw [Finset.card_univ, h_card]

end
end Slice
