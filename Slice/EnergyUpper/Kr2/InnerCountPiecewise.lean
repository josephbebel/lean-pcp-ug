import Slice.EnergyUpper.Kr2.RegionCount
import Slice.EnergyUpper.Helpers

/-!
# Piecewise formula for the inner count of an overlap-`(r - 2)` pair

`innerCount_kr2_piecewise_formula`: for fibers `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}` with
`|K| = r - 2`, the number of coordinates outside `F₁ ∪ F₂` whose ranks lie below both thresholds
`T₁ = T(F₁)`, `T₂ = T(F₂)` is `R₁ + R₂ + R₃`, a sum of truncated minima in `T₁`, `T₂` and the
positions `p_a < p_b` of `a`, `b` in the complement of `K`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Piecewise formula for `innerCount` of a fiber pair with overlap `r - 2`.

Let `2 < r < n` and let `F₁ ≠ F₂` be `(r - 1)`-fibers with `|F₁ ∩ F₂| = r - 2`. Then there are `K`,
`a ≠ b` with `|K| = r - 2`, `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}`, and the positions `p_a ≠ p_b` of `a`,
`b` in the sorted complement `compK` of `K` lie in `{1, …, N + 1}`, `N = n - r + 1`. If moreover
`p_a < p_b`, then with `T₁ = T(F₁)`, `T₂ = T(F₂)`,

  `innerCount F₁ F₂ = min(p_a - 1, T₁, T₂) + (min(p_b - 1, T₁ + 1, T₂) - p_a)`
  `                 + (min(N + 1, T₁ + 1, T₂ + 1) - p_b)`

(truncated subtraction). The formula is proved only in the case `p_a < p_b`; the statement
records it as an implication.

For `i ∈ compK \ {a, b}` with position `j`, `fiberRank F₁ i = j - 1 - [p_a < j]` and
`fiberRank F₂ i = j - 1 - [p_b < j]`. So the coordinates outside `F₁ ∪ F₂` split into three
regions:
- region 1 (`j < p_a`): both ranks are `j - 1`, and the condition is `j ≤ min T₁ T₂`;
- region 2 (`p_a < j < p_b`): the ranks are `j - 2` and `j - 1`, and the condition is
  `j ≤ min (T₁ + 1) T₂`;
- region 3 (`j > p_b`): both ranks are `j - 2`, and the condition is `j ≤ min (T₁ + 1) (T₂ + 1)`.
Counting each region gives the three terms.
-/
lemma _root_.Slice.UniqueTester.innerCount_kr2_piecewise_formula
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1))
    (h_ne : F₁ ≠ F₂)
    (h_overlap : (F₁.val ∩ F₂.val).card = r - 2) :
    let hr_pos : 0 < r := by omega
    let N := n - r + 1
    ∃ (K : Finset (Fin n)) (a b : Fin n) (p_a p_b : ℕ),
      -- `K`, `a`, `b` as in `kr2_pair_structure`
      K.card = r - 2 ∧
      F₁.val = K ∪ {a} ∧
      F₂.val = K ∪ {b} ∧
      a ≠ b ∧
      -- Positions in the complement of `K`
      1 ≤ p_a ∧ p_a ≤ N + 1 ∧
      1 ≤ p_b ∧ p_b ≤ N + 1 ∧
      p_a ≠ p_b ∧
      -- `p_a`, `p_b` are the positions of `a`, `b`
      (let compK := Finset.univ \ K
       let pos := fun x : Fin n => (compK.filter (fun y => y < x)).card + 1
       p_a = pos a ∧ p_b = pos b) ∧
      -- The formula, in the case `p_a < p_b`
      (p_a < p_b →
        ∃ (T₁ T₂ : ℕ),
          T₁ = fiberCount hr_pos U F₁ ∧
          T₂ = fiberCount hr_pos U F₂ ∧
          innerCount (by omega : 1 < r) U F₁ F₂ =
            -- Region 1, `j < p_a`: both ranks are `j - 1`
            (Nat.min (p_a - 1) (Nat.min T₁ T₂)  : ℝ)
            -- Region 2, `p_a < j < p_b`: the ranks are `j - 2` and `j - 1`
            + (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
            -- Region 3, `j > p_b`: both ranks are `j - 2`
            + (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)) := by
  intro hr_pos N

  -- `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}` (`kr2_pair_structure`)
  obtain ⟨K, a, b, hK_card, ha_ne_b, ha_notin_K, hb_notin_K, hK_inter, hF1_eq, hF2_eq⟩ :=
    kr2_pair_structure hr hrn F₁ F₂ h_ne h_overlap

  set compK := Finset.univ \ K with hcompK_def

  -- The complement of `K` has `N + 1` elements
  have hcompK_card : compK.card = N + 1 := by
    have h := compK_card hr hrn K hK_card
    simp only [N]
    omega

  -- Both `a` and `b` lie in the complement of `K`
  have ha_in_compK : a ∈ compK := by
    simp only [compK, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ha_notin_K

  have hb_in_compK : b ∈ compK := by
    simp only [compK, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hb_notin_K

  -- The position of `x` is one more than the number of elements of `compK` below `x`
  let pos : Fin n → ℕ := fun x => (compK.filter (fun y => y < x)).card + 1

  set p_a := pos a with hp_a_def
  set p_b := pos b with hp_b_def

  have hp_a_bounds : 1 ≤ p_a ∧ p_a ≤ N + 1 := by
    constructor
    · simp only [p_a, pos]
      omega
    · simp only [p_a, pos]
      have h1 : (compK.filter (fun y => y < a)).card < compK.card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · exact Finset.filter_subset _ _
        · intro h_eq
          have ha_in_filter : a ∈ compK.filter (fun y => y < a) := by
            rw [h_eq]
            exact ha_in_compK
          simp only [Finset.mem_filter] at ha_in_filter
          exact (lt_irrefl a) ha_in_filter.2
      have h2 : compK.card = N + 1 := hcompK_card
      omega

  have hp_b_bounds : 1 ≤ p_b ∧ p_b ≤ N + 1 := by
    constructor
    · simp only [p_b, pos]
      omega
    · simp only [p_b, pos]
      have h1 : (compK.filter (fun y => y < b)).card < compK.card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · exact Finset.filter_subset _ _
        · intro h_eq
          have hb_in_filter : b ∈ compK.filter (fun y => y < b) := by
            rw [h_eq]
            exact hb_in_compK
          simp only [Finset.mem_filter] at hb_in_filter
          exact (lt_irrefl b) hb_in_filter.2
      have h2 : compK.card = N + 1 := hcompK_card
      omega

  -- `p_a ≠ p_b`, since `a ≠ b` both lie in `compK`
  have hp_a_ne_p_b : p_a ≠ p_b := by
    intro heq
    simp only [p_a, p_b, pos] at heq
    have h_card_eq : (compK.filter (fun y => y < a)).card = (compK.filter (fun y => y < b)).card := by
      omega
    obtain hab | hba := Ne.lt_or_gt ha_ne_b
    · have h1 : a ∈ compK.filter (fun y => y < b) := by
        simp only [Finset.mem_filter]
        exact ⟨ha_in_compK, hab⟩
      have h2 : a ∉ compK.filter (fun y => y < a) := by
        simp only [Finset.mem_filter, not_and, not_lt]
        intro _
        exact le_rfl
      have h_subset : compK.filter (fun y => y < a) ⊆ compK.filter (fun y => y < b) := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hy.2 hab⟩
      have h_strict : (compK.filter (fun y => y < a)).card < (compK.filter (fun y => y < b)).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨h_subset, fun h_eq => h2 (h_eq ▸ h1)⟩
      omega
    · have h1 : b ∈ compK.filter (fun y => y < a) := by
        simp only [Finset.mem_filter]
        exact ⟨hb_in_compK, hba⟩
      have h2 : b ∉ compK.filter (fun y => y < b) := by
        simp only [Finset.mem_filter, not_and, not_lt]
        intro _
        exact le_rfl
      have h_subset : compK.filter (fun y => y < b) ⊆ compK.filter (fun y => y < a) := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hy.2 hba⟩
      have h_strict : (compK.filter (fun y => y < b)).card < (compK.filter (fun y => y < a)).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨h_subset, fun h_eq => h2 (h_eq ▸ h1)⟩
      omega

  use K, a, b, p_a, p_b

  constructor
  · exact hK_card
  constructor
  · exact hF1_eq
  constructor
  · exact hF2_eq
  constructor
  · exact ha_ne_b
  constructor
  · exact hp_a_bounds.1
  constructor
  · exact hp_a_bounds.2
  constructor
  · exact hp_b_bounds.1
  constructor
  · exact hp_b_bounds.2
  constructor
  · exact hp_a_ne_p_b

  constructor
  · constructor
    · exact hp_a_def
    · exact hp_b_def

  -- The formula in the case `p_a < p_b`
  intro hp_a_lt_p_b

  use fiberCount hr_pos U F₁, fiberCount hr_pos U F₂

  constructor
  · rfl
  constructor
  · rfl

  set T₁ := fiberCount hr_pos U F₁ with hT₁_def
  set T₂ := fiberCount hr_pos U F₂ with hT₂_def

  -- `x ∉ F₁ ↔ x ∈ compK ∧ x ≠ a`
  have hnotF1_iff : ∀ x : Fin n, x ∉ (F₁ : Finset (Fin n)) ↔ (x ∈ compK ∧ x ≠ a) := by
    intro x
    rw [hF1_eq]
    simp only [Finset.mem_union, Finset.mem_singleton, compK, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto

  -- `x ∉ F₂ ↔ x ∈ compK ∧ x ≠ b`
  have hnotF2_iff : ∀ x : Fin n, x ∉ (F₂ : Finset (Fin n)) ↔ (x ∈ compK ∧ x ≠ b) := by
    intro x
    rw [hF2_eq]
    simp only [Finset.mem_union, Finset.mem_singleton, compK, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto

  -- Only coordinates `i ∈ compK \ {a, b}` contribute to `innerCount`
  have h_innerCount_restrict : innerCount (by omega : 1 < r) U F₁ F₂ =
      ∑ i ∈ compK \ {a, b},
        (if fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂ then (1 : ℝ) else 0) := by
    unfold innerCount
    classical
    -- `i ∉ F₁ ∧ i ∉ F₂ ↔ i ∈ compK ∧ i ≠ a ∧ i ≠ b`
    have h_equiv : ∀ i : Fin n,
        (i ∉ (F₁ : Finset (Fin n)) ∧ i ∉ (F₂ : Finset (Fin n))) ↔
        (i ∈ compK ∧ i ≠ a ∧ i ≠ b) := by
      intro i
      constructor
      · intro ⟨h1, h2⟩
        have h1' := (hnotF1_iff i).mp h1
        have h2' := (hnotF2_iff i).mp h2
        exact ⟨h1'.1, h1'.2, h2'.2⟩
      · intro ⟨h1, h2, h3⟩
        constructor
        · exact (hnotF1_iff i).mpr ⟨h1, h2⟩
        · exact (hnotF2_iff i).mpr ⟨h1, h3⟩
    have : ∑ i : Fin n,
        (if i ∉ (F₁ : Finset _) ∧ fiberRank F₁ i < T₁ ∧ i ∉ (F₂ : Finset _) ∧ fiberRank F₂ i < T₂
         then (1 : ℝ) else 0) =
        ∑ i : Fin n,
        (if i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧ fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂
         then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ compK ∧ i ≠ a ∧ i ≠ b
      · have heq := (h_equiv i).mpr h
        by_cases hr : fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂
        · have lhs : (if i ∉ (F₁ : Finset (Fin n)) ∧ fiberRank F₁ i < T₁ ∧
                          i ∉ (F₂ : Finset (Fin n)) ∧ fiberRank F₂ i < T₂
                      then (1 : ℝ) else 0) = 1 := by
            simp [heq.1, heq.2, hr.1, hr.2]
          have rhs : (if i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧ fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂
                      then (1 : ℝ) else 0) = 1 := by
            simp [h.1, h.2.1, h.2.2, hr.1, hr.2]
          rw [lhs, rhs]
        · have lhs : (if i ∉ (F₁ : Finset (Fin n)) ∧ fiberRank F₁ i < T₁ ∧
                          i ∉ (F₂ : Finset (Fin n)) ∧ fiberRank F₂ i < T₂
                      then (1 : ℝ) else 0) = 0 := by
            have : ¬(i ∉ (F₁ : Finset (Fin n)) ∧ fiberRank F₁ i < T₁ ∧
                     i ∉ (F₂ : Finset (Fin n)) ∧ fiberRank F₂ i < T₂) := by
              intro ⟨_, hrank1, _, hrank2⟩
              exact hr ⟨hrank1, hrank2⟩
            simp [this]
          have rhs : (if i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧ fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂
                      then (1 : ℝ) else 0) = 0 := by
            have : ¬(i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧ fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) := by
              intro ⟨_, _, _, hrank1, hrank2⟩
              exact hr ⟨hrank1, hrank2⟩
            simp [this]
          rw [lhs, rhs]
      · have hneq : ¬(i ∉ (F₁ : Finset (Fin n)) ∧ i ∉ (F₂ : Finset (Fin n))) := by
          intro hcontra
          exact h ((h_equiv i).mp hcontra)
        have lhs : (if i ∉ (F₁ : Finset (Fin n)) ∧ fiberRank F₁ i < T₁ ∧
                        i ∉ (F₂ : Finset (Fin n)) ∧ fiberRank F₂ i < T₂
                    then (1 : ℝ) else 0) = 0 := by
          have : ¬(i ∉ (F₁ : Finset (Fin n)) ∧ fiberRank F₁ i < T₁ ∧
                   i ∉ (F₂ : Finset (Fin n)) ∧ fiberRank F₂ i < T₂) := by
            intro ⟨h1, _, h2, _⟩
            exact hneq ⟨h1, h2⟩
          simp [this]
        have rhs : (if i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧ fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂
                    then (1 : ℝ) else 0) = 0 := by
          have : ¬(i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧ fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) := by
            intro ⟨h1, h2, h3, _, _⟩
            exact h ⟨h1, h2, h3⟩
          simp [this]
        rw [lhs, rhs]
    rw [this]
    conv_lhs => rw [← Finset.sum_filter]
    have h_set_eq : (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ compK ∧ i ≠ a ∧ i ≠ b ∧
                                                    fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) =
                    (compK \ {a, b}).filter (fun i => fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
                 Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    rw [h_set_eq, Finset.sum_filter]

  -- The position function is a bijection from `compK` onto `{1, …, N + 1}`
  have pos_bij : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 → ∃! i : Fin n, i ∈ compK ∧ pos i = k := by
    intro k hk_lo hk_hi


    classical
    have h_exists : ∃ i ∈ compK, (compK.filter (fun j => j < i)).card = k - 1 := by



      have h_bound : k - 1 ≤ N := by omega


      have h_fiber_nonempty : {i ∈ compK | (compK.filter (fun j => j < i)).card = k - 1}.Nonempty := by
        classical

        let count := fun i : {x // x ∈ compK} => (compK.filter (fun j => j < i.val)).card

        have h_inj : Function.Injective count := by
          intro ⟨i, hi⟩ ⟨j, hj⟩ h_eq
          obtain hlt | heq | hgt := lt_trichotomy i j
          · have : count ⟨i, hi⟩ < count ⟨j, hj⟩ := by
              simp only [count]
              apply Finset.card_lt_card
              apply Finset.ssubset_iff_subset_ne.mpr
              constructor
              · intro z hz
                simp only [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, lt_trans hz.2 hlt⟩
              · intro heq_filter
                have hi_in : i ∈ compK.filter (fun z => z < j) := by
                  simp only [Finset.mem_filter]
                  exact ⟨hi, hlt⟩
                have hi_notin : i ∉ compK.filter (fun z => z < i) := by
                  simp only [Finset.mem_filter, not_and, not_lt]
                  intro _
                  exact le_rfl
                rw [← heq_filter] at hi_in
                exact hi_notin hi_in
            omega
          · exact Subtype.ext heq
          · have : count ⟨j, hj⟩ < count ⟨i, hi⟩ := by
              simp only [count]
              apply Finset.card_lt_card
              apply Finset.ssubset_iff_subset_ne.mpr
              constructor
              · intro z hz
                simp only [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, lt_trans hz.2 hgt⟩
              · intro heq_filter
                have hj_in : j ∈ compK.filter (fun z => z < i) := by
                  simp only [Finset.mem_filter]
                  exact ⟨hj, hgt⟩
                have hj_notin : j ∉ compK.filter (fun z => z < j) := by
                  simp only [Finset.mem_filter, not_and, not_lt]
                  intro _
                  exact le_rfl
                have : j ∈ compK.filter (fun z => z < j) := heq_filter ▸ hj_in
                exact hj_notin this
            omega

        have h_image_card : (Finset.univ.image count).card = N + 1 := by
          rw [Finset.card_image_of_injective _ h_inj]
          have hcard_coe : Fintype.card {x // x ∈ compK} = compK.card := Fintype.card_coe compK
          exact hcard_coe.trans hcompK_card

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
              have hi_in : i ∈ compK.filter (fun j => j < i) := by
                rw [h_eq]
                exact hi
              simp only [Finset.mem_filter] at hi_in
              exact (lt_irrefl i) hi_in.2
          rw [hcompK_card] at this
          omega

        have h_image_eq : Finset.univ.image count = Finset.range (N + 1) := by
          apply Finset.eq_of_subset_of_card_le h_image_subset
          rw [h_image_card, Finset.card_range]

        have : k - 1 ∈ Finset.univ.image count := by
          rw [h_image_eq]
          exact Finset.mem_range.mpr (by omega : k - 1 < N + 1)

        obtain ⟨⟨i, hi⟩, _, h_eq⟩ := Finset.mem_image.mp this
        use i
        simp only [Finset.mem_filter, count] at h_eq ⊢
        exact ⟨hi, h_eq⟩

      obtain ⟨i, hi⟩ := h_fiber_nonempty
      simp only [Finset.mem_filter] at hi
      exact ⟨i, hi.1, hi.2⟩

    obtain ⟨i, hi_compK, hi_card⟩ := h_exists
    use i
    constructor
    · constructor
      · exact hi_compK
      · simp only [pos]
        rw [hi_card]
        omega
    · intro j ⟨hj_compK, hj_pos⟩
      obtain hlt | heq | hgt := lt_trichotomy i j
      · have : (compK.filter (fun z => z < i)).card < (compK.filter (fun z => z < j)).card := by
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
            have hi_notin : i ∉ compK.filter (fun z => z < i) := by
              simp only [Finset.mem_filter, not_and, not_lt]
              intro _
              exact le_rfl
            rw [← heq_filter] at hi_in
            exact hi_notin hi_in
        simp only [pos] at hj_pos
        rw [hi_card] at this
        omega
      · exact heq.symm
      · have : (compK.filter (fun z => z < j)).card < (compK.filter (fun z => z < i)).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro z hz
            simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hgt⟩
          · intro heq_filter
            have hj_in : j ∈ compK.filter (fun z => z < i) := by
              simp only [Finset.mem_filter]
              exact ⟨hj_compK, hgt⟩
            have hj_notin : j ∉ compK.filter (fun z => z < j) := by
              simp only [Finset.mem_filter, not_and, not_lt]
              intro _
              exact le_rfl
            rw [← heq_filter] at hj_in
            exact hj_notin hj_in
        simp only [pos] at hj_pos
        rw [hi_card] at this
        omega

  -- The position function is strictly increasing on `compK`
  have pos_mono : ∀ x y : Fin n, x ∈ compK → y ∈ compK → x < y → pos x < pos y := by
    intro x y hx hy hxy
    simp only [pos]
    have : (compK.filter (fun z => z < x)).card < (compK.filter (fun z => z < y)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hxy⟩
      · intro heq
        have hx_in : x ∈ compK.filter (fun z => z < y) := by
          simp only [Finset.mem_filter]
          exact ⟨hx, hxy⟩
        rw [← heq] at hx_in
        simp only [Finset.mem_filter] at hx_in
        exact (lt_irrefl x) hx_in.2
    omega

  -- Rank formula: for `i ∈ compK \ {a, b}`, `fiberRank F₁ i = pos i - 1 - [a < i]` and
  -- `fiberRank F₂ i = pos i - 1 - [b < i]`
  have fiberRank_formula : ∀ i : Fin n,
      i ∈ compK → i ≠ a → i ≠ b →
      (fiberRank F₁ i = pos i - 1 - (if a < i then 1 else 0) ∧
       fiberRank F₂ i = pos i - 1 - (if b < i then 1 else 0)) := by
    intro i hi_compK hi_ne_a hi_ne_b

    constructor

    -- `fiberRank F₁ i`
    · unfold fiberRank
      classical

      have h_filter_eq : (Finset.univ.filter (fun y => y ∉ (F₁ : Finset (Fin n)) ∧ y < i)) =
                         (Finset.univ.filter (fun y => y ∈ compK ∧ y ≠ a ∧ y < i)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          rw [hnotF1_iff] at h1
          exact ⟨h1.1, h1.2, h2⟩
        · intro ⟨h1, h2, h3⟩
          constructor
          · rw [hnotF1_iff]
            exact ⟨h1, h2⟩
          · exact h3

      rw [h_filter_eq]

      have h_restrict : (Finset.univ.filter (fun y => y ∈ compK ∧ y ≠ a ∧ y < i)) =
                        compK.filter (fun y => y ≠ a ∧ y < i) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]

      rw [h_restrict]

      have h_split : compK.filter (fun y => y ≠ a ∧ y < i) =
                     (compK.filter (fun y => y < i)) \ {a} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
        tauto

      rw [h_split]

      simp only [pos]
      by_cases ha_lt_i : a < i
      · have ha_in_filter : a ∈ compK.filter (fun y => y < i) := by
          simp only [Finset.mem_filter]
          exact ⟨ha_in_compK, ha_lt_i⟩
        have h_card : ((compK.filter (fun y => y < i)) \ {a}).card =
                      (compK.filter (fun y => y < i)).card - 1 := by
          have h_union : (compK.filter (fun y => y < i)) \ {a} ∪ {a} = compK.filter (fun y => y < i) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · intro h
              cases h with
              | inl h => exact h.1
              | inr h => rw [h]; exact ha_in_filter
            · intro hx
              by_cases hxa : x = a
              · right; exact hxa
              · left; exact ⟨hx, hxa⟩
          have h_disj : Disjoint ((compK.filter (fun y => y < i)) \ {a}) {a} := by
            rw [Finset.disjoint_singleton_right]
            simp
          have := Finset.card_union_of_disjoint h_disj
          rw [h_union, Finset.card_singleton] at this
          omega
        rw [h_card]
        simp only [ha_lt_i, ite_true]
        omega

      · have ha_notin_filter : a ∉ compK.filter (fun y => y < i) := by
          simp only [Finset.mem_filter, not_and]
          intro _
          exact ha_lt_i
        have h_disjoint : Disjoint (compK.filter (fun y => y < i)) ({a} : Finset (Fin n)) := by
          rw [Finset.disjoint_singleton_right]
          exact ha_notin_filter
        have h_card : ((compK.filter (fun y => y < i)) \ {a}).card =
                      (compK.filter (fun y => y < i)).card := by
          have := Finset.sdiff_eq_self_iff_disjoint.mpr h_disjoint
          rw [this]
        rw [h_card]
        simp only [ha_lt_i, ite_false]
        rfl

    -- `fiberRank F₂ i`, symmetrically
    · unfold fiberRank
      classical

      have h_filter_eq : (Finset.univ.filter (fun y => y ∉ (F₂ : Finset (Fin n)) ∧ y < i)) =
                         (Finset.univ.filter (fun y => y ∈ compK ∧ y ≠ b ∧ y < i)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩
          rw [hnotF2_iff] at h1
          exact ⟨h1.1, h1.2, h2⟩
        · intro ⟨h1, h2, h3⟩
          constructor
          · rw [hnotF2_iff]
            exact ⟨h1, h2⟩
          · exact h3

      rw [h_filter_eq]

      have h_restrict : (Finset.univ.filter (fun y => y ∈ compK ∧ y ≠ b ∧ y < i)) =
                        compK.filter (fun y => y ≠ b ∧ y < i) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]

      rw [h_restrict]

      have h_split : compK.filter (fun y => y ≠ b ∧ y < i) =
                     (compK.filter (fun y => y < i)) \ {b} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
        tauto

      rw [h_split]

      simp only [pos]
      by_cases hb_lt_i : b < i
      · have hb_in_filter : b ∈ compK.filter (fun y => y < i) := by
          simp only [Finset.mem_filter]
          exact ⟨hb_in_compK, hb_lt_i⟩
        have h_card : ((compK.filter (fun y => y < i)) \ {b}).card =
                      (compK.filter (fun y => y < i)).card - 1 := by
          have h_union : (compK.filter (fun y => y < i)) \ {b} ∪ {b} = compK.filter (fun y => y < i) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · intro h
              cases h with
              | inl h => exact h.1
              | inr h => rw [h]; exact hb_in_filter
            · intro hx
              by_cases hxb : x = b
              · right; exact hxb
              · left; exact ⟨hx, hxb⟩
          have h_disj : Disjoint ((compK.filter (fun y => y < i)) \ {b}) {b} := by
            rw [Finset.disjoint_singleton_right]
            simp
          have := Finset.card_union_of_disjoint h_disj
          rw [h_union, Finset.card_singleton] at this
          omega
        rw [h_card]
        simp only [hb_lt_i, ite_true]
        omega

      · have hb_notin_filter : b ∉ compK.filter (fun y => y < i) := by
          simp only [Finset.mem_filter, not_and]
          intro _
          exact hb_lt_i
        have h_disjoint : Disjoint (compK.filter (fun y => y < i)) ({b} : Finset (Fin n)) := by
          rw [Finset.disjoint_singleton_right]
          exact hb_notin_filter
        have h_card : ((compK.filter (fun y => y < i)) \ {b}).card =
                      (compK.filter (fun y => y < i)).card := by
          have := Finset.sdiff_eq_self_iff_disjoint.mpr h_disjoint
          rw [this]
        rw [h_card]
        simp only [hb_lt_i, ite_false]
        rfl

  -- For `i ∈ compK`, `a < i ↔ p_a < pos i`

  have hpos_def : ∀ x ∈ compK, pos x = (compK.filter (fun y => y < x)).card + 1 := fun _ _ => rfl

  have pos_comparison_a : ∀ i : Fin n, i ∈ compK → (a < i ↔ p_a < pos i) :=
    fun i hi => pos_filter_lt_iff pos hpos_def ha_in_compK hi

  have pos_comparison_b : ∀ i : Fin n, i ∈ compK → (b < i ↔ p_b < pos i) :=
    fun i hi => pos_filter_lt_iff pos hpos_def hb_in_compK hi

  -- Rewrite `innerCount` with the rank formula
  rw [h_innerCount_restrict]

  have h_rank_simplified : ∀ i ∈ compK.filter (fun i => i ≠ a ∧ i ≠ b),
      (fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) ↔
      (pos i - 1 - (if p_a < pos i then 1 else 0) < T₁ ∧
       pos i - 1 - (if p_b < pos i then 1 else 0) < T₂) := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    have hi_compK := hi.1
    have hi_ne_a := hi.2.1
    have hi_ne_b := hi.2.2
    have h_ranks := fiberRank_formula i hi_compK hi_ne_a hi_ne_b
    have ha_iff := pos_comparison_a i hi_compK
    have hb_iff := pos_comparison_b i hi_compK
    constructor
    · intro ⟨h1, h2⟩
      constructor
      · rw [h_ranks.1] at h1
        by_cases h : a < i
        · simp only [h, ite_true, ha_iff.mp h, ite_true] at h1 ⊢
          exact h1
        · simp only [h, ite_false] at h1
          have : ¬(p_a < pos i) := by intro hcontra; exact h (ha_iff.mpr hcontra)
          simp only [this, ite_false]
          exact h1
      · rw [h_ranks.2] at h2
        by_cases h : b < i
        · simp only [h, ite_true, hb_iff.mp h, ite_true] at h2 ⊢
          exact h2
        · simp only [h, ite_false] at h2
          have : ¬(p_b < pos i) := by intro hcontra; exact h (hb_iff.mpr hcontra)
          simp only [this, ite_false]
          exact h2
    · intro ⟨h1, h2⟩
      constructor
      · rw [h_ranks.1]
        by_cases h : p_a < pos i
        · simp only [h, ite_true, ha_iff.mpr h, ite_true] at h1 ⊢
          exact h1
        · simp only [h, ite_false] at h1
          have : ¬(a < i) := by intro hcontra; exact h (ha_iff.mp hcontra)
          simp only [this, ite_false]
          exact h1
      · rw [h_ranks.2]
        by_cases h : p_b < pos i
        · simp only [h, ite_true, hb_iff.mpr h, ite_true] at h2 ⊢
          exact h2
        · simp only [h, ite_false] at h2
          have : ¬(b < i) := by intro hcontra; exact h (hb_iff.mp hcontra)
          simp only [this, ite_false]
          exact h2

  -- Partition `compK \ {a, b}` into three regions by position and count each


  let region1 := (compK \ {a, b}).filter (fun i => pos i < p_a)
  let region2 := (compK \ {a, b}).filter (fun i => p_a < pos i ∧ pos i < p_b)
  let region3 := (compK \ {a, b}).filter (fun i => p_b < pos i)

  -- The three regions cover `compK \ {a, b}`
  have h_partition : compK \ {a, b} = region1 ∪ region2 ∪ region3 := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hi_compK, hi_ne_ab⟩
      have hi_ne_a : i ≠ a := by tauto
      have hi_ne_b : i ≠ b := by tauto
      simp only [Finset.mem_union]
      obtain hlt | heq | hgt := lt_trichotomy (pos i) p_a
      · left
        left
        show i ∈ (compK \ {a, b}).filter (fun i => pos i < p_a)
        simp [hi_compK, hi_ne_ab, hlt]
      · -- `pos i = p_a` is impossible because `i ≠ a`
        exfalso
        have : i = a := pos_filter_injective pos hpos_def hi_compK ha_in_compK (heq.trans rfl)
        exact hi_ne_a this
      · obtain hlt2 | heq2 | hgt2 := lt_trichotomy (pos i) p_b
        · left
          right
          show i ∈ (compK \ {a, b}).filter (fun i => p_a < pos i ∧ pos i < p_b)
          simp [hi_compK, hi_ne_ab, hgt, hlt2]
        · -- `pos i = p_b` is impossible because `i ≠ b`
          exfalso
          have : i = b := pos_filter_injective pos hpos_def hi_compK hb_in_compK (heq2.trans rfl)
          exact hi_ne_b this
        · right
          show i ∈ (compK \ {a, b}).filter (fun i => p_b < pos i)
          simp [hi_compK, hi_ne_ab, hgt2]
    · intro h
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
                 Finset.mem_insert, Finset.mem_singleton, region1, region2, region3] at h ⊢
      cases h with
      | inl h1 => cases h1 with | inl h => exact h.1 | inr h => exact h.1
      | inr h2 => exact h2.1

  -- The regions are pairwise disjoint
  have h_disj12 : Disjoint region1 region2 := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [region1, region2, Finset.mem_filter] at h1 h2
    omega

  have h_disj13 : Disjoint region1 region3 := by
    rw [Finset.disjoint_left]
    intro i h1 h3
    simp only [region1, region3, Finset.mem_filter] at h1 h3
    have : p_a < p_b := hp_a_lt_p_b
    omega

  have h_disj23 : Disjoint region2 region3 := by
    rw [Finset.disjoint_left]
    intro i h2 h3
    simp only [region2, region3, Finset.mem_filter] at h2 h3
    omega

  -- Split the sum over the three regions
  rw [h_partition]
  have h_assoc : region1 ∪ region2 ∪ region3 = (region1 ∪ region2) ∪ region3 := by
    ext i
    simp only [Finset.mem_union]
  rw [h_assoc]
  rw [Finset.sum_union]
  rw [Finset.sum_union h_disj12]
  · 

    -- Region 1 (`pos i < p_a`): both ranks are `pos i - 1`, the condition is `pos i ≤ min T₁ T₂`,
    -- and the count is `min (p_a - 1) (min T₁ T₂)`

    have h_region1_sum : ∑ i ∈ region1, (if fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂ then (1 : ℝ) else 0) =
        (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ) := by
      have h_cond : ∀ i ∈ region1,
          (fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) ↔ pos i ≤ Nat.min T₁ T₂ := by
        intro i hi
        simp only [region1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
        obtain ⟨⟨hi_compK, hi_ne_ab⟩, hi_lt_pa⟩ := hi
        have hi_ne_a : i ≠ a := by
          tauto
        have hi_ne_b : i ≠ b := by
          tauto

        have hi_lt_a : ¬(a < i) := by
          intro hcontra
          have : p_a < pos i := pos_comparison_a i hi_compK |>.mp hcontra
          omega
        have hi_lt_b : ¬(b < i) := by
          intro hcontra
          have : p_b < pos i := pos_comparison_b i hi_compK |>.mp hcontra
          have : p_a < p_b := hp_a_lt_p_b
          omega

        have h_ranks := h_rank_simplified i (by simp [Finset.mem_filter, hi_compK, hi_ne_a, hi_ne_b])
        have hi_lt_a_pos : ¬(p_a < pos i) := by
          intro hcontra
          have : a < i := pos_comparison_a i hi_compK |>.mpr hcontra
          exact hi_lt_a this
        have hi_lt_b_pos : ¬(p_b < pos i) := by
          intro hcontra
          have : b < i := pos_comparison_b i hi_compK |>.mpr hcontra
          exact hi_lt_b this
        rw [h_ranks, ite_eq_right hi_lt_a_pos, ite_eq_right hi_lt_b_pos]
        have hpos_pos : 1 ≤ pos i := by
          simp only [pos]
          exact Nat.succ_pos _
        have key1 : (pos i - 1 < T₁) ↔ (pos i ≤ T₁) := sub_one_lt_iff_le (pos i) T₁ hpos_pos
        have key2 : (pos i - 1 < T₂) ↔ (pos i ≤ T₂) := sub_one_lt_iff_le (pos i) T₂ hpos_pos
        have h_simp : (pos i - 1 - 0 < T₁ ∧ pos i - 1 - 0 < T₂) ↔ (pos i - 1 < T₁ ∧ pos i - 1 < T₂) := by
          simp only [tsub_zero]
        rw [h_simp, key1, key2]
        constructor
        · intro ⟨h1, h2⟩
          exact Nat.le_min.mpr ⟨h1, h2⟩
        · intro h
          exact Nat.le_min.mp h


      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]

      have : (region1.filter (fun i => fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂)).card =
             (region1.filter (fun i => pos i ≤ Nat.min T₁ T₂)).card := by
        apply Finset.card_bij (fun i _ => i)
        · intro i hi
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, (h_cond i hi.1).mp hi.2⟩
        · intro _ _ _ _ h
          exact h
        · intro i hi
          simp only [Finset.mem_filter] at hi
          refine ⟨i, ?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨hi.1, (h_cond i hi.1).mpr hi.2⟩

      rw [this]




      have h_region1_card : region1.card = p_a - 1 := by

        have h_region1_char : ∀ i : Fin n, i ∈ region1 ↔ i ∈ compK ∧ i < a := by
          intro i
          constructor
          · intro hi
            simp only [Finset.mem_filter, region1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
            have hi_compK : i ∈ compK := hi.1.1
            have hi_ne_a : i ≠ a := by
              have : ¬(i = a ∨ i = b) := hi.1.2
              tauto
            have hi_lt_pa : pos i < p_a := hi.2
            by_contra h_not_lt
            push Not at h_not_lt
            have : a < i := by
              have : a ≤ i := h_not_lt hi_compK
              omega
            have : pos a < pos i := pos_mono a i ha_in_compK hi_compK this
            omega
          · intro ⟨hi_compK, hi_lt_a⟩
            simp only [Finset.mem_filter, region1]
            constructor
            · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact hi_compK
              · push Not
                constructor
                · exact ne_of_lt hi_lt_a
                · intro heq
                  rw [heq] at hi_lt_a hi_compK
                  have hpb_lt_pa : p_b < p_a := pos_mono _ _ hi_compK ha_in_compK hi_lt_a
                  omega
            · have : pos i < pos a := pos_mono i a hi_compK ha_in_compK hi_lt_a
              exact this

        have : region1 = compK.filter (fun i => i < a) := by
          ext i
          simp only [h_region1_char, Finset.mem_filter]
        rw [this]
        simp only [pos, p_a] at *
        omega

      -- The number of elements of `compK` with position `≤ k` is `k`, for `k ≤ N + 1`
      have pos_count : ∀ k : ℕ, k ≤ N + 1 →
          (compK.filter (fun i => pos i ≤ k)).card = k := by
        intro k hk
        -- Induction on `k`
        induction k with
        | zero =>
          have : compK.filter (fun i => pos i ≤ 0) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hi_compK
            simp only [pos]
            omega
          rw [this, Finset.card_empty]
        | succ k ih =>
          have hk_le : k ≤ N + 1 := by omega
          have ih_applied := ih hk_le
          have hk1_bound : k + 1 ≤ N + 1 := hk
          have hk1_pos : 1 ≤ k + 1 := by omega
          obtain ⟨i_k1, ⟨hi_k1_compK, hi_k1_pos⟩, hi_k1_uniq⟩ := pos_bij (k + 1) hk1_pos hk1_bound
          have h_split : compK.filter (fun i => pos i ≤ k + 1) =
                        (compK.filter (fun i => pos i ≤ k)) ∪ {i_k1} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
            constructor
            · intro ⟨hi_compK, hi_le⟩
              by_cases h : pos i ≤ k
              · left
                exact ⟨hi_compK, h⟩
              · right
                have hpos_eq : pos i = k + 1 := by omega
                exact hi_k1_uniq i ⟨hi_compK, hpos_eq⟩
            · intro h
              cases h with
              | inl h => exact ⟨h.1, by omega⟩
              | inr h => rw [h]; exact ⟨hi_k1_compK, by omega⟩
          rw [h_split]
          have h_disj : Disjoint (compK.filter (fun i => pos i ≤ k)) {i_k1} := by
            rw [Finset.disjoint_singleton_right]
            simp only [Finset.mem_filter, not_and]
            intro hi_k1_in_compK
            omega
          rw [Finset.card_union_of_disjoint h_disj]
          rw [ih_applied, Finset.card_singleton]

      have h_filtered_card : (region1.filter (fun i => pos i ≤ Nat.min T₁ T₂)).card =
                              Nat.min (p_a - 1) (Nat.min T₁ T₂) := by
        by_cases h : Nat.min T₁ T₂ < p_a
        · -- Case `min T₁ T₂ < p_a`
          have h_subset : compK.filter (fun i => pos i ≤ Nat.min T₁ T₂) ⊆ region1 := by
            intro i hi
            simp only [Finset.mem_filter] at hi ⊢
            have hi_compK := hi.1
            have hi_pos_le := hi.2
            simp only [region1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · constructor
              · exact hi_compK
              · push Not
                constructor
                · intro heq
                  subst heq
                  simp only [pos] at hi_pos_le
                  omega
                · intro heq
                  subst heq
                  simp only [pos] at hi_pos_le
                  have : p_a < p_b := hp_a_lt_p_b
                  omega
            · omega

          have h_eq : compK.filter (fun i => pos i ≤ Nat.min T₁ T₂) =
                      region1.filter (fun i => pos i ≤ Nat.min T₁ T₂) := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hi_compK, hi_pos⟩
              have : i ∈ compK.filter (fun i => pos i ≤ Nat.min T₁ T₂) := by
                simp only [Finset.mem_filter]
                exact ⟨hi_compK, hi_pos⟩
              exact ⟨h_subset this, hi_pos⟩
            · intro ⟨hi_region1, hi_pos⟩
              simp only [Finset.mem_filter, region1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi_region1
              exact ⟨hi_region1.1.1, hi_pos⟩

          rw [← h_eq]
          have hT1_le : T₁ ≤ N := by
            have := fiberCount_le_N hr_pos U F₁
            simp only [Fintype.card_fin] at this; omega
          have hT2_le : T₂ ≤ N := by
            have := fiberCount_le_N hr_pos U F₂
            simp only [Fintype.card_fin] at this; omega
          have hmin_bound : Nat.min T₁ T₂ ≤ N + 1 := by
            calc Nat.min T₁ T₂ ≤ T₁ := Nat.min_le_left _ _
              _ ≤ N := hT1_le
              _ ≤ N + 1 := by omega
          have h_min_eq : Nat.min (p_a - 1) (Nat.min T₁ T₂) = Nat.min T₁ T₂ := by
            have h1 : Nat.min T₁ T₂ + 1 ≤ p_a := h
            have h2 : Nat.min T₁ T₂ ≤ p_a - 1 := by omega
            exact Nat.min_eq_right h2
          rw [h_min_eq]
          exact pos_count (Nat.min T₁ T₂) hmin_bound

        · -- Case `p_a ≤ min T₁ T₂`
          push Not at h
          have : region1.filter (fun i => pos i ≤ Nat.min T₁ T₂) = region1 := by
            ext i
            simp only [Finset.mem_filter, region1]
            constructor
            · intro ⟨hi, _⟩
              exact hi
            · intro hi
              constructor
              · exact hi
              · have : pos i < p_a := hi.2
                omega
          rw [this, h_region1_card]
          have : p_a ≤ Nat.min T₁ T₂ := h
          have : p_a - 1 < Nat.min T₁ T₂ := by omega
          exact (Nat.min_eq_left (Nat.le_of_lt this)).symm

      exact congrArg (fun n : ℕ => (n : ℝ)) h_filtered_card

    -- Region 2 (`p_a < pos i < p_b`): the ranks are `pos i - 2` and `pos i - 1`, the condition is
    -- `pos i ≤ min (T₁ + 1) T₂`, and the count is `min (p_b - 1) (min (T₁ + 1) T₂) - p_a`
    have h_region2_sum : ∑ i ∈ region2, (if fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂ then (1 : ℝ) else 0) =
        (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ) := by
      have h_cond : ∀ i ∈ region2,
          (fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) ↔ pos i ≤ Nat.min (T₁ + 1) T₂ := by
        intro i hi
        simp only [region2, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
        obtain ⟨⟨hi_compK, hi_ne_ab⟩, hi_pos_range⟩ := hi
        have hi_ne_a : i ≠ a := by tauto
        have hi_ne_b : i ≠ b := by tauto
        have hi_gt_pa : p_a < pos i := hi_pos_range.1
        have hi_lt_pb : pos i < p_b := hi_pos_range.2

        have h_ranks := h_rank_simplified i (by simp [Finset.mem_filter, hi_compK, hi_ne_a, hi_ne_b])
        have hi_gt_pa_cond : p_a < pos i := hi_gt_pa
        have hi_not_gt_pb : ¬(p_b < pos i) := by omega
        rw [h_ranks, ite_eq_left hi_gt_pa_cond, ite_eq_right hi_not_gt_pb]

        have hpos_ge_2 : 2 ≤ pos i := by
          have hp_a_pos : 1 ≤ p_a := by
            simp only [p_a, pos]
            exact Nat.succ_pos _
          omega

        have h_sub1 : pos i - 1 - 1 = pos i - 2 := sub_one_sub_one (pos i) hpos_ge_2
        have h_sub2 : pos i - 1 - 0 = pos i - 1 := sub_one_sub_zero (pos i)
        rw [h_sub1, h_sub2]

        have key1 : (pos i - 2 < T₁) ↔ (pos i ≤ T₁ + 1) := sub_two_lt_iff_le_succ (pos i) T₁ hpos_ge_2
        have key2 : (pos i - 1 < T₂) ↔ (pos i ≤ T₂) := sub_one_lt_iff_le (pos i) T₂ (by omega : 1 ≤ pos i)
        rw [key1, key2]
        constructor
        · intro ⟨h1, h2⟩
          exact Nat.le_min.mpr ⟨h1, h2⟩
        · intro h
          exact Nat.le_min.mp h

      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]

      have : (region2.filter (fun i => fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂)).card =
             (region2.filter (fun i => pos i ≤ Nat.min (T₁ + 1) T₂)).card := by
        apply Finset.card_bij (fun i _ => i)
        · intro i hi
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, (h_cond i hi.1).mp hi.2⟩
        · intro _ _ _ _ h
          exact h
        · intro i hi
          simp only [Finset.mem_filter] at hi
          refine ⟨i, ?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨hi.1, (h_cond i hi.1).mpr hi.2⟩

      rw [this]


      have h_filtered_card : (region2.filter (fun i => pos i ≤ Nat.min (T₁ + 1) T₂)).card =
                              Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a := by

        by_cases h : Nat.min (T₁ + 1) T₂ < p_b
        · -- Case `min (T₁ + 1) T₂ < p_b`
          by_cases h2 : p_a < Nat.min (T₁ + 1) T₂
          · -- Subcase `p_a < min (T₁ + 1) T₂`
            have h_min_eq : Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂) = Nat.min (T₁ + 1) T₂ := by
              have : Nat.min (T₁ + 1) T₂ ≤ p_b - 1 := by omega
              exact Nat.min_eq_right this
            rw [h_min_eq]
            have pos_lower : ∀ i ∈ compK, 1 ≤ pos i := by
              intro i _
              simp only [pos]; omega
            have pos_upper : ∀ i ∈ compK, pos i ≤ N + 1 := by
              intro i hi_compK
              simp only [pos]
              have h_strict_subset : (compK.filter (fun y => y < i)).card < compK.card := by
                apply Finset.card_lt_card
                apply Finset.ssubset_iff_subset_ne.mpr
                constructor
                · exact Finset.filter_subset _ _
                · intro h_eq
                  have hi_not_mem : i ∉ compK.filter (fun y => y < i) := by
                    simp only [Finset.mem_filter, not_and, not_lt]
                    intro _; exact le_rfl
                  have hi_mem : i ∈ compK.filter (fun y => y < i) := by
                    rw [h_eq]; exact hi_compK
                  exact hi_not_mem hi_mem
              omega
            have pos_range_count := pos_range_count_bij compK N pos pos_lower pos_bij
            have : region2.filter (fun i => pos i ≤ Nat.min (T₁ + 1) T₂) =
                   compK.filter (fun i => p_a < pos i ∧ pos i ≤ Nat.min (T₁ + 1) T₂) := by
              ext i
              simp only [Finset.mem_filter, region2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ⟨⟨⟨hi_compK, hi_ne⟩, ⟨hgt_pa, hlt_pb⟩⟩, hle⟩
                exact ⟨hi_compK, hgt_pa, hle⟩
              · intro ⟨hi_compK, hgt_pa, hle⟩
                constructor
                · constructor
                  · constructor
                    · exact hi_compK
                    · push Not
                      constructor
                      · intro heq
                        rw [heq] at hgt_pa
                        simp only [p_a] at hgt_pa
                        omega
                      · intro heq
                        rw [heq] at hgt_pa hle
                        rw [← hp_b_def] at hgt_pa hle
                        have : Nat.min (T₁ + 1) T₂ < p_b := h
                        omega
                  · constructor
                    · exact hgt_pa
                    · have : Nat.min (T₁ + 1) T₂ < p_b := h
                      omega
                · exact hle
            rw [this]
            have hp_a_lt : p_a < Nat.min (T₁ + 1) T₂ := h2
            have hT2_le : T₂ ≤ N := by
              have := fiberCount_le_N hr_pos U F₂
              simp only [Fintype.card_fin] at this; omega
            have h_bound : Nat.min (T₁ + 1) T₂ ≤ N + 1 := by
              calc Nat.min (T₁ + 1) T₂ ≤ T₂ := Nat.min_le_right _ _
                _ ≤ N := hT2_le
                _ ≤ N + 1 := by omega
            exact pos_range_count p_a (Nat.min (T₁ + 1) T₂) hp_a_lt h_bound
          · -- Subcase `min (T₁ + 1) T₂ ≤ p_a`: no element satisfies `p_a < pos i ≤ min (T₁ + 1) T₂`
            push Not at h2
            have : region2.filter (fun i => pos i ≤ Nat.min (T₁ + 1) T₂) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hi
              simp only [region2, Finset.mem_filter] at hi
              have : p_a < pos i := hi.2.1
              omega
            rw [this, Finset.card_empty]
            have : Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂) ≤ p_a := by
              have : Nat.min (T₁ + 1) T₂ ≤ p_a := h2
              exact Nat.le_trans (Nat.min_le_right _ _) this
            exact (Nat.sub_eq_zero_of_le this).symm
        · -- Case `p_b ≤ min (T₁ + 1) T₂`: every element of region 2 satisfies the condition
          push Not at h
          have h_min_eq : Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂) = p_b - 1 := by
            have : p_b - 1 ≤ Nat.min (T₁ + 1) T₂ := by omega
            exact Nat.min_eq_left this
          rw [h_min_eq]
          have : region2.filter (fun i => pos i ≤ Nat.min (T₁ + 1) T₂) = region2 := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · intro h_mem
              exact h_mem.1
            · intro hi
              constructor
              · exact hi
              · simp only [region2, Finset.mem_filter] at hi
                have : pos i < p_b := hi.2.2
                omega
          rw [this]
          have pos_range_count : ∀ j k : ℕ, j < k → k ≤ N + 1 →
              (compK.filter (fun i => j < pos i ∧ pos i ≤ k)).card = k - j := by
            intro j k hjk hk
            have pos_lower : ∀ i ∈ compK, 1 ≤ pos i := by
              intro i _
              simp only [pos]
              omega
            have pos_upper : ∀ i ∈ compK, pos i ≤ N + 1 := by
              intro i hi_compK
              simp only [pos]
              have h_strict_subset : (compK.filter (fun y => y < i)).card < compK.card := by
                apply Finset.card_lt_card
                apply Finset.ssubset_iff_subset_ne.mpr
                constructor
                · exact Finset.filter_subset _ _
                · intro h_eq
                  have hi_not_mem : i ∉ compK.filter (fun y => y < i) := by
                    simp only [Finset.mem_filter, not_and, not_lt]
                    intro _
                    exact le_rfl
                  have hi_mem : i ∈ compK.filter (fun y => y < i) := by
                    rw [h_eq]
                    exact hi_compK
                  exact hi_not_mem hi_mem
              omega
            let target := Finset.range (k + 1) \ Finset.range (j + 1)
            have h_target_card : target.card = k - j := by
              have h_subset : Finset.range (j + 1) ⊆ Finset.range (k + 1) :=
                Finset.range_mono (Nat.le_of_lt (Nat.succ_lt_succ hjk))
              rw [Finset.card_sdiff_of_subset h_subset]
              simp only [Finset.card_range]
              omega
            suffices h : (compK.filter (fun i => j < pos i ∧ pos i ≤ k)).card = target.card by
              rw [h, h_target_card]
            apply Finset.card_bij (fun i _ => pos i)
            · intro i hi
              simp only [Finset.mem_filter, target, Finset.mem_sdiff, Finset.mem_range] at hi ⊢
              omega
            · intro a ha b hb hpos_eq
              simp only [Finset.mem_filter] at ha hb
              obtain ⟨ha_mem, ha_cond⟩ := ha
              obtain ⟨hb_mem, hb_cond⟩ := hb
              have ha_lo := pos_lower a ha_mem
              have ha_hi : pos a ≤ N + 1 := Nat.le_trans ha_cond.2 hk
              have hbij := pos_bij (pos a) ha_lo ha_hi
              obtain ⟨w, ⟨hw_mem, hw_pos⟩, h_unique⟩ := hbij
              have ha_sat : a ∈ compK ∧ pos a = pos a := ⟨ha_mem, rfl⟩
              have hb_sat : b ∈ compK ∧ pos b = pos a := ⟨hb_mem, hpos_eq.symm⟩
              calc a = w := h_unique a ha_sat
                _ = b := (h_unique b hb_sat).symm
            · intro m hm
              simp only [target, Finset.mem_sdiff, Finset.mem_range] at hm
              have hm_lo : 1 ≤ m := by omega
              have hm_hi : m ≤ N + 1 := Nat.le_trans (by omega : m ≤ k) hk
              obtain ⟨i, ⟨hi_compK, hi_pos⟩, _⟩ := pos_bij m hm_lo hm_hi
              refine ⟨i, ?_, hi_pos⟩
              rw [Finset.mem_filter]
              refine ⟨hi_compK, ?_⟩
              rw [hi_pos]; omega
          have : region2 = compK.filter (fun i => p_a < pos i ∧ pos i < p_b) := by
            ext i
            simp only [Finset.mem_filter, region2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro ⟨⟨hi_compK, hi_ne⟩, hrange⟩
              exact ⟨hi_compK, hrange⟩
            · intro ⟨hi_compK, hrange⟩
              constructor
              · constructor
                · exact hi_compK
                · push Not
                  constructor
                  · intro heq
                    rw [heq] at hrange
                    simp only [p_a] at hrange
                    omega
                  · intro heq
                    rw [heq] at hrange
                    simp only [p_b] at hrange
                    omega
              · exact hrange
          have h_equiv := filter_lt_eq_filter_le_sub_one compK pos p_a p_b (by omega)
          rw [this, h_equiv]
          by_cases h_empty : p_b ≤ p_a + 1
          · have h_region2_empty : compK.filter (fun i => p_a < pos i ∧ pos i ≤ p_b - 1) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hi hrange
              omega
            rw [h_region2_empty, Finset.card_empty]
            simp
            omega
          · push Not at h_empty
            have hp_a_lt_pb : p_a < p_b - 1 := by omega
            have h_bound : p_b - 1 ≤ N + 1 := by
              omega
            exact pos_range_count p_a (p_b - 1) hp_a_lt_pb h_bound

      exact congrArg (fun n : ℕ => (n : ℝ)) h_filtered_card

    -- Region 3 (`p_b < pos i`): both ranks are `pos i - 2`, the condition is
    -- `pos i ≤ min (T₁ + 1) (T₂ + 1)`, and the count is `min (N + 1) (min (T₁ + 1) (T₂ + 1)) - p_b`
    have h_region3_sum : ∑ i ∈ region3, (if fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂ then (1 : ℝ) else 0) =
        (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ) := by
      have h_cond : ∀ i ∈ region3,
          (fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂) ↔ pos i ≤ Nat.min (T₁ + 1) (T₂ + 1) := by
        intro i hi
        simp only [region3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
        obtain ⟨⟨hi_compK, hi_ne_ab⟩, hi_gt_pb⟩ := hi
        have hi_ne_a : i ≠ a := by tauto
        have hi_ne_b : i ≠ b := by tauto
        have hi_gt_pa : p_a < pos i := by omega
        have h_ranks := h_rank_simplified i (by simp [Finset.mem_filter, hi_compK, hi_ne_a, hi_ne_b])
        rw [h_ranks, ite_eq_left hi_gt_pa, ite_eq_left hi_gt_pb]
        have hpos_pos : 2 ≤ pos i := by simp only [pos, p_b] at hi_gt_pb; omega
        have key1 : (pos i - 1 - 1 < T₁) ↔ (pos i ≤ T₁ + 1) := by
          simp only [sub_one_sub_one (pos i) hpos_pos]; exact sub_two_lt_iff_le_succ (pos i) T₁ hpos_pos
        have key2 : (pos i - 1 - 1 < T₂) ↔ (pos i ≤ T₂ + 1) := by
          simp only [sub_one_sub_one (pos i) hpos_pos]; exact sub_two_lt_iff_le_succ (pos i) T₂ hpos_pos
        rw [key1, key2]
        exact ⟨fun ⟨h1, h2⟩ => Nat.le_min.mpr ⟨h1, h2⟩, fun h => Nat.le_min.mp h⟩

      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]

      have : (region3.filter (fun i => fiberRank F₁ i < T₁ ∧ fiberRank F₂ i < T₂)).card =
             (region3.filter (fun i => pos i ≤ Nat.min (T₁ + 1) (T₂ + 1))).card := by
        apply Finset.card_bij (fun i _ => i)
        · intro i hi; simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, (h_cond i hi.1).mp hi.2⟩
        · intro _ _ _ _ h; exact h
        · intro i hi; simp only [Finset.mem_filter] at hi
          refine ⟨i, ?_, rfl⟩; simp only [Finset.mem_filter]; exact ⟨hi.1, (h_cond i hi.1).mpr hi.2⟩

      rw [this]

      have h_filtered_card : (region3.filter (fun i => pos i ≤ Nat.min (T₁ + 1) (T₂ + 1))).card =
                              Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b := by
        have pos_lower : ∀ i ∈ compK, 1 ≤ pos i := by
          intro i _; simp only [pos]; omega
        have pos_upper : ∀ i ∈ compK, pos i ≤ N + 1 := by
          intro i hi_compK; simp only [pos]
          have h_strict_subset : (compK.filter (fun y => y < i)).card < compK.card := by
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            constructor
            · exact Finset.filter_subset _ _
            · intro h_eq
              have hi_not_mem : i ∉ compK.filter (fun y => y < i) := by
                simp only [Finset.mem_filter, not_and, not_lt]; intro _; exact le_rfl
              have hi_mem : i ∈ compK.filter (fun y => y < i) := by rw [h_eq]; exact hi_compK
              exact hi_not_mem hi_mem
          omega
        have pos_range_count := pos_range_count_bij compK N pos pos_lower pos_bij

        let M := Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))

        by_cases h : p_b < M
        · have : region3.filter (fun i => pos i ≤ Nat.min (T₁ + 1) (T₂ + 1)) =
                 compK.filter (fun i => p_b < pos i ∧ pos i ≤ M) := by
            ext i
            simp only [Finset.mem_filter, region3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro ⟨⟨⟨hi_compK, hi_ne_ab⟩, hi_gt_pb⟩, hi_pos_le⟩
              constructor; exact hi_compK
              constructor; exact hi_gt_pb
              have hpos_bound : pos i ≤ N + 1 := by
                simp only [pos]
                have h1 : (compK.filter (fun y => y < i)).card < compK.card := by
                  apply Finset.card_lt_card
                  apply Finset.ssubset_iff_subset_ne.mpr
                  constructor
                  · exact Finset.filter_subset _ _
                  · intro h_eq
                    have hi_in_filter : i ∈ compK.filter (fun y => y < i) := by
                      rw [h_eq]
                      exact hi_compK
                    simp only [Finset.mem_filter] at hi_in_filter
                    exact (lt_irrefl i) hi_in_filter.2
                have h2 : compK.card = N + 1 := hcompK_card
                omega
              exact Nat.le_min.mpr ⟨hpos_bound, hi_pos_le⟩
            · intro ⟨hi_compK, hi_gt_pb, hi_le_M⟩
              constructor
              · constructor
                · constructor; exact hi_compK
                  push Not; constructor
                  · intro heq
                    rw [heq] at hi_gt_pb
                    have : p_a < p_b := hp_a_lt_p_b
                    omega
                  · intro heq
                    rw [heq] at hi_gt_pb
                    omega
                · exact hi_gt_pb
              · have : M ≤ Nat.min (T₁ + 1) (T₂ + 1) := Nat.min_le_right _ _; omega

          rw [this]; exact pos_range_count p_b M h (Nat.min_le_left _ _)

        · push Not at h
          have : region3.filter (fun i => pos i ≤ Nat.min (T₁ + 1) (T₂ + 1)) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.notMem_empty]
            constructor
            · intro hmem
              have hj_region3 := hmem.1
              have hj_pos_le := hmem.2
              simp only [region3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj_region3
              have hj_gt_pb := hj_region3.2
              have hpos_bound : pos j ≤ N + 1 := by
                simp only [pos]
                have hj_compK : j ∈ compK := hj_region3.1.1
                have h1 : (compK.filter (fun y => y < j)).card < compK.card := by
                  apply Finset.card_lt_card
                  apply Finset.ssubset_iff_subset_ne.mpr
                  constructor
                  · exact Finset.filter_subset _ _
                  · intro h_eq
                    have hj_in_filter : j ∈ compK.filter (fun y => y < j) := by
                      rw [h_eq]
                      exact hj_compK
                    simp only [Finset.mem_filter] at hj_in_filter
                    exact (lt_irrefl j) hj_in_filter.2
                have h2 : compK.card = N + 1 := hcompK_card
                omega
              have hM_le_N : M ≤ N + 1 := Nat.min_le_left _ _
              have hM_le_pb : M ≤ p_b := h
              have hpb_lt_posj : p_b < pos j := hj_gt_pb
              have hposj_le_N : pos j ≤ N + 1 := hpos_bound
              by_cases hM_eq_N : M = N + 1
              · rw [hM_eq_N] at hM_le_pb
                omega
              · have hM_lt_N : M < N + 1 := Nat.lt_of_le_of_ne hM_le_N hM_eq_N
                have hmin_le : Nat.min (T₁ + 1) (T₂ + 1) ≤ N + 1 := by
                  have hT1_le : T₁ ≤ N := by
                    have := fiberCount_le_N hr_pos U F₁
                    simp only [Fintype.card_fin] at this; omega
                  have hT2_le : T₂ ≤ N := by
                    have := fiberCount_le_N hr_pos U F₂
                    simp only [Fintype.card_fin] at this; omega
                  have hT1_succ : T₁ + 1 ≤ N + 1 := Nat.add_le_add_right hT1_le 1
                  have hT2_succ : T₂ + 1 ≤ N + 1 := Nat.add_le_add_right hT2_le 1
                  calc Nat.min (T₁ + 1) (T₂ + 1) ≤ T₁ + 1 := Nat.min_le_left _ _
                    _ ≤ N + 1 := hT1_succ
                have hM_eq_min : M = Nat.min (T₁ + 1) (T₂ + 1) := Nat.min_eq_right hmin_le
                have : pos j ≤ M := by
                  rw [hM_eq_min]; exact hj_pos_le
                omega
            · intro h_false
              exact False.elim h_false
          rw [this, Finset.card_empty]
          exact (Nat.sub_eq_zero_of_le h).symm

      exact congrArg (fun n : ℕ => (n : ℝ)) h_filtered_card

    rw [h_region1_sum, h_region2_sum, h_region3_sum]

  · -- `region1 ∪ region2` is disjoint from `region3`
    rw [Finset.disjoint_union_left]
    exact ⟨h_disj13, h_disj23⟩




end
end Slice
