import Slice.EnergyUpper.Kr2.PairsReindex

/-!
# Applying the piecewise inner-count formula

`kr2_apply_piecewise_formula` rewrites the sum of `innerCount U F₁ F₂` over all overlap-`(r - 2)`
pairs `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}` term by term, using the closed form of
`innerCount_kr2_piecewise_formula` in terms of the positions `p_a`, `p_b` of `a`, `b` in the
complement of `K` and the thresholds `T₁`, `T₂`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The sum of `innerCount U F₁ F₂` over all `(K, a, b)` with `|K| = r - 2`, `a, b ∉ K`, `a ≠ b`
equals the sum of the three-region formula `R₁ + R₂ + R₃`, written with `a` before `b` or `b`
before `a` according to their positions in the complement of `K`. -/
lemma _root_.Slice.UniqueTester.kr2_apply_piecewise_formula
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let N : ℕ := n - r + 1
    let hr_pos : 0 < r := by omega
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
    if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
      let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
        omega⟩
      let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
        omega⟩
      innerCount (by omega : 1 < r) U F₁ F₂
    else 0) =
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
    if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
      let compK := Finset.univ \ K
      let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
      let p_a := pos a
      let p_b := pos b
      let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
        omega⟩
      let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
        omega⟩
      let T₁ := fiberCount hr_pos U F₁
      let T₂ := fiberCount hr_pos U F₂
      if p_a < p_b then
        let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
        let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
        let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
        R₁ + R₂ + R₃
      else
        let R₁ := (Nat.min (p_b - 1) (Nat.min T₂ T₁) : ℝ)
        let R₂ := (Nat.sub (Nat.min (p_a - 1) (Nat.min (T₂ + 1) T₁)) p_b : ℝ)
        let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₂ + 1) (T₁ + 1))) p_a : ℝ)
        R₁ + R₂ + R₃
    else 0) := by
  intro N hr_pos
  have hr1 : 1 < r := by omega
  congr 1; ext K; congr 1; ext a; congr 1; ext b
  by_cases hcond : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b
  · -- Case: `(K, a, b)` is admissible.
      set F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem hcond.2.1, hcond.1]
        omega⟩ with hF₁_def
      set F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem hcond.2.2.1, hcond.1]
        omega⟩ with hF₂_def

      simp [hcond]

      have hF₁_insert : (⟨insert a K, by rw [Finset.card_insert_of_notMem hcond.2.1, hcond.1]; omega⟩ : Slice n (r - 1)) = F₁ := by
        rw [hF₁_def]
        congr 1
        exact (Finset.union_singleton a K).symm
      have hF₂_insert : (⟨insert b K, by rw [Finset.card_insert_of_notMem hcond.2.2.1, hcond.1]; omega⟩ : Slice n (r - 1)) = F₂ := by
        rw [hF₂_def]
        congr 1
        exact (Finset.union_singleton b K).symm
      rw [hF₁_insert, hF₂_insert]

      -- `F₁ ≠ F₂` and `|F₁ ∩ F₂| = r - 2`.
      have h_ne : F₁ ≠ F₂ := by
        intro heq
        have : (K ∪ {a} : Finset (Fin n)) = K ∪ {b} := by
          have h1 := congr_arg Subtype.val heq
          exact h1
        have : a ∈ K ∪ {b} := by
          rw [← this]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        simp only [Finset.mem_union, Finset.mem_singleton] at this
        cases this with
        | inl h => exact hcond.2.1 h
        | inr h => exact hcond.2.2.2 h

      have h_overlap : (F₁.val ∩ F₂.val).card = r - 2 := by
        have : (K ∪ {a}) ∩ (K ∪ {b}) = K := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨h1, h2⟩
            cases h1 with
            | inl hx => exact hx
            | inr hx =>
              cases h2 with
              | inl hy => rw [hx] at hy; exact absurd hy hcond.2.1
              | inr hy =>
                have : a = b := hx.symm.trans hy
                exact absurd this hcond.2.2.2
          · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
        rw [this, hcond.1]

      -- The piecewise formula, for the decomposition `F₁ = K' ∪ {a'}`, `F₂ = K' ∪ {b'}`.
      obtain ⟨K', a', b', p_a', p_b', hK'_card, hF₁_eq, hF₂_eq, ha'_ne_b',
        hp_a'_bounds, _, hp_b'_bounds, _, hp_a'_ne_p_b', ⟨hp_a'_pos_eq, hp_b'_pos_eq⟩, h_formula⟩ :=
        innerCount_kr2_piecewise_formula hr hrn U F₁ F₂ h_ne h_overlap

      have ha'_notin_K' : a' ∉ K' := by
        intro h_in
        have h_union_eq : K' ∪ {a'} = K' := by
          ext y
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro h
            cases h with
            | inl hy => exact hy
            | inr hy => rw [hy]; exact h_in
          · intro hy; exact Or.inl hy
        have h_card : (K' ∪ {a'}).card = K'.card := by rw [h_union_eq]
        rw [← hF₁_eq] at h_card
        simp only [F₁.property, hK'_card] at h_card
        omega

      have hb'_notin_K' : b' ∉ K' := by
        intro h_in
        have h_union_eq : K' ∪ {b'} = K' := by
          ext y
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro h
            cases h with
            | inl hy => exact hy
            | inr hy => rw [hy]; exact h_in
          · intro hy; exact Or.inl hy
        have h_card : (K' ∪ {b'}).card = K'.card := by rw [h_union_eq]
        rw [← hF₂_eq] at h_card
        simp only [F₂.property, hK'_card] at h_card
        omega

      -- The decomposition is unique: `K' = K`, `a' = a`, `b' = b`.
      have hK'_eq : K' = K := by
        have h_inter : (K ∪ {a}) ∩ (K ∪ {b}) = K := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨h1, h2⟩
            cases h1 with
            | inl hx => exact hx
            | inr hx =>
              cases h2 with
              | inl hy => rw [hx] at hy; exact absurd hy hcond.2.1
              | inr hy =>
                have : a = b := hx.symm.trans hy
                exact absurd this hcond.2.2.2
          · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
        -- `K' = (K' ∪ {a'}) ∩ (K' ∪ {b'}) = (K ∪ {a}) ∩ (K ∪ {b}) = K`.
        calc K' = (K' ∪ {a'}) ∩ (K' ∪ {b'}) := by
                    ext x
                    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                    constructor
                    · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
                    · intro ⟨h1, h2⟩
                      cases h1 with
                      | inl hx => exact hx
                      | inr hx =>
                        cases h2 with
                        | inl hy => rw [hx] at hy; exact absurd hy ha'_notin_K'
                        | inr hy => rw [hy] at hx; exact absurd hx.symm ha'_ne_b'
            _ = (K ∪ {a}) ∩ (K ∪ {b}) := by rw [← hF₁_eq, ← hF₂_eq]
            _ = K := h_inter

      have ha'_eq : a' = a := by
        have h_F₁ : K ∪ {a} = K ∪ {a'} := by
          calc K ∪ {a} = F₁.val := rfl
               _ = K' ∪ {a'} := hF₁_eq
               _ = K ∪ {a'} := by rw [hK'_eq]
        have ha_sing : (K ∪ {a}) \ K = {a} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨hx, hx'⟩
            cases hx with
            | inl h => exact absurd h hx'
            | inr h => exact h
          · intro hx; rw [hx]; exact ⟨Or.inr rfl, hcond.2.1⟩
        have ha'_sing : (K ∪ {a'}) \ K = {a'} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨hx, hx'⟩
            cases hx with
            | inl h => exact absurd h hx'
            | inr h => exact h
          · intro hx
            rw [hx]
            constructor
            · exact Or.inr rfl
            · rw [← hK'_eq]
              exact ha'_notin_K'
        have ha'_eq_singleton : ({a'} : Finset (Fin n)) = {a} := by
          calc ({a'} : Finset (Fin n)) = (K ∪ {a'}) \ K := ha'_sing.symm
               _ = (K ∪ {a}) \ K := by rw [← h_F₁]
               _ = {a} := ha_sing
        have : a' ∈ ({a} : Finset (Fin n)) := by rw [← ha'_eq_singleton]; exact Finset.mem_singleton_self _
        simp only [Finset.mem_singleton] at this
        exact this

      have hb'_eq : b' = b := by
        have h_F₂ : K ∪ {b} = K ∪ {b'} := by
          calc K ∪ {b} = F₂.val := rfl
               _ = K' ∪ {b'} := hF₂_eq
               _ = K ∪ {b'} := by rw [hK'_eq]
        have hb_sing : (K ∪ {b}) \ K = {b} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨hx, hx'⟩
            cases hx with
            | inl h => exact absurd h hx'
            | inr h => exact h
          · intro hx; rw [hx]; exact ⟨Or.inr rfl, hcond.2.2.1⟩
        have hb'_sing : (K ∪ {b'}) \ K = {b'} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro ⟨hx, hx'⟩
            cases hx with
            | inl h => exact absurd h hx'
            | inr h => exact h
          · intro hx
            rw [hx]
            constructor
            · exact Or.inr rfl
            · rw [← hK'_eq]
              exact hb'_notin_K'
        have hb'_eq_singleton : ({b'} : Finset (Fin n)) = {b} := by
          calc ({b'} : Finset (Fin n)) = (K ∪ {b'}) \ K := hb'_sing.symm
               _ = (K ∪ {b}) \ K := by rw [← h_F₂]
               _ = {b} := hb_sing
        have : b' ∈ ({b} : Finset (Fin n)) := by rw [← hb'_eq_singleton]; exact Finset.mem_singleton_self _
        simp only [Finset.mem_singleton] at this
        exact this

      -- Hence the positions and thresholds in the formula are those of `K`, `a`, `b`.

      set compK := Finset.univ \ K
      set pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
      set p_a := pos a
      set p_b := pos b
      set T₁ := fiberCount hr_pos U F₁
      set T₂ := fiberCount hr_pos U F₂

      have hp_a_eq' : p_a' = p_a := by
        rw [hp_a'_pos_eq]
        unfold p_a pos compK
        rw [hK'_eq, ha'_eq]
      have hp_b_eq' : p_b' = p_b := by
        rw [hp_b'_pos_eq]
        unfold p_b pos compK
        rw [hK'_eq, hb'_eq]

      have hp_card_iff : {j ∈ compK | j < a}.card < {j ∈ compK | j < b}.card ↔ p_a < p_b := by
        unfold p_a p_b pos
        omega

      by_cases hp_order : p_a < p_b
      · -- Case `p_a < p_b`.
        have hp_order' : p_a' < p_b' := by rw [hp_a_eq', hp_b_eq']; exact hp_order
        obtain ⟨T₁', T₂', hT₁'_eq, hT₂'_eq, h_eq⟩ := h_formula hp_order'

        have h_eq' : innerCount hr1 U F₁ F₂ =
            ↑((p_a - 1).min (T₁.min T₂)) +
            ↑(((p_b - 1).min ((T₁ + 1).min T₂)).sub p_a) +
            ↑(((N + 1).min ((T₁ + 1).min (T₂ + 1))).sub p_b) := by
          simpa [hp_a_eq', hp_b_eq', hT₁'_eq, hT₂'_eq] using h_eq

        have hp_a_card : p_a - 1 = {j ∈ compK | j < a}.card := by
          unfold p_a pos; omega
        have hp_b_card : p_b - 1 = {j ∈ compK | j < b}.card := by
          unfold p_b pos; omega

        have hp_card_order : {j ∈ compK | j < a}.card < {j ∈ compK | j < b}.card := by
          rw [hp_card_iff]; exact hp_order

        rw [ite_eq_left hp_card_order]

        calc innerCount hr1 U F₁ F₂
          = ↑((p_a - 1).min (T₁.min T₂)) +
            ↑(((p_b - 1).min ((T₁ + 1).min T₂)).sub p_a) +
            ↑(((N + 1).min ((T₁ + 1).min (T₂ + 1))).sub p_b) := h_eq'
          _ = ↑({j ∈ compK | j < a}.card.min (T₁.min T₂)) +
              ↑(({j ∈ compK | j < b}.card.min ((T₁ + 1).min T₂)).sub ({j ∈ compK | j < a}.card + 1)) +
              ↑(((N + 1).min ((T₁ + 1).min (T₂ + 1))).sub ({j ∈ compK | j < b}.card + 1)) := by
            rw [hp_a_card, hp_b_card]
          _ = min (↑{j ∈ compK | j < a}.card) (min ↑T₁ ↑T₂) +
              ↑({j ∈ compK | j < b}.card.min ((T₁ + 1).min T₂) - ({j ∈ compK | j < a}.card + 1)) +
              ↑(min N (min T₁ T₂) - {j ∈ compK | j < b}.card) := by
            norm_cast
            simp

      · -- Case `p_b < p_a` (positions of distinct elements differ, by `pos_filter_injective`).
        have hp_card_order : ¬({j ∈ compK | j < a}.card < {j ∈ compK | j < b}.card) := by
          rw [hp_card_iff]; exact hp_order
        simp only [ite_eq_right hp_card_order]

        have hp_order' : p_b < p_a := by
          have ha_in : a ∈ compK := by simp [compK]; exact hcond.2.1
          have hb_in : b ∈ compK := by simp [compK]; exact hcond.2.2.1
          have hpos_def : ∀ x ∈ compK, pos x = (compK.filter (fun y => y < x)).card + 1 := fun _ _ => rfl
          have hp_ne : p_a ≠ p_b := fun heq =>
            hcond.2.2.2 (pos_filter_injective pos hpos_def ha_in hb_in heq)
          omega

        -- `innerCount` is symmetric in `F₁`, `F₂`.
        have h_symm : innerCount hr1 U F₁ F₂ =
                      innerCount hr1 U F₂ F₁ := by
          unfold innerCount
          apply Finset.sum_congr rfl
          intro i _
          by_cases h1 : i ∉ (F₁ : Finset _) ∧
                         fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                         i ∉ (F₂ : Finset _) ∧
                         fiberRank F₂ i < fiberCount hr_pos U F₂
          · simp only [ite_eq_left h1]
            have h2 : i ∉ (F₂ : Finset _) ∧
                      fiberRank F₂ i < fiberCount hr_pos U F₂ ∧
                      i ∉ (F₁ : Finset _) ∧
                      fiberRank F₁ i < fiberCount hr_pos U F₁ := by
              exact ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩
            simp only [ite_eq_left h2]
          · simp only [ite_eq_right h1]
            have h2 : ¬(i ∉ (F₂ : Finset _) ∧
                       fiberRank F₂ i < fiberCount hr_pos U F₂ ∧
                       i ∉ (F₁ : Finset _) ∧
                       fiberRank F₁ i < fiberCount hr_pos U F₁) := by
              intro ⟨h3, h4, h5, h6⟩
              exact h1 ⟨h5, h6, h3, h4⟩
            simp only [ite_eq_right h2]

        rw [h_symm]

        -- The piecewise formula for `(F₂, F₁)`, whose decomposition is `K`, `b`, `a`.
        have h_ne' : F₂ ≠ F₁ := h_ne.symm
        have h_overlap' : (F₂.val ∩ F₁.val).card = r - 2 := by
          rw [Finset.inter_comm]; exact h_overlap
        obtain ⟨K'', a'', b'', p_a'', p_b'', hK''_card, hF₂_eq', hF₁_eq', ha''_ne_b'',
          hp_a''_bounds, _, hp_b''_bounds, _, hp_a''_ne_p_b'', hp_pos_eqs, h_formula'⟩ :=
          innerCount_kr2_piecewise_formula hr hrn U F₂ F₁ h_ne' h_overlap'

        have hK''_eq : K'' = K := by
          have h_inter : (K ∪ {b}) ∩ (K ∪ {a}) = K := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
            constructor
            · intro ⟨h1, h2⟩
              cases h1 with
              | inl hx => exact hx
              | inr hx =>
                cases h2 with
                | inl hy => rw [hx] at hy; exact absurd hy hcond.2.2.1
                | inr hy => have : b = a := hx.symm.trans hy; exact absurd this.symm hcond.2.2.2
            · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
          calc K'' = (K'' ∪ {a''}) ∩ (K'' ∪ {b''}) := by
                      ext x
                      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
                      constructor
                      · intro hx; exact ⟨Or.inl hx, Or.inl hx⟩
                      · intro ⟨h1, h2⟩
                        cases h1 with
                        | inl hx => exact hx
                        | inr hx =>
                          cases h2 with
                          | inl hy => rw [hx] at hy
                                      have ha''_notin : a'' ∉ K'' := by
                                        intro h_in
                                        have : K'' ∪ {a''} = K'' := by
                                          ext y; simp only [Finset.mem_union, Finset.mem_singleton]
                                          constructor
                                          · intro h; cases h with
                                            | inl hy => exact hy
                                            | inr hy => rw [hy]; exact h_in
                                          · intro hy; exact Or.inl hy
                                        rw [this] at hF₂_eq'
                                        have hcard : F₂.val.card = K''.card := by rw [hF₂_eq']
                                        have h1 : F₂.val.card = r - 1 := F₂.property
                                        have h2 : K''.card = r - 2 := hK''_card
                                        have heq : r - 1 = r - 2 := by
                                          calc r - 1 = F₂.val.card := h1.symm
                                               _ = K''.card := hcard
                                               _ = r - 2 := h2
                                        have : r - 1 = r - 2 + 1 := by grind
                                        rw [heq] at this
                                        omega
                                      exact absurd hy ha''_notin
                          | inr hy => rw [hy] at hx; exact absurd hx.symm ha''_ne_b''
              _ = (K ∪ {b}) ∩ (K ∪ {a}) := by rw [← hF₂_eq', ← hF₁_eq']
              _ = K := h_inter

        have ha''_eq : a'' = b := by
          have hF₂_eq_K : K ∪ {a''} = K ∪ {b} := by
            have : K'' ∪ {a''} = F₂.val := hF₂_eq'.symm
            rw [hK''_eq] at this
            exact this
          have : {b} = (K ∪ {b}) \ K := by
            ext x; simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · intro hx; rw [hx]; exact ⟨Or.inr rfl, hcond.2.2.1⟩
            · intro ⟨hx, hx'⟩; cases hx with
              | inl h => exact absurd h hx'
              | inr h => exact h
          have : ({b} : Finset (Fin n)) = {a''} := by
            calc {b} = (K ∪ {b}) \ K := this
                 _ = (K ∪ {a''}) \ K := by rw [← hF₂_eq_K]
                 _ = {a''} := by
                    ext x; simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_union]
                    constructor
                    · intro ⟨hx, hx'⟩; cases hx with
                      | inl h => exact absurd h hx'
                      | inr h => exact h
                    · intro hx; rw [hx]
                      constructor
                      · exact Or.inr rfl
                      · intro h_in
                        have : K'' ∪ {a''} = K'' := by
                          ext y; simp only [Finset.mem_union, Finset.mem_singleton]
                          constructor
                          · intro h; cases h with
                            | inl hy => exact hy
                            | inr hy => rw [hy]; exact hK''_eq.symm ▸ h_in
                          · intro hy; exact Or.inl hy
                        rw [this] at hF₂_eq'
                        have hcard : F₂.val.card = K''.card := by rw [hF₂_eq']
                        have heq : r - 1 = r - 2 := by
                          have h1 : F₂.val.card = r - 1 := F₂.property
                          rw [h1, hK''_card] at hcard
                          exact hcard
                        have : r - 1 = r - 2 + 1 := by grind
                        rw [heq] at this
                        omega
          have : b ∈ ({a''} : Finset (Fin n)) := by rw [← this]; exact Finset.mem_singleton_self _
          simp only [Finset.mem_singleton] at this; exact this.symm

        have hb''_eq : b'' = a := by
          have hF₁_eq_K : K ∪ {b''} = K ∪ {a} := by
            have : K'' ∪ {b''} = F₁.val := hF₁_eq'.symm
            rw [hK''_eq] at this
            exact this
          have : {a} = (K ∪ {a}) \ K := by
            ext x; simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · intro hx; rw [hx]; exact ⟨Or.inr rfl, hcond.2.1⟩
            · intro ⟨hx, hx'⟩; cases hx with
              | inl h => exact absurd h hx'
              | inr h => exact h
          have : ({a}: Finset (Fin n)) = {b''} := by
            calc {a} = (K ∪ {a}) \ K := this
                 _ = (K ∪ {b''}) \ K := by rw [← hF₁_eq_K]
                 _ = {b''} := by
                    ext x; simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_union]
                    constructor
                    · intro ⟨hx, hx'⟩; cases hx with
                      | inl h => exact absurd h hx'
                      | inr h => exact h
                    · intro hx; rw [hx]
                      constructor
                      · exact Or.inr rfl
                      · intro h_in
                        have : K'' ∪ {b''} = K'' := by
                          ext y; simp only [Finset.mem_union, Finset.mem_singleton]
                          constructor
                          · intro h; cases h with
                            | inl hy => exact hy
                            | inr hy => rw [hy]; exact hK''_eq.symm ▸ h_in
                          · intro hy; exact Or.inl hy
                        rw [this] at hF₁_eq'
                        have hcard : F₁.val.card = K''.card := by rw [hF₁_eq']
                        have heq : r - 1 = r - 2 := by
                          have h1 : F₁.val.card = r - 1 := F₁.property
                          rw [h1, hK''_card] at hcard
                          exact hcard
                        have : r - 1 = r - 2 + 1 := by grind
                        rw [heq] at this
                        omega
          have : a ∈ ({b''} : Finset (Fin n)) := by rw [← this]; exact Finset.mem_singleton_self _
          simp only [Finset.mem_singleton] at this; exact this.symm

        have hp_a''_eq : p_a'' = p_b := by
          rw [hp_pos_eqs.1]; unfold p_b pos compK; rw [hK''_eq, ha''_eq]
        have hp_b''_eq : p_b'' = p_a := by
          rw [hp_pos_eqs.2]; unfold p_a pos compK; rw [hK''_eq, hb''_eq]

        have hp_order'' : p_a'' < p_b'' := by rw [hp_a''_eq, hp_b''_eq]; exact hp_order'
        obtain ⟨T₂', T₁', hT₂'_eq, hT₁'_eq, h_eq_swapped⟩ := h_formula' hp_order''

        have h_eq'' : innerCount hr1 U F₂ F₁ =
            ↑((p_b - 1).min (T₂.min T₁)) +
            ↑(((p_a - 1).min ((T₂ + 1).min T₁)).sub p_b) +
            ↑(((N + 1).min ((T₂ + 1).min (T₁ + 1))).sub p_a) := by
          simpa [hp_a''_eq, hp_b''_eq, hT₂'_eq, hT₁'_eq] using h_eq_swapped

        have hp_a_card : p_a - 1 = {j ∈ compK | j < a}.card := by
          unfold p_a pos; omega
        have hp_b_card : p_b - 1 = {j ∈ compK | j < b}.card := by
          unfold p_b pos; omega

        calc innerCount hr1 U F₂ F₁
          = ↑((p_b - 1).min (T₂.min T₁)) +
              ↑(((p_a - 1).min ((T₂ + 1).min T₁)).sub p_b) +
              ↑(((N + 1).min ((T₂ + 1).min (T₁ + 1))).sub p_a) := h_eq''
          _ = ↑({j ∈ compK | j < b}.card.min (T₂.min T₁)) +
              ↑(({j ∈ compK | j < a}.card.min ((T₂ + 1).min T₁)).sub ({j ∈ compK | j < b}.card + 1)) +
              ↑(((N + 1).min ((T₂ + 1).min (T₁ + 1))).sub ({j ∈ compK | j < a}.card + 1)) := by
            rw [hp_a_card, hp_b_card]
          _ = min (↑{j ∈ compK | j < b}.card) (min ↑T₂ ↑T₁) +
              ↑({j ∈ compK | j < a}.card.min ((T₂ + 1).min T₁) - ({j ∈ compK | j < b}.card + 1)) +
              ↑(min N (min T₂ T₁) - {j ∈ compK | j < a}.card) := by
            norm_cast
            simp
  · -- Case: `(K, a, b)` is not admissible; both sides are `0`.
    simp [hcond]

end
end Slice
