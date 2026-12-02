import Slice.Fiber.Count
import Slice.Compression.FiberBasePartner
import Slice.Compression.Step

/-!
# Fiber counts on fixed bases

An `(i,j)`-compression preserves the fiber count over every base fixed by `fiberBasePartner`.
-/

namespace Slice


/-- On a fixed base `F` (a singleton orbit of `fiberBasePartner`), compression preserves the
fibre count exactly.

Such a base contains both or neither of `i` and `j`. If it contains both, every fibre member is
fixed by the shift. If it contains neither, the members `F ∪ {i}` and `F ∪ {j}` trade places
and the identity `[a ∨ b] + [a ∧ b] = [a] + [b]` (with `a = [F ∪ {i} ∈ U]`,
`b = [F ∪ {j} ∈ U]`) balances the count; all other members are fixed. -/
lemma fiberCount_fixed_base [DecidableEq (Fin n)] (hm : 0 < m) (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) (F : Slice n (m - 1))
    (hfix : fiberBasePartner i j hij F = F) :
    fiberCount hm (compressStep i j hij U) F = fiberCount hm U F := by
  classical
  -- `hfix` forces both guards of `fiberBasePartner` to fail
  have hguard1_fails : ¬(j ∈ F.1 ∧ i ∉ F.1) := by
    unfold fiberBasePartner at hfix
    by_contra h
    simp [h] at hfix
    have himem : i ∈ (insert i (F.1.erase j)) := Finset.mem_insert_self i (F.1.erase j)
    have : (insert i (F.1.erase j) : Finset (Fin n)) = F.1 := by
      exact congrArg Subtype.val hfix
    rw [←this] at h
    exact h.2 himem

  have hguard2_fails : ¬(i ∈ F.1 ∧ j ∉ F.1) := by
    unfold fiberBasePartner at hfix
    by_contra h
    simp [h] at hfix
    have hjmem : j ∈ (insert j (F.1.erase i)) := Finset.mem_insert_self j (F.1.erase i)
    have : (insert j (F.1.erase i) : Finset (Fin n)) = F.1 := by
      exact congrArg Subtype.val hfix
    rw [←this] at h
    exact h.2 hjmem

  -- so `F` is fixed by the shift
  have hshift_F : Slice.shift i j hij F = F := by
    simp [Slice.shift, hguard1_fails]

  by_cases hboth_in : i ∈ F.1 ∧ j ∈ F.1
  · -- case `i ∈ F`, `j ∈ F`
    -- Every fiber member is fixed under shift
    have hfiber_fixed : ∀ (x : Fin n) (hx : x ∉ F.1),
        Slice.shift i j hij (fiberMember hm F x hx) = fiberMember hm F x hx := by
      intro x hx
      apply Slice.shift_of_not_applicable
      intro ⟨hj_in, hi_notin⟩
      -- `i ∈ F ⊆ F ∪ {x}`, so the shift does not fire
      simp only [fiberMember, Finset.mem_insert] at hi_notin
      exact hi_notin (Or.inr hboth_in.1)

    unfold fiberCount
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_attach]
    constructor
    · intro ⟨_, hmem⟩
      constructor
      · simp
      · rw [mem_compressStep_iff] at hmem
        rcases hmem with ⟨S, hS, hshift_eq⟩ | ⟨h_in, _⟩
        · have hx_notin : x.1 ∉ F.1 := by
            have := x.2
            simp only [mem_fiberChoices] at this
            exact this
          have hfiber_x := hfiber_fixed x.1 hx_notin
          -- `F ∪ {x}` contains both `i` and `j`, so the only slice of `U` shifting to it is
          -- `F ∪ {x}` itself

          have hi_in_fib : i ∈ (fiberMember hm F x.1 hx_notin : Finset (Fin n)) := by
            simp only [fiberMember, Finset.mem_insert]
            exact Or.inr hboth_in.1
          have hj_in_fib : j ∈ (fiberMember hm F x.1 hx_notin : Finset (Fin n)) := by
            simp only [fiberMember, Finset.mem_insert]
            exact Or.inr hboth_in.2

          have hS_eq : S = fiberMember hm F x.1 hx_notin := by
            apply Subtype.ext
            by_contra hne
            -- If the underlying finsets differ, then shift must have been applicable
            have hguard_applies : j ∈ (S : Finset (Fin n)) ∧ i ∉ (S : Finset (Fin n)) := by
              by_contra hng
              have : Slice.shift i j hij S = S := Slice.shift_of_not_applicable hng
              have : (S : Finset (Fin n)) = (fiberMember hm F x.1 hx_notin : Finset (Fin n)) := by
                calc (S : Finset (Fin n))
                    _ = (Slice.shift i j hij S : Finset (Fin n)) := (congrArg Subtype.val this.symm)
                    _ = (fiberMember hm F x.1 hx_notin : Finset (Fin n)) := congrArg Subtype.val hshift_eq
              exact hne this
            -- Otherwise the shift fires on `S` and `F ∪ {x} = (S \ {j}) ∪ {i}`
            have hfib_eq : (fiberMember hm F x.1 hx_notin : Finset (Fin n)) =
                insert i (S.1.erase j) := by
              have : (Slice.shift i j hij S : Finset (Fin n)) = insert i (S.1.erase j) :=
                Slice.shift_applicable hguard_applies.1 hguard_applies.2 ▸ rfl
              exact (congrArg Subtype.val hshift_eq).symm ▸ this
            -- `j ∈ F ∪ {x}` (as `j ∈ F`), but `j ∉ insert i (S.erase j)`
            have : j ∉ insert i (S.1.erase j) := by
              simp only [Finset.mem_insert, Finset.mem_erase]
              intro h
              cases h with
              | inl heq => exact (ne_of_lt hij).symm heq
              | inr hand =>
                have hne := hand.1
                exact hne rfl
            rw [← hfib_eq] at this
            exact this hj_in_fib

          convert hS using 1
          exact hS_eq.symm
        · exact h_in
    · intro ⟨_, hmem⟩
      constructor
      · simp
      · rw [mem_compressStep_iff]
        right
        rw [hfiber_fixed]
        exact ⟨hmem, hmem⟩
  · -- case `i ∉ F`, `j ∉ F`
    have hboth_notin : i ∉ F.1 ∧ j ∉ F.1 := by
      constructor
      · by_contra hi_in
        have hj_in : j ∈ F.1 := by
          by_contra hj_notin
          exact hguard2_fails ⟨hi_in, hj_notin⟩
        exact hboth_in ⟨hi_in, hj_in⟩
      · by_contra hj_in
        have hi_in : i ∈ F.1 := by
          by_contra hi_notin
          exact hguard1_fails ⟨hj_in, hi_notin⟩
        exact hboth_in ⟨hi_in, hj_in⟩

    -- `F ∪ {i}` is fixed by the shift, `F ∪ {j}` shifts to `F ∪ {i}`, and every other member
    -- `F ∪ {x}` is fixed

    have hi_avail : i ∈ fiberChoices F := by
      simp [mem_fiberChoices, hboth_notin.1]

    have hj_avail : j ∈ fiberChoices F := by
      simp [mem_fiberChoices, hboth_notin.2]

    have hshift_i : Slice.shift i j hij (fiberMember hm F i hboth_notin.1) =
                     fiberMember hm F i hboth_notin.1 := by
      apply Slice.shift_of_not_applicable
      intro ⟨hj_in, hi_notin⟩
      simp only [fiberMember] at hi_notin
      exact hi_notin (Finset.mem_insert_self i F.1)

    have hshift_j : Slice.shift i j hij (fiberMember hm F j hboth_notin.2) =
                     fiberMember hm F i hboth_notin.1 := by
      have hguard : j ∈ (fiberMember hm F j hboth_notin.2 : Finset (Fin n)) ∧
                    i ∉ (fiberMember hm F j hboth_notin.2 : Finset (Fin n)) := by
        simp only [fiberMember]
        constructor
        · exact Finset.mem_insert_self j F.1
        · simp only [Finset.mem_insert]
          push Not
          constructor
          · exact ne_of_lt hij
          · exact hboth_notin.1
      rw [Slice.shift_applicable hguard.1 hguard.2]
      simp only [fiberMember]
      congr 1
      rw [Finset.erase_insert hboth_notin.2]

    -- The counts agree by `[a ∨ b] + [a ∧ b] = [a] + [b]` for `a = [F ∪ {i} ∈ U]` and
    -- `b = [F ∪ {j} ∈ U]`; all other members contribute equally
    unfold fiberCount


    -- Membership of the fiber members in `compressStep i j U`
    have mem_i_compress : fiberMember hm F i hboth_notin.1 ∈ compressStep i j hij U ↔
        fiberMember hm F i hboth_notin.1 ∈ U ∨ fiberMember hm F j hboth_notin.2 ∈ U := by
      let S_i := fiberMember hm F i hboth_notin.1
      let S_j := fiberMember hm F j hboth_notin.2
      unfold compressStep
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        cases h with
        | inl h_image =>
          obtain ⟨S, hS_in_U, hS_shift⟩ := h_image
          -- the only `S` with `shift S = S_i` are `S_i` and `S_j`
          by_cases hS_eq_i : S = S_i
          · subst hS_eq_i; exact Or.inl hS_in_U
          · by_cases hS_eq_j : S = S_j
            · subst hS_eq_j; exact Or.inr hS_in_U
            · exfalso
              by_cases hcond : j ∈ (S : Finset (Fin n)) ∧ i ∉ (S : Finset (Fin n))
              · -- the shift fires on `S`: `shift S = (S \ {j}) ∪ {i}`
                have hS_shift_applied : Slice.shift i j hij S = ⟨insert i (S.1.erase j), by
                    have hi : i ∉ S.1.erase j := by simp [Finset.mem_erase, hcond.2, ne_of_lt hij]
                    have hcardInsert : (insert i (S.1.erase j)).card = (S.1.erase j).card + 1 :=
                      Finset.card_insert_of_notMem hi
                    have hcardErase : (S.1.erase j).card + 1 = S.1.card :=
                      Finset.card_erase_add_one (s := S.1) hcond.1
                    rw [hcardInsert, hcardErase]
                    exact S.2⟩ := Slice.shift_applicable hcond.1 hcond.2
                rw [hS_shift_applied] at hS_shift
                have h_eq : insert i (S.1.erase j) = insert i F.1 := by
                  have := congrArg Subtype.val hS_shift
                  simp only [fiberMember] at this
                  exact this
                -- `i ∉ S.erase j` and `i ∉ F`, so cancelling `i` gives `S.erase j = F`
                have h_erase_eq : S.1.erase j = F.1 := by
                  ext x
                  have hi_notin_l : i ∉ S.1.erase j := by simp [Finset.mem_erase, hcond.2, ne_of_lt hij]
                  have hi_notin_r : i ∉ F.1 := hboth_notin.1
                  by_cases hx_eq_i : x = i
                  · simp [hx_eq_i, hi_notin_l, hi_notin_r]
                  · have : x ∈ insert i (S.1.erase j) ↔ x ∈ insert i F.1 := by rw [h_eq]
                    simp only [Finset.mem_insert] at this
                    tauto
                -- hence `S = F ∪ {j} = S_j`
                have : S = S_j := by
                  have : S.1 = (fiberMember hm F j hboth_notin.2).1 := by
                    simp only [fiberMember]
                    ext x
                    simp only [Finset.mem_insert]
                    constructor
                    · intro hx
                      by_cases hx_eq_j : x = j
                      · exact Or.inl hx_eq_j
                      · apply Or.inr
                        rw [← h_erase_eq]
                        simp only [Finset.mem_erase]
                        constructor
                        · exact hx_eq_j
                        · exact hx
                    · intro hx
                      cases hx with
                      | inl h => rw [h]; exact hcond.1
                      | inr h =>
                        have : x ∈ S.1.erase j := h_erase_eq ▸ h
                        simp only [Finset.mem_erase] at this
                        exact this.2
                  exact Subtype.ext this
                exact hS_eq_j this
              · -- the shift does not fire on `S`, so `shift S = S`
                have hS_shift_not : Slice.shift i j hij S = S :=
                  Slice.shift_of_not_applicable hcond
                rw [hS_shift_not] at hS_shift
                exact hS_eq_i hS_shift
        | inr h_filter =>
          rw [hshift_i] at h_filter
          exact Or.inl h_filter.1
      · intro h
        cases h with
        | inl h_i =>
          -- S_i ∈ U, so S_i ∈ filter part (since shift S_i = S_i ∈ U)
          right
          constructor
          · exact h_i
          · rw [hshift_i]; exact h_i
        | inr h_j =>
          -- S_j ∈ U, and shift S_j = S_i, so S_i ∈ image part
          left
          exact ⟨S_j, h_j, hshift_j⟩

    have mem_j_compress : fiberMember hm F j hboth_notin.2 ∈ compressStep i j hij U ↔
        fiberMember hm F i hboth_notin.1 ∈ U ∧ fiberMember hm F j hboth_notin.2 ∈ U := by
      let S_i := fiberMember hm F i hboth_notin.1
      let S_j := fiberMember hm F j hboth_notin.2
      unfold compressStep
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        cases h with
        | inl h_image =>
          obtain ⟨S, hS_in_U, hS_shift⟩ := h_image
          -- No slice of `U` other than `S_j` can shift to `S_j`, and `S_j` itself shifts to
          -- `S_i ≠ S_j`
          exfalso
          by_cases hcond : j ∈ (S : Finset (Fin n)) ∧ i ∉ (S : Finset (Fin n))
          · -- the shift fires on `S`
            -- Then `i ∈ shift S`, but `i ∉ S_j = F ∪ {j}`
            have hS_applied : Slice.shift i j hij S = ⟨insert i (S.1.erase j), by
                rw [Probability.card_insert_erase S.1 i j hcond.2 hcond.1 (ne_of_lt hij)]
                exact S.2⟩ := Slice.shift_applicable hcond.1 hcond.2
            rw [hS_applied] at hS_shift
            have i_in_shift : i ∈ (Slice.shift i j hij S : Finset (Fin n)) := by
              rw [hS_applied]
              simp only
              exact Finset.mem_insert_self i (S.1.erase j)
            have i_notin_Sj : i ∉ (S_j : Finset (Fin n)) := by
              show i ∉ (fiberMember hm F j hboth_notin.2 : Finset (Fin n))
              simp only [fiberMember]
              intro hi
              simp only [Finset.mem_insert] at hi
              cases hi with
              | inl h => exact (ne_of_lt hij) h
              | inr h => exact hboth_notin.1 h
            have : i ∈ (S_j : Finset (Fin n)) := by
              have : Slice.shift i j hij S = S_j := by
                rw [hS_applied, hS_shift]
              rw [← this]; exact i_in_shift
            exact i_notin_Sj this
          · -- the shift does not fire on `S`, so `shift S = S`
            have hS_not : Slice.shift i j hij S = S :=
              Slice.shift_of_not_applicable hcond
            rw [hS_not] at hS_shift
            -- Then `S = S_j`, so `S_i = shift S_j = S_j`, a contradiction
            have heq : S_i = S_j := by
              calc S_i = Slice.shift i j hij (fiberMember hm F j hboth_notin.2) := hshift_j.symm
                _ = Slice.shift i j hij S := by rw [← hS_shift]
                _ = S := hS_not
                _ = S_j := hS_shift
            -- S_i ≠ S_j since they differ at coordinates i and j
            have hne : S_i ≠ S_j := by
              intro heq'
              have heq_finset : (S_i : Finset (Fin n)) = (S_j : Finset (Fin n)) := by
                exact congrArg Subtype.val heq'
              have j_in_Si : j ∈ (S_i : Finset (Fin n)) := by
                rw [heq_finset]
                show j ∈ (fiberMember hm F j hboth_notin.2 : Finset (Fin n))
                simp only [fiberMember]
                exact Finset.mem_insert_self j F.1
              show False
              have j_notin_Si : j ∉ (S_i : Finset (Fin n)) := by
                show j ∉ (fiberMember hm F i hboth_notin.1 : Finset (Fin n))
                simp only [fiberMember]
                intro hj
                simp only [Finset.mem_insert] at hj
                cases hj with
                | inl h => exact (ne_of_lt hij) h.symm
                | inr h => exact hboth_notin.2 h
              exact j_notin_Si j_in_Si
            exact hne heq
        | inr h_filter =>
          rw [hshift_j] at h_filter
          exact ⟨h_filter.2, h_filter.1⟩
      · intro ⟨h_i, h_j⟩
        -- Since shift S_j = S_i ∈ U and S_j ∈ U, S_j is in the filter part
        right
        constructor
        · exact h_j
        · rw [hshift_j]; exact h_i

    have mem_other_compress : ∀ (x : Fin n) (hx : x ∉ F.1) (hx_ne_i : x ≠ i) (hx_ne_j : x ≠ j),
        fiberMember hm F x hx ∈ compressStep i j hij U ↔ fiberMember hm F x hx ∈ U := by
      intro x hx hx_ne_i hx_ne_j
      let S_x := fiberMember hm F x hx
      -- the shift does not fire on `S_x`, since neither `i` nor `j` is in `S_x`
      have hshift_x : Slice.shift i j hij S_x = S_x := by
        apply Slice.shift_of_not_applicable
        intro ⟨hj_in, hi_notin⟩
        -- `j ∉ S_x = F ∪ {x}`, since `j ∉ F` and `x ≠ j`
        have : j ∉ (S_x : Finset (Fin n)) := by
          show j ∉ (fiberMember hm F x hx : Finset (Fin n))
          simp only [fiberMember]
          intro hj_mem
          simp only [Finset.mem_insert] at hj_mem
          cases hj_mem with
          | inl h => exact hx_ne_j h.symm
          | inr h => exact hboth_notin.2 h
        exact this hj_in
      unfold compressStep
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        cases h with
        | inl h_image =>
          obtain ⟨S, hS_in_U, hS_shift⟩ := h_image
          -- `shift S = S_x` forces `S = S_x`
          by_cases hS_eq : S = S_x
          · subst hS_eq; exact hS_in_U
          · exfalso
            by_cases hcond : j ∈ (S : Finset (Fin n)) ∧ i ∉ (S : Finset (Fin n))
            · -- If the shift fires on `S`, then `i ∈ shift S`, but `i ∉ S_x = F ∪ {x}`
              have hS_applied : Slice.shift i j hij S = ⟨insert i (S.1.erase j), by
                  rw [Probability.card_insert_erase S.1 i j hcond.2 hcond.1 (ne_of_lt hij)]
                  exact S.2⟩ := Slice.shift_applicable hcond.1 hcond.2
              have i_in_shift : i ∈ (Slice.shift i j hij S : Finset (Fin n)) := by
                rw [hS_applied]
                exact Finset.mem_insert_self i (S.1.erase j)
              have i_notin_Sx : i ∉ (S_x : Finset (Fin n)) := by
                show i ∉ (fiberMember hm F x hx : Finset (Fin n))
                simp only [fiberMember]
                intro hi
                simp only [Finset.mem_insert] at hi
                cases hi with
                | inl h => exact hx_ne_i h.symm
                | inr h => exact hboth_notin.1 h
              have : i ∈ (S_x : Finset (Fin n)) := by
                have : (Slice.shift i j hij S : Finset (Fin n)) = (S_x : Finset (Fin n)) := by
                  have : Slice.shift i j hij S = S_x := by
                    show Slice.shift i j hij S = fiberMember hm F x hx
                    exact hS_shift
                  exact congrArg Subtype.val this
                rw [← this]; exact i_in_shift
              exact i_notin_Sx this
            · -- the shift does not fire on `S`, so `shift S = S`
              have hS_not : Slice.shift i j hij S = S :=
                Slice.shift_of_not_applicable hcond
              rw [hS_not] at hS_shift
              exact hS_eq hS_shift
        | inr h_filter =>
          rw [hshift_x] at h_filter
          exact h_filter.1
      · intro h
        -- S_x ∈ U, so S_x ∈ filter part (since shift S_x = S_x ∈ U)
        right
        constructor
        · exact h
        · rw [hshift_x]; exact h

    -- The `i` and `j` indicators: `[a ∨ b] + [a ∧ b] = [a] + [b]`

    have boolean_identity :
        (if fiberMember hm F i hboth_notin.1 ∈ compressStep i j hij U then (1:ℕ) else 0) +
        (if fiberMember hm F j hboth_notin.2 ∈ compressStep i j hij U then (1:ℕ) else 0) =
        (if fiberMember hm F i hboth_notin.1 ∈ U then (1:ℕ) else 0) +
        (if fiberMember hm F j hboth_notin.2 ∈ U then (1:ℕ) else 0) := by
      simp only [mem_i_compress, mem_j_compress]
      rw [add_comm]
      exact Probability.bool_indicator_and_or_eq _ _

    -- Write both counts as sums of indicators over `fiberChoices F`

    have count_as_sum_lhs : fiberCount hm (compressStep i j hij U) F =
        (fiberChoices F).attach.sum fun x =>
          if fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U
          then 1 else 0 := by
      unfold fiberCount
      rw [Finset.card_eq_sum_ones]
      simp_rw [Finset.sum_filter]

    have count_as_sum_rhs : fiberCount hm U F =
        (fiberChoices F).attach.sum fun x =>
          if fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U
          then 1 else 0 := by
      unfold fiberCount
      rw [Finset.card_eq_sum_ones]
      simp_rw [Finset.sum_filter]

    -- Split off the `i` and `j` terms; the remaining terms agree termwise

    calc fiberCount hm (compressStep i j hij U) F
        = (fiberChoices F).attach.sum fun x =>
            if fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U
            then 1 else 0 := count_as_sum_lhs
      _ = (fiberChoices F).attach.sum fun x =>
            if fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U
            then 1 else 0 := by
          have hi_mem : i ∈ fiberChoices F := hi_avail
          have hj_mem : j ∈ fiberChoices F := hj_avail
          have hij_ne : i ≠ j := ne_of_lt hij

          let xi : {x // x ∈ fiberChoices F} := ⟨i, hi_mem⟩
          let xj : {x // x ∈ fiberChoices F} := ⟨j, hj_mem⟩

          have xi_mem : xi ∈ (fiberChoices F).attach := Finset.mem_attach _ _
          have xj_mem : xj ∈ (fiberChoices F).attach := Finset.mem_attach _ _
          have xij_ne : xj ≠ xi := by
            intro heq
            have : j = i := congrArg Subtype.val heq
            exact (ne_of_lt hij) this.symm

          rw [← Finset.add_sum_erase _ _ xi_mem]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase_of_ne_of_mem xij_ne xj_mem)]

          conv_rhs =>
            rw [← Finset.add_sum_erase _ _ xi_mem]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase_of_ne_of_mem xij_ne xj_mem)]

          rw [← add_assoc, ← add_assoc]

          -- The `i` and `j` terms, by `boolean_identity`
          have h_ij_equal : (if fiberMember hm F xi.1 (fiberChoices_witness F xi) ∈ compressStep i j hij U then 1 else 0) +
              (if fiberMember hm F xj.1 (fiberChoices_witness F xj) ∈ compressStep i j hij U then 1 else 0) =
            (if fiberMember hm F xi.1 (fiberChoices_witness F xi) ∈ U then 1 else 0) +
              (if fiberMember hm F xj.1 (fiberChoices_witness F xj) ∈ U then 1 else 0) := by
            simp only [xi, xj]
            have heq_i : fiberMember hm F i (by exact (mem_fiberChoices (F:=F)).1 hi_mem) =
                         fiberMember hm F i hboth_notin.1 := rfl
            have heq_j : fiberMember hm F j (by exact (mem_fiberChoices (F:=F)).1 hj_mem) =
                         fiberMember hm F j hboth_notin.2 := rfl
            rw [heq_i, heq_j]
            exact boolean_identity

          -- The remaining terms, by `mem_other_compress`
          have h_others_equal :
              (∑ x ∈ ((fiberChoices F).attach.erase xi).erase xj,
                if fiberMember hm F x.1 (fiberChoices_witness F x) ∈ compressStep i j hij U then 1 else 0 : ℕ) =
              (∑ x ∈ ((fiberChoices F).attach.erase xi).erase xj,
                if fiberMember hm F x.1 (fiberChoices_witness F x) ∈ U then 1 else 0 : ℕ) := by
            apply Finset.sum_congr rfl
            intro ⟨x, hx⟩ hx_mem
            have hx_ne_i : x ≠ i := by
              intro heq
              simp only [Finset.mem_erase, Finset.mem_attach, ne_eq] at hx_mem
              have : (⟨x, hx⟩ : {x // x ∈ fiberChoices F}) = xi := by
                simp only [xi]; apply Subtype.ext; exact heq
              exact hx_mem.2.1 this
            have hx_ne_j : x ≠ j := by
              intro heq
              simp only [Finset.mem_erase, Finset.mem_attach, ne_eq] at hx_mem
              have : (⟨x, hx⟩ : {x // x ∈ fiberChoices F}) = xj := by
                simp only [xj]; apply Subtype.ext; exact heq
              exact hx_mem.1 this
            have hx_notin : x ∉ F.1 := (mem_fiberChoices (F:=F)).1 hx
            have heq_x : fiberMember hm F x (by exact (mem_fiberChoices (F:=F)).1 hx) =
                         fiberMember hm F x hx_notin := rfl
            simp only [heq_x]
            have h_equiv := mem_other_compress x hx_notin hx_ne_i hx_ne_j
            by_cases h : fiberMember hm F x hx_notin ∈ U
            · simp [h, h_equiv.2 h]
            · simp [h, mt h_equiv.1 h]

          rw [h_ij_equal, h_others_equal]
      _ = fiberCount hm U F := count_as_sum_rhs.symm
end Slice
