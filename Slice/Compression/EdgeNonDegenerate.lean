import Slice.Basic
import Slice.Walk

/-!
# Shifts commute with non-degenerate walk steps

For an `(i,j)`-shift and a step `S --a,b--> T` of the Johnson walk (`T = step S a b`, which
removes `a ∈ S` and adds `b ∉ S`), the transported endpoints `ϕ_S i j S a` and `ϕ_S i j T b` give a
step `shift S --a',b'--> shift T`, provided the edge is non-degenerate in the sense of
`EdgeNondegenerate` (`shift_step_comm`).
-/

namespace Slice


/-- Transport of an edge endpoint under the `(i,j)`-shift of `S`: `x = j` is sent to `i` when
the shift fires on `S` (`j ∈ S`, `i ∉ S`); every other point is fixed. -/
def ϕ_S (i j : Fin n) (S : Slice n m) (x : Fin n) : Fin n :=
  if j ∈ S.1 ∧ i ∉ S.1 ∧ x = j then i else x

/-- The edge `(a, b)` from `S` (with `T = insert b (S.erase a)`) is non-degenerate for the
`(i,j)`-shift. Say the shift fires on a set `X` when `j ∈ X` and `i ∉ X`. The predicate excludes
three cases, in which the endpoint transport `ϕ_S` does not produce an edge of the shifted walk:
1. the shift fires on `S` and `b = i` (then `i` already lies in `shift S`);
2. the shift fires on `T` but not on `S`, and `b = j`;
3. the shift fires on `T` but not on `S`, and `a = i`. -/
def EdgeNondegenerate (i j : Fin n) (S : Slice n m) (a b : Fin n) : Prop :=
  ¬ ((j ∈ S.1 ∧ i ∉ S.1 ∧ b = i) ∨
     (¬(j ∈ S.1 ∧ i ∉ S.1) ∧ j ∈ (insert b (S.1.erase a)) ∧ i ∉ (insert b (S.1.erase a)) ∧ b = j) ∨
     (¬(j ∈ S.1 ∧ i ∉ S.1) ∧ j ∈ (insert b (S.1.erase a)) ∧ i ∉ (insert b (S.1.erase a)) ∧ a = i))

/-- **Step–shift commutation.** For a non-degenerate edge `S --a,b--> T`, the transported
endpoints `a' = ϕ_S i j S a` and `b' = ϕ_S i j T b` form an edge of `shift S`, and the step along it
lands at `shift T`: `step (shift S) a' b' = shift (step S a b)`. -/
lemma shift_step_comm
    (i j : Fin n) (hij : i < j)
    (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S)
    (hND : EdgeNondegenerate i j S a b) :
    let a' := ϕ_S i j S a
    let T := step S a b h
    let b' := ϕ_S i j T b
    ∃ h' : (a', b') ∈ transitions (Slice.shift i j hij S),
      step (Slice.shift i j hij S) a' b' h' = Slice.shift i j hij (step S a b h) := by
  classical
  have ha : a ∈ S.1 := (mem_transitions.mp h).1
  have hb : b ∉ S.1 := (mem_transitions.mp h).2

  -- Case split on whether the shift fires on `S`
  by_cases h_shift_S : j ∈ S.1 ∧ i ∉ S.1
  · -- The shift fires on `S`: `shift S = (S \ {j}) ∪ {i}`
    have hj_in_S : j ∈ S.1 := h_shift_S.1
    have hi_notin_S : i ∉ S.1 := h_shift_S.2
    have hS_shift_val : (Slice.shift i j hij S).1 = insert i (S.1.erase j) := by
      simp [Slice.shift_applicable hj_in_S hi_notin_S]

    -- Subcase on whether `a = j`
    by_cases ha_j : a = j
    · -- `a = j`, so `a' = ϕ_S i j S j = i`
      have ha' : ϕ_S i j S a = i := by
        unfold ϕ_S
        simp [h_shift_S, ha_j]
      -- T = (S \ {j}) ∪ {b}
      have hT_val : (step S a b h).1 = insert b (S.1.erase j) := by
        unfold step Slice.swap
        simp [ha_j]

      -- Further subcase on b = i
      by_cases hb_i : b = i
      · -- `b = i`: excluded by `EdgeNondegenerate`, since `i ∈ shift S`
        exfalso
        unfold EdgeNondegenerate at hND
        push Not at hND
        exact hND.1 hj_in_S hi_notin_S hb_i
      · -- `b ≠ i`. Since `b ≠ j`, `j ∉ T = (S \ {j}) ∪ {b}`; the shift does not fire on `T`, so
        -- `b' = b`
        have hb_ne_j : b ≠ j := by
          intro heq
          have : b ∈ S.1 := by rw [heq]; exact hj_in_S
          exact hb this
        have hj_notin_T : j ∉ (step S a b h).1 := by
          rw [hT_val]
          simp only [Finset.mem_insert, Finset.mem_erase]
          intro hj_in
          rcases hj_in with hj_eq_b | ⟨hj_ne_j, _⟩
          · exact hb_ne_j.symm hj_eq_b
          · exact hj_ne_j rfl
        have h_no_shift_T : ¬(j ∈ (step S a b h).1 ∧ i ∉ (step S a b h).1) := by
          simp [hj_notin_T]
        have hb' : ϕ_S i j (step S a b h) b = b := by
          unfold ϕ_S
          split_ifs with hcond
          · exact absurd ⟨hcond.1, hcond.2.1⟩ h_no_shift_T
          · rfl

        -- The transported edge is (i, b) where i ∈ shift S, b ∉ shift S
        have hb_notin_shiftS : b ∉ (Slice.shift i j hij S).1 := by
          rw [hS_shift_val]
          simp only [Finset.mem_insert, Finset.mem_erase]
          intro hb_in
          rcases hb_in with hb_eq_i | ⟨_, hb_in_S⟩
          · exact hb_i hb_eq_i
          · exact hb hb_in_S
        have hi_in_shiftS : i ∈ (Slice.shift i j hij S).1 := by
          rw [hS_shift_val]
          simp [Finset.mem_insert]
        have h' : (ϕ_S i j S a, ϕ_S i j (step S a b h) b) ∈ transitions (Slice.shift i j hij S) := by
          rw [ha', hb']
          exact mem_transitions.mpr ⟨hi_in_shiftS, hb_notin_shiftS⟩
        use h'

        -- `step (shift S) i b = T = shift T`
        apply Subtype.ext
        calc (step (Slice.shift i j hij S) (ϕ_S i j S a) (ϕ_S i j (step S a b h) b) h').1
            = insert (ϕ_S i j (step S a b h) b)
                (((Slice.shift i j hij S).1).erase (ϕ_S i j S a)) := by
                unfold step Slice.swap; simp
          _ = insert b (((Slice.shift i j hij S).1).erase i) := by
                rw [ha', hb']
          _ = insert b ((insert i ((S.1).erase j)).erase i) := by
                rw [hS_shift_val]
          _ = insert b ((S.1).erase j) := by
                ext x
                simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · intro hx
                  rcases hx with hx_b | ⟨hx_ne_i, hx_i_or⟩
                  · left; exact hx_b
                  · rcases hx_i_or with hx_eq_i | ⟨hx_ne_j, hx_in_S⟩
                    · exact absurd hx_eq_i hx_ne_i
                    · right; exact ⟨hx_ne_j, hx_in_S⟩
                · intro hx
                  rcases hx with hx_b | ⟨hx_ne_j, hx_in_S⟩
                  · left; exact hx_b
                  · right
                    refine ⟨?_, Or.inr ⟨hx_ne_j, hx_in_S⟩⟩
                    intro hx_eq_i
                    subst hx_eq_i
                    exact hi_notin_S hx_in_S
          _ = (step S a b h).1 := by
                rw [hT_val]
          _ = (Slice.shift i j hij (step S a b h)).1 := by
                exact (congrArg Subtype.val (Slice.shift_of_not_applicable h_no_shift_T)).symm
    · -- `a ≠ j`, so `a' = a`
      have ha' : ϕ_S i j S a = a := by
        unfold ϕ_S
        simp [ha_j]
      -- T = (S \ {a}) ∪ {b}
      have hT_val : (step S a b h).1 = insert b (S.1.erase a) := by
        unfold step Slice.swap
        simp

      -- Since a ∈ S and i ∉ S, we have a ≠ i
      have ha_ne_i : a ≠ i := by
        intro heq
        exact hi_notin_S (by rw [← heq]; exact ha)

      -- a ∈ shift S since a ∈ S, a ≠ j, and a ≠ i
      have ha_in_shiftS : a ∈ (Slice.shift i j hij S).1 := by
        rw [hS_shift_val]
        simp only [Finset.mem_insert, Finset.mem_erase]
        right
        exact ⟨ha_j, ha⟩

      have hb_ne_j : b ≠ j := by
        intro heq
        exact hb (by rw [heq]; exact hj_in_S)

      -- j ∈ T since j ∈ S and j ≠ a (we removed a ≠ j)
      have hj_in_T : j ∈ (step S a b h).1 := by
        rw [hT_val]
        simp only [Finset.mem_insert, Finset.mem_erase]
        right
        constructor
        · intro heq; exact ha_j heq.symm
        · exact hj_in_S

      -- Subcase on whether `b = i`
      by_cases hb_i : b = i
      · -- `b = i`: excluded by `EdgeNondegenerate`, since `i ∈ shift S`
        exfalso
        unfold EdgeNondegenerate at hND
        push Not at hND
        exact hND.1 hj_in_S hi_notin_S hb_i
      · -- `b ≠ i`: then `i ∉ T`, so the shift fires on `T`
        have hi_notin_T : i ∉ (step S a b h).1 := by
          rw [hT_val]
          simp only [Finset.mem_insert, Finset.mem_erase]
          push Not
          constructor
          · exact Ne.symm hb_i
          · intro _; exact hi_notin_S

        -- `shift T = (T \ {j}) ∪ {i}`
        have hshiftT_val : (Slice.shift i j hij (step S a b h)).1
                          = insert i (((step S a b h).1).erase j) := by
          exact congrArg Subtype.val (Slice.shift_applicable hj_in_T hi_notin_T)

        have hb' : ϕ_S i j (step S a b h) b = b := by
          unfold ϕ_S
          simp [hb_ne_j]

        -- `(a, b)` is an edge of `shift S`
        have hb_notin_shiftS : b ∉ (Slice.shift i j hij S).1 := by
          rw [hS_shift_val]
          simp only [Finset.mem_insert, Finset.mem_erase]
          intro hb_in
          rcases hb_in with hb_eq_i | hb_in_erase
          · exact hb_i hb_eq_i  -- `b ≠ i`
          · exact hb hb_in_erase.2  -- `b ∉ S`

        have h' : (ϕ_S i j S a, ϕ_S i j (step S a b h) b) ∈ transitions (Slice.shift i j hij S) := by
          rw [ha', hb']
          exact mem_transitions.mpr ⟨ha_in_shiftS, hb_notin_shiftS⟩
        use h'

        -- `step (shift S) a b = shift T`: both equal `(((S \ {a}) ∪ {b}) \ {j}) ∪ {i}`
        apply Subtype.ext
        calc (step (Slice.shift i j hij S) (ϕ_S i j S a) (ϕ_S i j (step S a b h) b) h').1
            = insert (ϕ_S i j (step S a b h) b)
                (((Slice.shift i j hij S).1).erase (ϕ_S i j S a)) := by
                unfold step Slice.swap; simp
          _ = insert b (((Slice.shift i j hij S).1).erase a) := by
                rw [ha', hb']
          _ = insert b ((insert i (S.1.erase j)).erase a) := by
                rw [hS_shift_val]
          _ = (Slice.shift i j hij (step S a b h)).1 := by
                rw [hshiftT_val, hT_val]
                ext x
                simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · intro hx
                  -- LHS: x ∈ ((S \ j) ∪ i) \ a ∪ b
                  rcases hx with hx_b | ⟨hx_ne_a, hx_in_shift⟩
                  · -- x = b
                    right
                    constructor
                    · rw [hx_b]; exact hb_ne_j
                    · left; exact hx_b
                  · -- x ∈ (S \ j) ∪ i and x ≠ a
                    rcases hx_in_shift with hx_i | ⟨hx_ne_j, hx_in_S⟩
                    · -- x = i
                      left; exact hx_i
                    · -- x ∈ S, x ≠ j, x ≠ a
                      right
                      exact ⟨hx_ne_j, Or.inr ⟨hx_ne_a, hx_in_S⟩⟩
                · intro hx
                  -- RHS: x ∈ ((S \ a) ∪ b) \ j ∪ i
                  rcases hx with hx_i | ⟨hx_ne_j, hx_in_T⟩
                  · -- x = i
                    right
                    constructor
                    · rw [hx_i]; exact ha_ne_i.symm
                    · left; exact hx_i
                  · -- x ∈ (S \ a) ∪ b and x ≠ j
                    rcases hx_in_T with hx_b | ⟨hx_ne_a, hx_in_S⟩
                    · -- x = b
                      left; exact hx_b
                    · -- x ∈ S, x ≠ a, x ≠ j
                      right
                      exact ⟨hx_ne_a, Or.inr ⟨hx_ne_j, hx_in_S⟩⟩

  · -- The shift does not fire on `S`: `shift S = S` and `a' = a`
    have hS_eq : Slice.shift i j hij S = S := Slice.shift_of_not_applicable h_shift_S
    have ha' : ϕ_S i j S a = a := by
      unfold ϕ_S
      split_ifs with hcond
      · exact absurd ⟨hcond.1, hcond.2.1⟩ h_shift_S
      · rfl

    -- T = step S a b = (S \ {a}) ∪ {b}
    have hT_val : (step S a b h).1 = insert b (S.1.erase a) := by
      unfold step Slice.swap
      simp

    -- Case split on whether the shift fires on `T`
    by_cases h_shift_T : j ∈ (step S a b h).1 ∧ i ∉ (step S a b h).1
    · -- The shift fires on `T` but not on `S`; both subcases are excluded by `EdgeNondegenerate`

      by_cases hb_j : b = j
      · -- `b = j`: the second excluded case
        exfalso
        unfold EdgeNondegenerate at hND
        apply hND
        right; left
        refine ⟨h_shift_S, ?_, ?_, hb_j⟩
        · rw [← hT_val]; exact h_shift_T.1
        · rw [← hT_val]; exact h_shift_T.2
      · -- `b ≠ j`: then `j ∈ S`, hence `i ∈ S`, and `i ∉ T` forces `a = i`, the third excluded case
        exfalso
        unfold EdgeNondegenerate at hND
        apply hND
        right; right
        constructor
        · exact h_shift_S
        constructor
        · rw [← hT_val]; exact h_shift_T.1
        constructor
        · rw [← hT_val]; exact h_shift_T.2
        ·
          -- From j ∈ T and b ≠ j, we get j ∈ S
          have hj_in_S : j ∈ S.1 := by
            have hj_in_T : j ∈ insert b (S.1.erase a) := by
              rw [← hT_val]; exact h_shift_T.1
            simp only [Finset.mem_insert, Finset.mem_erase] at hj_in_T
            rcases hj_in_T with hj_eq_b | ⟨_, hj_in_S⟩
            · exact absurd hj_eq_b.symm hb_j
            · exact hj_in_S
          -- From ¬(j ∈ S ∧ i ∉ S) and j ∈ S, we get i ∈ S
          have hi_in_S : i ∈ S.1 := by
            by_contra hi_notin_S
            exact h_shift_S ⟨hj_in_S, hi_notin_S⟩
          -- From i ∉ T = (S \ a) ∪ b and i ∈ S, we get i = a
          have hi_notin_T : i ∉ insert b (S.1.erase a) := by
            rw [← hT_val]; exact h_shift_T.2
          have : i = a := by
            by_contra hi_ne_a
            -- If i ≠ a and i ∈ S, then i ∈ S \ a
            have hi_in_erase : i ∈ S.1.erase a := by
              simp [Finset.mem_erase, hi_in_S, hi_ne_a]
            -- But also i ∉ insert b (S \ a), which contradicts i ∈ S \ a
            have : i ∈ insert b (S.1.erase a) := by
              simp [Finset.mem_insert, hi_in_erase]
            exact absurd this hi_notin_T
          exact this.symm
    · -- The shift fires on neither `S` nor `T`
      have hT_eq : Slice.shift i j hij (step S a b h) = step S a b h :=
        Slice.shift_of_not_applicable h_shift_T
      have hb' : ϕ_S i j (step S a b h) b = b := by
        unfold ϕ_S
        split_ifs with hcond
        · exact absurd ⟨hcond.1, hcond.2.1⟩ h_shift_T
        · rfl
      -- Transition is preserved: (a, b) in S gives (a, b) in shift S = S
      have h' : (ϕ_S i j S a, ϕ_S i j (step S a b h) b) ∈ transitions (Slice.shift i j hij S) := by
        rw [ha', hb', hS_eq]
        exact h
      use h'
      -- Both sides equal `step S a b h`
      apply Subtype.ext
      have hLHS : (step (Slice.shift i j hij S) (ϕ_S i j S a) (ϕ_S i j (step S a b h) b) h').1
                  = insert (ϕ_S i j (step S a b h) b) ((Slice.shift i j hij S).1.erase (ϕ_S i j S a)) := by
        unfold step Slice.swap; simp
      have hRHS : (Slice.shift i j hij (step S a b h)).1 = insert b (S.1.erase a) := by
        rw [hT_eq]
        unfold step Slice.swap; simp
      rw [hLHS, hRHS, hS_eq, ha', hb']

/-- Step–shift commutation for non-degenerate edges; the same statement as `shift_step_comm`. -/
lemma shift_step_comm_nondeg
    (i j : Fin n) (hij : i < j)
    (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S)
    (hND : EdgeNondegenerate i j S a b) :
    let a' := ϕ_S i j S a
    let T := step S a b h
    let b' := ϕ_S i j T b
    ∃ h' : (a', b') ∈ transitions (Slice.shift i j hij S),
      step (Slice.shift i j hij S) a' b' h' = Slice.shift i j hij (step S a b h) := by
  exact shift_step_comm i j hij S a b h hND
end Slice
