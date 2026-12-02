import Slice.Basic
import Slice.Compression.Step

namespace Slice

/-! # Preimages of a shifted slice

The partner `partnerBase i j S` of a slice, and the description of membership of a shifted
slice in `compressStep` through its two possible preimages (`mem_compressStep_shift_iff`). These
fiber-level facts are used to show that single-step compression preserves the mean and does not
increase the energy. Compression is not an isometry: in general
`indicator (compressStep U) ∘ shift ≠ indicator U`. -/

/-- Partner base: the non-fixed preimage of `S*` under the `(i,j)`-shift.
When `i ∈ S*` and `j ∉ S*`, this is `(S* \ {i}) ∪ {j}`, the slice whose shift is `S*`;
otherwise it returns `S*` unchanged. -/
def partnerBase (i j : Fin n) (S : Slice n m) : Slice n m :=
  open Classical in
  if h : i ∈ S.1 ∧ j ∉ S.1 then
    -- `i ∈ S` and `j ∉ S`: replace `i` by `j`.
    ⟨insert j (S.1.erase i), by
      have hj_nmem' : j ∉ S.1.erase i := by simp [Finset.mem_erase, h.2]
      rw [Finset.card_insert_of_notMem hj_nmem', Finset.card_erase_add_one h.1]
      exact S.2⟩
  else
    -- Otherwise `S` itself.
    S

/-- If `shift T = S*`, then `T` is either `S*` or `partnerBase S*`.

Used for `mem_compressStep_shift_iff`. The proof is by cases on whether the shift fires
on `T`. -/
lemma shift_eq_implies_preimage
    (i j : Fin n) (hij : i < j) (S_star T : Slice n m)
    (h_eq : Slice.shift i j hij T = S_star) :
    T = S_star ∨ T = partnerBase i j S_star := by
  classical
  by_cases h_cond_T : j ∈ T.1 ∧ i ∉ T.1
  · -- the shift fires on `T`, so `shift T = insert i (T.erase j) = S*`
    have hT_shift_val : (Slice.shift i j hij T).1 = insert i (T.1.erase j) := by
      simp [Slice.shift_applicable h_cond_T.1 h_cond_T.2]
    have hS_eq : S_star.1 = insert i (T.1.erase j) := by
      rw [← h_eq]; exact hT_shift_val

    -- From S* = insert i (T.erase j), deduce i ∈ S* and j ∉ S*
    have hi_in_S : i ∈ S_star.1 := by
      rw [hS_eq]; simp
    have hj_notin_S : j ∉ S_star.1 := by
      rw [hS_eq]
      intro hj
      simp [Finset.mem_insert, Finset.mem_erase] at hj
      exact Ne.symm (ne_of_lt hij) hj

    right
    unfold partnerBase
    simp [hi_in_S, hj_notin_S]

    -- `T = (S* \ {i}) ∪ {j}`.
    ext x
    constructor
    · intro hx_in_T
      by_cases hx_j : x = j
      · -- case `x = j`
        simp [hx_j]
      · -- case `x ≠ j`
        simp [Finset.mem_insert, Finset.mem_erase]
        right
        constructor
        · intro hx_i
          rw [hx_i] at hx_in_T
          exact h_cond_T.2 hx_in_T
        · rw [hS_eq]
          simp only [Finset.mem_insert, Finset.mem_erase]
          right
          exact And.intro hx_j hx_in_T
    · intro hx_in_target
      simp [Finset.mem_insert, Finset.mem_erase] at hx_in_target
      cases hx_in_target with
      | inl hx_j =>
        rw [hx_j]
        exact h_cond_T.1
      | inr h_and =>
        have hx_ne_i := h_and.1
        have hx_in_S := h_and.2
        have : x ∈ insert i (T.1.erase j) := by
          rw [← hS_eq]; exact hx_in_S
        simp only [Finset.mem_insert, Finset.mem_erase] at this
        cases this with
        | inl hx_i => exact absurd hx_i hx_ne_i
        | inr h_and2 =>
          exact h_and2.2
  · -- the shift does not fire on `T`, so `shift T = T = S*`
    left
    have : Slice.shift i j hij T = T := Slice.shift_of_not_applicable h_cond_T
    rw [this] at h_eq
    exact h_eq

/-- Membership in `compressStep U` at a shifted slice: `shift S ∈ compressStep U` if and only if
`shift S ∈ U` or `partnerBase (shift S) ∈ U`. The preimages of `shift S` under the shift are
exactly `shift S` and `partnerBase (shift S)` (`shift_eq_implies_preimage`). -/
lemma mem_compressStep_shift_iff
    (i j : Fin n) (hij : i < j) (U : Finset (Slice n m)) (S : Slice n m) :
    Slice.shift i j hij S ∈ compressStep i j hij U
      ↔ Slice.shift i j hij S ∈ U ∨ partnerBase i j (Slice.shift i j hij S) ∈ U := by
  classical
  unfold compressStep
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  set S_star := Slice.shift i j hij S
  constructor
  · intro h
    rcases h with ⟨T, hT_mem, hT_shift⟩ | ⟨hS_mem, _⟩
    · -- image case: `S* = shift T` with `T ∈ U`, so `T` is `S*` or `partnerBase S*`
      have : T = S_star ∨ T = partnerBase i j S_star :=
        shift_eq_implies_preimage i j hij S_star T hT_shift
      cases this with
      | inl hT_eq => left; rwa [← hT_eq]
      | inr hT_eq => right; rwa [← hT_eq]
    · -- Filter case: `shift S ∈ U`.
      left
      exact hS_mem
  · intro h
    cases h with
    | inl hS_star_mem =>
      -- S* ∈ U, so S* ∈ image shift (using idempotence)
      left
      exact ⟨S_star, hS_star_mem, Slice.shift_idem S⟩
    | inr h_partner_mem =>
      by_cases h_cond : i ∈ S_star.1 ∧ j ∉ S_star.1
      · -- case `i ∈ S*`, `j ∉ S*`: `partnerBase S* = (S* \ {i}) ∪ {j}`,
        -- which shifts back to `S*`
        left
        use partnerBase i j S_star, h_partner_mem
        have h_partner_val : (partnerBase i j S_star).1 = insert j (S_star.1.erase i) := by
          unfold partnerBase
          simp [h_cond]
        have hj_in : j ∈ (partnerBase i j S_star).1 := by
          rw [h_partner_val]
          simp
        have hi_notin : i ∉ (partnerBase i j S_star).1 := by
          rw [h_partner_val]
          intro hi
          simp only [Finset.mem_insert, Finset.mem_erase] at hi
          cases hi with
          | inl hi_eq_j => exact Ne.symm (ne_of_lt hij) (Eq.symm hi_eq_j)
          | inr h_and => exact h_and.1 rfl
        have h_shift_partner : (Slice.shift i j hij (partnerBase i j S_star)).1
            = insert i ((partnerBase i j S_star).1.erase j) := by
          simp [Slice.shift_applicable hj_in hi_notin]
        -- `shift (partnerBase S*) = insert i ((insert j (S*.erase i)).erase j)`
        -- `= insert i (S*.erase i)`
        -- `= S*` (as `i ∈ S*`)
        apply Subtype.ext
        rw [h_shift_partner, h_partner_val]
        have h_erase_cancel : (insert j (S_star.1.erase i)).erase j = S_star.1.erase i := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · intro ⟨hy_ne_j, hy_in⟩
            cases hy_in with
            | inl hy_j => exact absurd hy_j hy_ne_j
            | inr hy_erase => exact hy_erase
          · intro hy_erase
            constructor
            · intro hy_j
              rw [hy_j] at hy_erase
              have : j ∈ S_star.1 := hy_erase.2
              exact h_cond.2 this
            · right; exact hy_erase
        rw [h_erase_cancel]
        ext y
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hy
          cases hy with
          | inl hy_i => rw [hy_i]; exact h_cond.1
          | inr h_and => exact h_and.2
        · intro hy_S
          by_cases hy_i : y = i
          · left; exact hy_i
          · right; exact And.intro hy_i hy_S
      · -- otherwise `partnerBase S* = S*`
        have h_eq : partnerBase i j S_star = S_star := by
          unfold partnerBase
          simp [h_cond]
        have hS_star_mem : S_star ∈ U := by rwa [← h_eq]
        left
        exact ⟨S_star, hS_star_mem, Slice.shift_idem S⟩
end Slice
