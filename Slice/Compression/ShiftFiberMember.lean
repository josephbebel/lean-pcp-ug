import Slice.Basic
import Slice.Compression.FiberBasePartner
import Slice.Fiber.Member
import Slice.Compression.TransportX
import Slice.Compression.Shift

/-!
# Shifts of fiber members

How the `(i,j)`-shift acts on the fiber members `fiberMember F x = F ∪ {x}`: it commutes with
taking fiber members up to the transport `transportX` of the added point (`shift_member_comm`),
fixes the members of the partner base `F'`, and sends members of `F` to members of `F'`.
-/

namespace Slice
variable [DecidableEq (Fin n)]
/-- Fiber members of the partner `F'` are fixed under shift.

When `j ∈ F` and `i ∉ F`, the partner `F'` has `i ∈ F'`
and `j ∉ F'`, so fiber members of `F'` are not affected by the `(i,j)`-shift. -/
lemma shift_fiberMember_F'_fixed (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    (y : Fin n) (hy : y ∉ (fiberBasePartner i j hij F : Finset (Fin n))) :
    Slice.shift i j hij (fiberMember hm (fiberBasePartner i j hij F) y hy) =
      fiberMember hm (fiberBasePartner i j hij F) y hy := by
  classical
  let F' := fiberBasePartner i j hij F
  have hF'_val : (F' : Finset (Fin n)) = insert i (F.1.erase j) := by
    unfold F' fiberBasePartner
    simp [hF]
  apply Slice.shift_of_not_applicable
  intro ⟨hj_in, hi_notin⟩
  -- Contradiction: i ∈ F', so i ∈ fiberMember F' y = insert y F'
  have : i ∈ (fiberMember hm F' y hy : Finset (Fin n)) := by
    simp [fiberMember, hF'_val]
  exact hi_notin this

/-- The shift of a fiber member is a fiber member of the shifted base:
`shift (F ∪ {x}) = shift F ∪ {transportX x}`. -/
lemma shift_member_comm (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) {x : Fin n} (hx : x ∉ F.1) :
    Slice.shift i j hij (fiberMember hm F x hx) =
      fiberMember hm (Slice.shift i j hij F)
        (transportX i j F x)
        (transportX_not_mem_shiftF hij F hx) := by
  classical
  apply Subtype.ext
  unfold fiberMember transportX Slice.shift
  by_cases hF : j ∈ F.1 ∧ i ∉ F.1
  · -- Case `j ∈ F`, `i ∉ F`: the base moves, `shift F = (F \ {j}) ∪ {i}`.
    simp only [hF]
    by_cases hxi : x = i
    · -- Subcase `x = i`: the shift does not fire on `F ∪ {i}`, and `transportX i = j`; both sides
      -- equal `F ∪ {i}`.
      simp only [hxi, ite_true]
      have h_no_shift : ¬(j ∈ insert i F.1 ∧ i ∉ insert i F.1) := by
        intro ⟨_, hi⟩
        exact hi (Finset.mem_insert_self i F.1)
      simp [id]
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ha
        rcases ha with rfl | ha
        · right; left; rfl
        · by_cases haj : a = j
          · subst haj; left; rfl
          · right; right; exact ⟨haj, ha⟩
      · intro ha
        rcases ha with rfl | rfl | ⟨haj, ha⟩
        · exact Or.inr hF.1
        · left; rfl
        · right; exact ha
    · -- Subcase `x ≠ i`: the shift fires on `F ∪ {x}`, and `transportX x = x`; both sides equal
      -- `(F \ {j}) ∪ {i, x}`.
      simp only [hxi, ite_false]
      have hxj : x ≠ j := by intro h; subst h; exact hx hF.1
      have h_shift : j ∈ insert x F.1 ∧ i ∉ insert x F.1 := by
        constructor
        · exact Finset.mem_insert_of_mem hF.1
        · intro hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hxi rfl
          · exact hF.2 hi
      suffices insert i ((insert x F.1).erase j) = insert x (insert i (F.1.erase j)) by
        have h_cond : (j = x ∨ j ∈ F.1) ∧ ¬(i = x) ∧ i ∉ F.1 := by
          constructor
          · exact Or.inr hF.1
          · constructor
            · exact ne_comm.mp hxi
            · exact hF.2
        have h_not_ix : ¬(i = x) := ne_comm.mp hxi
        simp [hF, h_not_ix, this]
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ha
        rcases ha with rfl | ⟨haj, (rfl | ha)⟩
        · right; left; rfl
        · left; rfl
        · by_cases hai : a = i
          · subst hai; right; left; rfl
          · right; right; exact ⟨haj, ha⟩
      · intro ha
        rcases ha with rfl | rfl | ⟨haj, ha⟩
        · right; exact ⟨hxj, Or.inl rfl⟩
        · left; rfl
        · right; exact ⟨haj, Or.inr ha⟩
  · -- Otherwise the base is fixed, `shift F = F`.
    have thisF : Slice.shift i j hij F = F := by
      simp [Slice.shift, hF]
    simp only [hF, ite_false]
    -- Split on whether `x = j` and `i ∉ F`.
    by_cases hxj : x = j ∧ i ∉ F.1
    · -- Subcase `x = j`, `i ∉ F`: the shift fires on `F ∪ {j}` and `transportX j = i`.
      have hj_not_mem : j ∉ F.1 := by
        intro hj
        exact hF ⟨hj, hxj.2⟩
      simp only [hxj]
      have eq1 : insert i ((insert x F.1).erase j) = insert i F.1 := by
        rw [hxj.1]
        simp [hj_not_mem]
      have h_shift : j ∈ insert x F.1 ∧ i ∉ insert x F.1 := by
        constructor
        · rw [hxj.1]; exact Finset.mem_insert_self j F.1
        · rw [hxj.1]; intro hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact (ne_of_lt hij) rfl
          · exact hxj.2 hi
      simp [hxj, ne_of_lt hij, hj_not_mem]
    · -- Otherwise the shift does not fire on `F ∪ {x}`, and `transportX x = x`.
      have h_no_shift :
        ¬ (j ∈ insert x F.1 ∧ i ∉ insert x F.1) :=
        no_shift_on_insert (F := F.1) (hF := hF) (hxj := hxj)
      have h_cond : ¬((j = x ∨ j ∈ F.1) ∧ ¬(i = x) ∧ i ∉ F.1) := by
        intro ⟨hjx, hix, hiF⟩
        rcases hjx with rfl | hjF
        · exact hxj ⟨rfl, hiF⟩
        · exact hF ⟨hjF, hiF⟩
      simp [hxj, h_cond]

/-- Shift maps fiber members of `F` to fiber members of the partner `F'`.

Combines `shift_member_comm` with `shift_eq_fiberBasePartner` to show that
`Slice.shift (fiberMember F x) = fiberMember F' (transportX x)`. -/
lemma shift_fiberMember_F_to_F' (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    (x : Fin n) (hx : x ∉ F.1) :
    Slice.shift i j hij (fiberMember hm F x hx) =
      fiberMember hm (fiberBasePartner i j hij F) (transportX i j F x)
        (by rw [← shift_eq_fiberBasePartner hij F hF]; exact transportX_not_mem_shiftF hij F hx) := by
  apply Subtype.ext
  have h_comm := shift_member_comm hm hij F hx
  have h_shift_F := shift_eq_fiberBasePartner hij F hF
  have h_eq : (Slice.shift i j hij (fiberMember hm F x hx)).val =
              (fiberMember hm (Slice.shift i j hij F) (transportX i j F x)
                (transportX_not_mem_shiftF hij F hx)).val :=
    congrArg Subtype.val h_comm
  calc (Slice.shift i j hij (fiberMember hm F x hx)).val
      = (fiberMember hm (Slice.shift i j hij F) (transportX i j F x)
          (transportX_not_mem_shiftF hij F hx)).val := h_eq
    _ = insert (transportX i j F x) (Slice.shift i j hij F).val := by unfold fiberMember; rfl
    _ = insert (transportX i j F x) (fiberBasePartner i j hij F).val := by rw [h_shift_F]
    _ = (fiberMember hm (fiberBasePartner i j hij F) (transportX i j F x) _).val := by
          unfold fiberMember; rfl

end Slice
