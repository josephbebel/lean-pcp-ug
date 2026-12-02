import Slice.Basic
import Slice.Walk
import Slice.Fiber.Choices
import Slice.Fiber.Member

/-!
# Transitions projecting to a fiber

A transition `(a, b)` of the slice walk from `S` projects to the fiber base `F` when
`S \ {a} = F` (`projectsToFiber`). The lemmas here identify such slices as fiber members
`F ∪ {x}` and show that slices with no projecting transition contribute nothing to fiber sums.
-/

namespace Slice


variable [DecidableEq (Fin n)]

/-- A transition `(a, b)` from the slice `S` projects to the fiber base `F` when its removed
element `a` satisfies `S \ {a} = F`; then `S = F ∪ {a}` lies in the fiber over `F`. -/
def projectsToFiber (F : Slice n (m - 1)) (S : Slice n m) (ab : {ab // ab ∈ transitions S}) : Prop :=
  ∃ (a : Fin n) (_ha : a ∈ S.1), S.1.erase a = F.1 ∧ ab.1.1 = a

open Classical in
/-- If `S` has a transition projecting to fiber `F`, then `S = F ∪ {x}` for some `x ∉ F`. -/
lemma S_is_fiberMember (hm : 0 < m) (F : Slice n (m - 1)) (S : Slice n m) :
    (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) →
    (∃ x ∈ fiberChoices F, ∃ (hx : x ∉ (F : Finset _)), S = fiberMember hm F x hx) := by
  intro ⟨ab, ⟨a, ha, hF_eq, hab_eq⟩⟩
  use a
  constructor
  · simp only [mem_fiberChoices]
    intro ha_in_F
    have : a ∈ S.1.erase a := by
      rw [hF_eq]
      exact ha_in_F
    simp at this
  · have hx : a ∉ (F : Finset _) := by
      intro ha_in_F
      have : a ∈ S.1.erase a := by
        rw [hF_eq]
        exact ha_in_F
      simp at this
    use hx
    ext y
    simp only [fiberMember, Finset.mem_insert]
    constructor
    · intro hy
      by_cases h : y = a
      · left; exact h
      · right
        have : y ∈ S.1.erase a := by
          simp [h, hy]
        rw [hF_eq] at this
        exact this
    · intro hy
      cases hy with
      | inl h => rw [h]; exact ha
      | inr h =>
        have hy_in_erase : y ∈ S.1.erase a := by
          rw [hF_eq]
          exact h
        simp [Finset.mem_erase] at hy_in_erase
        exact hy_in_erase.2

open Classical in
/-- In the sum over slices `S` of the boundary-crossing transitions of `S` projecting to `F`, the
slices with no transition projecting to `F` may be dropped. -/
lemma lhs_sparse (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
      if projectsToFiber F S ab then
        (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
      else 0) =
    (∑ S : Slice n m,
      if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
        (∑ ab : {ab // ab ∈ transitions S},
          if projectsToFiber F S ab then
            (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
          else 0)
      else 0) := by
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : ∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro ab _
    have : ¬projectsToFiber F S ab := by
      intro hab
      exact h ⟨ab, hab⟩
    simp only [this, ↓reduceIte]
end Slice
