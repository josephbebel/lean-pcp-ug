import Slice.Basic
import Probability.Average.Basic

/-!
# Coordinate symmetry of the slice

Every coordinate `i : Fin n` lies in the same fraction of the `r`-subsets of `Fin n`: the swap
`Equiv.swap i j` lifts to a bijection of the slice exchanging the events `i ∈ S` and `j ∈ S`.
-/

namespace Slice


/--
All coordinates lie in the same fraction of the `r`-subsets of `Fin n`.

For any two coordinates `i` and `j`, the average of `1_{i ∈ S}` over the slice equals the average
of `1_{j ∈ S}`, because `Equiv.swap i j` induces a bijection of the slice exchanging the two events.
-/
lemma slice_coordinate_symmetry (i j : Fin n) :
    Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0) =
    Probability.avg (fun S : Slice n r => if j ∈ S.val then (1 : ℝ) else 0) := by
  unfold Probability.avg
  congr 1

  let e : Equiv (Fin n) (Fin n) := Equiv.swap i j

  -- Lift the swap to slices
  let swap_slice : Equiv (Slice n r) (Slice n r) := {
    toFun := fun S => ⟨S.val.image e, by
      rw [Finset.card_image_of_injective _ e.injective]
      exact S.property⟩
    invFun := fun S => ⟨S.val.image e.symm, by
      rw [Finset.card_image_of_injective _ e.symm.injective]
      exact S.property⟩
    left_inv := fun S => by
      ext x
      simp [Finset.mem_image, Equiv.symm_apply_apply]
    right_inv := fun S => by
      ext x
      simp [Finset.mem_image, Equiv.apply_symm_apply]
  }

  -- The swap exchanges the events: i ∈ S ↔ j ∈ swap_slice(S)
  have swap_property : ∀ S : Slice n r, (i ∈ S.val) ↔ (j ∈ (swap_slice S).val) := by
    intro S
    simp [swap_slice, Finset.mem_image]
    constructor
    · intro hi
      use i, hi
      exact Equiv.swap_apply_left i j
    · intro ⟨k, hk, hek⟩
      rw [Equiv.swap_apply_def] at hek
      by_cases hki : k = i
      · rw [← hki]; exact hk
      · by_cases hkj : k = j
        · rw [ite_eq_right hki, ite_eq_left hkj] at hek
          have : i = k := Eq.trans hek hkj.symm
          rw [this]; exact hk
        · rw [ite_eq_right hki, ite_eq_right hkj] at hek
          exact absurd hek hkj

  rw [Fintype.sum_equiv swap_slice]
  intro S
  by_cases hi : i ∈ S.val
  · rw [ite_eq_left hi, ite_eq_left ((swap_property S).mp hi)]
  · rw [ite_eq_right hi, ite_eq_right (mt (swap_property S).mpr hi)]
end Slice
