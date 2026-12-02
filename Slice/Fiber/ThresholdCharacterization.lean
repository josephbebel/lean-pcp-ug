import Slice.Basic
import Slice.Fiber.Count
open Finset

/-! # Fiber threshold characterization

For a left-compressed family `U` of `r`-sets and a fiber base `F`, `F ∪ {x} ∈ U` holds exactly
when the rank of `x` among the elements outside `F` is below `T(F) = fiberCount hr U F`
(`leftCompressed_threshold_characterization`). So within each fiber, `U` is an initial segment in
the rank order.
-/

namespace Slice

open BigOperators

variable {n r : ℕ}

noncomputable section

section FiberThreshold

variable [DecidableEq (Fin n)]

/--
**Fiber rank**: Given a fiber `F` (an `(r-1)`-subset), assigns each element `x ∉ F`
its rank in the natural ordering of `Fin n \ F`.

Concretely, `fiberRank F x` counts elements `y < x` with `y ∉ F`.
-/
def fiberRank (F : Slice n (r - 1)) (x : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun y => y ∉ (F : Finset _) ∧ y < x)).card

/--
For `x < y`, both outside `F`, the `(x, y)`-shift of `F ∪ {y}` is `F ∪ {x}`. Combined with
left-compression, this moves membership in `U` down the rank order of a fiber.
-/
lemma shift_fiberMember_eq (hr : 0 < r) (F : Slice n (r - 1))
    (x y : Fin n) (hxy : x < y) (hx : x ∉ F.1) (hy : y ∉ F.1) :
    Slice.shift x y hxy (fiberMember hr F y hy) = fiberMember hr F x hx := by
  apply Subtype.ext
  show (Slice.shift x y hxy (fiberMember hr F y hy)).val = insert x F.1
  unfold Slice.shift fiberMember
  simp only
  have hy_in : y ∈ insert y F.1 := Finset.mem_insert_self y F.1
  have hx_not_in : x ∉ insert y F.1 := by
    intro hx_mem
    simp [Finset.mem_insert] at hx_mem
    cases hx_mem with
    | inl heq =>
      have : x.val = y.val := Fin.val_eq_of_eq heq
      omega
    | inr hmem => exact hx hmem
  split_ifs with h
  · simp only
    rw [Finset.erase_insert (by simpa using hy)]
  · exact absurd ⟨hy_in, hx_not_in⟩ h

/--
**Threshold characterization lemma**: for left-compressed `U`, a fiber base `F` and `x ∉ F`,
`F ∪ {x} ∈ U` if and only if `rank_F(x) < T(F)`, where `T(F) = fiberCount hr U F`.

That is, membership within each fiber forms an initial segment in the rank ordering.
-/
lemma leftCompressed_threshold_characterization
    (hr : 0 < r) (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (F : Slice n (r - 1))
    (x : Fin n) (hx : x ∉ (F : Finset _)) :
    fiberMember hr F x hx ∈ U ↔
      fiberRank F x < fiberCount hr U F := by
  classical
  unfold fiberCount fiberRank

  constructor

  -- Forward: F ∪ {x} ∈ U implies rank(x) < T(F)
  · intro hxU
    -- By left-compression, all y < x with y ∉ F satisfy F ∪ {y} ∈ U
    have h_shift : ∀ y : Fin n, y ∉ F.1 → y < x → ∃ (hy : y ∉ F.1),
        fiberMember hr F y hy ∈ U := by
      intro y hy_nmem_F hyx_lt
      use hy_nmem_F
      -- Shifting F ∪ {x} by (y, x) yields F ∪ {y}; left-compression preserves membership
      rw [← shift_fiberMember_eq hr F y x hyx_lt hy_nmem_F hx]
      exact hU_compressed hyx_lt hxU

    -- `rankSet = {y ∉ F : y < x}` and `thresholdSet = {y ∉ F : F ∪ {y} ∈ U}`; by `h_shift`,
    -- `rankSet ⊆ thresholdSet`, and `x ∈ thresholdSet \ rankSet`.
    let rankSet := (Finset.univ : Finset (Fin n)).filter (fun y => y ∉ F.1 ∧ y < x)
    let thresholdSet := (fiberChoices F).attach.filter fun y =>
      fiberMember hr F y.1 (by have := y.2; exact (mem_fiberChoices).1 this) ∈ U

    have h_subset : rankSet.card < thresholdSet.card := by
      -- x is in thresholdSet but not in rankSet
      have hx_in_threshold : ∃ (y : {x // x ∈ fiberChoices F}), y.1 = x ∧
          fiberMember hr F y.1 (by have := y.2; exact (mem_fiberChoices).1 this) ∈ U := by
        have hx_in_choices : x ∈ fiberChoices F := by
          simp [fiberChoices, Finset.mem_filter, hx]
        use ⟨x, hx_in_choices⟩

      have hx_not_in_rank : x ∉ rankSet := by
        simp [rankSet, Finset.mem_filter]

      -- Each y ∈ rankSet maps to thresholdSet via h_shift
      have h_rank_subset : ∀ y ∈ rankSet, ∃ (z : {x // x ∈ fiberChoices F}),
          z.1 = y ∧ fiberMember hr F z.1 (by have := z.2; exact (mem_fiberChoices).1 this) ∈ U := by
        intro y hy_in_rank
        simp [rankSet, Finset.mem_filter] at hy_in_rank
        obtain ⟨hy_not_F, hy_lt_x⟩ := hy_in_rank
        obtain ⟨hy_proof, hy_in_U⟩ := h_shift y hy_not_F hy_lt_x
        have hy_in_choices : y ∈ fiberChoices F := by
          simp [fiberChoices, Finset.mem_filter, hy_not_F]
        use ⟨y, hy_in_choices⟩

      -- `thresholdSet.image (·.1)` strictly contains `rankSet`.

      have hx_in_thresh_filter : ∃ (z : {x // x ∈ fiberChoices F}), z ∈ thresholdSet ∧ z.1 = x := by
        obtain ⟨z, hz_eq, hz_U⟩ := hx_in_threshold
        use z
        constructor
        · simp only [thresholdSet, Finset.mem_filter, Finset.mem_attach, true_and]
          exact hz_U
        · exact hz_eq

      have h_image_subset : rankSet ⊆ thresholdSet.image (·.1) := by
        intro y hy
        obtain ⟨z, hz_eq, hz_U⟩ := h_rank_subset y hy
        simp only [Finset.mem_image]
        use z
        constructor
        · simp only [thresholdSet, Finset.mem_filter, Finset.mem_attach, true_and]
          exact hz_U
        · exact hz_eq

      have h_x_in_image : x ∈ thresholdSet.image (·.1) := by
        obtain ⟨z, hz_in, hz_eq⟩ := hx_in_thresh_filter
        simp only [Finset.mem_image]
        exact ⟨z, hz_in, hz_eq⟩

      have h_strict : rankSet ⊂ thresholdSet.image (·.1) := by
        constructor
        · exact h_image_subset
        · intro h_eq
          have : x ∈ rankSet := by
            have : thresholdSet.image (·.1) ⊆ rankSet := by
              intro y hy
              exact h_eq hy
            exact this h_x_in_image
          exact hx_not_in_rank this

      calc rankSet.card
          < (thresholdSet.image (·.1)).card := Finset.card_lt_card h_strict
        _ ≤ thresholdSet.card := Finset.card_image_le

    exact h_subset

  -- Backward: rank(x) < T(F) implies F ∪ {x} ∈ U (by contraposition)
  · intro hrank_lt
    by_contra hxU_not
    let rankSet := (Finset.univ : Finset (Fin n)).filter (fun y => y ∉ F.1 ∧ y < x)
    let thresholdSet := (fiberChoices F).attach.filter fun y =>
      fiberMember hr F y.1 (by have := y.2; exact (mem_fiberChoices).1 this) ∈ U

    -- If F ∪ {x} ∉ U, then by left-compression, F ∪ {y} ∉ U for all y > x with y ∉ F
    have h_upper_not_in_U : ∀ y : Fin n, y ∉ F.1 → x < y → ∃ (hy : y ∉ F.1),
        fiberMember hr F y hy ∉ U := by
      intro y hy_nmem_F hxy_lt
      use hy_nmem_F
      intro hy_in_U
      -- Shifting F ∪ {y} by (x, y) yields F ∪ {x}; left-compression would give contradiction
      have : fiberMember hr F x hx ∈ U := by
        rw [← shift_fiberMember_eq hr F x y hxy_lt hx hy_nmem_F]
        exact hU_compressed hxy_lt hy_in_U
      exact hxU_not this

    -- Since elements y > x are not in U, thresholdSet.image (·.1) ⊆ rankSet
    have h_threshold_le_rank : thresholdSet.card ≤ rankSet.card := by
      have h_image_subset : thresholdSet.image (·.1) ⊆ rankSet := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨z, hz_in, hz_eq⟩ := hy
        simp only [thresholdSet, Finset.mem_filter, Finset.mem_attach, true_and] at hz_in
        simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and]
        subst hz_eq
        constructor
        · exact (mem_fiberChoices).1 z.2
        · -- If z.1 ≥ x, then F ∪ {z.1} ∉ U by h_upper_not_in_U, contradicting hz_in
          by_contra h_not_lt
          push Not at h_not_lt
          by_cases h_eq : z.1 = x
          · subst h_eq; exact hxU_not hz_in
          · have hxz_lt : x < z.1 := by
              exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne
                (Fin.le_iff_val_le_val.mp h_not_lt) (fun h => h_eq (Fin.ext h).symm))
            have hz_not_F : z.1 ∉ F.1 := (mem_fiberChoices).1 z.2
            obtain ⟨_, hz_not_U⟩ := h_upper_not_in_U z.1 hz_not_F hxz_lt
            exact hz_not_U hz_in

      -- Subtype projection is injective, so |thresholdSet| = |image| ≤ |rankSet|
      have h_injOn : Set.InjOn (fun (z : {x // x ∈ fiberChoices F}) => z.1) thresholdSet := by
        intro z1 hz1 z2 hz2 h_eq
        exact Subtype.ext h_eq

      calc thresholdSet.card
          = (thresholdSet.image (·.1)).card := (Finset.card_image_of_injOn h_injOn).symm
        _ ≤ rankSet.card := Finset.card_le_card h_image_subset

    -- Contradiction: |thresholdSet| ≤ |rankSet| < |thresholdSet|
    exact Nat.lt_irrefl thresholdSet.card (Nat.lt_of_le_of_lt h_threshold_le_rank hrank_lt)

end FiberThreshold

end
end Slice
