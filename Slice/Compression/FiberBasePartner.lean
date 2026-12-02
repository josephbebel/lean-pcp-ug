import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Finset.Image
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fintype.Powerset
import Slice.Basic
import Probability.Average.Basic

/-!
# The orbit partner of a fiber base

The involution `fiberBasePartner i j` on fiber bases, which swaps `j` for `i` (or `i` for `j`)
when exactly one of them lies in the base, and its relation to `Slice.shift`.
-/

namespace Slice
open Probability
noncomputable section

variable {n m : ℕ} [DecidableEq (Fin n)]
variable (hm : 0 < m)

/-!
### Fiber orbit structure under `(i,j)`-compression

Each `(i,j)`-compression partitions fiber bases into orbits under `fiberBasePartner`:
- **Singleton orbits**: Fibers `F` containing both or neither of `i` and `j`. These are fixed by
  `fiberBasePartner`.
- **Two-element orbits**: Pairs `{F, F'}` where `F` contains `j` but not `i`, and
  `F' = (F \ {j}) ∪ {i}` contains `i` but not `j`.

Fiber counts are analyzed by orbit type:
- For singleton orbits, use `fiberCount_fixed_base`.
- For two-element orbits, use `fiberCount_pair_sum`, which tracks how counts transfer between
  partners.
-/

/-- The orbit partner of a fiber base under `(i,j)`-compression.

- If `j ∈ F` and `i ∉ F`: returns `(F \ {j}) ∪ {i}` (swap `j` for `i`).
- If `i ∈ F` and `j ∉ F`: returns `(F \ {i}) ∪ {j}` (swap `i` for `j`).
- Otherwise: returns `F` (fixed point).

This is an involution (see `fiberBasePartner_involutive`), so fiber bases
partition into singleton and two-element orbits. -/
def fiberBasePartner (i j : Fin n) (hij : i < j) (F : Slice n (m - 1)) :
    Slice n (m - 1) :=
  if h : j ∈ F.1 ∧ i ∉ F.1 then
    ⟨insert i (F.1.erase j), by
      classical
      rw [card_insert_erase F.1 i j h.2 h.1 (ne_of_lt hij)]
      exact F.property⟩
  else if h : i ∈ F.1 ∧ j ∉ F.1 then
    ⟨insert j (F.1.erase i), by
      classical
      rw [card_insert_erase F.1 j i h.2 h.1 (ne_of_lt hij).symm]
      exact F.property⟩
  else
    F

/-- `fiberBasePartner` is an involution: applying it twice returns the original fiber.

This means fiber bases partition into singleton orbits (fixed points) and
two-element orbits `{F, F'}` where `F' = fiberBasePartner i j F ≠ F`. -/
lemma fiberBasePartner_involutive (i j : Fin n) (hij : i < j) :
    Function.Involutive (fiberBasePartner (n:=n) (m:=m) i j hij) := by
  classical
  intro F
  unfold fiberBasePartner
  classical
  set S := F.1 with hS
  by_cases h₁ : j ∈ S ∧ i ∉ S
  · have hij_ne : i ≠ j := ne_of_lt hij
    have h₁' : j ∈ F.val ∧ i ∉ F.val := by simpa [← hS] using h₁
    have hF' :
        fiberBasePartner i j hij F
          =
        ⟨insert i (S.erase j), by
          rw [card_insert_erase S i j h₁.2 h₁.1 (ne_of_lt hij), hS]
          exact F.property⟩ := by
          unfold fiberBasePartner
          simp only [h₁']
          rfl
    -- Describe the underlying finset of the partner.
    have hval :
        (fiberBasePartner i j hij F : Finset (Fin n))
          = insert i (S.erase j) := by
      simpa [Subtype.ext_iff, fiberBasePartner, h₁] using congrArg Subtype.val hF'
    -- On `F' = insert i (S.erase j)` the first guard fails and the second holds.
    have hguard₁ :
        ¬ (j ∈ insert i (S.erase j) ∧ i ∉ insert i (S.erase j)) := by
      intro h
      rcases h with ⟨hj, hi⟩
      rcases Finset.mem_insert.mp hj with hj_eq | hj_mem
      · exact hij_ne (by simp [hj_eq])
      · have : j ∈ S.erase j := hj_mem
        simp_all [Finset.mem_erase]
    have hguard₂ :
        i ∈ insert i (S.erase j) ∧ j ∉ insert i (S.erase j) := by
      constructor
      · simp
      · simp only [Finset.mem_insert, Finset.mem_erase]
        push Not
        constructor
        · exact hij_ne.symm
        · intro h
          exact absurd rfl h
    have hguard₂_F' : i ∈ insert i (S.erase j) ∧ j ∉ insert i (S.erase j) := hguard₂
    -- Evaluate the second application.
    have hSecond :
        fiberBasePartner i j hij
          (fiberBasePartner i j hij F)
          =
        ⟨insert j ((insert i (S.erase j)).erase i), by
          have hErase_inner : (insert i (S.erase j)).erase i = S.erase j := by
            simp [h₁.2]
          have hj : j ∉ S.erase j := Finset.notMem_erase j S
          have hcard : (S.erase j).card + 1 = S.card :=
            Finset.card_erase_add_one h₁.1
          rw [hErase_inner]
          have h_eq : (insert j (S.erase j)).card = (S.erase j).card + 1 :=
            Finset.card_insert_of_notMem hj
          rw [h_eq, hcard, hS]
          exact F.property⟩ := by
          rw [hF']
          unfold fiberBasePartner
          simp only [hguard₂_F']
          rfl
    have hErase :
        (insert i (S.erase j)).erase i = S.erase j := by
      simp [h₁.2]
    have hInsert :
        insert j (S.erase j) = S := by
      have : j ∈ S := h₁.1
      simp [Finset.insert_erase this]
    -- Conclude involutivity in this branch.
    apply Subtype.ext
    show (fiberBasePartner i j hij (fiberBasePartner i j hij F)).val = F.val
    rw [hSecond]
    simp only
    rw [← hS, hErase, hInsert, hS]
  · -- Case `¬(j ∈ S ∧ i ∉ S)`
    by_cases h₂ : i ∈ S ∧ j ∉ S
    · -- Case `i ∈ S`, `j ∉ S`: the partner swaps `i` for `j`, symmetric to the first case.
      have hij_ne : i ≠ j := ne_of_lt hij
      have h₂' : i ∈ F.val ∧ j ∉ F.val := by simpa [← hS] using h₂
      have hF' :
          fiberBasePartner i j hij F
            =
          ⟨insert j (S.erase i), by
            rw [card_insert_erase S j i h₂.2 h₂.1 (ne_of_lt hij).symm, hS]
            exact F.property⟩ := by
          unfold fiberBasePartner
          simp only [h₂']
          rfl
      have hval :
          (fiberBasePartner i j hij F : Finset (Fin n))
            = insert j (S.erase i) := by
        simpa [Subtype.ext_iff, fiberBasePartner, h₁, h₂] using
          congrArg Subtype.val hF'
      have hguard₁ :
          j ∈ insert j (S.erase i) ∧ i ∉ insert j (S.erase i) := by
        constructor
        · simp
        · simp [Finset.mem_insert, hij_ne, Finset.mem_erase]
      have hguard₂ :
          ¬ (i ∈ insert j (S.erase i) ∧ j ∉ insert j (S.erase i)) := by
        intro h
        rcases h with ⟨hi, hj⟩
        rcases Finset.mem_insert.mp hi with hi_eq | hi_mem
        · exact hij_ne (by simp [hi_eq.symm])
        · have : i ∈ S.erase i := hi_mem
          simp_all [Finset.mem_erase]
      -- Guards for the second application
      have hguard₁_F' : j ∈ insert j (S.erase i) ∧ i ∉ insert j (S.erase i) := hguard₁
      have hSecond :
          fiberBasePartner i j hij
            (fiberBasePartner i j hij F)
            =
          ⟨insert i ((insert j (S.erase i)).erase j), by
            have hErase_inner : (insert j (S.erase i)).erase j = S.erase i := by
              have : j ∉ S.erase i := by simp [Finset.mem_erase, h₂.2]
              simp [this]
            have hi : i ∉ S.erase i := Finset.notMem_erase i S
            have hcard : (S.erase i).card + 1 = S.card :=
              Finset.card_erase_add_one h₂.1
            rw [hErase_inner]
            have h_eq : (insert i (S.erase i)).card = (S.erase i).card + 1 :=
              Finset.card_insert_of_notMem hi
            rw [h_eq, hcard, hS]
            exact F.property⟩ := by
          rw [hF']
          unfold fiberBasePartner
          simp only [hguard₁_F']
          rfl
      have hErase :
          (insert j (S.erase i)).erase j = S.erase i := by
        have : j ∉ S.erase i := by simp [Finset.mem_erase, h₂.2]
        simp [this]
      have hInsert :
          insert i (S.erase i) = S := by
        have : i ∈ S := h₂.1
        simp [Finset.insert_erase this]
      -- Conclude involutivity in this branch.
      apply Subtype.ext
      show (fiberBasePartner i j hij (fiberBasePartner i j hij F)).val = F.val
      rw [hSecond]
      simp only
      rw [← hS, hErase, hInsert, hS]
    · -- Both guards false: partner is the identity.
      have h₁' : ¬(j ∈ F.val ∧ i ∉ F.val) := by simpa [← hS] using h₁
      have h₂' : ¬(i ∈ F.val ∧ j ∉ F.val) := by simpa [← hS] using h₂
      have hF_eq : fiberBasePartner i j hij F = F := by
        unfold fiberBasePartner
        simp only [h₁', h₂']
        rfl
      show fiberBasePartner i j hij (fiberBasePartner i j hij F) = F
      rw [hF_eq, hF_eq]

/-- When `j ∈ F` and `i ∉ F`, the `(i,j)`-shift of `F` equals `fiberBasePartner i j F`. -/
lemma shift_eq_fiberBasePartner {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1) :
    Slice.shift i j hij F = fiberBasePartner i j hij F := by
  classical
  unfold Slice.shift fiberBasePartner
  simp [hF]

/-- `fiberBasePartner` applied twice returns the original fiber (involution property). -/
lemma shift_fiberBasePartner_eq {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) :
    fiberBasePartner i j hij (fiberBasePartner i j hij F) = F := by
  have := fiberBasePartner_involutive (n:=n) (m:=m) i j hij
  unfold Function.Involutive at this
  exact this F

end
end Slice
