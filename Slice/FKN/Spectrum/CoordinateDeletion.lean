import Mathlib.Algebra.BigOperators.Fin
import Slice.FKN.Basic

/-!
# Deleting a fixed coordinate from a multislice

The fiber of a fixed color at a fixed coordinate is a smaller multislice.
Deleting that coordinate decreases its color multiplicity by one and
intertwines every transposition supported on the remaining coordinates.
-/

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- Decrement the multiplicity of color `i` by one. -/
def deleteColor (κ : Fin c → ℕ) (i : Fin c) : Fin c → ℕ :=
  fun j => κ j - if j = i then 1 else 0

theorem deleteColor_add (i : Fin c) (hi : 0 < κ i) (j : Fin c) :
    deleteColor κ i j + (if j = i then 1 else 0) = κ j := by
  by_cases h : j = i
  · subst j
    simp [deleteColor, Nat.sub_add_cancel hi]
  · simp [deleteColor, h]

theorem sum_deleteColor (i : Fin c) (hi : 0 < κ i) (hsum : ∑ j, κ j = n + 1) :
    ∑ j, deleteColor κ i j = n := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => deleteColor_add i hi j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsum] at h
  omega

theorem card_color_removeNth (p : Fin (n + 1)) (u : Fin (n + 1) → Fin c) (j : Fin c) :
    (Finset.univ.filter (fun k => p.removeNth u k = j)).card + (if u p = j then 1 else 0) =
      (Finset.univ.filter (fun k => u k = j)).card := by
  have h := (Fin.sum_univ_succAbove
    (fun k : Fin (n + 1) => if u k = j then (1 : ℕ) else 0) p).symm
  simpa only [Fin.removeNth_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add, Nat.cast_id, add_comm] using! h

/-- A coordinate fiber is identified with the multislice on the remaining coordinates. -/
def coordFiberEquiv (p : Fin (n + 1)) (i : Fin c) (hi : 0 < κ i) :
    Multislice n c (deleteColor κ i) ≃ {u : Multislice (n + 1) c κ // u.val p = i} where
  toFun u :=
    ⟨⟨p.insertNth i u.val, fun j => by
      have h := card_color_removeNth p (p.insertNth i u.val) j
      simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same, u.property,
        eq_comm (a := i)] at h
      exact h.symm.trans (deleteColor_add i hi j)⟩,
      Fin.insertNth_apply_same (α := fun _ => Fin c) p i u.val⟩
  invFun u := ⟨p.removeNth u.val.val, fun j => by
    have h := card_color_removeNth p u.val.val j
    rw [u.property, u.val.property j] at h
    simp only [eq_comm (a := i)] at h
    exact Nat.add_right_cancel (h.trans (deleteColor_add i hi j).symm)⟩
  left_inv u := by
    apply Subtype.ext
    exact Fin.removeNth_insertNth (α := fun _ => Fin c) p i u.val
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Fin.insertNth_eq_iff (α := fun _ => Fin c)).2 ⟨u.property.symm, rfl⟩

@[simp]
theorem coordFiberEquiv_apply_val (p : Fin (n + 1)) (i : Fin c) (hi : 0 < κ i)
    (u : Multislice n c (deleteColor κ i)) :
    (coordFiberEquiv p i hi u).val.val = p.insertNth i u.val := rfl

theorem color_pos_of_coordFiber (u : Multislice (n + 1) c κ) (p : Fin (n + 1)) :
    0 < κ (u.val p) := by
  rw [← u.property (u.val p)]
  exact Finset.card_pos.2 ⟨p, by simp⟩

/-- Partition a multislice into the smaller multislices obtained by
deleting a coordinate, indexed by the color deleted. -/
def splitCoordinateEquiv (p : Fin (n + 1)) :
    (Σ i : {i : Fin c // 0 < κ i}, Multislice n c (deleteColor κ i.val)) ≃
      Multislice (n + 1) c κ :=
  let color (u : Multislice (n + 1) c κ) : {i : Fin c // 0 < κ i} :=
    ⟨u.val p, color_pos_of_coordFiber u p⟩
  (Equiv.sigmaCongrRight fun i =>
    (coordFiberEquiv p i.val i.property).trans (Equiv.subtypeEquivRight fun _ =>
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)).trans (Equiv.sigmaFiberEquiv color)

@[simp]
theorem splitCoordinateEquiv_apply (p : Fin (n + 1))
    (i : {i : Fin c // 0 < κ i}) (u : Multislice n c (deleteColor κ i.val)) :
    splitCoordinateEquiv p ⟨i, u⟩ = (coordFiberEquiv p i.val i.property u).val := rfl

/-- Summing over all coordinate fibers counts every word once. -/
theorem sum_splitCoordinate (p : Fin (n + 1)) {R : Type*} [AddCommMonoid R]
    (f : Multislice (n + 1) c κ → R) :
    (∑ i : {i : Fin c // 0 < κ i}, ∑ u, f (coordFiberEquiv p i.val i.property u).val) =
      ∑ u, f u := by
  classical
  simpa only [Fintype.sum_sigma, splitCoordinateEquiv_apply] using
    (splitCoordinateEquiv p).sum_comp f

theorem succAbove_swap (p : Fin (n + 1)) (a b k : Fin n) :
    p.succAbove (Equiv.swap a b k) = Equiv.swap (p.succAbove a) (p.succAbove b) (p.succAbove k) := by
  by_cases ha : k = a
  · subst k
    simp
  · by_cases hb : k = b
    · subst k
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
        Equiv.swap_apply_of_ne_of_ne (p.succAbove_right_injective.ne ha)
          (p.succAbove_right_injective.ne hb)]

theorem coordFiberEquiv_transposeCoords (p : Fin (n + 1)) (i : Fin c) (hi : 0 < κ i)
    (a b : Fin n) (u : Multislice n c (deleteColor κ i)) :
    (coordFiberEquiv p i hi (transposeCoords a b u)).val =
      transposeCoords (p.succAbove a) (p.succAbove b) (coordFiberEquiv p i hi u).val := by
  apply Subtype.ext
  funext k
  rcases p.eq_self_or_eq_succAbove k with hk | ⟨k, rfl⟩
  · subst k
    simp [transposeCoords, permAction, Function.comp_def, Equiv.swap_apply_of_ne_of_ne,
      (Fin.succAbove_ne p a).symm, (Fin.succAbove_ne p b).symm]
  · simp only [coordFiberEquiv_apply_val, transposeCoords, permAction, Function.comp_apply,
      ← succAbove_swap, Fin.insertNth_apply_succAbove]

end Slice.FKN
