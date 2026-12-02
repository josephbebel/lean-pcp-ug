import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# Prefix replacement and telescoping

The Lindeberg proof of the uniform `q`-ary invariance principle compares a discrete ensemble with
a Gaussian one by replacing coordinates one at a time. This file defines the hybrid
`mooReplacePrefix k X Y` (first `k` coordinates from `Y`, the rest from `X`) and proves the
telescoping bound `|F(Y) - F(X)| ≤ ∑_k |F(hybrid k+1) - F(hybrid k)|`.
-/

namespace UniqueGames
section

open scoped BigOperators

section Prefix

variable {R : ℕ} {α : Type*}

/-- Replace the first `k` coordinates of `X` by those of `Y`. -/
def mooReplacePrefix (k : ℕ) (X Y : Fin R → α) : Fin R → α :=
  fun i => if i.1 < k then Y i else X i

@[simp] theorem mooReplacePrefix_zero (X Y : Fin R → α) :
    mooReplacePrefix 0 X Y = X := by
  funext i
  unfold mooReplacePrefix
  simp

@[simp] theorem mooReplacePrefix_all (X Y : Fin R → α) :
    mooReplacePrefix R X Y = Y := by
  funext i
  unfold mooReplacePrefix
  have hi : i.1 < R := i.2
  simp [hi]

theorem mooReplacePrefix_succ_eq_update
    (k : ℕ) (hk : k < R) (X Y : Fin R → α) :
    mooReplacePrefix (k + 1) X Y
      =
    Function.update (mooReplacePrefix k X Y) ⟨k, hk⟩ (Y ⟨k, hk⟩) := by
  funext i
  by_cases hki : i = ⟨k, hk⟩
  · subst hki
    simp [mooReplacePrefix]
  · unfold mooReplacePrefix
    simp [Function.update, hki]
    have hneq : i.1 ≠ k := by
      intro hEq
      apply hki
      ext
      simpa using hEq
    by_cases hi : i.1 < k
    · have his : i.1 < k + 1 := Nat.lt_succ_of_lt hi
      simp [hi, his]
    · have hklt : k < i.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi) hneq.symm
      have hnot : ¬ i.1 < k + 1 := by
        exact not_lt_of_ge (Nat.succ_le_of_lt hklt)
      simp [hi, hnot]

end Prefix

section Telescope

theorem abs_sub_le_sum_range_succ
    (g : ℕ → ℝ) (n : ℕ) :
    abs (g n - g 0) ≤
      Finset.sum (Finset.range n) (fun k => abs (g (k + 1) - g k)) := by
  induction n with
  | zero =>
      simp
  | succ n ihn =>
      calc
        |g (n + 1) - g 0|
          = |(g (n + 1) - g n) + (g n - g 0)| := by
              rw [sub_add_sub_cancel]
        _ ≤ |g (n + 1) - g n| + |g n - g 0| := abs_add_le _ _
        _ ≤ |g (n + 1) - g n| +
            Finset.sum (Finset.range n) (fun k => abs (g (k + 1) - g k)) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right ihn |g (n + 1) - g n|
        _ = Finset.sum (Finset.range (n + 1)) (fun k => abs (g (k + 1) - g k)) := by
              simp [Finset.sum_range_succ_comm]

/-- The telescoping bound along the replacement chain:
`|F(Y) - F(X)| ≤ ∑_{k < R} |F(mooReplacePrefix (k+1) X Y) - F(mooReplacePrefix k X Y)|`. -/
theorem abs_sub_le_sum_prefix_steps
    {R : ℕ} {α : Type*}
    (F : (Fin R → α) → ℝ) (X Y : Fin R → α) :
    abs (F (mooReplacePrefix R X Y) - F (mooReplacePrefix 0 X Y))
      ≤
    Finset.sum (Finset.range R)
      (fun k => abs (F (mooReplacePrefix (k + 1) X Y) - F (mooReplacePrefix k X Y))) := by
  simpa [mooReplacePrefix_all, mooReplacePrefix_zero] using
    abs_sub_le_sum_range_succ (fun k => F (mooReplacePrefix k X Y)) R

end Telescope

end
end UniqueGames
