import Mathlib.Tactic

/-!
# Natural-number arithmetic for colex compression

Small arithmetic lemmas used by `Slice.Colex.Basic`. Each lemma isolates one `omega` call,
so that the large proof contexts of that file do not invoke `omega` directly.

The lemmas fall into three groups:
- **Symmetric deficit arithmetic**: how `(a - b) + (b - a)` changes under increments.
- **Filter cardinality**: relations between filter sizes and complements.
- **Fin/Nat arithmetic**: basic inequalities for indices.
-/

namespace Slice.Colex.Omega

/-! ### Symmetric deficit arithmetic

The "symmetric deficit" `(a - b) + (b - a)` measures the absolute difference `|a - b|`
in natural number arithmetic. These lemmas capture how it changes when one side is bumped.
-/

/-- When `a ≥ b + 1`, the symmetric deficit `(a - b) + (b - a)` minus
    `(a - (b+1)) + ((b+1) - a)` equals 1. -/
lemma symDeficit_sub_bumped_eq_one {a b : ℕ} (h : a ≥ b + 1) :
    (a - b + (b - a)) - (a - (b + 1) + (b + 1 - a)) = 1 := by omega

/-- When `a < b + 1` (i.e., `a ≤ b`), the symmetric deficit `(a - b) + (b - a)` minus
    `(a - (b+1)) + ((b+1) - a)` equals 0. -/
lemma symDeficit_sub_bumped_eq_zero {a b : ℕ} (h : ¬(a ≥ b + 1)) :
    (a - b + (b - a)) - (a - (b + 1) + (b + 1 - a)) = 0 := by omega

/-- Rewriting `a - (b+1) + ((b+1) - a)` when `a ≥ b + 1`. -/
lemma symDeficit_bumped_rearrange {a b : ℕ} (_ : a ≥ b) (h2 : b + 1 ≤ a) :
    a - (b + 1) + (b + 1 - a) = (a - b - 1) + (b - a) := by
  rw [Nat.sub_sub]; omega

/-- When `a ≥ b + 1`, we have `(a - b - 1) + (b - a) = (a - b) + (b - a) - 1`. -/
lemma symDeficit_sub_one {a b : ℕ} (h : a ≥ b + 1) :
    a - b - 1 + (b - a) = a - b + (b - a) - 1 := by omega

/-- When `a ≤ b`, we have `(b + 1) - a = (b - a) + 1`. -/
lemma succ_sub_eq_sub_add_one {a b : ℕ} (h : a ≤ b) :
    b + 1 - a = b - a + 1 := by omega

/-- When `a > b`, we have `b - a = 0` and `a - b ≥ 1`. -/
lemma symDeficit_when_gt {a b : ℕ} (h : a > b) :
    b - a = 0 ∧ a - b ≥ 1 := ⟨Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.sub_pos_of_lt h⟩

/-- The symmetric deficit `(a - b) + (b - a)` is at least `1` when `a > b`. -/
lemma symDeficit_ge_one_of_gt {a b : ℕ} (h : a > b) :
    a - b + (b - a) ≥ 1 := by omega

/-! ### Filter cardinality arithmetic

These lemmas handle the relationship between filter cardinalities when
partitioning a set by a predicate and its negation.
-/

/-- If `filterA + filterB = total`, then `filterA = total - filterB`. -/
lemma filter_card_eq_sub {filterA filterB total : ℕ}
    (h : filterA + filterB = total) :
    filterA = total - filterB := by omega

/-- The sum bound: if `diff ≥ 1` then `base + diff ≥ base + 1`. -/
lemma add_ge_add_one {base diff : ℕ} (h : diff ≥ 1) :
    base + diff ≥ base + 1 := by omega

/-! ### Fin/Nat index arithmetic

These lemmas handle common patterns with `Fin n` indices and their underlying
natural numbers, especially around predecessor operations.
-/

/-- If `i < m` as `Fin n` values, then `i.val ≤ m.val - 1`. -/
lemma fin_lt_implies_val_le_pred {n : ℕ} {i m : Fin n} (h : i < m) :
    (i : ℕ) ≤ (m : ℕ) - 1 := Nat.le_pred_of_lt h

/-- If `i.val < m.val` and `t.val = m.val - 1`, then `i.val ≤ t.val`. -/
lemma val_le_of_lt_and_pred {i m t : ℕ} (hi_lt : i < m) (ht_eq : t = m - 1) :
    i ≤ t := by omega

/-- Constructing `m - 1 < n` from `m < n` and `0 < m`. -/
lemma pred_lt_of_pos_lt {m n : ℕ} (hm_pos : 0 < m) (hm_lt : m < n) :
    m - 1 < n := by omega

/-- If `x < 0` for a natural number, contradiction. -/
lemma not_lt_zero_nat {x : ℕ} : ¬(x < 0) := Nat.not_lt_zero x

/-- If `0 < m` and `x < m`, then `x < m`. The hypothesis `0 < m` is not used. -/
lemma lt_of_pos {x m : ℕ} (_ : 0 < m) (hx_lt : x < m) : x < m := hx_lt

/-! ### Subtraction identities -/

/-- `a - b - c = a - (b + c)` in `ℕ` (already in Mathlib as `Nat.sub_sub`). -/
lemma nat_sub_sub (a b c : ℕ) : a - b - c = a - (b + c) := Nat.sub_sub a b c

/-- When `a ≥ b + 1`, we have `a - b ≥ 1`. -/
lemma sub_pos_of_ge_succ {a b : ℕ} (h : a ≥ b + 1) : a - b ≥ 1 := by omega

/-- When `a ≥ 1`, we have `a - 1 + 1 = a`. -/
lemma sub_one_add_one {a : ℕ} (h : a ≥ 1) : a - 1 + 1 = a := by omega

end Slice.Colex.Omega
