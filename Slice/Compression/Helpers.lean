import Slice.Compression.Step
import Slice.Fiber.Count
import Slice.Compression.FiberBasePartner
open Finset

/-!
# Finite-sum and quadratic identities for compression

Elementary lemmas used by the compression argument: casts between `ℕ` and `ℝ`; the inequality
that a sum-preserving redistribution which increases the sum of squares decreases the sum of
`x * (N - x)` (`quadratic_mono_of_sum_invariant`); splitting a sum into fixed and moving points
of a map; cardinality equality from a bijection; and the fact that `fiberBasePartner` moves every
base containing exactly one of `i`, `j`.
-/

noncomputable section

namespace Slice

open BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-! ## Casts between `ℕ` and `ℝ` -/

omit [DecidableEq (Fin n)] in
lemma natCast_pos {a : ℕ} (ha : 0 < a) : (0 : ℝ) < a :=
  Nat.cast_pos.mpr ha

omit [DecidableEq (Fin n)] in
lemma natCast_ne_zero {a : ℕ} (ha : a ≠ 0) : (a : ℝ) ≠ 0 :=
  (Nat.cast_ne_zero).2 ha

omit [DecidableEq (Fin n)] in
lemma natCast_ne_zero_of_pos {a : ℕ} (ha : 0 < a) : (a : ℝ) ≠ 0 :=
  natCast_ne_zero (a := a) (Nat.ne_of_gt ha)

omit [DecidableEq (Fin n)] in
lemma natCast_sub_eq {a b : ℕ} (h : b ≤ a) : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := by
  exact (Nat.cast_sub h)

omit [DecidableEq (Fin n)] in
lemma natCast_sub_eq_symm {a b : ℕ} (h : b ≤ a) : (a : ℝ) - b = (a - b : ℕ) := by
  simp [natCast_sub_eq (a := a) (b := b) h]

omit [DecidableEq (Fin n)] in
lemma natCast_sub_pos_of_lt {a b : ℕ} (hab : a < b) : (0 : ℝ) < (b - a : ℕ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)

omit [DecidableEq (Fin n)] in
lemma natCast_sub_ne_zero_of_lt {a b : ℕ} (hab : a < b) : ((b - a : ℕ) : ℝ) ≠ 0 :=
  natCast_ne_zero (a := b - a) (Nat.sub_ne_zero_of_lt hab)


/-! ## Sum of squares and concavity -/

/--
Concavity inequality: if `a' + b' = a + b` and `a'² + b'² ≥ a² + b²`, then
`a'(N - a') + b'(N - b') ≤ a(N - a) + b(N - b)`.

This is the algebraic step of the energy comparison: a sum-preserving redistribution that
increases the sum of squares decreases the total of `x(N-x)`.
-/
lemma quadratic_mono_of_sum_invariant (a b a' b' N : ℝ)
    (hsum : a' + b' = a + b)
    (hsq : a' * a' + b' * b' ≥ a * a + b * b) :
    a' * (N - a') + b' * (N - b') ≤ a * (N - a) + b * (N - b) := by
  have expand1 : a * (N - a) + b * (N - b) = N * (a + b) - (a * a + b * b) := by ring
  have expand2 : a' * (N - a') + b' * (N - b') = N * (a' + b') - (a' * a' + b' * b') := by ring
  rw [expand1, expand2, hsum]
  linarith [hsq]


/-! ## Splitting a sum by fixed points -/

/--
Splits `∑ a, f a` into the terms with `p a = a` and the terms with `p a ≠ a`. The involution
hypothesis is not needed for this identity.
-/
lemma sum_partition_by_fixed_point {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → α) (_hinv : ∀ a, p (p a) = a) (f : α → ℝ) :
    (∑ a : α, f a) =
      (∑ a : α, if p a = a then f a else 0) +
      (∑ a : α, if p a ≠ a then f a else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a = a
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, zero_add]

/-! ## Insert and erase -/



/--
Replacing `j` by `i`: `insert i (s.erase j) = (s \ {j}) ∪ {i}`.
-/
lemma erase_insert_eq {α : Type*} [DecidableEq α] {s : Finset α} {i j : α} :
    insert i (s.erase j) = (s \ {j}) ∪ {i} := by
  ext a
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
             Finset.mem_sdiff, Finset.mem_singleton]
  tauto

/-! ## Bijections and cardinality -/

/--
If `f` maps `s` into `t`, is injective on `s`, and every element of `t` is the image of an
element of `s`, then `s.card = t.card`.
-/
lemma card_eq_of_bij {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β)
    (hf_mem : ∀ a ∈ s, f a ∈ t)
    (hf_inj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = f a₂ → a₁ = a₂)
    (hf_surj : ∀ b ∈ t, ∃ a ∈ s, f a = b) :
    s.card = t.card := by
  apply Finset.card_bij (i := fun a _ => f a)
  · exact hf_mem
  · exact hf_inj
  · intro b hb
    obtain ⟨a, ha, hab⟩ := hf_surj b hb
    exact ⟨a, ha, hab⟩



/-! ## Casts of sums and inequalities -/

/--
The equality `a + b = a' + b'` of natural numbers, cast to `ℝ`.
-/
lemma nat_sum_cast_eq {a b a' b' : ℕ} (h : a + b = a' + b') :
    (a : ℝ) + b = (a' : ℝ) + b' := by
  norm_cast

/--
The inequality `a ≤ b` of natural numbers, cast to `ℝ`.
-/
lemma nat_le_cast_of_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by
  exact Nat.cast_le.mpr h

/-! ## Moving bases -/

/--
If exactly one of `i`, `j` lies in `F`, then `fiberBasePartner i j hij F ≠ F`. This is the
converse of `guard_of_fiberBasePartner_ne`.
-/
lemma fiberBasePartner_ne_self_of_guard {i j : Fin n} (hij : i < j) {F : Slice n (m - 1)}
    (hguard : (j ∈ F.1 ∧ i ∉ F.1) ∨ (i ∈ F.1 ∧ j ∉ F.1)) :
    fiberBasePartner i j hij F ≠ F := by
  intro heq
  rcases hguard with ⟨hj, hi⟩ | ⟨hi, hj⟩
  · -- Case 1: j ∈ F and i ∉ F
    -- The partner is `(F \ {j}) ∪ {i}`, which contains `i`.
    have hpartner_val : (fiberBasePartner i j hij F).val = insert i (F.val.erase j) := by
      simp only [fiberBasePartner, hj, hi, not_false_eq_true, and_self, ↓reduceDIte]
    have hi_in_partner : i ∈ (fiberBasePartner i j hij F).val := by
      rw [hpartner_val]
      simp only [Finset.mem_insert, true_or]
    rw [heq] at hi_in_partner
    exact hi hi_in_partner
  · -- Case 2: i ∈ F and j ∉ F
    -- The partner is `(F \ {i}) ∪ {j}`, which contains `j`.
    have hpartner_val : (fiberBasePartner i j hij F).val = insert j (F.val.erase i) := by
      simp only [fiberBasePartner, hi, hj, not_true_eq_false, ↓reduceDIte, not_false_eq_true,
                 and_self]
    have hj_in_partner : j ∈ (fiberBasePartner i j hij F).val := by
      rw [hpartner_val]
      simp only [Finset.mem_insert, true_or]
    rw [heq] at hj_in_partner
    exact hj hj_in_partner



end Slice
