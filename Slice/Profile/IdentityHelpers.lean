import Mathlib.Analysis.RCLike.Basic
import Slice.Basic
open Finset

/-!
# Cardinality and finite-sum identities for slice profiles

The lemmas give positivity of slice cardinalities when `m ≤ n`, nonzero denominators
when `0 < m < n`, and identities for interchanging sums and converting indicator sums
to cardinalities.
-/

noncomputable section

namespace Slice

open BigOperators Slice

variable {n m : ℕ}

/-! ## Cardinality of a complement -/

/-- Cardinality of Fin n universe minus a singleton is n - 1. -/
lemma card_complement_singleton (i : Fin n) :
    ((Finset.univ : Finset (Fin n)) \ {i}).card = n - 1 := by
  have h_sub : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
  rw [Finset.card_sdiff_of_subset h_sub, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

/-! ## Positivity of the slice cardinality -/

/-- Slice cardinality (as ℕ) is positive when m ≤ n.
-/
lemma slice_card_pos (hm : m ≤ n) : 0 < Fintype.card (Slice n m) := by
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact Nat.choose_pos hm

/-- Slice cardinality (cast to ℝ) is non-zero when m ≤ n. -/
lemma slice_card_ne_zero (hm : m ≤ n) : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
  simp only [ne_eq, Nat.cast_eq_zero]
  exact Nat.pos_iff_ne_zero.mp (slice_card_pos hm)

/-- Slice cardinality (cast to ℝ) is positive when m ≤ n. -/
lemma slice_card_cast_pos (hm : m ≤ n) : (0 : ℝ) < Fintype.card (Slice n m) :=
  Nat.cast_pos.mpr (slice_card_pos hm)

/-! ## Nonzero casts -/

/-- Natural number cast to ℝ is non-zero when positive. -/
lemma nat_cast_ne_zero_of_pos' {k : ℕ} (hk : 0 < k) : (k : ℝ) ≠ 0 := by
  simp [Nat.cast_eq_zero]
  omega

/-- n is non-zero as ℝ when 0 < n. -/
lemma n_cast_ne_zero (hn : 0 < n) : (n : ℝ) ≠ 0 :=
  nat_cast_ne_zero_of_pos' hn

/-- m is non-zero as ℝ when 0 < m. -/
lemma m_cast_ne_zero (hm : 0 < m) : (m : ℝ) ≠ 0 :=
  nat_cast_ne_zero_of_pos' hm

/-! ## Positive casts -/

/-- The cast to `ℝ` of a positive natural number is positive. -/
lemma nat_cast_pos_of_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < k :=
  Nat.cast_pos.mpr hk

/-- The cast to `ℝ` of a positive natural number is positive (a duplicate of
`nat_cast_pos_of_pos`). -/
lemma nat_cast_pos_of_lt {k : ℕ} (hk : 0 < k) : (0 : ℝ) < k :=
  Nat.cast_pos.mpr hk

/-- n - m is positive as ℝ when m < n. -/
lemma n_sub_m_cast_pos (hmn : m < n) : (0 : ℝ) < n - m := by
  exact sub_pos.mpr (Nat.cast_lt.mpr hmn)

/-! ## Nonzero denominators -/

/-- For `0 < m < n`, the reals `n`, `m`, `n - m` and `|Slice n m|` are nonzero; these are
the usual side conditions of `field_simp` in slice computations. -/
lemma field_simp_slice_preconds (hm : 0 < m) (hmn : m < n) :
    (n : ℝ) ≠ 0 ∧ (m : ℝ) ≠ 0 ∧ ((n : ℝ) - m) ≠ 0 ∧ (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nat_cast_ne_zero_of_pos' (Nat.zero_lt_of_lt hmn)
  · exact nat_cast_ne_zero_of_pos' hm
  · have h : (0 : ℝ) < n - m := n_sub_m_cast_pos hmn
    linarith
  · exact slice_card_ne_zero (le_of_lt hmn)

/-! ## Pointwise equal sums -/

/-- Two sums over `s` agree when the summands agree on `s`. -/
lemma sum_eq_sum_of_eq {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : α → ℝ} (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x :=
  Finset.sum_congr rfl h

/-! ## Swapping sums -/

/-- Swap order of summation over Slice and Fin. -/
lemma sum_swap_slice_fin {f : Fin n → Slice n m → ℝ} :
    ∑ S : Slice n m, ∑ i : Fin n, f i S = ∑ i : Fin n, ∑ S : Slice n m, f i S :=
  Finset.sum_comm

/-- Swap order of summation over two Finsets. -/
lemma sum_swap_finset {α β : Type*} [Fintype α] [Fintype β] {f : α → β → ℝ} :
    ∑ a : α, ∑ b : β, f a b = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

/-! ## Sums inside products -/

/-- Swap sum through multiplication for inner product computations. -/
lemma inner_sum_mul_swap {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β → ℝ} {g : β → ℝ} :
    ∑ b : β, (∑ a : α, f a b) * g b = ∑ a : α, ∑ b : β, f a b * g b := by
  conv_lhs => arg 2; ext b; rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ## Factoring constants out of sums -/

/-- Factor constant out of sum in multiplication. -/
lemma mul_sum_factor {α : Type*} [Fintype α] {c : ℝ} {f : α → ℝ} :
    c * ∑ a : α, f a = ∑ a : α, c * f a :=
  Finset.mul_sum _ _ _

/-- Factor sum through inverse multiplication. -/
lemma sum_mul_inv_factor {α : Type*} [Fintype α] {c : ℝ} {f g : α → ℝ} :
    ∑ a : α, f a * g a * c⁻¹ = (∑ a : α, f a * g a) * c⁻¹ := by
  rw [← Finset.sum_mul]

/-! ## Indicator sums as cardinalities -/

/-- Sum of indicator equals card of filter (with cast). -/
lemma indicator_sum_eq_card_filter_cast {α : Type*} [DecidableEq α] [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (∑ a : α, if p a then (1 : ℕ) else 0 : ℝ) = ((Finset.univ.filter p).card : ℝ) := by
  norm_cast
  exact Finset.sum_boole _ _

/-- Sum of indicator over attach equals card of filter. -/
lemma indicator_attach_sum_eq_card_filter {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s.attach, if p a.val then (1 : ℕ) else 0 : ℝ) =
    ((s.filter p).card : ℝ) := by
  have h : (s.attach.filter (fun a => p a.val)).card = (s.filter p).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at ha
      simp only [Finset.mem_filter]
      exact ⟨a.property, ha⟩
    · intro a b _ _ hab
      exact Subtype.ext hab
    · intro b hb
      simp only [Finset.mem_filter] at hb
      use ⟨b, hb.1⟩
      simp [hb.2]
  simp only [← h]
  norm_cast
  exact Finset.sum_boole _ _

/-! ## Filters on `attach` -/

/-- Card of filter on attach equals card of filter on base set. -/
lemma card_attach_filter_eq_card_filter {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.attach.filter (fun a => p a.val)).card = (s.filter p).card := by
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at ha
    simp only [Finset.mem_filter]
    exact ⟨a.property, ha⟩
  · intro a b _ _ hab
    exact Subtype.ext hab
  · intro b hb
    simp only [Finset.mem_filter] at hb
    use ⟨b, hb.1⟩
    simp [hb.2]

/-! ## Positivity of `m(n-m)` -/

/-- m * (n - m) is positive when 0 < m < n.
Common denominator in profile identity proofs. -/
lemma m_mul_n_sub_m_pos (hm : 0 < m) (hmn : m < n) : (0 : ℝ) < m * (n - m) := by
  apply mul_pos
  · exact nat_cast_pos_of_pos hm
  · exact n_sub_m_cast_pos hmn

/-- m * (n - m) is non-zero when 0 < m < n. -/
lemma m_mul_n_sub_m_ne_zero (hm : 0 < m) (hmn : m < n) : (m : ℝ) * (n - m) ≠ 0 := by
  have h := m_mul_n_sub_m_pos hm hmn
  linarith

/-- Inverse of m * (n - m) is positive when 0 < m < n. -/
lemma m_mul_n_sub_m_inv_pos (hm : 0 < m) (hmn : m < n) : (0 : ℝ) < ((m : ℝ) * (n - m))⁻¹ := by
  apply inv_pos.mpr
  exact m_mul_n_sub_m_pos hm hmn

/-! ## Cardinality of `Fin n` -/

/-- Fintype.card (Fin n) = n. -/
lemma fintype_card_fin (n : ℕ) : Fintype.card (Fin n) = n :=
  Fintype.card_fin n

/-- Fintype.card (Fin n) cast to ℝ equals n. -/
lemma fintype_card_fin_cast' (n : ℕ) : (Fintype.card (Fin n) : ℝ) = n := by
  simp [Fintype.card_fin]

end Slice
