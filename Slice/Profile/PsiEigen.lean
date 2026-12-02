import Probability.Average.Basic
import Slice.Walk
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Card
import Slice.MarkovOp

/-!
# Centered coordinate indicators are eigenfunctions

Each centered coordinate indicator `ψ_i = x_i - m/n` is an eigenfunction of the Markov operator
`P` of the one-step walk on `Slice n m`, with eigenvalue `λ₁ = 1 - n/(m(n-m))` (`psi_eigen`).
The proof counts the transitions that keep, remove or add coordinate `i`.
-/

open Finset

namespace Slice

open BigOperators Real Slice
open scoped Slice.Markov

variable {n m : ℕ}

/--
The degree-1 eigenvalue `λ₁ = 1 - n/(m(n-m))` of the one-step walk on `J(n,m)`. Its spectral
gap `1 - λ₁ = n/(m(n-m))` is the Poincaré constant of the walk (`spectralGap`).
-/
noncomputable def lambda1 (n m : ℕ) : ℝ :=
  1 - (n : ℝ) / ((m : ℝ) * (n - m : ℝ))

/-! ### Counting transitions that keep, remove or add a coordinate -/

/-- Membership in a step: i is in S' = (S \ a) ∪ {b} iff (i ∈ S ∧ i ≠ a) ∨ i = b. -/
lemma mem_step_iff (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S) (i : Fin n) :
    i ∈ (step S a b h : Finset (Fin n)) ↔ (i ∈ S.val ∧ i ≠ a) ∨ i = b := by
  have hab := mem_transitions.mp h
  unfold step Slice.swap
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

/-- When `i ∈ S`, membership in the step is equivalent to `i ≠ a`. -/
lemma mem_step_iff_ne_of_mem {S : Slice n m} {i a b : Fin n} (hi : i ∈ S.val)
    (h : (a, b) ∈ transitions S) : i ∈ (step S a b h).val ↔ i ≠ a := by
  have hab := mem_transitions.mp h
  rw [mem_step_iff]
  constructor
  · intro h'
    cases h' with
    | inl h'' => exact h''.2
    | inr heq => subst heq; exact absurd hi hab.2
  · intro hne
    left
    exact ⟨hi, hne⟩

/-- When `i ∉ S`, membership in the step is equivalent to `i = b`. -/
lemma mem_step_iff_eq_of_not_mem {S : Slice n m} {i a b : Fin n} (hi : i ∉ S.val)
    (h : (a, b) ∈ transitions S) : i ∈ (step S a b h).val ↔ i = b := by
  have hab := mem_transitions.mp h
  rw [mem_step_iff]
  constructor
  · intro h'
    cases h' with
    | inl h'' => exact (hi h''.1).elim
    | inr heq => exact heq
  · intro heq
    right
    exact heq

/-- Cardinality of the complement of a slice in Fin n. -/
lemma card_compl_slice (S : Slice n m) : (Finset.univ \ S.val).card = n - m := by
  have : S.val ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset this, Finset.card_univ, Fintype.card_fin, Slice.card_coe]

/-- Convert a sum over attach to a filtered cardinality using a predicate equivalence. -/
lemma sum_attach_indicator_eq_filter_card {S : Slice n m} (i : Fin n) (p : Fin n × Fin n → Prop) [DecidablePred p]
    (h_equiv : ∀ (a b : Fin n) (h : (a, b) ∈ transitions S), i ∈ (step S a b h).val ↔ p (a, b)) :
    ∑ ab ∈ (transitions S).attach, (if i ∈ (step S ab.val.1 ab.val.2 ab.property).val then (1 : ℝ) else 0) =
    ↑((transitions S).filter p).card := by
  calc ∑ ab ∈ (transitions S).attach, (if i ∈ (step S ab.val.1 ab.val.2 ab.property).val then (1:ℝ) else 0)
      = ∑ ab ∈ (transitions S).attach, (if p ab.val then (1:ℝ) else 0) := by
        congr 1; ext ab; congr 1
        exact propext (h_equiv ab.val.1 ab.val.2 ab.property)
    _ = (∑ ab ∈ (transitions S).attach, (if p ab.val then (1:ℕ) else 0) : ℝ) := by norm_cast
    _ = ↑((transitions S).attach.filter (fun ab => p ab.val)).card := by
        norm_cast; exact Finset.sum_boole _ _
    _ = ↑((transitions S).filter p).card := by
        congr 1
        apply Finset.card_bij (fun ab _ => ab.val)
        · intro ab hab
          exact Finset.mem_filter.mpr ⟨ab.property, (Finset.mem_filter.mp hab).2⟩
        · intro a b _ _ heq; exact Subtype.ext heq
        · intro ab hab
          simp [Finset.mem_filter] at hab
          use ⟨ab, hab.1⟩
          simp [Finset.mem_filter, hab]

/-- The filtered transitions where i ≠ a are exactly S.erase(i) × (univ \ S). -/
lemma transitions_filter_ne {S : Slice n m} {i : Fin n} :
    (transitions S).filter (fun ab => i ≠ ab.1) = (S.val.erase i).product (Finset.univ \ S.val) := by
  ext ⟨a, b⟩
  simp only [mem_transitions, Finset.mem_filter]
  constructor
  · intro ⟨⟨ha, hb⟩, hne⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ne_comm.mp hne, ha⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
  · intro h
    have h' := Finset.mem_product.mp h
    have ha := Finset.mem_erase.mp h'.1
    have hb := (Finset.mem_sdiff.mp h'.2).2
    exact ⟨⟨ha.2, hb⟩, ne_comm.mp ha.1⟩

/-- When i ∉ S, the filtered transitions where i is added are exactly S × {i}. -/
lemma transitions_filter_eq_of_not_mem {S : Slice n m} {i : Fin n} (hi : i ∉ S.val) :
    (transitions S).filter (fun ab => i = ab.2) = S.val.product {i} := by
  ext ⟨a, b⟩
  simp [mem_transitions, Finset.mem_filter]
  intro heq _
  rw [← heq]
  exact hi

/-- Count of transitions where i stays in S (when i ∈ S): (m-1) * (n-m). -/
lemma coordIndicator_sum_mem (hm : 1 < m) (hmn : m < n) {S : Slice n m} {i : Fin n} (hi : i ∈ S.val) :
    ∑ ab ∈ (transitions S).attach,
      (if i ∈ (step S ab.val.1 ab.val.2 ab.property).val then (1 : ℝ) else 0) =
    (m - 1 : ℝ) * (n - m : ℝ) := by
  have h_equiv : ∀ (a b : Fin n) (h : (a, b) ∈ transitions S),
      i ∈ (step S a b h).val ↔ i ≠ a := fun a b h => mem_step_iff_ne_of_mem hi h
  rw [sum_attach_indicator_eq_filter_card i (fun ab => i ≠ ab.1) h_equiv]
  rw [transitions_filter_ne]
  have h_card : ((S.val.erase i).product (Finset.univ \ S.val)).card =
      (S.val.erase i).card * (Finset.univ \ S.val).card := Finset.card_product _ _
  rw [h_card]
  have h1 : (S.val.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem hi, Slice.card_coe]
  rw [h1, card_compl_slice]
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  have hmn' : m ≤ n := Nat.le_of_lt hmn
  simp only [Nat.cast_mul]
  rw [Nat.cast_sub hm1, Nat.cast_sub hmn']
  norm_num

/-- Count of transitions where i is added to S (when i ∉ S): m. -/
lemma coordIndicator_sum_not_mem {S : Slice n m} {i : Fin n} (hi : i ∉ S.val) :
    ∑ ab ∈ (transitions S).attach,
      (if i ∈ (step S ab.val.1 ab.val.2 ab.property).val then (1 : ℝ) else 0) =
    (m : ℝ) := by
  have h_equiv : ∀ (a b : Fin n) (h : (a, b) ∈ transitions S),
      i ∈ (step S a b h).val ↔ i = b := fun a b h => mem_step_iff_eq_of_not_mem hi h
  rw [sum_attach_indicator_eq_filter_card i (fun ab => i = ab.2) h_equiv]
  rw [transitions_filter_eq_of_not_mem hi]
  simp [Slice.card_coe]

/--
For `1 < m < n`, each centered coordinate indicator is an eigenfunction of the walk:
`P(ψ_i) = λ₁ · ψ_i` with `λ₁ = 1 - n/(m(n-m))`.

Proof by counting transitions:
- if `i ∈ S`, the step removes `i` with probability `1/m`, so `E[x_i(S') | S] = 1 - 1/m`;
- if `i ∉ S`, the step adds `i` with probability `1/(n-m)`, so `E[x_i(S') | S] = 1/(n-m)`;
- hence `E[x_i(S') | S] = (1 - 1/m - 1/(n-m))·x_i(S) + 1/(n-m)`, and subtracting `m/n` gives
  the eigenvalue equation for `ψ_i = x_i - m/n`.
-/
lemma psi_eigen (hm : 1 < m) (hmn : m < n) (i : Fin n) :
    ∀ S, P (centeredCoordIndicator (n := n) (m := m) i) S =
         lambda1 n m * centeredCoordIndicator (n := n) (m := m) i S := by
  intro S
  simp only [markovOp_def]
  unfold centeredCoordIndicator lambda1 coordIndicator
  have h2 : m ≤ n := Nat.le_of_lt hmn
  have h_r_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have h_n_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (Nat.zero_lt_of_lt hmn))
  have h_n_sub_r_pos : (0 : ℝ) < n - m := by
    exact sub_pos.mpr (Nat.cast_lt.mpr hmn)

  by_cases hi : i ∈ S.val
  case pos =>
    -- i ∈ S case: use coordIndicator_sum_mem
    simp only [hi, ite_true]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, card_transitions,
        coordIndicator_sum_mem hm hmn hi]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub h2]
    field_simp [h_r_pos.ne', h_n_pos.ne', h_n_sub_r_pos.ne']
    ring
  case neg =>
    -- i ∉ S case: use coordIndicator_sum_not_mem
    simp only [hi, ite_false]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, card_transitions,
        coordIndicator_sum_not_mem hi]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub h2]
    field_simp [h_r_pos.ne', h_n_pos.ne', h_n_sub_r_pos.ne']
    ring

end Slice
