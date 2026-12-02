import Slice.Lp.L2Inner
import Slice.CoordIndicator
import Slice.Card
import Slice.MeanCoordIndicator

/-!
# Inner products of centered coordinate indicators

Two distinct centered coordinate indicators `ψ_i, ψ_j` on the slice `Slice n m` have inner
product `-m(n-m)/(n²(n-1))`.
-/

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ}

/--
Inner product of two distinct centered coordinate indicators: for `i ≠ j`,
`⟨ψ_i, ψ_j⟩ = -m(n-m)/(n²(n-1))`.

Proof: `∑_k ψ_k = 0` pointwise, so `⟨ψ_i, ψ_i⟩ + ∑_{k ≠ i} ⟨ψ_k, ψ_i⟩ = 0`. By symmetry all
`n - 1` off-diagonal terms are equal, so `⟨ψ_j, ψ_i⟩ = -⟨ψ_i, ψ_i⟩/(n-1)`, and
`⟨ψ_i, ψ_i⟩ = m(n-m)/n²` (`l2NormSq_centeredCoordIndicator`).
-/
lemma l2Inner_centeredCoordIndicator_ne (hm : 1 < m) (hmn : m < n) (i j : Fin n) (hij : i ≠ j) :
    l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
      -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ)) := by

  -- `∑_k ψ_k = 0` pointwise
  have h_sum_zero : ∀ S : Slice n m, ∑ k : Fin n, centeredCoordIndicator (n := n) (m := m) k S = 0 :=
    sum_centeredCoordIndicator_eq_zero

  -- hence `⟨∑_k ψ_k, ψ_i⟩ = 0`
  have h_inner_zero : l2Inner (fun S => ∑ k : Fin n, centeredCoordIndicator (n := n) (m := m) k S)
                               (centeredCoordIndicator (n := n) (m := m) i) = 0 := by
    unfold l2Inner Probability.avg
    simp only [h_sum_zero, zero_mul, Finset.sum_const_zero, zero_div]

  -- linearity in the first argument
  have h_linearity : l2Inner (fun S => ∑ k : Fin n, centeredCoordIndicator (n := n) (m := m) k S)
                              (centeredCoordIndicator (n := n) (m := m) i) =
      ∑ k : Fin n, l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) := by
    unfold l2Inner Probability.avg
    have h_swap : ∑ S : Slice n m, (∑ k : Fin n, centeredCoordIndicator (n := n) (m := m) k S) *
                                     centeredCoordIndicator (n := n) (m := m) i S =
                  ∑ k : Fin n, ∑ S : Slice n m, centeredCoordIndicator (n := n) (m := m) k S *
                                                 centeredCoordIndicator (n := n) (m := m) i S := by
      conv_lhs => arg 2; ext S; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h_swap, Finset.sum_div]

  rw [h_linearity] at h_inner_zero

  -- split off the term `k = i`
  have h_split : ∑ k : Fin n, l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) =
      l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) i) +
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) := by
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun k => k = i)]
    congr 1
    have : Finset.filter (fun k => k = i) Finset.univ = {i} := by ext k; simp
    rw [this, Finset.sum_singleton]

  rw [h_split] at h_inner_zero

  -- by symmetry, every off-diagonal term equals `⟨ψ_j, ψ_i⟩`
  have h_symmetry : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i),
      l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) =
      l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
    intro k hk
    apply l2Inner_centeredCoordIndicator_symmetry hm i j k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk
    · exact Ne.symm hij

  -- there are `n - 1` off-diagonal terms
  have h_card : (Finset.univ.filter (fun k => k ≠ i)).card = n - 1 := by
    have h1 : (Finset.univ : Finset (Fin n)) = {i} ∪ Finset.univ.filter (fun k => k ≠ i) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : k = i <;> simp [h]
    have h_disj : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter (fun k => k ≠ i)) := by
      simp
    have h_card_union : ({i} ∪ Finset.univ.filter (fun k => k ≠ i)).card =
                        ({i} : Finset (Fin n)).card + (Finset.univ.filter (fun k => k ≠ i)).card := by
      exact Finset.card_union_of_disjoint h_disj
    rw [← h1] at h_card_union
    have h_fin_card : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    rw [h_fin_card] at h_card_union
    simp only [Finset.card_singleton] at h_card_union
    have : 1 ≤ n := by omega
    omega

  have h_sum_eq : ∑ k ∈ Finset.univ.filter (fun k => k ≠ i),
      l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) =
      (n - 1 : ℝ) * l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
    have hj_in : j ∈ Finset.univ.filter (fun k => k ≠ i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Ne.symm hij
    have h_all_equal : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i),
        l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) =
        l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := h_symmetry
    trans (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i))
    · apply Finset.sum_congr rfl
      intro k hk
      exact h_all_equal k hk
    · rw [Finset.sum_const, h_card, nsmul_eq_mul]
      have h1_le_n : 1 ≤ n := by omega
      rw [Nat.cast_sub h1_le_n]
      simp

  rw [h_sum_eq] at h_inner_zero

  -- solve for `⟨ψ_j, ψ_i⟩` using `⟨ψ_i, ψ_i⟩ = m(n-m)/n²`
  have h_diag := l2NormSq_centeredCoordIndicator (Nat.zero_lt_of_lt hm) hmn i
  unfold l2NormSq at h_diag

  have h_n_ge_2 : 2 ≤ n := by
    have h1 : m ≤ n - 1 := Nat.le_pred_of_lt hmn
    have h2 : 2 ≤ m := hm
    omega


  have h_nonzero_n1 : ((n : ℝ) - 1) ≠ 0 := by
    have : 1 < (n : ℝ) := by simp only [Nat.one_lt_cast]; omega
    linarith

  have h_solve : l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) =
      -l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) i) / ((n : ℝ) - 1) := by
    field_simp [h_nonzero_n1] at h_inner_zero ⊢
    linarith

  -- symmetry of the inner product
  have h_comm : l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
                l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by
    unfold l2Inner Probability.avg
    congr 1
    apply Finset.sum_congr rfl
    intro S _
    ring

  rw [h_comm, h_solve, h_diag]

  have h_nonzero_n : (n : ℝ) ≠ 0 := by
    have : n ≥ 2 := h_n_ge_2
    norm_cast
    exact Nat.pos_iff_ne_zero.mp (by omega : 0 < n)
  field_simp [h_nonzero_n1, h_nonzero_n]
end Slice
