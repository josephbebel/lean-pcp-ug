import Probability.Average.Basic
import Slice.Walk
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Card
import Slice.Lp.L2Inner
import Slice.Lp.L2InnerCentered
import Slice.MeanCoordIndicator
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection

/-!
# The span of the centered coordinate indicators

Facts about `span{ψ_i}` on `Slice n m`, where `ψ_i` is the centered indicator of coordinate
`i`: the degree-1 projection is orthogonal to constants, every element has a unique zero-sum
coefficient vector, and for such a representation `u = ∑ c_i ψ_i` the Gram matrix gives
`⟨u, ψ_j⟩ = C · c_j` and `‖u‖₂² = C · ∑ c_i²` with `C = m(n-m)/(n(n-1))`. These combine into
`irreducibility_constant`: `∑_i ⟨u, ψ_i⟩² = C · ‖u‖₂²`.
-/

open Finset

namespace Slice
open Probability

open BigOperators Real Slice

variable {n m : ℕ}


/--
The degree-1 part has mean zero: `⟨f^{=1}, 1⟩ = 0`.

Writing `f^{=1} = ∑_i c_i ψ_i` (`degree1_in_span`), this follows from `E[ψ_i] = 0`
(`mean_centeredCoordIndicator`).
-/
lemma degree1_orthogonal_to_constants (hm : 0 < m) (hmn : m ≤ n) (f : Slice n m → ℝ) :
    mean (f^{=1}) = 0 := by
  obtain ⟨c, hc⟩ := degree1_in_span f
  unfold mean avg
  simp only [hc]
  -- exchange the sums over `S` and `i`
  have h_swap : ∑ S : Slice n m, ∑ i : Fin n, c i * centeredCoordIndicator i S =
                ∑ i : Fin n, ∑ S : Slice n m, c i * centeredCoordIndicator i S := by
    rw [Finset.sum_comm]
  rw [h_swap]
  have h_factor : ∀ i : Fin n, ∑ S : Slice n m, c i * centeredCoordIndicator i S =
                  c i * ∑ S : Slice n m, centeredCoordIndicator i S := by
    intro i
    rw [← Finset.mul_sum]
  simp_rw [h_factor]
  have h_mean_zero : ∀ i : Fin n, ∑ S : Slice n m, centeredCoordIndicator i S = 0 := by
    intro i
    have h := mean_centeredCoordIndicator hm hmn i
    unfold mean avg at h
    have h_card_pos : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
      simp [Nat.cast_eq_zero]
      exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
    field_simp [h_card_pos] at h
    simp only [mul_zero] at h
    exact h
  simp_rw [h_mean_zero]
  simp

/--
Zero-sum representation in `span{ψ_i}`: for `1 < m < n`, every `u = ∑_i c'_i ψ_i` has a unique
coefficient vector `c` with `∑_i c_i = 0` and `u = ∑_i c_i ψ_i`.

Existence: take `c_i = c'_i - (∑_j c'_j)/n`, which represents the same `u` because
`∑_i ψ_i = 0`. Uniqueness: if a zero-sum `d` satisfies `∑_i d_i ψ_i = 0`, taking the inner
product with `ψ_j` and using the Gram matrix gives `d_j (σ² - τ) = 0`, where
`σ² - τ = m(n-m)/(n(n-1)) ≠ 0`.
-/
lemma span_centeredCoord_canonical_rep (hm : 1 < m) (hmn : m < n)
    (u : Slice n m → ℝ)
    (h_in_span : ∃ c' : Fin n → ℝ, ∀ S, u S = ∑ i : Fin n, c' i * centeredCoordIndicator i S) :
    ∃! c : Fin n → ℝ, (∑ i : Fin n, c i = 0) ∧ (∀ S, u S = ∑ i : Fin n, c i * centeredCoordIndicator i S) := by
  -- the zero-sum representation
  obtain ⟨c', hc'⟩ := h_in_span
  let α := (∑ i : Fin n, c' i) / (n : ℝ)
  let c_norm := fun i => c' i - α

  have h_norm_sum : ∑ i : Fin n, c_norm i = 0 := by
    unfold c_norm α
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn_pos : (n : ℝ) ≠ 0 := by
      simp [Nat.cast_eq_zero]
      omega
    field_simp [hn_pos]
    simp

  -- it represents `u`, since `∑_i ψ_i = 0`
  have h_norm_rep : ∀ S, u S = ∑ i : Fin n, c_norm i * centeredCoordIndicator i S := by
    intro S
    rw [hc' S]
    have h_expand : ∑ i : Fin n, c_norm i * centeredCoordIndicator i S =
                    ∑ i : Fin n, (c' i - α) * centeredCoordIndicator i S := by
      simp only [c_norm]
    rw [h_expand]
    have h_split : ∑ i : Fin n, (c' i - α) * centeredCoordIndicator i S =
                   ∑ i : Fin n, c' i * centeredCoordIndicator i S - ∑ i : Fin n, α * centeredCoordIndicator i S := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h_split]
    simp only [← Finset.mul_sum]
    rw [sum_centeredCoordIndicator_eq_zero S]
    ring


  have h_mean_u : mean u = 0 := by
    unfold mean avg
    simp only [hc']
    have h_swap : ∑ S : Slice n m, ∑ i : Fin n, c' i * centeredCoordIndicator i S =
                  ∑ i : Fin n, c' i * (∑ S : Slice n m, centeredCoordIndicator i S) := by
      rw [Finset.sum_comm]
      congr 1; ext i
      rw [← Finset.mul_sum]
    rw [h_swap]
    have h_zero : ∀ i, ∑ S : Slice n m, centeredCoordIndicator i S = 0 := by
      intro i
      have h := mean_centeredCoordIndicator (by omega : 0 < m) (by omega : m ≤ n) i
      unfold mean avg at h
      have h_card_pos : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
        simp [Nat.cast_eq_zero]
        exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
      field_simp [h_card_pos] at h
      simp at h
      exact h
    simp_rw [h_zero]
    simp



  -- a zero-sum vector representing `0` vanishes
  have uniqueness : ∀ d : Fin n → ℝ, (∑ i, d i = 0) →
      (∀ S : Slice n m, ∑ i, d i * centeredCoordIndicator (n := n) (m := m) i S = 0) → (∀ i, d i = 0) := by
    intro d hd_sum hd_zero
    -- take the inner product of `∑_i d_i ψ_i = 0` with each `ψ_j`
    have h_inner : ∀ j, l2Inner (fun S : Slice n m => ∑ i, d i * centeredCoordIndicator (n := n) (m := m) i S) (centeredCoordIndicator (n := n) (m := m) j) = 0 := by
      intro j
      unfold l2Inner avg
      simp only [hd_zero, zero_mul, Finset.sum_const_zero, zero_div]
    have h_expand : ∀ j, ∑ i, d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) = 0 := by
      intro j
      have := h_inner j
      unfold l2Inner avg at this
      have h_swap : (∑ S : Slice n m, (∑ i, d i * centeredCoordIndicator (n := n) (m := m) i S) * centeredCoordIndicator (n := n) (m := m) j S) =
                    ∑ i, ∑ S : Slice n m, d i * centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S := by
        conv_lhs => arg 2; ext S; rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h_swap] at this
      have h_div_swap : (∑ i, ∑ S : Slice n m, d i * centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S) / (Fintype.card (Slice n m) : ℝ) =
                        ∑ i, (∑ S : Slice n m, d i * centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S) / (Fintype.card (Slice n m) : ℝ) := by
        rw [Finset.sum_div]
      rw [h_div_swap] at this
      have h_formula : ∀ i, (∑ S : Slice n m, d i * centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S) / (Fintype.card (Slice n m) : ℝ) =
                           d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) := by
        intro i
        unfold l2Inner avg
        have h_factor : ∑ S : Slice n m, d i * centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S =
                        d i * ∑ S : Slice n m, centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S := by
          trans (∑ S : Slice n m, d i * (centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S))
          · congr 1; funext S; ring
          · rw [← Finset.mul_sum]
        rw [h_factor, mul_div_assoc]
      have h_conv : ∑ i, (∑ S : Slice n m, d i * centeredCoordIndicator (n := n) (m := m) i S * centeredCoordIndicator (n := n) (m := m) j S) / (Fintype.card (Slice n m) : ℝ) =
                    ∑ i, d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) := by
        congr 1
        ext i
        exact h_formula i
      rw [← h_conv]
      exact this
    -- the Gram matrix: diagonal `σ²`, off-diagonal `τ`
    let σ_sq : ℝ := (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2
    let τ : ℝ := -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))
    have h_gram_diag : ∀ i, l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) i) = σ_sq := by
      intro i
      have := l2NormSq_centeredCoordIndicator (by omega : 0 < m) hmn i
      unfold l2NormSq at this
      exact this
    have h_gram_off : ∀ i j, i ≠ j → l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) = τ := by
      intro i j hij
      exact l2Inner_centeredCoordIndicator_ne hm hmn i j hij
    -- for each `j`: `d_j σ² + τ ∑_{i≠j} d_i = 0`, and `∑_{i≠j} d_i = -d_j`,
    -- so `d_j (σ² - τ) = 0`
    have h_coeff : ∀ j, d j * (σ_sq - τ) = 0 := by
      intro j
      have := h_expand j
      have h_split : ∑ i, d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
                     d j * l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) j) +
                     ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) := by
        conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i = j)]
        congr 1
        have : Finset.filter (fun i => i = j) Finset.univ = {j} := by ext i; simp
        rw [this, Finset.sum_singleton]
      rw [h_split] at this
      rw [h_gram_diag j] at this
      have h_off_terms : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
                         τ * ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i := by
        have h_rewrite : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
                         ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i * τ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [h_gram_off i j hi]
        rw [h_rewrite]
        rw [← Finset.sum_mul]
        ring
      rw [h_off_terms] at this
      have h_sum_ne : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i = -d j := by
        have : ∑ i : Fin n, d i = d j + ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), d i := by
          conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i = j)]
          congr 1
          have : Finset.filter (fun i => i = j) Finset.univ = {j} := by ext i; simp
          rw [this, Finset.sum_singleton]
        rw [hd_sum] at this
        linarith
      rw [h_sum_ne] at this
      linarith
    -- `σ² - τ ≠ 0`
    have h_nonzero : σ_sq - τ ≠ 0 := by
      have h1 : σ_sq = (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2 := rfl
      have h2 : τ = -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ)) := rfl
      -- `σ² - τ = m(n-m)/n² · (1 + 1/(n-1)) = m(n-m)/(n(n-1))`
      have h_formula : σ_sq - τ = (m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
        rw [h1, h2]
        have hn_ne : (n : ℝ) ≠ 0 := by simp; omega
        have hn1_ne : (n - 1 : ℝ) ≠ 0 := by
          have h1n : 1 < n := Nat.lt_trans hm hmn
          have h_pos : 0 < (n : ℝ) - 1 := by
            have : (1 : ℝ) < n := Nat.one_lt_cast.mpr h1n
            linarith
          linarith
        field_simp [hn_ne, hn1_ne]
        ring
      rw [h_formula]
      have hn_pos : (0 : ℝ) < n := by
        have : 0 < n := by omega
        exact Nat.cast_pos.mpr this
      have hm_pos : (0 : ℝ) < m := by
        have : 0 < m := by omega
        exact Nat.cast_pos.mpr this
      have hnr_pos : (0 : ℝ) < n - m := by
        have : m < n := hmn
        exact sub_pos.mpr (Nat.cast_lt.mpr this)
      have hn1_pos : (0 : ℝ) < n - 1 := by
        have h_nat : 1 < n := by omega
        have : (1 : ℝ) < (n : ℝ) := by norm_cast
        exact sub_pos.mpr this
      have h_num_pos : (0 : ℝ) < m * (n - m) := mul_pos hm_pos hnr_pos
      have h_den_pos : (0 : ℝ) < n * (n - 1) := mul_pos hn_pos hn1_pos
      exact div_pos h_num_pos h_den_pos |>.ne'
    intro j
    have := h_coeff j
    have h_factor : σ_sq - τ ≠ 0 := h_nonzero
    have : d j * (σ_sq - τ) = d j * 0 := by rw [this]; ring
    simp at this
    have : d j = 0 := by
      by_contra h_contra
      have : d j * (σ_sq - τ) ≠ 0 := mul_ne_zero h_contra h_factor
      simp [h_coeff j] at this
    exact this

  use c_norm
  constructor
  · exact ⟨h_norm_sum, h_norm_rep⟩

  -- uniqueness: apply the vanishing statement to `c - c_norm`
  intro c ⟨hc_sum, hc_rep⟩

  have h_diff_zero : ∀ S, ∑ i, (c i - c_norm i) * centeredCoordIndicator (n := n) (m := m) i S = 0 := by
    intro S
    calc ∑ i, (c i - c_norm i) * centeredCoordIndicator (n := n) (m := m) i S
        = ∑ i, c i * centeredCoordIndicator (n := n) (m := m) i S -
          ∑ i, c_norm i * centeredCoordIndicator (n := n) (m := m) i S := by
          simp only [sub_mul, Finset.sum_sub_distrib]
      _ = u S - u S := by rw [← hc_rep S, ← h_norm_rep S]
      _ = 0 := by ring

  have h_diff_sum : ∑ i, (c i - c_norm i) = 0 := by
    calc ∑ i, (c i - c_norm i)
        = ∑ i, c i - ∑ i, c_norm i := by simp only [Finset.sum_sub_distrib]
      _ = 0 - 0 := by rw [hc_sum, h_norm_sum]
      _ = 0 := by ring

  have h_all_zero := uniqueness (fun i => c i - c_norm i) h_diff_sum h_diff_zero

  ext i
  have := h_all_zero i
  linarith


/--
Inner products in `span{ψ_i}`: for `1 < m < n`, if `u = ∑_i c_i ψ_i` with `∑_i c_i = 0`, then
`⟨u, ψ_j⟩ = c_j · C` with `C = m(n-m)/(n(n-1))`.

Expand `⟨u, ψ_j⟩ = ∑_i c_i ⟨ψ_i, ψ_j⟩`, with `⟨ψ_j, ψ_j⟩ = σ² = m(n-m)/n²` and
`⟨ψ_i, ψ_j⟩ = τ = -m(n-m)/(n²(n-1))` for `i ≠ j`. Since `∑_{i≠j} c_i = -c_j`, the sum is
`c_j (σ² - τ) = c_j · C`.
-/
lemma span_centeredCoord_inner_formula (hm : 1 < m) (hmn : m < n)
    (c : Fin n → ℝ) (u : Slice n m → ℝ)
    (hc_sum : ∑ i : Fin n, c i = 0)
    (hc : ∀ S, u S = ∑ i : Fin n, c i * centeredCoordIndicator i S)
    (j : Fin n) :
    l2Inner u (centeredCoordIndicator j) =
      c j * ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) := by
  unfold l2Inner avg
  simp only [hc]

  have h_swap : ∑ S : Slice n m, (∑ i : Fin n, c i * centeredCoordIndicator i S) * centeredCoordIndicator j S =
                ∑ i : Fin n, ∑ S : Slice n m, c i * centeredCoordIndicator i S * centeredCoordIndicator j S := by
    conv_lhs => arg 2; ext S; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h_swap, Finset.sum_div]

  have h_factor : ∑ i : Fin n, (∑ S : Slice n m, c i * centeredCoordIndicator i S * centeredCoordIndicator j S) / (Fintype.card (Slice n m) : ℝ) =
                  ∑ i : Fin n, c i * ((∑ S : Slice n m, centeredCoordIndicator i S * centeredCoordIndicator j S) / (Fintype.card (Slice n m) : ℝ)) := by
    congr 1
    ext i
    have h_extract : ∑ S : Slice n m, c i * centeredCoordIndicator i S * centeredCoordIndicator j S =
                     c i * ∑ S : Slice n m, centeredCoordIndicator i S * centeredCoordIndicator j S := by
      trans (∑ S : Slice n m, c i * (centeredCoordIndicator i S * centeredCoordIndicator j S))
      · congr 1; funext S; ring
      · rw [Finset.mul_sum]
    rw [h_extract]
    ring
  rw [h_factor]

  have h_inner : ∀ i, (∑ S : Slice n m, centeredCoordIndicator i S * centeredCoordIndicator j S) / (Fintype.card (Slice n m) : ℝ) =
                       l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) := by
    intro i
    unfold l2Inner avg
    rfl
  simp_rw [h_inner]

  -- split into the diagonal term and the off-diagonal terms
  have h_split : ∑ i : Fin n, c i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
      c j * l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) j) +
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) := by
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i = j)]
    congr 1
    have : Finset.filter (fun i => i = j) Finset.univ = {j} := by ext i; simp
    rw [this, Finset.sum_singleton]
  rw [h_split]

  -- diagonal: `⟨ψ_j, ψ_j⟩ = m(n-m)/n²`
  have h_diag : l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) j) =
                (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2 := by
    have := l2NormSq_centeredCoordIndicator (Nat.zero_lt_of_lt hm) hmn j
    unfold l2NormSq at this
    exact this

  -- off-diagonal: `⟨ψ_i, ψ_j⟩ = -m(n-m)/(n²(n-1))`
  have h_offdiag : ∀ i ∈ Finset.univ.filter (fun i => i ≠ j),
      l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
      -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact l2Inner_centeredCoordIndicator_ne hm hmn i j hi

  rw [h_diag]

  have h_sum_rewrite : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i * l2Inner (centeredCoordIndicator (n := n) (m := m) i) (centeredCoordIndicator (n := n) (m := m) j) =
                       ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i * (-(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact h_offdiag i hi
  rw [h_sum_rewrite]

  have h_factor_off : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i * (-(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))) =
                      (-(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))) * ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h_factor_off]

  -- `∑_{i≠j} c_i = -c_j`
  have sum_c_zero := hc_sum

  have h_sum_ne : ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i = -c j := by
    have h_split_sum : ∑ i : Fin n, c i = c j + ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), c i := by
      conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i = j)]
      congr 1
      have : Finset.filter (fun i => i = j) Finset.univ = {j} := by ext i; simp
      rw [this, Finset.sum_singleton]
    rw [sum_c_zero] at h_split_sum
    linarith

  rw [h_sum_ne]

  -- `c_j · m(n-m)/n² + c_j · m(n-m)/(n²(n-1)) = c_j · m(n-m)/(n(n-1))`

  have hn : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : 1 < (n : ℝ) := by simp only [Nat.one_lt_cast]; omega
    linarith

  field_simp [hn, hn1]
  ring

/--
Norms in `span{ψ_i}`: for `1 < m < n`, if `u = ∑_i c_i ψ_i` with `∑_i c_i = 0`, then
`‖u‖₂² = C · ∑_i c_i²` with `C = m(n-m)/(n(n-1))`.

Expanding `‖u‖₂² = ∑_{i,j} c_i c_j ⟨ψ_i, ψ_j⟩` and using the Gram matrix and `∑_i c_i = 0` gives
`(σ² - τ) ∑_i c_i² = C ∑_i c_i²`.
-/
lemma span_centeredCoord_norm_formula (hm : 1 < m) (hmn : m < n)
    (c : Fin n → ℝ) (u : Slice n m → ℝ)
    (hc_sum : ∑ i : Fin n, c i = 0)
    (hc : ∀ S, u S = ∑ i : Fin n, c i * centeredCoordIndicator i S) :
    l2NormSq u = ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) * ∑ i, c i ^ 2 := by
  set C := (m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) with hC_def
  unfold l2NormSq l2Inner avg
  simp only [hc]
  calc (∑ S : Slice n m, (∑ i : Fin n, c i * centeredCoordIndicator i S) * (∑ j : Fin n, c j * centeredCoordIndicator j S)) / (Fintype.card (Slice n m) : ℝ)
      = (∑ S : Slice n m, ∑ i : Fin n, ∑ j : Fin n, c i * centeredCoordIndicator i S * (c j * centeredCoordIndicator j S)) / (Fintype.card (Slice n m) : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_mul]
        congr 1; ext i
        rw [Finset.mul_sum]
    _ = (∑ i : Fin n, ∑ j : Fin n, ∑ S : Slice n m, c i * centeredCoordIndicator i S * (c j * centeredCoordIndicator j S)) / (Fintype.card (Slice n m) : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        congr 1; ext i
        rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n, (c i * c j * ∑ S : Slice n m, centeredCoordIndicator i S * centeredCoordIndicator j S) / (Fintype.card (Slice n m) : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        calc ∑ S, c i * (ψ_ i) S * (c j * (ψ_ j) S)
            = ∑ S, c i * c j * ((ψ_ i) S * (ψ_ j) S) := by
              apply Finset.sum_congr rfl
              intro S _
              ring
          _ = c i * c j * ∑ S, (ψ_ i) S * (ψ_ j) S := by
              rw [← Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, c i * c j * l2Inner (centeredCoordIndicator i) (centeredCoordIndicator j) := by
        congr 1
        apply funext; intro i
        congr 1
        apply funext; intro j
        rw [mul_div_assoc]
        rfl
    _ = ∑ i : Fin n, (c i * c i * l2Inner (centeredCoordIndicator i) (centeredCoordIndicator i) +
                       ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j * l2Inner (centeredCoordIndicator i) (centeredCoordIndicator j)) := by
        congr 1
        apply funext; intro i
        conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j => j = i)]
        congr 1
        have : Finset.filter (fun j => j = i) Finset.univ = {i} := by ext j; simp
        rw [this, Finset.sum_singleton]
    _ = ∑ i : Fin n, c i * c i * l2Inner (centeredCoordIndicator i) (centeredCoordIndicator i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j * l2Inner (centeredCoordIndicator i) (centeredCoordIndicator j) := by
        rw [Finset.sum_add_distrib]
    _ = C * ∑ i, c i ^ 2 := by
        set sigma_sq := (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2 with hsigma_def
        have h_diag : ∀ i : Fin n, @l2Inner n m (centeredCoordIndicator (m:=m) i) (centeredCoordIndicator (m:=m) i) = sigma_sq := by
          intro i
          have := l2NormSq_centeredCoordIndicator (Nat.zero_lt_of_lt hm) hmn i
          unfold l2NormSq at this
          exact this
        set tau := -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ)) with htau_def
        have h_offdiag : ∀ i j, i ≠ j → @l2Inner n m (centeredCoordIndicator (m:=m) i) (centeredCoordIndicator (m:=m) j) = tau := by
          intros i j hij
          exact l2Inner_centeredCoordIndicator_ne hm hmn i j hij
        simp_rw [h_diag]
        have h_diag_sum : ∑ i : Fin n, c i * c i * sigma_sq = sigma_sq * ∑ i : Fin n, c i ^ 2 := by
          rw [show ∑ i : Fin n, c i * c i * sigma_sq = ∑ i : Fin n, sigma_sq * (c i * c i) by
            congr 1; apply funext; intro i; ring]
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h_diag_sum]
        have sum_c_zero := hc_sum
        have h_offdiag_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j * @l2Inner n m (centeredCoordIndicator (m:=m) i) (centeredCoordIndicator (m:=m) j) =
                             tau * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j := by
          have : ∀ i j, j ∈ Finset.univ.filter (fun j => j ≠ i) → @l2Inner n m (centeredCoordIndicator (m:=m) i) (centeredCoordIndicator (m:=m) j) = tau := by
            intros i j hij
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
            exact h_offdiag i j (Ne.symm hij)
          trans (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j * tau)
          · congr 1
            apply funext; intro i
            apply Finset.sum_congr rfl
            intro j hij
            rw [this i j hij]
          trans (∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j) * tau)
          · congr 1
            apply funext; intro i
            rw [← Finset.sum_mul]
          trans (tau * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j)
          · rw [← Finset.sum_mul, mul_comm]
          rfl
        rw [h_offdiag_sum]
        have h_double_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j =
                            (∑ i : Fin n, c i) * (∑ j : Fin n, c j) - ∑ i : Fin n, c i ^ 2 := by
          have h_full : ∑ i : Fin n, ∑ j : Fin n, c i * c j = (∑ i : Fin n, c i) * (∑ j : Fin n, c j) := by
            rw [Finset.sum_mul]
            congr 1
            apply funext; intro i
            rw [Finset.mul_sum]
          have h_split' : ∑ i : Fin n, ∑ j : Fin n, c i * c j =
                          ∑ i : Fin n, c i ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j := by
            trans (∑ i : Fin n, (c i ^ 2 + ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c i * c j))
            · congr 1
              apply funext; intro i
              conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j => j = i)]
              have h1 : Finset.filter (fun j => j = i) Finset.univ = {i} := by ext j; simp
              have h2 : Finset.filter (fun j => ¬ j = i) Finset.univ = Finset.univ.filter (fun j => j ≠ i) := by
                ext j; simp
              rw [h1, h2, Finset.sum_singleton]
              ring
            rw [← Finset.sum_add_distrib]
          rw [h_full] at h_split'
          linarith
        rw [h_double_sum, sum_c_zero]
        simp only [zero_mul, zero_sub, mul_neg]
        ring_nf
        have h_sigma_tau : sigma_sq - tau = C := by
          rw [hsigma_def, htau_def, hC_def]
          have hn : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
          have hn1 : ((n : ℝ) - 1) ≠ 0 := by
            have : 1 < (n : ℝ) := by simp only [Nat.one_lt_cast]; omega
            linarith
          field_simp [hn, hn1]
          ring
        rw [← h_sigma_tau]
        ring

/--
The irreducibility constant of the degree-1 eigenspace: for `1 < m < n` and every
`u ∈ span{ψ_i}`,
  `∑_i ⟨u, ψ_i⟩² = c_{n,m} · ‖u‖₂²` with `c_{n,m} = m(n-m)/(n(n-1))`.

The proof uses the zero-sum representation of `u` (`span_centeredCoord_canonical_rep`) and the
formulas `span_centeredCoord_inner_formula` and `span_centeredCoord_norm_formula`.
-/
lemma irreducibility_constant (hm : 1 < m) (hmn : m < n) (u : Slice n m → ℝ)
    (h_in_span : ∃ c : Fin n → ℝ, ∀ S, u S = ∑ i : Fin n, c i * centeredCoordIndicator i S) :
    ∑ i : Fin n, (l2Inner u (centeredCoordIndicator i)) ^ 2 =
      ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) * l2NormSq u := by
  have hn : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have hn1_nat : 0 < n - 1 := by omega

  set C := (m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) with hC_def

  obtain ⟨c_canon, ⟨⟨hc_sum, hc_rep⟩, hc_unique⟩⟩ := span_centeredCoord_canonical_rep hm hmn u h_in_span

  have sum_c_zero : ∑ i, c_canon i = 0 := hc_sum

  have inner_eq : ∀ j, l2Inner u (centeredCoordIndicator j) = c_canon j * C :=
    span_centeredCoord_inner_formula hm hmn c_canon u sum_c_zero hc_rep

  have norm_eq : l2NormSq u = C * ∑ i, c_canon i ^ 2 := span_centeredCoord_norm_formula hm hmn c_canon u sum_c_zero hc_rep

  calc ∑ i, (l2Inner u (centeredCoordIndicator i)) ^ 2
      = ∑ i, (c_canon i * C) ^ 2 := by simp_rw [inner_eq]
    _ = ∑ i, c_canon i ^ 2 * C ^ 2 := by congr 1; ext i; ring
    _ = (∑ i, c_canon i ^ 2) * C ^ 2 := by rw [Finset.sum_mul]
    _ = C * (C * ∑ i, c_canon i ^ 2) := by ring
    _ = C * l2NormSq u := by rw [← norm_eq]


end Slice
