import Probability.Average.Basic
import Mathlib.Basic.Real.Basic
import Slice.CoordIndicator
import Slice.Card
import Slice.Lp.L2Inner
import Slice.Lp.L2InnerCentered
import Slice.MeanCoordIndicator
import Slice.Profile.Variance
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection
import Slice.Profile.Degree1Span
import Slice.Profile.Energy.SpectralFormulas

/-!
# Profile variance formula

The identity `∑_{p<q} (z_p - z_q)² = n ∑ z_i² - (∑ z_i)²`, and its consequence for the profile
variance of `f` on `Slice n m`:
`ProfileVariance(f) = (n³/m²) ∑_i ⟨f, ψ_i⟩² = (n²(n-m)/(m(n-1))) · ‖f^{=1}‖₂²`
(`profileVariance_eq_inner_products`, `profileVariance_eq_l2norm_degree1`).
-/

open Finset

namespace Slice
open Probability

open BigOperators Real Slice

variable {n m : ℕ}

/-! ## Profile Variance Formula -/

/-- Each `z_i²` occurs `n - 1` times in `∑_{p<q} (z_p² + z_q²)`. -/
lemma count_squares_in_upper_triangular (z : Fin n → ℝ) :
    ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z p) ^ 2 + (z q) ^ 2 else 0) =
      ((n : ℝ) - 1) * ∑ i : Fin n, (z i) ^ 2 := by
  -- Split into two sums: one for z_p² and one for z_q²
  have h_split : ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z p) ^ 2 + (z q) ^ 2 else 0) =
      ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z p) ^ 2 else 0) +
      ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z q) ^ 2 else 0) := by
    conv_lhs => rhs; ext p; rhs; ext q
    rw [← Finset.sum_add_distrib]
    congr 1
    ext p
    rw [← Finset.sum_add_distrib]
    congr 1
    ext q
    by_cases h : p < q <;> simp [h]
  rw [h_split]

  -- first sum: each `z_p²` is counted once for each `q > p`
  have h1 : ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z p) ^ 2 else 0) =
      ∑ p : Fin n, (z p) ^ 2 * (Finset.univ.filter (fun q => p < q)).card := by
    congr 1
    ext p
    have : ∑ q : Fin n, (if p < q then (z p) ^ 2 else 0) =
           ∑ q ∈ Finset.univ.filter (fun q => p < q), (z p) ^ 2 := by
      rw [← Finset.sum_filter]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    ring

  -- second sum: each `z_q²` is counted once for each `p < q`
  have h2 : ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z q) ^ 2 else 0) =
      ∑ q : Fin n, (z q) ^ 2 * (Finset.univ.filter (fun p => p < q)).card := by
    have h_swap : ∑ p : Fin n, ∑ q : Fin n, (if p < q then (z q) ^ 2 else 0) =
                  ∑ q : Fin n, ∑ p : Fin n, (if p < q then (z q) ^ 2 else 0) := by
      rw [Finset.sum_comm]
    rw [h_swap]
    congr 1
    ext q
    have : ∑ p : Fin n, (if p < q then (z q) ^ 2 else 0) =
           ∑ p ∈ Finset.univ.filter (fun p => p < q), (z q) ^ 2 := by
      rw [← Finset.sum_filter]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    ring

  rw [h1, h2]

  -- for each `i`, `#{q > i} + #{p < i} = n - 1`
  have h_card : ∀ i : Fin n,
      (Finset.univ.filter (fun q => i < q)).card + (Finset.univ.filter (fun p => p < i)).card = n - 1 := by
    intro i
    have h_total : (Finset.univ.filter (fun q => i < q)).card +
                   (Finset.univ.filter (fun p => p < i)).card + 1 = n := by
      have : Finset.univ = Finset.univ.filter (fun q => i < q) ∪
                           Finset.univ.filter (fun p => p < i) ∪ {i} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and]
        constructor
        · intro _
          by_cases h1 : i < x
          · left; left; exact h1
          · by_cases h2 : x < i
            · left; right; exact h2
            · right
              have : x.val = i.val := by omega
              exact Fin.ext this
        · intro _; trivial
      have h_disj1 : Disjoint (Finset.univ.filter (fun q => i < q)) (Finset.univ.filter (fun p => p < i)) := by
        simp only [Finset.disjoint_filter]
        intro x _ h1 h2
        exact absurd (Nat.lt_trans h2 h1) (Nat.lt_irrefl x.val)
      have h_disj2 : Disjoint (Finset.univ.filter (fun q => i < q)) {i} := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        exact Nat.lt_irrefl i.val h
      have h_disj3 : Disjoint (Finset.univ.filter (fun p => p < i)) {i} := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        exact Nat.lt_asymm h h
      have h_card_total : (Finset.univ.filter (fun q => i < q) ∪
                           Finset.univ.filter (fun p => p < i) ∪ {i}).card = n := by
        rw [← this]
        exact Fintype.card_fin n
      have h_union_disj : Disjoint (Finset.univ.filter (fun q => i < q) ∪ Finset.univ.filter (fun p => p < i)) {i} := by
        rw [Finset.disjoint_union_left]
        exact ⟨h_disj2, h_disj3⟩
      rw [Finset.card_union_of_disjoint h_union_disj] at h_card_total
      rw [Finset.card_union_of_disjoint h_disj1, Finset.card_singleton] at h_card_total
      omega
    omega

  have h_combine : ∑ i : Fin n, (z i) ^ 2 * (Finset.univ.filter (fun q => i < q)).card +
                   ∑ i : Fin n, (z i) ^ 2 * (Finset.univ.filter (fun p => p < i)).card =
                   ∑ i : Fin n, (z i) ^ 2 * ((Finset.univ.filter (fun q => i < q)).card +
                                             (Finset.univ.filter (fun p => p < i)).card) := by
    simp only [← Finset.sum_add_distrib, mul_add]
  rw [h_combine]

  have h_eq : ∑ i : Fin n, (z i) ^ 2 * ((Finset.univ.filter (fun q => i < q)).card +
                                         (Finset.univ.filter (fun p => p < i)).card) =
              ∑ i : Fin n, (z i) ^ 2 * (n - 1) := by
    congr 1
    ext i
    congr 1
    have h := h_card i
    have h_n_pos : 0 < n := i.pos
    have h_one_le_n : 1 ≤ n := h_n_pos
    rw [← Nat.cast_add, h, Nat.cast_sub h_one_le_n]
    simp
  rw [h_eq]

  rw [← Finset.sum_mul]
  ring

/-- The off-diagonal sum `∑_{i ≠ j} z_i z_j` is twice the upper-triangular sum
`∑_{p<q} z_p z_q`. -/
lemma off_diagonal_twice_upper (z : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then z i * z j else 0) =
      2 * ∑ p : Fin n, ∑ q : Fin n, (if p < q then z p * z q else 0) := by
  -- Split off-diagonal into upper (i < j) and lower (i > j) triangular parts
  have h_split : ∀ i j : Fin n,
      (if i ≠ j then z i * z j else 0) =
      (if i < j then z i * z j else 0) + (if i > j then z i * z j else 0) := by
    intros i j
    rcases lt_trichotomy i j with hij | heq | hji
    · -- Case: i < j
      rw [ite_eq_left (ne_of_lt hij), ite_eq_left hij, ite_eq_right (not_lt.mpr (le_of_lt hij))]
      ring
    · -- Case: i = j
      rw [heq]
      simp
    · -- Case: i > j
      rw [ite_eq_left (ne_of_gt hji), ite_eq_right (not_lt.mpr (le_of_lt hji)), ite_eq_left hji]
      ring
  simp_rw [h_split, Finset.sum_add_distrib]

  -- Show lower triangular = upper triangular by swapping indices
  have h_lower_eq_upper :
      ∑ i : Fin n, ∑ j : Fin n, (if i > j then z i * z j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then z i * z j else 0) := by
    trans (∑ j : Fin n, ∑ i : Fin n, (if i > j then z i * z j else 0))
    · rw [Finset.sum_comm]
    trans (∑ j : Fin n, ∑ i : Fin n, (if j < i then z i * z j else 0))
    · rfl
    trans (∑ j : Fin n, ∑ i : Fin n, (if j < i then z j * z i else 0))
    · congr 1
      ext j
      congr 1
      ext i
      by_cases h : j < i <;> simp [h, mul_comm]
    · rw [Finset.sum_comm]

  linarith

/--
The sum of pairwise squared differences:

  ∑_{p < q} (z_p - z_q)² = n·∑_i z_i² - (∑_i z_i)².

Proof: expand `(z_p - z_q)² = z_p² - 2z_p z_q + z_q²`; the squares contribute `(n-1)·∑_i z_i²`
(`count_squares_in_upper_triangular`), and `2∑_{p<q} z_p z_q = (∑_i z_i)² - ∑_i z_i²`
(`off_diagonal_twice_upper`).
-/
lemma sum_pairwise_diff_sq (z : Fin n → ℝ) :
    (∑ p : Fin n, ∑ q : Fin n, if p < q then (z p - z q) ^ 2 else 0) =
      (n : ℝ) * (∑ i : Fin n, (z i) ^ 2) - (∑ i : Fin n, z i) ^ 2 := by
  have h_expand : ∀ p q, (z p - z q) ^ 2 = (z p) ^ 2 - 2 * z p * z q + (z q) ^ 2 := by
    intros; ring
  simp_rw [h_expand]

  -- Separate into three terms
  conv_lhs => arg 2; ext p; arg 2; ext q
              rw [show (if p < q then (z p) ^ 2 - 2 * z p * z q + (z q) ^ 2 else 0) =
                  (if p < q then (z p) ^ 2 + (z q) ^ 2 else 0) - (if p < q then 2 * z p * z q else 0) by
                by_cases h : p < q <;> simp [h]; ring]
  simp only [Finset.sum_sub_distrib]

  -- Handle the squares: ∑_{p < q}(z_p² + z_q²) = (n-1)·∑z_i²
  have h1 := count_squares_in_upper_triangular z

  -- Handle the cross terms: 2·∑_{p < q} z_p·z_q = (∑z_i)² - ∑z_i²
  have h2 : 2 * ∑ p : Fin n, ∑ q : Fin n, (if p < q then z p * z q else 0) =
      (∑ i : Fin n, z i) ^ 2 - ∑ i : Fin n, (z i) ^ 2 := by
    have h_expand_square : (∑ i : Fin n, z i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, z i * z j := by
      rw [pow_two, Fintype.sum_mul_sum]
    rw [h_expand_square]
    -- Split into diagonal (i=j) and off-diagonal (i≠j)
    have h_split : ∑ i : Fin n, ∑ j : Fin n, z i * z j =
        ∑ i : Fin n, (z i) ^ 2 + ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then z i * z j else 0) := by
      have : ∀ i : Fin n, ∑ j : Fin n, z i * z j = (z i) ^ 2 + ∑ j : Fin n, (if i ≠ j then z i * z j else 0) := by
        intro i
        calc ∑ j : Fin n, z i * z j
            = z i * z i + ∑ j ∈ ({i} : Finset (Fin n))ᶜ, z i * z j := by
              rw [← Finset.sum_add_sum_compl ({i} : Finset (Fin n))]
              simp [Finset.sum_singleton]
          _ = (z i) ^ 2 + ∑ j : Fin n, (if i ≠ j then z i * z j else 0) := by
              congr 1
              · simp [pow_two]
              · rw [← Finset.sum_filter]
                congr 1
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_singleton]
                exact ne_comm
      simp_rw [this]
      rw [Finset.sum_add_distrib]
    rw [h_split]
    -- the off-diagonal part is twice the upper triangle
    rw [off_diagonal_twice_upper z]
    ring

  have h3 : ∑ p : Fin n, ∑ q : Fin n, (if p < q then 2 * z p * z q else 0) =
      2 * ∑ p : Fin n, ∑ q : Fin n, (if p < q then z p * z q else 0) := by
    have : ∀ p q : Fin n, (if p < q then 2 * z p * z q else 0) = 2 * (if p < q then z p * z q else 0) := by
      intros p q
      by_cases h : p < q <;> simp [h]; ring
    simp only [this, Finset.mul_sum]
  rw [h3, h1]

  -- (n-1)·∑z_i² - 2·∑_{p < q} z_p·z_q = n·∑z_i² - (∑z_i)²
  linarith [h2]

/--
Profile variance in terms of the inner products with the `ψ_i`: for `0 < m ≤ n`,

  ∑_{p < q} (α_p - α_q)² = (n³/m²) · ∑_i ⟨f, ψ_i⟩².

By `conditionalExpectation_eq_centered`, `α_i = (n/m)·⟨f, ψ_i⟩ + E[f]`, so `sum_pairwise_diff_sq`
gives `(n²/m²) · [n·∑_i ⟨f, ψ_i⟩² - (∑_i ⟨f, ψ_i⟩)²]`, and the second term vanishes because
`∑_i ψ_i ≡ 0`.
-/
lemma profileVariance_eq_inner_products (hm : 0 < m) (hmn : m ≤ n) (f : Slice n m → ℝ) :
    profileVariance f =
      ((n : ℝ) ^ 3 / (m : ℝ) ^ 2) * (∑ i : Fin n, (l2Inner f (centeredCoordIndicator (n := n) (m := m) i)) ^ 2) := by
  unfold profileVariance
  rw [sum_pairwise_diff_sq]

  -- α_i = (n/m)·⟨f, ψ_i⟩ + mean f
  simp_rw [conditionalExpectation_eq_centered hm hmn f]

  -- with `β_i = ⟨f, ψ_i⟩` and `μ = mean f`, `α_i = (n/m)·β_i + μ`
  set α := fun i => conditionalExpectation f i
  set β := fun i => l2Inner f (centeredCoordIndicator (n := n) (m := m) i)
  set μ := mean f

  -- `∑_i β_i = 0`, because `∑_i ψ_i ≡ 0`
  have h_sum_beta : ∑ i : Fin n, β i = 0 := by
    unfold β l2Inner avg
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have h_factor : ∑ S : Slice n m, ∑ i : Fin n, f S * centeredCoordIndicator i S =
        ∑ S : Slice n m, f S * (∑ i : Fin n, centeredCoordIndicator i S) := by
      congr 1; ext S
      rw [← Finset.mul_sum]
    rw [h_factor]
    simp only [sum_centeredCoordIndicator_eq_zero, mul_zero, Finset.sum_const_zero, zero_div]

  have h_expand : ∀ i, ((n:ℝ)/(m:ℝ) * β i + μ) ^ 2 =
      ((n:ℝ)/(m:ℝ))^2 * (β i)^2 + 2 * ((n:ℝ)/(m : ℝ)) * μ * β i + μ^2 := by
    intro i; ring

  conv_lhs =>
    arg 1; arg 2; arg 2; ext i
    rw [h_expand i]

  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

  have h_term1 : ∑ i : Fin n, ((n:ℝ)/(m:ℝ))^2 * (β i)^2 =
      ((n:ℝ)/(m:ℝ))^2 * ∑ i : Fin n, (β i)^2 := by
    rw [Finset.mul_sum]

  have h_term2 : ∑ i : Fin n, 2 * ((n:ℝ)/(m:ℝ)) * μ * β i = 0 := by
    calc ∑ i : Fin n, 2 * ((n:ℝ)/(m:ℝ)) * μ * β i
        = 2 * ((n:ℝ)/(m:ℝ)) * μ * (∑ i : Fin n, β i) := by rw [← Finset.mul_sum]
      _ = 2 * ((n:ℝ)/(m:ℝ)) * μ * 0 := by rw [h_sum_beta]
      _ = 0 := by ring

  have h_term3 : ∑ i : Fin n, μ^2 = (n:ℝ) * μ^2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

  rw [h_term1, h_term2, h_term3]
  simp only [add_zero]

  have h_sum_alpha : ∑ i : Fin n, ((n:ℝ)/(m:ℝ) * β i + μ) = (n:ℝ) * μ := by
    calc ∑ i : Fin n, ((n:ℝ)/(m:ℝ) * β i + μ)
        = (∑ i : Fin n, (n:ℝ)/(m:ℝ) * β i) + (∑ i : Fin n, μ) := by rw [Finset.sum_add_distrib]
      _ = (n:ℝ)/(m:ℝ) * (∑ i : Fin n, β i) + (∑ i : Fin n, μ) := by rw [← Finset.mul_sum]
      _ = (n:ℝ)/(m:ℝ) * 0 + (∑ i : Fin n, μ) := by rw [h_sum_beta]
      _ = 0 + (n:ℝ) * μ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ = (n:ℝ) * μ := by ring

  rw [h_sum_alpha]

  ring_nf
  rfl

/--
Profile variance in terms of the L² norm of the degree-1 component: for `1 < m < n`,

  ∑_{p < q} (α_p - α_q)² = (n²(n-m)/(m(n-1))) · ‖f^{=1}‖₂².

Since `⟨f, ψ_i⟩ = ⟨f^{=1}, ψ_i⟩` and `∑_i ⟨u, ψ_i⟩² = (m(n-m)/(n(n-1))) · ‖u‖₂²` for `u` in the
degree-1 space (`irreducibility_constant`), this follows from `profileVariance_eq_inner_products`:
`(n³/m²) · m(n-m)/(n(n-1)) = n²(n-m)/(m(n-1))`.
-/
lemma profileVariance_eq_l2norm_degree1 (hm : 1 < m) (hmn : m < n) (f : Slice n m → ℝ) :
    profileVariance f =
      ((n : ℝ) ^ 2 * (n - m : ℝ) / ((m : ℝ) * (n - 1 : ℝ))) * l2NormSq (f^{=1}) := by
  have h_profile : profileVariance f =
      ((n : ℝ) ^ 3 / (m : ℝ) ^ 2) * (∑ i : Fin n, (l2Inner f (centeredCoordIndicator i)) ^ 2) := by
    exact profileVariance_eq_inner_products (by omega : 0 < m) (by omega : m ≤ n) f

  -- `∑_i ⟨f, ψ_i⟩ = 0`, because `∑_i ψ_i ≡ 0`; then `⟨f, ψ_i⟩ = ⟨f^{=1}, ψ_i⟩` for every `i`
  have h_sum_inner_zero : ∑ i : Fin n, l2Inner f (centeredCoordIndicator i) = 0 := by
    unfold l2Inner avg
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have h_factor : ∑ S : Slice n m, ∑ i : Fin n, f S * centeredCoordIndicator i S =
        ∑ S : Slice n m, f S * (∑ i : Fin n, centeredCoordIndicator i S) := by
      congr 1; ext S
      rw [← Finset.mul_sum]
    rw [h_factor]
    simp only [sum_centeredCoordIndicator_eq_zero, mul_zero, Finset.sum_const_zero, zero_div]

  have h_inner_eq : ∀ i : Fin n, l2Inner f (centeredCoordIndicator i) =
                                   l2Inner (f^{=1}) (centeredCoordIndicator i) := by
    intro i
    -- Gram entries: `σ_sq = ⟨ψ_i, ψ_i⟩` and `τ = ⟨ψ_i, ψ_j⟩` for `i ≠ j`
    set σ_sq : ℝ := (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2
    set τ : ℝ := -(m : ℝ) * (n - m : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))
    set coeff := (n : ℝ) * (n - 1 : ℝ) / ((m : ℝ) * (n - m : ℝ))

    -- `coeff · (σ_sq - τ) = 1`
    have h_coeff_cancel : coeff * (σ_sq - τ) = 1 := by
      have hn : (n : ℝ) ≠ 0 := by simp; omega
      have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
      have h_nmr : (n - m : ℝ) ≠ 0 := by
        have h : m < n := hmn
        have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt h)).symm
        rw [this]
        simp
        omega
      have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
        have h1 : 1 < n := by omega
        have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
        linarith
      unfold σ_sq τ coeff
      field_simp [hn, hm_pos, h_nmr, h_nm1]
      ring

    unfold degree1Projection
    -- `f^{=1} = ∑_j c_j ψ_j` with `c_j = coeff · ⟨f, ψ_j⟩` and `∑_j c_j = 0`
    set c_i_def := fun j => coeff * l2Inner f (centeredCoordIndicator j)

    have h_f1_rep : ∀ S, (f^{=1}) S = ∑ j : Fin n, c_i_def j * centeredCoordIndicator j S := by
      intro S
      unfold degree1Projection
      simp only [c_i_def, coeff]
      rw [Finset.mul_sum]
      congr 1
      ext j
      ring

    have h_c_sum : ∑ j : Fin n, c_i_def j = 0 := by
      unfold c_i_def
      rw [← Finset.mul_sum]
      rw [h_sum_inner_zero]
      ring

    have h_formula := span_centeredCoord_inner_formula hm hmn c_i_def (f^{=1}) h_c_sum h_f1_rep i
    -- `⟨f^{=1}, ψ_i⟩ = coeff · ⟨f, ψ_i⟩ · (σ² - τ) = ⟨f, ψ_i⟩`

    suffices l2Inner f (centeredCoordIndicator i) = l2Inner (f^{=1}) (centeredCoordIndicator i) by exact this

    rw [h_formula]
    unfold c_i_def
    have h_C_eq : (m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) = σ_sq - τ := by
      simp only [σ_sq, τ]
      have hn : (n : ℝ) ≠ 0 := by simp; omega
      have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
        have h1 : 1 < n := by omega
        have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
        linarith
      field_simp [hn, h_nm1]
      ring
    rw [h_C_eq]
    conv_rhs => rw [mul_comm coeff, mul_assoc]
    rw [h_coeff_cancel]
    ring

  -- hence `∑_i ⟨f, ψ_i⟩² = ∑_i ⟨f^{=1}, ψ_i⟩²`
  have h_sum_eq : ∑ i : Fin n, (l2Inner f (centeredCoordIndicator i)) ^ 2 =
                  ∑ i : Fin n, (l2Inner (f^{=1}) (centeredCoordIndicator i)) ^ 2 := by
    congr 1
    ext i
    rw [h_inner_eq i]

  -- `irreducibility_constant` for `f^{=1}`
  have h_irrep : ∑ i : Fin n, (l2Inner (f^{=1}) (centeredCoordIndicator i)) ^ 2 =
      ((m : ℝ) * (n - m : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) * l2NormSq (f^{=1}) := by
    apply irreducibility_constant hm hmn (f^{=1})
    exact degree1_in_span f

  rw [h_profile, h_sum_eq, h_irrep]
  -- remaining: `(n³/m²) · m(n-m)/(n(n-1)) = n²(n-m)/(m(n-1))`
  have hn : (n : ℝ) ≠ 0 := by simp; omega
  have hm_pos : (m : ℝ) ≠ 0 := by simp; omega
  have h_nmr : (n - m : ℝ) ≠ 0 := by
    have h : m < n := hmn
    have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt h)).symm
    rw [this]
    simp
    omega
  have h_nm1 : (n - 1 : ℝ) ≠ 0 := by
    have h1 : 1 < n := by omega
    have h2 : 1 < (n : ℝ) := by exact_mod_cast h1
    linarith
  field_simp [hn, hm_pos, h_nmr, h_nm1]

end Slice
