import Probability.Average.Basic
import Slice.CoordIndicator
import Slice.Card
import Slice.Lp.L2Inner

/-!
# Means and covariances of coordinate indicators on the slice

For the coordinate indicator `x_i` on `Slice n m` and its centered version `ψ_i = x_i - m/n`:
`E[x_i] = m/n`, `E[ψ_i] = 0`, `Var[x_i] = ‖ψ_i‖₂² = m(n-m)/n²`, and the off-diagonal inner
products `⟨ψ_k, ψ_i⟩`, `k ≠ i`, do not depend on `k`.
-/

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ}


/--
The expectation of a coordinate indicator is the density `m/n`: `E[x_i] = Pr[i ∈ S] = m/n`.

The proof counts: `C(n-1, m-1)` slices contain `i` (`card_slices_containing`), and
`n · C(n-1, m-1) = C(n, m) · m` (`Probability.choose_mul_eq_of_pos`).
-/
lemma mean_coordIndicator (hm : 0 < m) (hmn : m ≤ n) (i : Fin n) :
    mean (coordIndicator (n := n) (m := m) i) = (m : ℝ) / (n : ℝ) := by
  unfold mean coordIndicator Probability.avg
  -- `C(n-1, m-1)` slices contain `i`
  have h_count : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.val)).card
      = Nat.choose (n - 1) (m - 1) := by
    exact card_slices_containing hm i
  have h_sum : ∑ S : Slice n m, (if i ∈ S.val then (1 : ℝ) else 0) =
      ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.val)).card := by
    simp only [Finset.sum_boole]
  rw [h_sum, h_count]
  rw [Slice.card]
  -- `n · C(n-1, m-1) = C(n, m) · m`
  have h_pos_n : 0 < n := Nat.lt_of_lt_of_le hm hmn
  have h_identity := Probability.choose_mul_eq_of_pos h_pos_n hm
  have h_cast : (n : ℝ) * (Nat.choose (n - 1) (m - 1) : ℝ) =
      (Nat.choose n m : ℝ) * (m : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, h_identity]
  have h_nonzero_n : (n : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]
    omega
  have h_nonzero_choose : (Nat.choose n m : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)
  field_simp [h_nonzero_n, h_nonzero_choose] at h_cast ⊢
  linarith

/-- Centered coordinate indicators have mean zero: `E[ψ_i] = E[x_i] - m/n = 0`. -/
lemma mean_centeredCoordIndicator (hm : 0 < m) (hmn : m ≤ n) (i : Fin n) :
    mean (centeredCoordIndicator (n := n) (m := m) i) = 0 := by
  unfold centeredCoordIndicator mean Probability.avg
  have h_expand : (∑ S : Slice n m, (coordIndicator i S - (m : ℝ) / (n : ℝ))) / (Fintype.card (Slice n m) : ℝ) =
      (∑ S : Slice n m, coordIndicator i S) / (Fintype.card (Slice n m) : ℝ) - (m : ℝ) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h_card_pos : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
      simp [Nat.cast_eq_zero]
      exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
    field_simp [h_card_pos]
  rw [h_expand]
  have h_mean := mean_coordIndicator hm hmn i
  unfold mean Probability.avg at h_mean
  change (∑ S : Slice n m, coordIndicator i S) / (Fintype.card (Slice n m) : ℝ) -
    (m : ℝ) / (n : ℝ) = 0
  rw [h_mean]
  ring


/-! ## Covariance Structure of Centered Indicators -/

/--
Variance of a coordinate indicator: `Var[x_i] = m(n-m)/n²` for `0 < m < n`.

Since `x_i² = x_i`, `Var[x_i] = E[x_i] - E[x_i]² = m/n - (m/n)²`.
-/
lemma variance_coordIndicator (hm : 0 < m) (hmn : m < n) (i : Fin n) :
    variance (coordIndicator (n := n) (m := m) i) = (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2 := by
  unfold variance l2NormSq l2Inner mean Probability.avg
  -- `x_i² = x_i`
  have h_eq : (∑ S : Slice n m, coordIndicator (n := n) (m := m) i S * coordIndicator (n := n) (m := m) i S) =
              (∑ S : Slice n m, coordIndicator (n := n) (m := m) i S) := by
    congr 1
    ext S
    unfold coordIndicator
    by_cases h : i ∈ S.val <;> simp [h]
  rw [h_eq]
  have h_mean := mean_coordIndicator hm (le_of_lt hmn) i
  unfold mean Probability.avg at h_mean
  rw [h_mean]
  field_simp

/--
The squared L² norm of a centered coordinate indicator: `‖ψ_i‖₂² = m(n-m)/n²` for `0 < m < n`.

Expanding, `E[(x_i - m/n)²] = E[x_i] - 2(m/n)E[x_i] + (m/n)² = m/n - (m/n)²`, using
`x_i² = x_i` and `mean_coordIndicator`.
-/
lemma l2NormSq_centeredCoordIndicator (hm : 0 < m) (hmn : m < n) (i : Fin n) :
    l2NormSq (centeredCoordIndicator (n := n) (m := m) i) = (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2 := by
  unfold l2NormSq centeredCoordIndicator l2Inner Probability.avg coordIndicator

  set s := ∑ S : Slice n m, (if i ∈ S.val then (1:ℝ) else 0) with hs
  set c := (Fintype.card (Slice n m) : ℝ) with hc
  set μ := (m : ℝ) / (n : ℝ) with hμ

  -- `x_i² = x_i`
  have h_sq : ∑ S : Slice n m, (if i ∈ S.val then (1:ℝ) else 0) * (if i ∈ S.val then (1:ℝ) else 0) = s := by
    simp only [hs]
    congr 1
    funext x
    by_cases h : i ∈ x.val <;> simp [h]

  have h_mean : s / c = μ := mean_coordIndicator hm (le_of_lt hmn) i

  calc (∑ S : Slice n m, ((if i ∈ S.val then 1 else 0) - μ) * ((if i ∈ S.val then 1 else 0) - μ)) / c
      = (∑ S : Slice n m, ((if i ∈ S.val then 1 else 0) * (if i ∈ S.val then 1 else 0) -
                           2*μ*(if i ∈ S.val then 1 else 0) + μ^2)) / c := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = (s - 2*μ*s + c*μ^2) / c := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h_sq, ← Finset.mul_sum, ← hs,
            Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
    _ = s/c - 2*μ*(s/c) + μ^2 := by
        have : c ≠ 0 := by
          simp [Nat.cast_eq_zero, hc]
          exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
        field_simp [this]
    _ = μ - 2*μ*μ + μ^2 := by rw [h_mean]
    _ = μ - μ^2 := by ring
    _ = (m : ℝ) * (n - m : ℝ) / (n : ℝ) ^ 2 := by
        have hn : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
        rw [hμ]
        field_simp [hn]

/--
The off-diagonal inner products of centered coordinate indicators do not depend on the
coordinate: for `1 < m`, `k ≠ i` and `j ≠ i`, `⟨ψ_k, ψ_i⟩ = ⟨ψ_j, ψ_i⟩`.

After expanding the products, both sides involve `E[x_a x_i]` for `a ≠ i`, which equals
`C(n-2, m-2) / C(n, m)` (`card_slices_containing_pair`), and `E[x_a] = C(n-1, m-1) / C(n, m)`.
-/
lemma l2Inner_centeredCoordIndicator_symmetry (hm : 1 < m)
    (i j k : Fin n) (hk : k ≠ i) (hj : j ≠ i) :
    l2Inner (centeredCoordIndicator (n := n) (m := m) k) (centeredCoordIndicator (n := n) (m := m) i) =
    l2Inner (centeredCoordIndicator (n := n) (m := m) j) (centeredCoordIndicator (n := n) (m := m) i) := by

  unfold l2Inner centeredCoordIndicator coordIndicator Probability.avg

  -- `(x_a - m/n)(x_i - m/n) = x_a x_i - (m/n) x_a - (m/n) x_i + (m/n)²`
  have expand_k : ∀ S : Slice n m,
      ((if k ∈ S.val then (1 : ℝ) else 0) - (m : ℝ) / (n : ℝ)) *
      ((if i ∈ S.val then (1 : ℝ) else 0) - (m : ℝ) / (n : ℝ)) =
      (if k ∈ S.val then (1 : ℝ) else 0) * (if i ∈ S.val then (1 : ℝ) else 0) -
      (m : ℝ) / (n : ℝ) * (if k ∈ S.val then (1 : ℝ) else 0) -
      (m : ℝ) / (n : ℝ) * (if i ∈ S.val then (1 : ℝ) else 0) +
      (m : ℝ) / (n : ℝ) * ((m : ℝ) / (n : ℝ)) := by
    intro S; ring

  have expand_j : ∀ S : Slice n m,
      ((if j ∈ S.val then (1 : ℝ) else 0) - (m : ℝ) / (n : ℝ)) *
      ((if i ∈ S.val then (1 : ℝ) else 0) - (m : ℝ) / (n : ℝ)) =
      (if j ∈ S.val then (1 : ℝ) else 0) * (if i ∈ S.val then (1 : ℝ) else 0) -
      (m : ℝ) / (n : ℝ) * (if j ∈ S.val then (1 : ℝ) else 0) -
      (m : ℝ) / (n : ℝ) * (if i ∈ S.val then (1 : ℝ) else 0) +
      (m : ℝ) / (n : ℝ) * ((m : ℝ) / (n : ℝ)) := by
    intro S; ring

  simp_rw [expand_k, expand_j]

  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

  -- `E[x_k x_i] = E[x_j x_i]`: both equal `C(n-2, m-2) / C(n, m)`
  congr 1

  have prod_k_eq : ∀ S : Slice n m,
      (if k ∈ S.val then (1 : ℝ) else 0) * (if i ∈ S.val then (1 : ℝ) else 0) =
      if k ∈ S.val ∧ i ∈ S.val then (1 : ℝ) else 0 := by
    intro S
    by_cases hk : k ∈ S.val <;> by_cases hi : i ∈ S.val <;> simp [hk, hi]

  have prod_j_eq : ∀ S : Slice n m,
      (if j ∈ S.val then (1 : ℝ) else 0) * (if i ∈ S.val then (1 : ℝ) else 0) =
      if j ∈ S.val ∧ i ∈ S.val then (1 : ℝ) else 0 := by
    intro S
    by_cases hjm : j ∈ S.val <;> by_cases hi : i ∈ S.val <;> simp [hjm, hi]

  simp_rw [prod_k_eq, prod_j_eq]

  have count_k : ∑ S : Slice n m, (if k ∈ S.val ∧ i ∈ S.val then (1 : ℝ) else 0) =
      ((Finset.univ : Finset (Slice n m)).filter (fun S => k ∈ S.val ∧ i ∈ S.val)).card := by
    simp only [Finset.sum_boole]

  have count_j : ∑ S : Slice n m, (if j ∈ S.val ∧ i ∈ S.val then (1 : ℝ) else 0) =
      ((Finset.univ : Finset (Slice n m)).filter (fun S => j ∈ S.val ∧ i ∈ S.val)).card := by
    simp only [Finset.sum_boole]

  rw [count_k, count_j]

  rw [card_slices_containing_pair hm k i hk]
  rw [card_slices_containing_pair hm j i hj]

  -- the linear terms: `∑_S x_a(S) = C(n-1, m-1)` for every `a`
  congr 1
  have h_m_pos : 0 < m := by omega
  have sum_k_eq : ∑ x : Slice n m, (if k ∈ x.val then (1 : ℝ) else 0) =
      (Nat.choose (n - 1) (m - 1) : ℝ) := by
    have h1 : ∑ x : Slice n m, (if k ∈ x.val then (1 : ℝ) else 0) =
        ((Finset.univ : Finset (Slice n m)).filter (fun S => k ∈ S.val)).card := by
      simp only [Finset.sum_boole]
    rw [h1, card_slices_containing h_m_pos k]

  have sum_j_eq : ∑ x : Slice n m, (if j ∈ x.val then (1 : ℝ) else 0) =
      (Nat.choose (n - 1) (m - 1) : ℝ) := by
    have h1 : ∑ x : Slice n m, (if j ∈ x.val then (1 : ℝ) else 0) =
        ((Finset.univ : Finset (Slice n m)).filter (fun S => j ∈ S.val)).card := by
      simp only [Finset.sum_boole]
    rw [h1, card_slices_containing h_m_pos j]


  conv_lhs => arg 1; arg 2; rw [← Finset.mul_sum]
  conv_rhs => arg 1; arg 2; rw [← Finset.mul_sum]

  rw [sum_k_eq, sum_j_eq]
end Slice
