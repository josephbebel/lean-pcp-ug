import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Basic
import Slice.EnergyUpper
open scoped Slice.Markov
open Finset
/-!
# Spectral properties of the Johnson walk

Basic spectral facts about the Markov operator `P` of the Johnson walk on the slice `Slice n r`,
and variance identities for indicator functions.

## Main results

- `markovOp_preserves_constants`: `P` fixes constant functions, so `1` is an eigenvalue
  (`markovOp_largest_eigenvalue`).
- `markovOp_eigenvalues_le_one`: every eigenvalue of `P` is at most `1`.
- `variance_mean_zero`: a mean-zero function has variance `E[f²]`.
- `indicator_variance_formula`: an indicator with mean `μ` has variance `μ(1-μ)`.
- `mean_var_le_deficit_sum`: for an indicator, `μ(1-μ) ≤ (1/n) ∑_i (1 - α_i)`, where `α_i` is the
  conditional expectation given `i ∈ S`.

## Energy versus variance

The inequality `energy f ≤ variance f` fails in general. For `n = 3`, `r = 1` the Johnson graph is
`K_3`; for `f = 1_{{0}}`, `energy f = 1/3` while `variance f = (1/3)(2/3) = 2/9`. This happens
because the Johnson walk has negative eigenvalues: the degree-`d` eigenvalue
`λ_d = 1 - d(n-d+1)/(r(n-r))` (`lambdaDeg`) is negative when `d(n-d+1) > r(n-r)`.
-/

namespace Slice
open Probability Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ}

section MarkovProperties

/-- For `0 < r < n`, the Markov operator fixes every constant function: `P(c) = c`. Equivalently,
the uniform distribution is stationary for the Johnson walk. -/
lemma markovOp_preserves_constants (hr : 0 < r) (hrn : r < n) (c : ℝ) :
    markovOp (fun _ : Slice n r => c) = fun _ => c := by
  ext S
  simp only [markovOp_def]
  -- `P(c) = (1/(r(n-r))) ∑_{neighbors} c = c`
  have h_card : (transitions S).card = r * (n - r) := card_transitions S

  -- Sum of constant over transitions is just c * card
  have h_sum : ∑ ab ∈ (transitions S).attach,
      (fun _ : Slice n r => c) (step S ab.1.1 ab.1.2 ab.2) = c * (transitions S).card := by
    simp only
    rw [Finset.sum_const]
    simp only [Finset.card_attach, nsmul_eq_mul]
    ring

  rw [h_sum, h_card]
  simp only [Nat.cast_mul]
  -- Unify the casts: ↑(n - r) = ↑n - ↑r
  simp only [Nat.cast_sub hrn.le]
  have h_pos : (r : ℝ) * ((n : ℝ) - (r : ℝ)) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (ne_of_gt hr)
    · have h_sub : n - r > 0 := Nat.sub_pos_of_lt hrn
      have : (n : ℝ) - (r : ℝ) = ((n - r : ℕ) : ℝ) := by simp [Nat.cast_sub hrn.le]
      rw [this]
      exact Nat.cast_ne_zero.mpr (ne_of_gt h_sub)
  calc ((r : ℝ) * ((n : ℝ) - (r : ℝ)))⁻¹ * (c * ((r : ℝ) * ((n : ℝ) - (r : ℝ))))
      = ((r : ℝ) * ((n : ℝ) - (r : ℝ)))⁻¹ * ((r : ℝ) * ((n : ℝ) - (r : ℝ))) * c := by ring
    _ = 1 * c := by rw [inv_mul_cancel₀ h_pos]
    _ = c := by ring

/-- For `0 < r < n`, `1` is an eigenvalue of the Markov operator: the constant function `1` is a
nonzero fixed point. -/
lemma markovOp_largest_eigenvalue (hr : 0 < r) (hrn : r < n) :
    ∃ (f : Slice n r → ℝ), f ≠ 0 ∧ markovOp f = f := by
  use fun _ => 1
  constructor
  · intro h
    -- The slice is nonempty since `r ≤ n`.
    have h_nonempty : Fintype.card (Slice n r) > 0 := by
      rw [Slice.card]
      exact Nat.choose_pos hrn.le
    have h_exists : ∃ S : Slice n r, True := by
      by_contra h_none
      push Not at h_none
      have h_empty : IsEmpty (Slice n r) := ⟨fun S => (h_none S).elim⟩
      have : Fintype.card (Slice n r) = 0 := Fintype.card_eq_zero_iff.mpr h_empty
      omega
    obtain ⟨S, _⟩ := h_exists
    have : (fun _ : Slice n r => (1 : ℝ)) S = 0 := congr_fun h S
    simp at this
  · exact markovOp_preserves_constants hr hrn 1

/-- For `0 < r < n`, every eigenvalue of the Markov operator is at most `1`: if `P f = λ f` with
`f ≠ 0`, then `λ ≤ 1`. By the Dirichlet identity `E(f) = ⟨f, f - Pf⟩` the energy is
`(1 - λ) ‖f‖²`, and the energy is nonnegative. -/
lemma markovOp_eigenvalues_le_one (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (lam : ℝ) (h_eigen : markovOp f = fun S => lam * f S)
    (h_nonzero : f ≠ 0) : lam ≤ 1 := by
  -- Dirichlet identity: `energy f = ⟨f, f - P f⟩`
  have h_dirichlet : energy f = l2Inner f (fun S => f S - P f S) :=
    dirichlet_identity hr hrn f

  have h_expand : l2Inner f (fun S => f S - P f S) = l2NormSq f - l2Inner f (P f) := by
    unfold l2Inner l2NormSq avg
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_div]
    rfl

  have h_inner_eigen : l2Inner f (P f) = lam * l2NormSq f := by
    have h_eq : ∀ S, f S * P f S = lam * (f S * f S) := by
      intro S
      have : P f S = lam * f S := congr_fun h_eigen S
      rw [this]; ring
    calc l2Inner f (P f)
        = avg (fun S => f S * P f S) := rfl
      _ = avg (fun S => lam * (f S * f S)) := by congr 1; ext S; exact h_eq S
      _ = lam * avg (fun S => f S * f S) := by
          unfold avg
          rw [← Finset.mul_sum, mul_div_assoc]
      _ = lam * l2NormSq f := rfl

  -- `energy f = (1 - lam) ‖f‖²`
  have h_energy_eq : energy f = (1 - lam) * l2NormSq f := by
    rw [h_dirichlet, h_expand, h_inner_eigen]
    ring

  have h_energy_nonneg : 0 ≤ energy f := energy_nonneg hr hrn f

  have h_norm_pos : 0 < l2NormSq f := by
    unfold l2NormSq l2Inner avg
    have h_exists : ∃ S : Slice n r, f S ≠ 0 := by
      by_contra h_all_zero
      push Not at h_all_zero
      have : f = 0 := funext h_all_zero
      exact h_nonzero this
    obtain ⟨S₀, hS₀⟩ := h_exists
    have h_term_pos : 0 < f S₀ * f S₀ := by
      have : f S₀ * f S₀ = (f S₀)^2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero hS₀
    have h_sum_pos : 0 < ∑ S : Slice n r, f S * f S := by
      have h_nonneg : ∀ S, 0 ≤ f S * f S := fun S => mul_self_nonneg (f S)
      have h_subset : {S₀} ⊆ Finset.univ := Finset.subset_univ _
      calc ∑ S : Slice n r, f S * f S
          = ∑ S ∈ Finset.univ, f S * f S := by rfl
        _ ≥ ∑ S ∈ ({S₀} : Finset (Slice n r)), f S * f S := by
            apply Finset.sum_le_sum_of_subset_of_nonneg h_subset
            intro S _ _
            exact h_nonneg S
        _ = f S₀ * f S₀ := by simp
        _ > 0 := h_term_pos
    have h_card_pos : 0 < (Fintype.card (Slice n r) : ℝ) := by
      have h_card_nat : 0 < Fintype.card (Slice n r) := card_slice_pos hrn.le
      exact Nat.cast_pos.mpr h_card_nat
    exact div_pos h_sum_pos h_card_pos

  have h_factor_nonneg : 0 ≤ (1 - lam) := by
    rw [h_energy_eq] at h_energy_nonneg
    rw [mul_comm] at h_energy_nonneg
    exact nonneg_of_mul_nonneg_right h_energy_nonneg h_norm_pos

  linarith

end MarkovProperties

section VarianceHelpers

/-- For a function with `E[f] = 0`, the variance equals the second moment `E[f²]`. -/
lemma variance_mean_zero (f : Slice n r → ℝ) (h_mean : avg f = 0) :
    variance f = l2NormSq f := by
  unfold variance l2NormSq l2Inner
  unfold mean
  rw [h_mean]
  simp

end VarianceHelpers

section IndicatorBounds

/-- An indicator function `1_U` with mean `μ` has variance `μ(1 - μ)`, the Bernoulli variance. -/
lemma indicator_variance_formula
    (U : Finset (Slice n r)) :
    variance (indicator U) = mean (indicator U) * (1 - mean (indicator U)) := by
  unfold variance mean
  -- `1_U² = 1_U`, so `Var = E[1_U] - E[1_U]² = μ(1 - μ)`.
  classical
  have h_sq : ∀ S, (indicator U S)^2 = indicator U S := by
    intro S
    unfold indicator
    by_cases h : S ∈ U <;> simp [h]

  have h_avg_sq : avg (fun S => (indicator U S)^2) = avg (indicator U) := by
    unfold avg
    simp only [h_sq]

  unfold l2NormSq l2Inner
  rw [← h_avg_sq]
  ring_nf

/-- For `0 < r < n` and an indicator `1_U` with mean `μ`, `μ(1 - μ) ≤ (1/n) ∑_i (1 - α_i)`, where
`α_i = E[1_U | i ∈ S]` is the conditional expectation. The profile sum identity
`∑_i α_i = n μ` (`profile_sum_threshold`) makes the right side `1 - μ`, and `μ ≤ 1`. -/
lemma mean_var_le_deficit_sum (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let μ := mean (indicator U)
    let α := fun i => conditionalExpectation (indicator U) i
    μ * (1 - μ) ≤ (1 / n : ℝ) * ∑ i, (1 - α i) := by
  intro μ α

  have h_sum_alpha : ∑ i : Fin n, α i = n * μ :=
    profile_sum_threshold hr hrn U

  have h_deficit_sum : ∑ i : Fin n, (1 - α i) = n - n * μ := by
    have : ∑ i : Fin n, (1 - α i) = ∑ i : Fin n, (1 : ℝ) - ∑ i : Fin n, α i := by
      simp only [Finset.sum_sub_distrib]
    rw [this, h_sum_alpha]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

  -- The right side is `(1/n) · n(1-μ) = 1-μ`.
  have h_rhs : (1 / n : ℝ) * ∑ i : Fin n, (1 - α i) = 1 - μ := by
    rw [h_deficit_sum]
    have hn_pos : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      exact Nat.cast_ne_zero.mpr (ne_of_gt this)
    field_simp

  rw [h_rhs]

  -- `0 ≤ μ ≤ 1` for an indicator mean
  have h_mean_nonneg : 0 ≤ μ := by
    show 0 ≤ mean (indicator U)
    unfold mean avg indicator
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro S _
      by_cases hS : S ∈ U <;> simp [hS]
    · exact Nat.cast_nonneg _

  have h_mean_le_one : μ ≤ 1 := by
    show mean (indicator U) ≤ 1
    unfold mean avg
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      have := card_slice_pos hrn.le
      exact Nat.cast_pos.mpr this
    rw [div_le_one h_card_pos]
    have h_indicator_le_one : ∀ S, indicator U S ≤ 1 := by
      intro S
      unfold indicator
      by_cases hS : S ∈ U <;> simp [hS]
    calc ∑ S : Slice n r, indicator U S
        ≤ ∑ _S : Slice n r, (1 : ℝ) := Finset.sum_le_sum (fun S _ => h_indicator_le_one S)
      _ = Fintype.card (Slice n r) := by simp

  nlinarith [sq_nonneg (1 - μ)]

end IndicatorBounds

end Slice
