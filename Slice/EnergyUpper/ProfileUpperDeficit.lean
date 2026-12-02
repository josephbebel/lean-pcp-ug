import Slice.EnergyUpper.ApproxBound
import Slice.Profile.VectorInequality

/-!
# Energy upper bound via coordinate deficits

`energy_profile_upper_deficit`: for `1 < r < n` and `g : Slice n r → [0, 1]`,
`energy g ≤ (n - 1) / (n (n - r)²) · n · ∑ᵢ (1 - αᵢ)` with `αᵢ = conditionalMean g i`. The proof
passes from the indicator case `energy_indicator_deficit_bound` to bounded functions through
level-set approximation and convexity of the energy.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real Slice

variable {n r : ℕ}

/--
Energy upper bound for bounded functions in terms of the deficits `1 - αᵢ`.

For `1 < r < n` and `g : Slice n r → [0, 1]`, with `αᵢ = conditionalMean g i` and the full-slice
constant `C_full = (n - 1)/(n (n - r)²)`,

  `energy g ≤ C_full · n · ∑ᵢ (1 - αᵢ)`.

The bound cannot be derived from `energy g ≤ C_full * profileVariance g`, which is false for
general bounded `g`: a function with nonzero components of degree `≥ 2` and no degree-1
component has `profileVariance = 0` but positive energy.

Proof:
1. `energy_indicator_deficit_bound` gives the bound for every indicator.
2. Approximate `g` by the average `g_m` of `m` level-set indicators (`dyadicApprox`).
3. Convexity of energy: `energy(g_m) ≤ (1/m) * ∑_k energy(indicator(U_k))`.
4. Apply `energy_indicator_deficit_bound` to each indicator; the deficits average to those of
   `g_m`.
5. Let `m → ∞`, using `energy_approx_bound` and `conditionalExpectation_dyadicApprox_error`.
-/
lemma _root_.Slice.UniqueTester.energy_profile_upper_deficit
    (hr : 1 < r) (hrn : r < n)
    (g : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1) :
    energy g ≤ ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * n *
    (∑ i : Fin n, (1 - conditionalMean g i)) := by
  -- Replace `conditionalMean` by `conditionalExpectation`
  have h_cond_eq : ∀ i, conditionalMean g i = conditionalExpectation g i := by
    intro i
    exact conditionalMean_eq_conditionalExpectation (by omega : 0 < r) (by omega : r ≤ n) g i

  conv_rhs => arg 2; arg 2; ext i; rw [h_cond_eq i]

  let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))
  show energy g ≤ C_full * n * ∑ i, (1 - conditionalExpectation g i)

  have h_profile_bound : profileVariance g ≤ n * ∑ i, (1 - conditionalExpectation g i) := by
    unfold profileVariance
    -- The conditional expectations lie in `[0, 1]`
    have h_ce_bounds : ∀ i, 0 ≤ conditionalExpectation g i ∧ conditionalExpectation g i ≤ 1 := by
      intro i
      constructor
      · -- `0 ≤ αᵢ`
        unfold conditionalExpectation avgOn
        classical
        set U := (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)
        by_cases h_empty : U.card = 0
        · simp [h_empty]
        · simp only [h_empty, dite_false]
          apply div_nonneg
          · apply Finset.sum_nonneg
            intro S _
            exact (h_bounded S).1
          · simp only [Nat.cast_nonneg]
      · -- `αᵢ ≤ 1`
        unfold conditionalExpectation avgOn
        classical
        set U := (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)
        by_cases h_empty : U.card = 0
        · simp [h_empty]
        · simp only [h_empty, dite_false]
          have h_sum_le : U.sum g ≤ U.sum (fun _ => (1 : ℝ)) := by
            apply Finset.sum_le_sum
            intro S _
            exact (h_bounded S).2
          rw [Finset.sum_const] at h_sum_le
          have h_card_pos : 0 < U.card := by omega
          have h_cast_pos : 0 < (U.card : ℝ) := by exact_mod_cast h_card_pos
          have h_div : U.sum g / (U.card : ℝ) ≤ 1 := by
            rw [div_le_one h_cast_pos]
            simp only [nsmul_eq_mul, mul_one] at h_sum_le
            exact h_sum_le
          exact h_div
    exact pairwise_diff_sq_le_n_sum_one_minus (fun i => conditionalExpectation g i) h_ce_bounds


  have hr' : 0 < r := by omega
  have hr_le_n : r ≤ n := le_of_lt hrn

  -- For every `m > 0`, `energy g_m ≤ C_full · n · ∑ᵢ (1 - αᵢ(g_m))`
  have h_approx_bound : ∀ m : ℕ, 0 < m →
      energy (dyadicApprox g m) ≤ C_full * n * ∑ i, (1 - conditionalExpectation (dyadicApprox g m) i) := by
    intro m hm


    -- `energy_indicator_deficit_bound` for each level-set indicator
    have h_indicator_bounds : ∀ k ∈ Finset.range m,
        energy (indicator (levelSet g (k + 1) m)) ≤
          C_full * n * ∑ i, (1 - conditionalExpectation (indicator (levelSet g (k + 1) m)) i) := by
      intro k _
      exact energy_indicator_deficit_bound hr hrn (levelSet g (k + 1) m)

    -- Convexity of energy: `energy((1/m) ∑_k 1_{U_k}) ≤ (1/m) ∑_k energy(1_{U_k})`




    -- The level-set indicators, indexed by `Fin m`
    let fk : Fin m → (Slice n r → ℝ) := fun k => indicator (levelSet g (k.val + 1) m)

    -- `g_m` is the average of the level-set indicators
    have h_dyadic_fin : ∀ S, dyadicApprox g m S = (1 / (m : ℝ)) * ∑ k : Fin m, fk k S := by
      intro S
      rw [dyadicApprox_eq_indicator_sum]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => indicator (levelSet g (i + 1) m) S) m]

    have h_dyadic_eq : dyadicApprox g m = fun S => (1 / (m : ℝ)) * ∑ k : Fin m, fk k S := by
      ext S; exact h_dyadic_fin S

    -- Convexity of energy (`energy_avg_le_avg_energy`)
    have h_energy_convex : energy (dyadicApprox g m) ≤ (1 / (m : ℝ)) * ∑ k : Fin m, energy (fk k) := by
      rw [h_dyadic_eq]
      exact energy_avg_le_avg_energy hr' hrn m hm fk

    -- The indicator bound for each `k`
    have h_sum_bound : ∑ k : Fin m, energy (fk k) ≤
        ∑ k : Fin m, (C_full * n * ∑ i, (1 - conditionalExpectation (fk k) i)) := by
      apply Finset.sum_le_sum
      intro k _
      simp only [fk]
      exact h_indicator_bounds k.val (Finset.mem_range.mpr k.isLt)

    -- Combine the two bounds
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h_step3 : energy (dyadicApprox g m) ≤
        (1 / (m : ℝ)) * ∑ k : Fin m, (C_full * n * ∑ i, (1 - conditionalExpectation (fk k) i)) := by
      calc energy (dyadicApprox g m)
          ≤ (1 / (m : ℝ)) * ∑ k : Fin m, energy (fk k) := h_energy_convex
        _ ≤ (1 / (m : ℝ)) * ∑ k : Fin m, (C_full * n * ∑ i, (1 - conditionalExpectation (fk k) i)) := by
            apply mul_le_mul_of_nonneg_left h_sum_bound
            exact div_nonneg zero_le_one (le_of_lt hm_pos)

    -- Factor out `C_full · n` and swap the sums over `k` and `i`
    have h_factor : (1 / (m : ℝ)) * ∑ k : Fin m, (C_full * n * ∑ i, (1 - conditionalExpectation (fk k) i)) =
        C_full * n * ∑ i : Fin n, (1 / (m : ℝ)) * ∑ k : Fin m, (1 - conditionalExpectation (fk k) i) := by
      have h1 : (1 / (m : ℝ)) * ∑ k : Fin m, (C_full * n * ∑ i, (1 - conditionalExpectation (fk k) i)) =
          C_full * n * ((1 / (m : ℝ)) * ∑ k : Fin m, ∑ i, (1 - conditionalExpectation (fk k) i)) := by
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum]
        ring
      rw [h1]
      congr 1
      have h2 : ∑ k : Fin m, ∑ i : Fin n, (1 - conditionalExpectation (fk k) i) =
          ∑ i : Fin n, ∑ k : Fin m, (1 - conditionalExpectation (fk k) i) := Finset.sum_comm
      rw [h2, Finset.mul_sum]

    -- Linearity: `(1/m) ∑_k (1 - αᵢᵏ) = 1 - (1/m) ∑_k αᵢᵏ`
    have h_linear : ∀ i : Fin n,
        (1 / (m : ℝ)) * ∑ k : Fin m, (1 - conditionalExpectation (fk k) i) =
        1 - (1 / (m : ℝ)) * ∑ k : Fin m, conditionalExpectation (fk k) i := by
      intro i
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      rw [Finset.mul_sum]
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      field_simp

    -- `(1/m) ∑_k αᵢᵏ = αᵢ(g_m)` (`conditionalExpectation_avg`)
    have h_cond_avg : ∀ i : Fin n,
        (1 / (m : ℝ)) * ∑ k : Fin m, conditionalExpectation (fk k) i =
        conditionalExpectation (dyadicApprox g m) i := by
      intro i
      rw [h_dyadic_eq]
      rw [← conditionalExpectation_avg m hm fk i]

    have h_final_step : C_full * n * ∑ i : Fin n, (1 / (m : ℝ)) * ∑ k : Fin m, (1 - conditionalExpectation (fk k) i) =
        C_full * n * ∑ i : Fin n, (1 - conditionalExpectation (dyadicApprox g m) i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [h_linear i, h_cond_avg i]

    calc energy (dyadicApprox g m)
        ≤ (1 / (m : ℝ)) * ∑ k : Fin m, (C_full * n * ∑ i, (1 - conditionalExpectation (fk k) i)) := h_step3
      _ = C_full * n * ∑ i : Fin n, (1 / (m : ℝ)) * ∑ k : Fin m, (1 - conditionalExpectation (fk k) i) := h_factor
      _ = C_full * n * ∑ i : Fin n, (1 - conditionalExpectation (dyadicApprox g m) i) := h_final_step

  -- Limit `m → ∞`

  -- `|∑ᵢ (1 - αᵢ(g_m)) - ∑ᵢ (1 - αᵢ)| ≤ n/m`
  have h_rhs_error : ∀ m : ℕ, 0 < m →
      |∑ i : Fin n, (1 - conditionalExpectation (dyadicApprox g m) i) -
       ∑ i : Fin n, (1 - conditionalExpectation g i)| ≤ n / (m : ℝ) := by
    intro m hm
    -- `|∑ᵢ (αᵢ - αᵢ(g_m))| ≤ ∑ᵢ |αᵢ - αᵢ(g_m)| ≤ n/m`
    calc |∑ i : Fin n, (1 - conditionalExpectation (dyadicApprox g m) i) -
          ∑ i : Fin n, (1 - conditionalExpectation g i)|
        = |∑ i : Fin n, ((1 - conditionalExpectation (dyadicApprox g m) i) -
                         (1 - conditionalExpectation g i))| := by
          congr 1; rw [← Finset.sum_sub_distrib]
      _ = |∑ i : Fin n, (conditionalExpectation g i - conditionalExpectation (dyadicApprox g m) i)| := by
          congr 1; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i : Fin n, |conditionalExpectation g i - conditionalExpectation (dyadicApprox g m) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |conditionalExpectation (dyadicApprox g m) i - conditionalExpectation g i| := by
          apply Finset.sum_congr rfl; intro i _; rw [abs_sub_comm]
      _ ≤ ∑ _i : Fin n, (1 / (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          exact conditionalExpectation_dyadicApprox_error g h_bounded m hm i
      _ = n / (m : ℝ) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring


  have hm_pos_real : ∀ m : ℕ, 0 < m → (0 : ℝ) < m := fun m hm => Nat.cast_pos.mpr hm
  have hC_full_nonneg : 0 ≤ C_full := by
    simp only [C_full]
    apply div_nonneg
    · have hn_gt_1 : n > 1 := by omega
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hn_gt_1
      linarith
    · apply mul_nonneg
      · exact Nat.cast_nonneg n
      · exact sq_nonneg _

  -- Suppose `energy g > RHS`; a large `m` gives a contradiction

  by_contra h_neg
  push Not at h_neg
  set RHS := C_full * n * ∑ i, (1 - conditionalExpectation g i) with hRHS_def

  -- `δ = (energy g - RHS)/2 > 0`
  have hδ_pos : 0 < (energy g - RHS) / 2 := by linarith
  set δ := (energy g - RHS) / 2 with hδ_def

  -- For every `m > 0`, `energy g ≤ RHS + (C_full n² + 2)/m`, from
  -- `energy g ≤ energy g_m + 2/m ≤ RHS_m + 2/m ≤ RHS + C_full n²/m + 2/m`



















  have h_combined : ∀ m : ℕ, 0 < m →
      energy g ≤ RHS + (C_full * n * n + 2) / m := by
    intro m hm
    have h1 := h_approx_bound m hm

    set RHS_m := C_full * n * ∑ i, (1 - conditionalExpectation (dyadicApprox g m) i)

    -- `RHS_m ≤ RHS + C_full n²/m`
    have h_rhs_bound : RHS_m ≤ RHS + C_full * n * n / m := by
      have h_err := h_rhs_error m hm
      have h_diff : RHS_m - RHS =
          C_full * n * (∑ i, (1 - conditionalExpectation (dyadicApprox g m) i) -
                        ∑ i, (1 - conditionalExpectation g i)) := by
        simp only [RHS_m, RHS]
        ring
      have h_abs : |RHS_m - RHS| ≤ C_full * n * (n / m) := by
        rw [h_diff, abs_mul, abs_mul]
        have hC_abs : |C_full| = C_full := abs_of_nonneg hC_full_nonneg
        have hn_abs : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
        rw [hC_abs, hn_abs]
        apply mul_le_mul_of_nonneg_left h_err
        exact mul_nonneg hC_full_nonneg (Nat.cast_nonneg n)
      have h_le : RHS_m - RHS ≤ |RHS_m - RHS| := le_abs_self _
      calc RHS_m = RHS + (RHS_m - RHS) := by ring
        _ ≤ RHS + |RHS_m - RHS| := by linarith
        _ ≤ RHS + C_full * n * (n / m) := by linarith [h_abs]
        _ = RHS + C_full * n * n / m := by ring

    -- Energy approximation: `energy g ≤ energy g_m + 2/m`






    have h_energy_approx : energy g ≤ energy (dyadicApprox g m) + 2 / m := by
      -- `energy_approx_bound` with `ε = 1/m`
      have hm_pos' := hm_pos_real m hm
      have hε : (0 : ℝ) ≤ 1 / m := div_nonneg zero_le_one (le_of_lt hm_pos')

      -- `0 ≤ g_m ≤ 1`
      have h_gm_bounded : ∀ S, 0 ≤ dyadicApprox g m S ∧ dyadicApprox g m S ≤ 1 := by
        intro S
        constructor
        · -- `g_m ≥ 0`: it is `1/m` times a nonnegative sum
          unfold dyadicApprox levelSet
          apply mul_nonneg
          · exact div_nonneg zero_le_one (Nat.cast_nonneg m)
          · apply Finset.sum_nonneg
            intro k _
            split_ifs <;> linarith
        · -- `g_m ≤ 1`: it is `1/m` times a sum of at most `m` ones
          unfold dyadicApprox levelSet
          have h_sum_le : ∑ k ∈ Finset.range m,
              (if k + 1 ≤ m ∧ S ∈ Finset.filter (fun S => g S ≥ ↑(k + 1) / ↑m) Finset.univ then 1 else 0) ≤
              (m : ℝ) := by
            calc ∑ k ∈ Finset.range m, _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
                   apply Finset.sum_le_sum
                   intro k _
                   split_ifs <;> linarith
              _ = (Finset.range m).card := by simp [Finset.sum_const]
              _ = m := by simp [Finset.card_range]
          calc 1 / (m : ℝ) * ∑ k ∈ Finset.range m, _ ≤ 1 / m * m := by
                apply mul_le_mul_of_nonneg_left h_sum_le
                exact div_nonneg zero_le_one (Nat.cast_nonneg m)
            _ = 1 := by field_simp

      -- `|g - g_m| ≤ 1/m`
      have h_approx : ∀ S, |g S - dyadicApprox g m S| ≤ 1 / m := by
        intro S
        rw [abs_sub_comm]
        exact dyadicApprox_error g m hm h_bounded S

      -- Apply `energy_approx_bound`
      have h_lipschitz := energy_approx_bound hr' hrn g (dyadicApprox g m) h_bounded h_gm_bounded
        (1 / m) hε h_approx
      have h_abs_bound : energy g - energy (dyadicApprox g m) ≤
          |energy g - energy (dyadicApprox g m)| := le_abs_self _
      calc energy g
          = energy (dyadicApprox g m) + (energy g - energy (dyadicApprox g m)) := by ring
        _ ≤ energy (dyadicApprox g m) + |energy g - energy (dyadicApprox g m)| := by linarith [h_abs_bound]
        _ ≤ energy (dyadicApprox g m) + 2 * (1 / m) := by linarith [h_lipschitz]
        _ = energy (dyadicApprox g m) + 2 / m := by ring

    calc energy g
        ≤ energy (dyadicApprox g m) + 2 / m := h_energy_approx
      _ ≤ RHS_m + 2 / m := by linarith [h1]
      _ ≤ RHS + C_full * n * n / m + 2 / m := by linarith [h_rhs_bound]
      _ = RHS + (C_full * n * n + 2) / m := by ring

  -- Choose `m` with `(C_full n² + 2)/m < energy g - RHS` (Archimedean property)


  have h_gap : 0 < energy g - RHS := by linarith

  -- The constant in the bound
  let C_bound := C_full * n * n + 2



  have h_exists_m : ∃ m : ℕ, 0 < m ∧ C_bound / m < energy g - RHS := by
    -- Archimedean property
    have h_arch := exists_nat_gt (C_bound / (energy g - RHS))
    obtain ⟨m, hm⟩ := h_arch
    use m + 1
    constructor
    · omega
    · have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm1_pos' : (0 : ℝ) < ((m : ℝ) + 1) := by linarith
      rw [div_lt_iff₀ hm1_pos]
      have h_bound_from_arch : C_bound / (energy g - RHS) < (m : ℝ) + 1 := by
        calc C_bound / (energy g - RHS) < m := hm
          _ < (m : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ h_gap] at h_bound_from_arch
      rw [mul_comm] at h_bound_from_arch
      simp only [Nat.cast_add, Nat.cast_one] at *
      linarith

  obtain ⟨m, hm_pos, hm_bound⟩ := h_exists_m

  have h_final := h_combined m hm_pos

  have : energy g < energy g := by linarith
  exact lt_irrefl _ this
end
end Slice
