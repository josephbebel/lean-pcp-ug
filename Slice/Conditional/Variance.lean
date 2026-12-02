import Mathlib.Data.Nat.Cast.Order.Ring
import Slice.Conditional.Mean
import Slice.Probability
import Slice.Walk

/-!
# Conditional variance bounds

For `g` valued in `[0,1]` and a conditioning event,
`Var(g | event) ≤ E[g | event](1 - E[g | event])` (`conditionalVariance_bound`), with its two
instances for the events `i ∈ S` and `i ∉ S`, and the sum of the conditional means given `i ∉ S`.
-/

namespace Slice


/--
For `g` valued in `[0,1]`, `g(S)² ≤ g(S)` for every slice `S`, since `x² = x·x ≤ x·1 = x` for
`x ∈ [0,1]`.
-/
lemma sq_le_self_of_bounded_01 {n r : ℕ} (g : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1) :
    ∀ S, (g S)^2 ≤ g S := by
  intro S
  obtain ⟨h_nonneg, h_le_one⟩ := h_bounded S
  calc (g S)^2 = g S * g S := sq (g S)
       _ ≤ g S * 1 := mul_le_mul_of_nonneg_left h_le_one h_nonneg
       _ = g S := mul_one (g S)

/-- The fraction `θ = r/n` is nonzero when `0 < r < n`. -/
lemma theta_ne_zero {n r : ℕ} (hr : 0 < r) (hrn : r < n) : (r : ℝ) / (n : ℝ) ≠ 0 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (Nat.zero_lt_of_lt hr) hrn)
  exact div_ne_zero (ne_of_gt hr_pos) (ne_of_gt hn_pos)

/-- The fraction `1 - θ = (n-r)/n` is nonzero when `0 < r < n`. -/
lemma one_minus_theta_ne_zero {n r : ℕ} (hr : 0 < r) (hrn : r < n) : ((n - r) : ℝ) / (n : ℝ) ≠ 0 := by
  have h_n_sub_r_pos : (0 : ℝ) < (n - r) := by
    exact sub_pos.mpr (Nat.cast_lt.mpr hrn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (Nat.zero_lt_of_lt hr) hrn)
  exact div_ne_zero (ne_of_gt h_n_sub_r_pos) (ne_of_gt hn_pos)


/-- A conditioning event on the slice: a decidable predicate together with its probability
`prob = 𝔼[1_{event}]`, which is required to be nonzero. `conditionalProblem_in` and
`conditionalProblem_out` are the events `i ∈ S` and `i ∉ S`.
-/
structure ConditionalVarianceProblem (n r : ℕ) where
  /-- The predicate defining the conditioning event. -/
  indicator : Slice n r → Prop
  /-- Decidability of the predicate. -/
  [indicator_decidable : DecidablePred indicator]
  /-- The probability of the event. -/
  prob : ℝ
  /-- `prob` is the average of the indicator of the event. -/
  prob_correct : Probability.avg (fun S => if indicator S then (1:ℝ) else 0) = prob
  /-- The event has nonzero probability. -/
  prob_ne_zero : prob ≠ 0

/--
**Conditional variance bound** for functions valued in `[0,1]`.

For `r < n`, `g` with values in `[0,1]` and a conditioning event of nonzero probability,
  `Var(g | event) ≤ 𝔼[g | event] · (1 - 𝔼[g | event])`,
where conditional expectations are averages of `g · 1_{event}` divided by the probability. The
proof uses `x² ≤ x` on `[0,1]` and `Var(X) = 𝔼[X²] - 𝔼[X]²`, so
`Var(X) ≤ 𝔼[X] - 𝔼[X]² = 𝔼[X](1 - 𝔼[X])`.

The events `i ∈ S` and `i ∉ S` are the instances `conditionalProblem_in` and
`conditionalProblem_out`.
-/
lemma conditionalVariance_bound {n r : ℕ}
    (hrn : r < n) (g : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (problem : ConditionalVarianceProblem n r)
    [DecidablePred problem.indicator] :
    let cond_mean := Probability.avg (fun S => if problem.indicator S then g S else 0) / problem.prob
    let cond_var := Probability.avg (fun S => if problem.indicator S then (g S - cond_mean)^2 else 0) / problem.prob
    cond_var ≤ cond_mean * (1 - cond_mean) := by
  intro cond_mean cond_var

  -- For any x ∈ [0,1], we have x² ≤ x
  have h_sq_le := sq_le_self_of_bounded_01 g h_bounded

  let E_g_sq := Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0) / problem.prob

  -- `𝔼[g² | event] ≤ 𝔼[g | event]`.
  have h_E_g_sq_le_mean : E_g_sq ≤ cond_mean := by
    have h_nonempty : Nonempty (Slice n r) := by
      have h_pos := card_slice_pos (le_of_lt hrn)
      exact Fintype.card_pos_iff.mp h_pos
    have h_denom_pos : (0 : ℝ) ≤ problem.prob := by
      rw [← problem.prob_correct]
      apply Probability.avg_nonneg
      intro S
      by_cases h : problem.indicator S <;> simp [h]
    apply div_le_div_of_nonneg_right _ h_denom_pos
    unfold Probability.avg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro S _
    by_cases h : problem.indicator S
    · simp [h]
      exact h_sq_le S
    · simp [h]

  -- `Var(g | event) = 𝔼[g² | event] - 𝔼[g | event]²`.
  have h_var_expand : cond_var = E_g_sq - cond_mean^2 := by
    have h_prob := problem.prob_correct

    have h_g : Probability.avg (fun S => if problem.indicator S then g S else 0) = problem.prob * cond_mean := by
      unfold cond_mean
      field_simp [problem.prob_ne_zero]

    -- Expand `(g - 𝔼[g | event])²` pointwise.
    have h_expand : ∀ S : Slice n r,
        (if problem.indicator S then (g S - cond_mean)^2 else 0)
        = (if problem.indicator S then (g S)^2 else 0)
          - 2 * cond_mean * (if problem.indicator S then g S else 0)
          + cond_mean^2 * (if problem.indicator S then 1 else 0) := by
      intro S
      by_cases h : problem.indicator S
      · simp only [h, ↓reduceIte]
        rw [sub_sq]
        ring
      · simp only [h, ↓reduceIte]
        ring

    have h_num : Probability.avg (fun S => if problem.indicator S then (g S - cond_mean)^2 else 0)
                = Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
                  - 2 * cond_mean * Probability.avg (fun S => if problem.indicator S then g S else 0)
                  + cond_mean^2 * Probability.avg (fun S => if problem.indicator S then 1 else 0) := by
      simp only [Probability.avg]
      conv_lhs =>
        arg 1
        arg 2
        ext S
        rw [h_expand S]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
        norm_cast
        rw [Fintype.card_finset_len, Fintype.card_fin]
        exact Nat.choose_pos (le_of_lt hrn)
      field_simp [ne_of_gt h_card_pos]

    calc cond_var
      = Probability.avg (fun S => if problem.indicator S then (g S - cond_mean)^2 else 0) / problem.prob := rfl
      _ = (Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
           - 2 * cond_mean * Probability.avg (fun S => if problem.indicator S then g S else 0)
           + cond_mean^2 * Probability.avg (fun S => if problem.indicator S then 1 else 0)) / problem.prob := by
        rw [h_num]
      _ = (Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
           - cond_mean^2 * problem.prob) / problem.prob := by
        congr 1
        calc Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
               - 2 * cond_mean * Probability.avg (fun S => if problem.indicator S then g S else 0)
               + cond_mean^2 * Probability.avg (fun S => if problem.indicator S then 1 else 0)
             = Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
               - 2 * cond_mean * (problem.prob * cond_mean)
               + cond_mean^2 * Probability.avg (fun S => if problem.indicator S then 1 else 0) := by rw [h_g]
           _ = Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
               - 2 * cond_mean * (problem.prob * cond_mean)
               + cond_mean^2 * problem.prob := by
               congr 2
               convert h_prob
           _ = Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0)
               - cond_mean^2 * problem.prob := by ring
      _ = Probability.avg (fun S => if problem.indicator S then (g S)^2 else 0) / problem.prob
           - (cond_mean^2 * problem.prob) / problem.prob := by
        rw [sub_div]
      _ = E_g_sq - cond_mean^2 := by
        congr 1
        rw [mul_div_cancel_right₀]
        exact problem.prob_ne_zero

  -- Conclude from `𝔼[g² | event] ≤ 𝔼[g | event]`.
  calc cond_var = E_g_sq - cond_mean^2 := h_var_expand
       _ ≤ cond_mean - cond_mean^2 := by linarith [h_E_g_sq_le_mean]
       _ = cond_mean * (1 - cond_mean) := by ring

/-- The conditioning event `i ∈ S`, of probability `r/n`, for `0 < r < n`. -/
noncomputable def conditionalProblem_in (hr : 0 < r) (hrn : r < n) (i : Fin n) :
    ConditionalVarianceProblem n r where
  indicator := fun S => i ∈ S.val
  prob := r / n
  prob_correct := prob_coord_present hr (le_of_lt hrn) i
  prob_ne_zero := theta_ne_zero hr hrn

/-- The conditioning event `i ∉ S`, of probability `(n - r)/n`, for `0 < r < n`. -/
noncomputable def conditionalProblem_out (hr : 0 < r) (hrn : r < n) (i : Fin n) :
    ConditionalVarianceProblem n r where
  indicator := fun S => i ∉ S.val
  prob := (n - r) / n
  prob_correct := by
    -- `𝔼[1_{i ∉ S}] = 1 - r/n`, from `prob_coord_present`.
    have h_complement : ∀ S : Slice n r,
        (if i ∈ S.val then (1 : ℝ) else 0) + (if i ∉ S.val then (1 : ℝ) else 0) = 1 := by
      intro S
      by_cases h : i ∈ S.val <;> simp [h]
    have h_avg_split :
        Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0)
        + Probability.avg (fun S : Slice n r => if i ∉ S.val then (1 : ℝ) else 0) = 1 := by
      simp only [Probability.avg]
      rw [← add_div, ← Finset.sum_add_distrib]
      have h_sum_eq : ∑ S : Slice n r, ((if i ∈ S.val then (1 : ℝ) else 0) + (if i ∉ S.val then (1 : ℝ) else 0))
                     = ∑ S : Slice n r, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro S _
        exact h_complement S
      rw [h_sum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
        norm_cast
        rw [Fintype.card_finset_len, Fintype.card_fin]
        exact Nat.choose_pos (le_of_lt hrn)
      field_simp [ne_of_gt h_card_pos]
    have h_prob_in := prob_coord_present hr (le_of_lt hrn) i
    calc Probability.avg (fun S : Slice n r => if i ∉ S.val then (1 : ℝ) else 0)
         = 1 - Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0) := by linarith [h_avg_split]
       _ = 1 - (r : ℝ) / n := by rw [h_prob_in]
       _ = ((n - r) : ℝ) / n := by
           have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (Nat.zero_lt_of_lt hr) hrn)
           field_simp [ne_of_gt hn_pos]
  prob_ne_zero := one_minus_theta_ne_zero hr hrn

set_option maxHeartbeats 800000
/--
**Conditional variance bound when the coordinate is present.**

For `0 < r < n` and `g` with values in `[0,1]`, the conditional variance given `i ∈ S` satisfies
  `Var(g | i ∈ S) ≤ αᵢ (1 - αᵢ)`,
where `αᵢ = conditionalMean g i`. This is `conditionalVariance_bound` for
`conditionalProblem_in`.
-/
lemma conditionalVariance_bound_in {n r : ℕ}
    (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (i : Fin n) :
    let α_i := conditionalMean g i
    let Var_in := Probability.avg (fun S : Slice n r => if i ∈ S.val then (g S - α_i)^2 else 0) / (r / n)
    Var_in ≤ α_i * (1 - α_i) := by
  let problem := conditionalProblem_in hr hrn i
  have h_prob_ne : (r : ℝ) / n ≠ 0 := theta_ne_zero hr hrn

  have h_unified := @conditionalVariance_bound n r hrn g h_bounded problem
    (fun S => Finset.decidableMem i S.val)

  simp only [conditionalMean, h_prob_ne, ↓reduceIte]
  exact h_unified

/--
**Conditional variance bound when the coordinate is absent.**

For `0 < r < n` and `g` with values in `[0,1]`, the conditional variance given `i ∉ S` satisfies
  `Var(g | i ∉ S) ≤ βᵢ (1 - βᵢ)`,
where `βᵢ = 𝔼[g · 1_{i ∉ S}] / ((n - r)/n)` is the conditional mean given `i ∉ S`. This is
`conditionalVariance_bound` for `conditionalProblem_out`.
-/
lemma conditionalVariance_bound_out
    (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1)
    (i : Fin n) :
    let β_i := Probability.avg (fun S : Slice n r => if i ∉ S.val then g S else 0) / ((n - r) / n)
    let Var_out := Probability.avg (fun S : Slice n r => if i ∉ S.val then (g S - β_i)^2 else 0) / ((n - r) / n)
    Var_out ≤ β_i * (1 - β_i) := by
  let problem := conditionalProblem_out hr hrn i

  have h_unified := @conditionalVariance_bound n r hrn g h_bounded problem
    (fun S => @instDecidableNot (i ∈ S.val) (Finset.decidableMem i S.val))

  exact h_unified

/-- For `0 < r < n`, the conditional means `βᵢ = 𝔼[g · 1_{i ∉ S}] / ((n - r)/n)` given `i ∉ S`
sum to `n · 𝔼[g]`. This is the analogue of `sum_conditionalMean` for the complementary event. -/
lemma sum_conditionalMeanOut (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ) :
    (∑ i : Fin n, Probability.avg (fun S => if i ∉ S.val then g S else 0) / ((n - r) / n)) = n * Probability.avg g := by
  have hn : 0 < n := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnr_pos : (0 : ℝ) < n - r := by
    exact sub_pos.mpr (Nat.cast_lt.mpr hrn)
  have h_denom : (n - r : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero hnr_pos.ne' hn_pos.ne'

  -- For each slice, `∑_i 1_{i ∉ S} = n - r`.
  have h_key : (∑ i : Fin n, Probability.avg (fun S => if i ∉ S.val then g S else 0)) = (n - r) * Probability.avg g := by
    unfold Probability.avg
    have h_total_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      apply Nat.cast_pos.mpr
      rw [Fintype.card_pos_iff]
      refine ⟨⟨Finset.image (Fin.castLE (Nat.le_of_lt hrn)) (Finset.univ : Finset (Fin r)), ?_⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.le_of_lt hrn))]
      simp [Fintype.card_fin]
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have h_inner : ∀ S : Slice n r, (∑ i : Fin n, if i ∉ S.val then g S else 0) = g S * (n - r) := by
      intro S
      have h_count : (∑ i : Fin n, if i ∉ S.val then (1 : ℝ) else 0) = n - r := by
        rw [Finset.sum_boole]
        have h_eq : (Finset.univ.filter fun i => i ∉ S.val) = S.valᶜ := by
          ext i
          simp [Finset.mem_compl, Finset.mem_filter]
        rw [h_eq, Finset.card_compl, S.property, Fintype.card_fin]
        rw [Nat.cast_sub (Nat.le_of_lt hrn)]
      calc (∑ i : Fin n, if i ∉ S.val then g S else 0)
          = (∑ i : Fin n, (if i ∉ S.val then 1 else 0) * g S) := by
            congr 1; ext i; by_cases hi : i ∉ S.val <;> simp [hi]
        _ = (∑ i : Fin n, if i ∉ S.val then 1 else 0) * g S := by rw [← Finset.sum_mul]
        _ = (n - r) * g S := by rw [h_count]
        _ = g S * (n - r) := mul_comm _ _
    simp only [h_inner]
    rw [← Finset.sum_mul, mul_comm, mul_div_assoc]

  calc (∑ i : Fin n, Probability.avg (fun S => if i ∉ S.val then g S else 0) / ((n - r) / n))
      = ∑ i : Fin n, Probability.avg (fun S => if i ∉ S.val then g S else 0) * (n / (n - r)) := by
        congr 1; ext i
        rw [div_eq_mul_inv, inv_div, mul_comm]
    _ = (∑ i : Fin n, Probability.avg (fun S => if i ∉ S.val then g S else 0)) * (n / (n - r)) := by
        rw [← Finset.sum_mul]
    _ = (n - r) * Probability.avg g * (n / (n - r)) := by rw [h_key]
    _ = (n - r) * (n / (n - r)) * Probability.avg g := by ring
    _ = n * Probability.avg g := by field_simp [hnr_pos.ne']
end Slice
