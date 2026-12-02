import Slice.Conditional.Mean
import Slice.Probability
import Slice.Walk
import Slice.Block

/-!
# Conditional means of indicators

For the indicator of a family `U`, the conditional mean `α_i` is the fraction of slices containing
`i` that lie in `U`. This file proves its nonnegativity, the block-sum identity
`sum_condMean_block_to_setsum`, the averaging identity `(1/n) ∑ i, α_i = μ`, and the existence of a
coordinate with `α_i ≥ μ`.
-/

namespace Slice


/--
For `0 < r ≤ n` and the indicator of a family `U`, the conditional mean is a ratio of
cardinalities: `αᵢ = |{S ∈ U : i ∈ S}| / |{S : i ∈ S}|`, the fraction of slices containing `i`
that belong to `U`.
-/
lemma conditionalMean_indicator (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
    conditionalMean (indicator U) i =
      (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) /
      (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) := by
  -- The numerator counts the `S ∈ U` with `i ∈ S`; the denominator `𝔼[1_{i ∈ S}] = r/n` is
  -- `|{S : i ∈ S}| / |Ω|` (`prob_coord_present`).

  have hn := Fin.pos i
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_denom := r_div_n_ne_zero hr hn

  rw [conditionalMean_eq_of_denom_ne_zero _ _ h_denom]
  unfold Probability.avg indicator

  -- Simplify the numerator: count sets where i∈S and S∈U
  have h_num : (∑ S : Slice n r, if i ∈ S.val then (if S ∈ U then 1 else 0) else 0) =
      (Finset.card (Finset.filter (fun S => i ∈ S.val) U) : ℝ) := by
    trans (∑ S : Slice n r, if i ∈ S.val ∧ S ∈ U then (1 : ℝ) else 0)
    · apply Finset.sum_congr rfl
      intro S _
      by_cases hi : i ∈ S.val <;> by_cases hU : S ∈ U <;> simp [hi, hU]
    rw [Finset.sum_boole]
    have h_filter_eq : Finset.filter (fun S => i ∈ S.val ∧ S ∈ U) Finset.univ = Finset.filter (fun S => i ∈ S.val) U := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [h_filter_eq]

  rw [h_num]

  -- `𝔼[1_{i ∈ S}] = r/n` (`prob_coord_present`).
  have h_prob := prob_coord_present hr hrn i
  unfold Probability.avg at h_prob

  -- Convert sum of indicators to cardinality
  have h_denom_sum : (∑ S : Slice n r, if i ∈ S.val then (1 : ℝ) else 0) =
      (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) := by
    rw [Finset.sum_boole]

  have h_total_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    apply Nat.cast_pos.mpr
    rw [Fintype.card_pos_iff]
    -- `Slice n r` is nonempty for `r ≤ n`: take the first `r` elements.
    refine ⟨⟨Finset.image (Fin.castLE hrn) (Finset.univ : Finset (Fin r)), ?_⟩⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn)]
    simp [Fintype.card_fin]

  rw [h_denom_sum] at h_prob

  -- `|{S : i ∈ S}| = (r/n) · |Ω|`.
  have h_card_eq : (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) Finset.univ) : ℝ) =
      (r / n) * (Fintype.card (Slice n r) : ℝ) := by
    field_simp [h_total_pos.ne'] at h_prob ⊢
    exact h_prob

  field_simp [h_denom, h_total_pos.ne']
  rw [h_card_eq]
  field_simp [hr_pos.ne', hn_pos.ne', h_total_pos.ne']

/--
**Nonnegativity of the conditional mean of an indicator.** For `0 < r ≤ n`,
`αᵢ = 𝔼[1_U | i ∈ S] ≥ 0`, as an average of values in `[0, 1]`.
-/
lemma conditionalMean_indicator_nonneg (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
    0 ≤ conditionalMean (indicator U) i := by
  simp only [conditionalMean]
  split_ifs with hdenom
  · linarith
  · apply div_nonneg
    · have : Nonempty (Slice n r) := by
        refine ⟨⟨Finset.image (Fin.castLE hrn) (Finset.univ : Finset (Fin r)), ?_⟩⟩
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn)]
        simp [Fintype.card_fin]
      apply Probability.avg_nonneg
      intro S
      by_cases hmem : i ∈ S.val
      · simp [hmem, indicator]
        by_cases hU : S ∈ U <;> simp [hU]
      · simp [hmem]
    · have hn : 0 < n := Fin.pos i
      apply le_of_lt
      apply div_pos
      · exact Nat.cast_pos.mpr hr
      · exact Nat.cast_pos.mpr hn

/--
The sum of the conditional means of `1_U` over a block. For `0 < r < n` and the block
`A_m = {0, …, m-1}` of the first `m ≤ n` coordinates,
`∑_{i < m} αᵢ = (n/r) · 𝔼[1_U(S) · |S ∩ A_m|]`,
using `αᵢ = 𝔼[1_U · 1_{i∈S}] · (n/r)` and `∑_{i < m} 1_{i ∈ S} = |S ∩ A_m|`.
-/
lemma sum_condMean_block_to_setsum
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (m : ℕ) (hm : m ≤ n) :
    let A_m := block n m hm
    (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) =
      (n : ℝ) / r * Probability.avg (fun S : Slice n r =>
        (indicator U S) * ((S.val ∩ A_m).card : ℝ)) := by
  classical
  intro A_m

  -- Each coordinate lies in a uniform slice with probability `r/n`.
  have p_coord : ∀ i : Fin n,
      Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0) = (r : ℝ) / n := by
    intro i
    exact prob_coord_present hr (Nat.le_of_lt hrn) i

  conv_lhs =>
    arg 2
    ext i
    rw [conditionalMean_wellDefined hr (indicator U) (Fin.castLE hm i)]

  -- With `αᵢ = (n/r) · 𝔼[1_U · 1_{i∈S}]`, it remains to show
  -- `∑_{i < m} 𝔼[1_U · 1_{i∈S}] = 𝔼[1_U · |S ∩ A_m|]`.

  unfold Probability.avg

  -- For fixed `S`, `∑_{i < m} 1_{i ∈ S} = |S ∩ A_m|`.
  have h_count : ∀ S : Slice n r,
      (∑ i : Fin m, if Fin.castLE hm i ∈ S.val then (1 : ℝ) else 0) =
      ((S.val ∩ A_m).card : ℝ) := by
    intro S

    rw [Finset.sum_boole]
    congr 1

    -- `i ↦ Fin.castLE hm i` is a bijection from `{i : Fin m | i ∈ S}` onto `S ∩ A_m`.
    apply Finset.card_bij (fun i _ => Fin.castLE hm i)

    · intro i hi
      simp [Finset.mem_filter] at hi
      simp [A_m, block, Finset.mem_inter, Finset.mem_image]
      exact hi

    · intros i _ j _ h_eq
      exact Fin.castLE_injective hm h_eq

    · intro x hx
      simp [A_m, block, Finset.mem_inter, Finset.mem_image] at hx
      obtain ⟨hx_S, ⟨i, _, rfl⟩⟩ := hx
      use i
      simp [Finset.mem_filter, hx_S]

  have h_expand : ∀ i : Fin m,
      conditionalMean (indicator U) (Fin.castLE hm i) =
      (∑ S : Slice n r, if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
        (Fintype.card (Slice n r)) * ((n : ℝ) / r) := by
    intro i
    rw [conditionalMean_wellDefined hr (indicator U)]
    unfold Probability.avg
    ring

  show (∑ i : Fin m, (∑ S : Slice n r, if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
        (Fintype.card (Slice n r)) * ((n : ℝ) / r)) = _

  calc ∑ i : Fin m,
          ((∑ S : Slice n r, if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
            (Fintype.card (Slice n r)) * ((n : ℝ) / r))
      = ∑ i : Fin m,
          ((n / r) * ((∑ S : Slice n r, if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
            (Fintype.card (Slice n r)))) := by
          congr; ext i; ring
    _ = (n / r) * ∑ i : Fin m,
          ((∑ S : Slice n r, if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
            (Fintype.card (Slice n r))) := by
          rw [Finset.mul_sum]
    _ = (n / r) * (∑ i : Fin m, ∑ S : Slice n r,
          (if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
            (Fintype.card (Slice n r))) := by
          congr 1; congr 1; ext i; rw [Finset.sum_div]
    _ = (n / r) * (∑ S : Slice n r, ∑ i : Fin m,
          (if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
            (Fintype.card (Slice n r))) := by
          congr 1; rw [Finset.sum_comm]
    _ = (n / r) * (∑ S : Slice n r, ((∑ i : Fin m, if Fin.castLE hm i ∈ S.val then indicator U S else 0) /
            (Fintype.card (Slice n r)))) := by
          congr 1; congr 1; ext S; rw [← Finset.sum_div]
    _ = (n / r) * (∑ S : Slice n r, ((∑ i : Fin m, if Fin.castLE hm i ∈ S.val then (1 : ℝ) else 0) * indicator U S /
            (Fintype.card (Slice n r)))) := by
          congr 1; congr 1; ext S
          congr 1
          -- `1_U(S)` does not depend on `i`.
          trans ((∑ i : Fin m, if Fin.castLE hm i ∈ S.val then (1 : ℝ) else 0) * indicator U S)
          · symm
            calc (∑ i : Fin m, if Fin.castLE hm i ∈ S.val then (1 : ℝ) else 0) * indicator U S
                = ∑ i : Fin m, (if Fin.castLE hm i ∈ S.val then (1 : ℝ) else 0) * indicator U S := by
                    rw [Finset.sum_mul]
              _ = ∑ i : Fin m, if Fin.castLE hm i ∈ S.val then indicator U S else 0 := by
                    congr 1
                    ext i
                    split_ifs <;> ring
          · rfl
    _ = (n / r) * (∑ S : Slice n r, ((S.val ∩ A_m).card : ℝ) * indicator U S / (Fintype.card (Slice n r))) := by
          congr 1; congr 1; ext S; rw [h_count]
    _ = (n / r) * ((∑ S : Slice n r, indicator U S * ((S.val ∩ A_m).card : ℝ)) / (Fintype.card (Slice n r))) := by
          congr 1
          rw [← Finset.sum_div]
          congr 1
          congr 1
          ext S
          ring

/-- **Averaging identity for indicators.** For `0 < r < n`, the average of the conditional means
is the mean: `(1/n) ∑_i αᵢ = μ`. This follows from `sum_conditionalMean`. -/
lemma avg_conditionalMean_indicator_eq_mean
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) :
  ( (∑ i : Fin n, conditionalMean (indicator U) i) / (n : ℝ) )
  = mean (indicator U) := by
  have hsum := sum_conditionalMean hr hrn (f := indicator U)
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le r) hrn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  calc
    (∑ i : Fin n, conditionalMean (indicator U) i) / (n : ℝ)
        = ( (n : ℝ) * mean (indicator U) ) / (n : ℝ) := by rw [hsum]; simp [mean]
    _   = mean (indicator U) := by rw [mul_comm]; exact mul_div_cancel_right₀ _ hn0

/-- **Pigeonhole for conditional means.** For `0 < r < n`, some coordinate `i` has conditional
mean `αᵢ ≥ μ`, the mean of `1_U`. If all `αᵢ < μ`, their average would be less than `μ`,
contradicting `avg_conditionalMean_indicator_eq_mean`. -/
lemma exists_coord_conditionalMean_ge_mean
  (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) :
  let μ := mean (indicator U)
  ∃ i : Fin n,
    conditionalMean (indicator U) i ≥ μ := by
  classical
  intro μ
  by_contra h
  have hlt : ∀ i : Fin n, conditionalMean (indicator U) i < μ := by
    intro i
    by_contra hi
    exact h ⟨i, le_of_not_gt hi⟩
  have hle : ∀ i : Fin n, conditionalMean (indicator U) i ≤ μ := fun i =>
    le_of_lt (hlt i)
  have hsum_lt :
      (∑ i : Fin n, conditionalMean (indicator U) i) < (∑ _i : Fin n, μ) := by
    have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le r) hrn
    refine Finset.sum_lt_sum ?hle_all ?hexists
    · intro i _hi; exact hle i
    · exact ⟨⟨0, hnpos⟩, by simp, hlt ⟨0, hnpos⟩⟩
  have hsum_const :
      (∑ _i : Fin n, μ) = (Fintype.card (Fin n) : ℝ) * μ := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by
    simp
  have hsum_lt_scale :
      (∑ i : Fin n, conditionalMean (indicator U) i) < (n : ℝ) * μ := by
    simpa [hsum_const, hcard] using hsum_lt
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le r) hrn
    exact_mod_cast (Nat.ne_of_gt this)
  have havg_lt :
      ( (∑ i : Fin n, conditionalMean (indicator U) i) / (n : ℝ) ) < μ := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hrn)
    rw [div_lt_iff₀ hn_pos, mul_comm]
    exact hsum_lt_scale
  -- Contradicts the averaging identity
  have havg_eq := avg_conditionalMean_indicator_eq_mean hr hrn U
  rw [havg_eq] at havg_lt
  exact lt_irrefl μ havg_lt
end Slice
