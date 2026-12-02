import Slice.Restrict
import Slice.UniqueTester.Iteration.Step
import Slice.UniqueTester.Iteration.InfluenceChoice
import Slice.BlockBump.AvgMinTail
import Slice.Influence.Sum
import Slice.Walk
open scoped BigOperators

/-!
# Iteration Glue: Connecting Acceptance to Low-Influence Coordinates

This file provides the theorems that connect the UST acceptance condition
(low conductance) to the existence of low-influence coordinates. These are
the key "bridge" lemmas between the spectral and combinatorial parts of the proof.

## Main Results

* `eventual_bump_under_acceptance`: The iterate-or-bump disjunction for general parameters.
* `acceptance_bridge_low_influence`: Under acceptance and no-bump, find a coordinate with
  influence at most `(2/n) * mu * epsilon^{1/4}`.
* `many_low_influence_under_acceptance`: At least half of coordinates have low influence.

## Context

These theorems establish that when the indicator `1_U` has low conductance (the
"acceptance" condition in the UST verifier), then most coordinates have low
normalized influence. This is essential for the robust stability cleanup phase.
-/

namespace Slice.UniqueTester
open Probability

/-- **Iterate-or-bump disjunction (acceptance form).**

For `0 < r < n` and family `U` with mean `mu`, given parameters `c_0 > 0` and
`0 < kappa <= c_0`, we have the disjunction:

- **Either** some coordinate's restriction raises density by factor `(1 + kappa)`,
- **Or** some coordinate has influence at most `(2/n) * E(1_U)` with restricted mean at most `(1 + c_0) * mu`.

This is a direct corollary of `iterate_or_bump_step`. -/
theorem eventual_bump_under_acceptance
    {n r : ℕ}
    (hr : 0 < r) (hrn_lt : r < n) (hn : 0 < n)
    (U : Finset (Slice n r))
    (μ c₀ κ : ℝ)
    (hκ : 0 < κ) (hκ_le : κ ≤ c₀) :
  (∃ i : Fin n,
      avg (indicatorRestrictAt hr U i) ≥ (1 + κ) * μ)
  ∨
  (∃ i : Fin n,
      normalizedInfluence (indicator U) i
        ≤ (2 / (n : ℝ)) * energy (indicator U)
    ∧ avg (indicatorRestrictAt hr U i) ≤ (1 + c₀) * μ) := by
  -- We apply the library's iterate-or-bump disjunction at scale κ.
  -- Its second branch already gives exactly the claimed low-influence + restricted-mean bound.
  have := iterate_or_bump_step
            (n:=n) (r:=r)
            (hr:=hr) (hrn_lt:=hrn_lt) (hn:=hn)
            (U:=U) (μ:=μ) (c₀:=c₀) (κ:=κ)
            (hκpos:=hκ) (hκle:=hκ_le)
  -- The library statement is already in the desired form, except that its
  -- restricted means are written directly; our `avg (indicatorRestrictAt ...)`
  -- coincides with the conditional mean, and we don't even need to rewrite it here.
  simpa using this

/-- **Acceptance bridge: low-influence coordinate under no-bump.**

Given the UST acceptance condition `conductance(1_U) <= epsilon^{1/4}` and no singleton
bump of factor `1 + c_0`, there exists a coordinate `i` satisfying:
1. `Inf_i(1_U) <= (2/n) * mu * epsilon^{1/4}` (influence scales with acceptance parameter)
2. `avg(1_{U|i}) <= (1 + c_0) * mu` (bounded restricted mean)

This is the key "bridge" lemma converting the spectral acceptance condition into a
concrete low-influence coordinate, with the `epsilon^{1/4}` scaling made explicit via
the identity `E(1_U) = mu * Phi`. -/
theorem acceptance_bridge_low_influence
    {n r : ℕ}
    (hr : 0 < r) (hrn_lt : r < n) (hn : 0 < n)
    (U : Finset (Slice n r))
    (ε : ℝ)
    (c₀ : ℝ)
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hNoBump : ¬ hasSingletonBump U c₀ μ)
    (hAcc : conductance (indicator U) ≤ ε ^ (1/4 : ℝ)) :
  ∃ i : Fin n,
      normalizedInfluence (indicator U) i
        ≤ (2 / (n : ℝ)) * μ * (ε ^ (1/4 : ℝ))
    ∧ avg (indicatorRestrictAt hr U i) ≤ (1 + c₀) * μ := by
  classical
  -- From the iterate-or-bump *no-bump* choice, we get a coordinate with
  -- influence ≤ (2/n) * energy(1_U) and restricted mean ≤ (1+c₀) μ.
  obtain ⟨i, hInf_le, hRestr_le⟩ :=
    choose_lowInfluence_coord_and_restrict_mean
      (n:=n) (r:=r)
      (hr:=hr) (hrn_lt:=hrn_lt) (hn:=hn)
      (U:=U) (μ:=μ) (c₀:=c₀) (hNoBump:=hNoBump)

  -- Convert acceptance-scale conductance into an energy bound:
  -- conductance = energy / mean, so energy ≤ conductance * mean ≤ μ * ε^{1/4}.
  have hEnergy_le :
      energy (indicator U)
      ≤ μ * (ε ^ (1/4 : ℝ)) := by
    -- First, prove μ ≥ 0 (mean of indicator is nonnegative)
    have hμ_nonneg : 0 ≤ μ := by
      rw [hμ]
      have hmean := mean_indicator U
      have hcard_Ω_pos : 0 < Fintype.card (Slice n r) :=
        card_slice_pos (Nat.le_of_lt hrn_lt)
      have hden_pos : 0 < (Fintype.card (Slice n r) : ℝ) := by
        exact_mod_cast hcard_Ω_pos
      have hnum_nonneg : 0 ≤ (U.card : ℝ) := by
        exact_mod_cast (Nat.zero_le _)
      rw [hmean]
      exact div_nonneg hnum_nonneg (le_of_lt hden_pos)

    -- Now we split on whether μ = 0 or μ > 0
    by_cases hμ_zero : μ = 0
    · -- Case μ = 0: need to show energy ≤ 0, but energy ≥ 0, so energy = 0
      rw [hμ_zero]
      simp only [zero_mul]
      -- Prove energy = 0 when μ = 0 (i.e., U is empty)
      have hU_empty : U = ∅ := by
        by_contra h_nonempty
        have hcard_pos : 0 < U.card := by
          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h_nonempty)
        have : 0 < μ := by
          rw [hμ, mean_indicator]
          have hden_pos : 0 < (Fintype.card (Slice n r) : ℝ) := by
            have := card_slice_pos (Nat.le_of_lt hrn_lt)
            exact_mod_cast this
          exact div_pos (by exact_mod_cast hcard_pos) hden_pos
        linarith
      -- When U is empty, indicator is identically 0, so edgeSum = 0
      have hE_zero : energy (indicator U) = 0 := by
        have hedge_zero : edgeSum (indicator U) = 0 := by
          unfold edgeSum
          apply Finset.sum_eq_zero
          intro S _
          apply Finset.sum_eq_zero
          intro ab _
          simp only [hU_empty, indicator, Finset.notMem_empty, ↓reduceIte]
          ring
        unfold energy
        simp only [hedge_zero]
        norm_num
      rw [hE_zero]
    · -- Case μ > 0: use conductance = energy / μ
      have hμ_pos : 0 < μ := by
        exact lt_of_le_of_ne hμ_nonneg (Ne.symm hμ_zero)
      -- conductance = energy / μ, so energy = μ * conductance
      have h_cond_eq : conductance (indicator U)
                        = energy (indicator U) / μ := by
        unfold conductance
        rw [hμ]
      -- From conductance ≤ ε^(1/4) and energy = μ * conductance (when μ > 0)
      calc
        energy (indicator U)
          = μ * (energy (indicator U) / μ) := by
              rw [mul_div_cancel₀]
              exact ne_of_gt hμ_pos
        _ = μ * conductance (indicator U) := by
              rw [← h_cond_eq]
        _ ≤ μ * (ε ^ (1/4 : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hAcc hμ_nonneg
  -- Finally, combine the influence bound `(2/n) * energy` with the energy bound from acceptance.
  refine ⟨i, ?_, hRestr_le⟩
  calc
    normalizedInfluence (indicator U) i
        ≤ (2 / (n : ℝ)) * energy (indicator U) := hInf_le
    _ ≤ (2 / (n : ℝ)) * (μ * (ε ^ (1/4 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hEnergy_le
                 (by
                   -- 2/n ≥ 0 since n ≥ 1
                   have : 0 < (n : ℝ) := by exact_mod_cast hn
                   have : 0 ≤ 2 / (n : ℝ) := by exact div_nonneg (by norm_num) (le_of_lt this)
                   simpa using this)
    _ = (2 / (n : ℝ)) * μ * (ε ^ (1/4 : ℝ)) := by ring

/-- **At least half of coordinates have low influence under acceptance.**

Given the UST acceptance condition `conductance(1_U) <= epsilon^{1/4}`, at least
half of the coordinates have normalized influence at most the threshold:
```
tau := (4/n) * mu * epsilon^{1/4}
```

The proof uses the sum identity `sum_i Inf_i = 2 * E(1_U)` together with
`E(1_U) <= mu * Phi <= mu * epsilon^{1/4}`. By averaging, if the low-influence
set had fewer than `n/2` coordinates, the sum would exceed `2 * E(1_U)`. -/
theorem many_low_influence_under_acceptance
    {n r : ℕ}
    (hr : 0 < r) (hrn_lt : r < n) (hn : 0 < n)
    (U : Finset (Slice n r))
    (ε : ℝ) (_hε : 0 < ε ∧ ε < 1)
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hAcc : conductance (indicator U) ≤ ε ^ (1/4 : ℝ)) :
  let I  : Fin n → ℝ :=
        fun i => normalizedInfluence (indicator U) i
  let τ  : ℝ := (4 / (n : ℝ)) * μ * (ε ^ (1/4 : ℝ))
  let Low : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i => I i ≤ τ)
  -- Real-valued lower bound on the size of the low-influence set:
  (Low.card : ℝ) ≥ (n : ℝ) / 2 := by
  classical
  intro I τ Low
  -- The proof follows from: ∑ I_i = 2E ≤ 2μ·ε^{1/4} = (n/2)·τ
  -- So on average, influences are ≤ τ, hence at least half have I_i ≤ τ.
  have hSumI : (∑ i : Fin n, I i) = 2 * energy (indicator U) :=
    sum_normalizedInfluence_eq_two_energy (indicator U)
  have hEnergy_le : energy (indicator U) ≤ μ * (ε ^ (1/4 : ℝ)) := by
    have hμ_nonneg : 0 ≤ μ := by
      rw [hμ, mean_indicator U]
      exact div_nonneg (by exact_mod_cast (Nat.zero_le _))
        (by exact le_of_lt (by exact_mod_cast (card_slice_pos (Nat.le_of_lt hrn_lt))))
    by_cases hμ_zero : μ = 0
    · have hRHS : μ * (ε ^ (1/4 : ℝ)) = 0 := by rw [hμ_zero]; ring
      rw [hRHS]
      -- When μ = 0, mean(indicator U) = 0, so U is empty, so energy = 0
      have hU_empty : U = ∅ := by
        by_contra h
        have hU_nonempty : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
        have : 0 < (U.card : ℝ) := by
          have : 0 < U.card := Finset.card_pos.mpr hU_nonempty
          exact_mod_cast this
        have : 0 < μ := by
          rw [hμ, mean_indicator]
          exact div_pos this (by exact_mod_cast (card_slice_pos (Nat.le_of_lt hrn_lt)))
        linarith
      have : edgeSum (indicator U) = 0 := by
        unfold edgeSum
        apply Finset.sum_eq_zero
        intro S _
        apply Finset.sum_eq_zero
        intro ab _
        simp [hU_empty, indicator]
      unfold energy
      simp [this]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ_zero)
      calc energy (indicator U)
        = μ * (energy (indicator U) / μ) := (mul_div_cancel₀ _ (ne_of_gt hμ_pos)).symm
        _ = μ * conductance (indicator U) := by rw [conductance, hμ]
        _ ≤ μ * (ε ^ (1/4 : ℝ)) := mul_le_mul_of_nonneg_left hAcc hμ_nonneg
  -- τ = (4/n) μ ε^{1/4}, so n·τ = 4μ ε^{1/4}, thus 2E ≤ 2μ ε^{1/4} = n·τ/2
  have hsum_bound : (∑ i : Fin n, I i) ≤ (n : ℝ) * τ / 2 := by
    have : 2 * (μ * (ε ^ (1/4 : ℝ))) = (n : ℝ) * τ / 2 := by
      have hτ : τ = (4 / (n : ℝ)) * μ * (ε ^ (1/4 : ℝ)) := rfl
      have hn_ne : (n : ℝ) ≠ 0 := by
        intro h
        have : (n : ℝ) = 0 := h
        have : n = 0 := by exact_mod_cast this
        linarith
      calc 2 * (μ * (ε ^ (1/4 : ℝ)))
        = 2 * μ * ε ^ (1/4 : ℝ) := by ring
        _ = (n : ℝ) * ((4 / (n : ℝ)) * μ * ε ^ (1/4 : ℝ)) / 2 := by field_simp [hn_ne]; ring
        _ = (n : ℝ) * τ / 2 := by rw [← hτ]
    calc (∑ i : Fin n, I i)
      = 2 * energy (indicator U) := hSumI
      _ ≤ 2 * (μ * (ε ^ (1/4 : ℝ))) := mul_le_mul_of_nonneg_left hEnergy_le (by norm_num)
      _ = (n : ℝ) * τ / 2 := this
  -- By averaging: if Low.card < n/2, then High.card > n/2, but sum over High exceeds bound
  by_contra h
  push Not at h
  -- h : (Low.card : ℝ) < (n : ℝ) / 2
  let High := (Finset.univ : Finset (Fin n)).filter (fun i => τ < I i)
  have hunion : Low ∪ High = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    simp only [Low, High, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : I i ≤ τ
    · left; exact h
    · right; push Not at h; exact h
  have disj : Disjoint Low High := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Low, High, Finset.mem_filter] at hi1 hi2
    linarith [hi1.2, hi2.2]
  have card_eq : Low.card + High.card = n := by
    have := Finset.card_union_of_disjoint disj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hHigh_large : (n : ℝ) / 2 < (High.card : ℝ) := by
    have : (n : ℝ) = (Low.card : ℝ) + (High.card : ℝ) := by
      norm_cast
      exact card_eq.symm
    linarith
  -- If τ ≤ 0, then sum ≤ 0, but sum ≥ 0, so sum = 0 and all I_i = 0
  -- This means Low = univ, contradicting Low.card < n/2
  by_cases hτ_pos : 0 < τ
  · -- Case τ > 0: use the averaging argument
    have hHigh_pos : 0 < High.card := by
      have : 0 < (High.card : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) / 2 := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          linarith
        linarith [hHigh_large]
      exact_mod_cast this
    have : (n : ℝ) * τ / 2 < (∑ i ∈ High, I i) := by
      calc (n : ℝ) * τ / 2
        < (High.card : ℝ) * τ := by nlinarith [hHigh_large, hτ_pos]
        _ ≤ (∑ i ∈ High, I i) := by
            have hτ_lt : ∀ i ∈ High, τ < I i := fun i hi => (Finset.mem_filter.mp hi).2
            calc (High.card : ℝ) * τ
              = (∑ _i ∈ High, τ) := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (∑ i ∈ High, I i) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  exact le_of_lt (hτ_lt i hi)
    have : (∑ i ∈ High, I i) ≤ (∑ i : Fin n, I i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => normalizedInfluence_nonneg hr hrn_lt (indicator U) i)
    linarith
  · -- Case τ ≤ 0: then sum ≤ n*τ/2 ≤ 0, so all I_i = 0, so Low = univ
    push Not at hτ_pos
    have : (∑ i : Fin n, I i) ≤ 0 := by
      calc (∑ i : Fin n, I i)
        ≤ (n : ℝ) * τ / 2 := hsum_bound
        _ ≤ 0 := by
            have : (n : ℝ) > 0 := by exact_mod_cast hn
            nlinarith
    have : (∑ i : Fin n, I i) = 0 := by
      have : 0 ≤ (∑ i : Fin n, I i) := by
        apply Finset.sum_nonneg
        intro i _
        exact normalizedInfluence_nonneg hr hrn_lt (indicator U) i
      linarith
    have : ∀ i, I i = 0 := by
      intro i
      have : (∑ j : Fin n, I j) = 0 := ‹_›
      have : 0 ≤ I i := normalizedInfluence_nonneg hr hrn_lt (indicator U) i
      by_contra h_ne
      have : 0 < I i := lt_of_le_of_ne ‹0 ≤ I i› (Ne.symm h_ne)
      have : 0 < (∑ j : Fin n, I j) := by
        calc (0 : ℝ)
          < I i := ‹_›
        _ ≤ (∑ j : Fin n, I j) := Finset.single_le_sum (by intro j _; exact normalizedInfluence_nonneg hr hrn_lt (indicator U) j) (Finset.mem_univ i)
      linarith
    have hτ_zero : τ = 0 := by
      -- We have sum ≤ n*τ/2 and sum = 0 and n > 0
      -- If τ < 0, then n*τ/2 < 0, contradicting sum = 0 ≥ 0
      -- So τ ≥ 0. Combined with τ ≤ 0, we get τ = 0.
      have : 0 ≤ (n : ℝ) * τ / 2 := by
        calc (0 : ℝ)
          = (∑ i : Fin n, I i) := ‹(∑ i : Fin n, I i) = 0›.symm
          _ ≤ (n : ℝ) * τ / 2 := hsum_bound
      have : 0 ≤ τ := by
        by_contra h
        push Not at h
        have : (n : ℝ) * τ / 2 < 0 := by
          have : (n : ℝ) > 0 := by exact_mod_cast hn
          nlinarith
        linarith
      linarith [hτ_pos]
    have : Low = Finset.univ := by
      ext i
      simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [‹∀ i, I i = 0› i, hτ_zero]
      norm_num
    rw [this, Finset.card_univ, Fintype.card_fin] at h
    have : (n : ℝ) < (n : ℝ) / 2 := h
    linarith

end Slice.UniqueTester
