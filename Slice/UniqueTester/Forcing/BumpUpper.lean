import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Extension.Linear
import Slice.UniqueTester.Barrier
import Slice.Walk
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean
import Slice.Compression.StepEnergy
import Slice.Profile.Identity
import Slice.Fiber.PairDecomposition
import Slice.BlockBump.BlockAverage
import Slice.PermAction
import Slice.BlockBump.AvgMinTail
import Slice.BlockBump.Monotonicity
import Slice.UniqueTester.Forcing.BlockFunctional

namespace Slice.UniqueTester
open Probability

open BigOperators

/-- **Singleton bump or upper tail control**: Either some coordinate has conditional mean
exceeding `(1 + c₀) * μ` (a "singleton bump"), or the fiber-averaged minimum tail is
controlled by `θ * N * m * (1 + c₀) * μ`.

This dichotomy is fundamental to the density increment argument: the first branch leads
directly to a dictator decoder via junta analysis, while the second branch enables
iterative restriction. -/
lemma bump_or_upper_tail_control
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ : ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n)
  :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let N : ℕ := n - r + 1
  let A_m := block n m hm
  let T : Slice n (r - 1) → ℕ := fiberCount hr U
  hasSingletonBump U c₀ μ
  ∨
  avg (fun F : Slice n (r - 1) =>
        (min (T F) ((A_m \ F.1).card) : ℝ))
    ≤ θ * (N : ℝ) * (m : ℝ) * (1 + c₀) * μ
:= by
  intro θ N A_m T
  classical
  by_cases hB : hasSingletonBump U c₀ μ
  · exact Or.inl hB
  · -- No singleton bump implies all conditional means are bounded by (1 + c₀) * μ
    have hNoBump :
      ∀ i : Fin n, conditionalMean (indicator U) i ≤ (1 + c₀) * μ := by
      intro i
      by_contra hlt
      exact hB ⟨i, lt_of_not_ge hlt⟩

    -- Block average bound: averaging the pointwise bounds gives (∑_{i<m} CM(i)) / m ≤ (1+c₀)μ
    have hBlockAvg_le :
      ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i))
        / (m : ℝ))
      ≤ (1 + c₀) * μ := by
      -- Each coordinate in the block satisfies the pointwise bound
      have hpt :
        ∀ i : Fin m,
          conditionalMean (indicator U) (Fin.castLE hm i)
            ≤ (1 + c₀) * μ := by
        intro i; simpa using hNoBump (Fin.castLE hm i)
      -- Sum of pointwise bounds
      have hsum_le :
        (∑ i : Fin m,
          conditionalMean (indicator U) (Fin.castLE hm i))
        ≤
        (∑ _i : Fin m, (1 + c₀) * μ) := by
        classical
        exact Finset.sum_le_sum (fun i _ => hpt i)
      -- Constant sum evaluates to m * (1 + c₀) * μ
      have hsum_const :
        (∑ _i : Fin m, (1 + c₀) * μ)
          = (m : ℝ) * ((1 + c₀) * μ) := by
        classical
        simp [Finset.card_univ, nsmul_eq_mul,
          (Finset.sum_const ((1 + c₀) * μ) :
            (∑ _i : Fin m, (1 + c₀) * μ)
            = (Fintype.card (Fin m)) • ((1 + c₀) * μ))]
      have hm_pos_real : 0 < (m : ℝ) := by exact_mod_cast hm_pos
      -- Scale by 1/m (preserves inequality since 1/m ≥ 0)
      have hscaled :
        (1 / (m : ℝ)) *
            (∑ i : Fin m,
              conditionalMean (indicator U) (Fin.castLE hm i))
        ≤
        (1 / (m : ℝ)) * ((m : ℝ) * ((1 + c₀) * μ)) := by
        have hdiv_nonneg : 0 ≤ (1 / (m : ℝ)) :=
          by exact one_div_nonneg.mpr (le_of_lt hm_pos_real)
        have : (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i))
              ≤ (m : ℝ) * ((1 + c₀) * μ) := by
          calc (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i))
            ≤ (∑ _i : Fin m, (1 + c₀) * μ) := hsum_le
          _ = (m : ℝ) * ((1 + c₀) * μ) := hsum_const
        exact mul_le_mul_of_nonneg_left this hdiv_nonneg
      calc ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ))
          = (1 / (m : ℝ)) * (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) := by
            rw [div_eq_mul_one_div, mul_comm]
        _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * ((1 + c₀) * μ)) := hscaled
        _ = (1 + c₀) * μ := by field_simp

    -- Single-block identity relating Xi-average to block-averaged conditional means
    have hXi :=
      Xi_singleBlock_controls_blockAvgConditional
        hr hrn U hLC m hm_pos hm

    -- L: block-averaged conditional mean; RHSAvg: fiber-averaged Xi functional
    set L : ℝ :=
      ((∑ i : Fin m,
          conditionalMean (indicator U) (Fin.castLE hm i))
        / (m : ℝ)) with hL
    set RHSAvg : ℝ :=
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
        + (min (T F) ((A_m \ F.1).card) : ℝ)) with hRHS
    -- The identity: (1/θ) * L = (1/(θ² * N * m)) * RHSAvg
    have hXi_clean :
      (1 / θ) * L = (1 / (θ^2 * (N : ℝ) * (m : ℝ))) * RHSAvg :=
      hXi

    -- Multiply by D = θ² * N * m to clear denominators and isolate RHSAvg
    set D : ℝ := θ^2 * (N : ℝ) * (m : ℝ) with hD
    have hθ_pos : 0 < θ := by
      have hn_pos : 0 < (n : ℝ) := by
        have : 0 < n := Nat.lt_trans hr hrn
        exact Nat.cast_pos.mpr this
      have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
      exact div_pos hr_pos hn_pos
    have hN_pos : 0 < (N : ℝ) := by
      simpa using N_pos_of_r_lt_n (N:=N) (hrn:=hrn) (hN:=rfl)
    have hm_pos_real : 0 < (m : ℝ) := by exact_mod_cast hm_pos
    have hD_ne : D ≠ 0 := by
      have hθ_ne : (θ : ℝ) ≠ 0 := ne_of_gt hθ_pos
      have h1 : θ^2 ≠ 0 := by simpa [pow_two] using mul_ne_zero hθ_ne hθ_ne
      have h2 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      have h3 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos_real
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    have hmul := congrArg (fun x : ℝ => D * x) hXi_clean
    -- After clearing denominators: RHSAvg = θ * N * m * L
    have hAvgEq :
      RHSAvg = θ * (N : ℝ) * (m : ℝ) * L := by
      -- Using D * (1/D) = 1 since D ≠ 0
      have : D * ((1 / θ) * L) = RHSAvg := by
        calc D * ((1 / θ) * L)
            = D * (1 / θ * L) := by ring
          _ = D * (1 / D * RHSAvg) := hmul
          _ = (D * (1 / D)) * RHSAvg := by ring
          _ = 1 * RHSAvg := by rw [mul_one_div_cancel hD_ne]
          _ = RHSAvg := one_mul _
      have hθ_ne : (θ : ℝ) ≠ 0 := ne_of_gt hθ_pos
      -- Simplify D * (1/θ) = θ² * N * m * (1/θ) = θ * N * m
      have hD_div :
        D * (1 / θ) = θ * (N : ℝ) * (m : ℝ) := by
        calc D * (1 / θ)
            = (θ^2 * (N : ℝ) * (m : ℝ)) * (1 / θ) := by rw [hD]
          _ = θ^2 * (1 / θ) * (N : ℝ) * (m : ℝ) := by ring
          _ = (θ * θ) * (1 / θ) * (N : ℝ) * (m : ℝ) := by rw [pow_two]
          _ = θ * (θ * (1 / θ)) * (N : ℝ) * (m : ℝ) := by ring
          _ = θ * 1 * (N : ℝ) * (m : ℝ) := by rw [mul_one_div_cancel hθ_ne]
          _ = θ * (N : ℝ) * (m : ℝ) := by ring
      -- Substitute to obtain the final equality
      calc RHSAvg
          = D * ((1 / θ) * L) := this.symm
        _ = (D * (1 / θ)) * L := by ring
        _ = (θ * (N : ℝ) * (m : ℝ)) * L := by rw [hD_div]
        _ = θ * (N : ℝ) * (m : ℝ) * L := by ring

    -- Combine with the block-average bound to get the final inequality
    have hθNm_nonneg :
      0 ≤ θ * (N : ℝ) * (m : ℝ) := by
      have hθ_nonneg : 0 ≤ θ := le_of_lt hθ_pos
      have hN_nonneg  : 0 ≤ (N : ℝ) := le_of_lt hN_pos
      have hm_nonneg  : 0 ≤ (m : ℝ) := le_of_lt hm_pos_real
      have h1 : 0 ≤ θ * (N : ℝ) := mul_nonneg hθ_nonneg hN_nonneg
      exact mul_nonneg h1 hm_nonneg
    have :
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
        + (min (T F) ((A_m \ F.1).card) : ℝ))
      ≤ θ * (N : ℝ) * (m : ℝ) * (1 + c₀) * μ := by
      -- From RHSAvg = θ * N * m * L and L ≤ (1+c₀)μ, deduce RHSAvg ≤ θ * N * m * (1+c₀)μ
      have := mul_le_mul_of_nonneg_left hBlockAvg_le hθNm_nonneg
      simpa [RHSAvg, hAvgEq, mul_comm, mul_left_comm, mul_assoc]

    -- Drop the nonnegative intersection term to isolate the minimum-tail contribution
    have hNonneg :
      ∀ F : Slice n (r - 1),
        0 ≤ ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ) := by
      intro F
      have h1 : 0 ≤ ((F.1 ∩ A_m).card : ℝ) := by exact_mod_cast (Nat.zero_le _)
      have h2 : 0 ≤ (T F : ℝ) := by exact_mod_cast (Nat.zero_le _)
      nlinarith
    have hDrop :
      avg (fun F : Slice n (r - 1) =>
        (min (T F) ((A_m \ F.1).card) : ℝ))
      ≤
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
        + (min (T F) ((A_m \ F.1).card) : ℝ)) := by
      have : Nonempty (Slice n (r - 1)) := slice_r_minus_one_nonempty (le_of_lt hrn)
      apply avg_le_of_pointwise
      intro F
      have := hNonneg F
      nlinarith
    exact Or.inr (le_trans hDrop this)

/-- **Single-block Xi upper bound or singleton bump**: For a left-compressed family `U`,
either there exists a coordinate with conditional mean exceeding `(1 + c₀) * μ`,
or the normalized Xi-average over the block `A_m` satisfies the stated upper bound.

The Xi functional `Xi(F, A_m) = |F ∩ A_m| * T(F) + min(T(F), |A_m \ F|)` captures the
interaction between a fiber `F` and the coordinate block `A_m`. This lemma shows that
the average of Xi (appropriately scaled) is controlled unless a singleton bump exists. -/
lemma singleBlock_Xi_upper_or_bump
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ : ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n) :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let N : ℕ := n - r + 1
  let A_m := block n m hm
  let T : Slice n (r - 1) → ℕ := fiberCount hr U
  hasSingletonBump U c₀ μ
  ∨
  (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
    avg (fun F : Slice n (r - 1) =>
      ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
      + (min (T F) ((A_m \ F.1).card) : ℝ))
  ≤ (1 / θ) * (1 + c₀) * μ
:= by
  intro θ N A_m T
  classical
  by_cases hB : hasSingletonBump U c₀ μ
  · exact Or.inl hB
  · -- No singleton bump: all conditional means are bounded by (1 + c₀) * μ
    have hNoBump :
        ∀ i : Fin n, conditionalMean (indicator U) i ≤ (1 + c₀) * μ := by
        intro i; by_contra h; exact hB ⟨i, lt_of_not_ge h⟩

    -- L: block-average of conditional means over coordinates 0, ..., m-1
    set L : ℝ :=
      ((∑ i : Fin m,
          conditionalMean (indicator U) (Fin.castLE hm i))
        / (m : ℝ)) with hL

    -- From no-bump, each summand is bounded, so L ≤ (1 + c₀) * μ
    have hL_le : L ≤ (1 + c₀) * μ := by
      have hpt :
        ∀ i : Fin m,
          conditionalMean (indicator U) (Fin.castLE hm i)
            ≤ (1 + c₀) * μ := by
        intro i; simpa using hNoBump (Fin.castLE hm i)
      have hsum_le :
        (∑ i : Fin m,
          conditionalMean (indicator U) (Fin.castLE hm i))
        ≤ (∑ _i : Fin m, (1 + c₀) * μ) :=
        Finset.sum_le_sum (by intro i _; exact hpt i)
      have hm_pos_real : 0 < (m : ℝ) := by exact_mod_cast hm_pos
      have hsum_const :
        (∑ _i : Fin m, (1 + c₀) * μ) = (m : ℝ) * ((1 + c₀) * μ) := by
        simp [Finset.card_univ, nsmul_eq_mul,
          (Finset.sum_const ((1 + c₀) * μ) :
            (∑ _i : Fin m, (1 + c₀) * μ)
            = (Fintype.card (Fin m)) • ((1 + c₀) * μ))]
      have hscale :
        (1 / (m : ℝ))
          * (∑ i : Fin m,
               conditionalMean (indicator U) (Fin.castLE hm i))
        ≤
        (1 / (m : ℝ)) * ((m : ℝ) * ((1 + c₀) * μ)) := by
        have : 0 ≤ (1 / (m : ℝ)) := by exact (one_div_nonneg.mpr (le_of_lt hm_pos_real))
        have h_bound : (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i))
                      ≤ (m : ℝ) * ((1 + c₀) * μ) := by
          calc (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i))
              ≤ (∑ _i : Fin m, (1 + c₀) * μ) := hsum_le
            _ = (m : ℝ) * ((1 + c₀) * μ) := hsum_const
        exact mul_le_mul_of_nonneg_left h_bound this
      calc L
          = ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ)) := rfl
        _ = (1 / (m : ℝ)) * (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) := by
            rw [div_eq_mul_one_div, mul_comm]
        _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * ((1 + c₀) * μ)) := hscale
        _ = (1 + c₀) * μ := by field_simp

    -- RHSAvg: fiber-average of the Xi functional
    set RHSAvg : ℝ :=
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
        + (min (T F) ((A_m \ F.1).card) : ℝ)) with hRHS
    -- Single-block identity: (1/θ) * L = (1/(θ² * N * m)) * RHSAvg
    have hXi :=
      Xi_singleBlock_controls_blockAvgConditional
        hr hrn U hLC m hm_pos hm
    have hEq :
      (1 / θ) * L = (1 / (θ^2 * (N : ℝ) * (m : ℝ))) * RHSAvg :=
      hXi

    -- Positivity of θ = r/n (needed to preserve inequality direction)
    have hθ_pos : 0 < (θ : ℝ) := by
      have hn_pos : 0 < (n : ℝ) := by
        have : 0 < n := Nat.lt_trans hr hrn
        exact Nat.cast_pos.mpr this
      have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
      exact div_pos hr_pos hn_pos
    have hscale_pos : 0 ≤ (1 / θ) := le_of_lt (one_div_pos.mpr hθ_pos)

    -- Conclude the upper bound by combining the identity with L ≤ (1 + c₀) * μ
    have heq_symm : (1 / (θ^2 * (N : ℝ) * (m : ℝ))) * RHSAvg
            = (1 / θ) * L := hEq.symm
    refine Or.inr ?_
    have hbound : (1 / θ) * L ≤ (1 / θ) * ((1 + c₀) * μ) :=
      mul_le_mul_of_nonneg_left hL_le hscale_pos
    calc (1 / (θ^2 * (N : ℝ) * (m : ℝ))) * RHSAvg
        = (1 / θ) * L := heq_symm
      _ ≤ (1 / θ) * ((1 + c₀) * μ) := hbound
      _ = (1 / θ) * (1 + c₀) * μ := by ring

/-- **Large Xi-average implies singleton bump**: If the normalized Xi-average over the block
`A_m` strictly exceeds `(1/θ) * (1 + c₀) * μ`, then a singleton bump must exist.

This is the contrapositive of `singleBlock_Xi_upper_or_bump`: if the Xi-average is too large
to satisfy the upper bound, the alternative branch (singleton bump) must hold. -/
lemma bump_of_singleBlock_Xi_large
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ : ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n) :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  let N : ℕ := n - r + 1
  let A_m := block n m hm
  let T : Slice n (r - 1) → ℕ := fiberCount hr U
  ( (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
        + (min (T F) ((A_m \ F.1).card) : ℝ))
    > (1 / θ) * (1 + c₀) * μ )
  → hasSingletonBump U c₀ μ :=
by
  intro θ N A_m T hstrict
  classical
  -- Eliminate the non-bump branch via contradiction with the strict inequality
  have hdisj :=
    singleBlock_Xi_upper_or_bump
      hr hrn U hLC μ c₀ hc₀ m hm_pos hm
  rcases hdisj with hBump | hle
  · exact hBump
  · exact (lt_of_le_of_lt hle hstrict).false.elim

/-- **Large block-average implies singleton bump**: If the average conditional mean over the
first `m` coordinates strictly exceeds `(1 + c₀) * μ`, then a singleton bump exists.

This provides a direct criterion for detecting bumps from block-averaged data, which is
useful in the density increment iteration where we analyze coordinate blocks. -/
lemma bump_of_blockAvgConditional_large
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ : ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n) :
  ( blockAvgConditional (indicator U) m hm > (1 + c₀) * μ )
  → hasSingletonBump U c₀ μ :=
by
  classical
  intro hstrict
  -- Use the single-block identity to translate blockAvgConditional to Xi-average
  set θ : ℝ := (r : ℝ) / (n : ℝ)
  set N : ℕ := n - r + 1
  have hθ_pos : 0 < θ := by
    have hn_pos : 0 < (n : ℝ) := by
      have : 0 < n := Nat.lt_trans hr hrn
      exact Nat.cast_pos.mpr this
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
    exact div_pos hr_pos hn_pos
  -- Single-block identity: (1/θ) * blockAvgConditional = (1/(θ² * N * m)) * Xi-average
  have hXi :=
    Xi_singleBlock_controls_blockAvgConditional
      (U:=U) (hr:=hr) (hrn:=hrn) (hLC:=hLC)
      (m:=m) (hm_pos:=hm_pos) (hmn:=hm)
  have heq_avg :
    (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ block n m hm).card : ℝ)
        * (fiberCount hr U F : ℝ)
        + (min (fiberCount hr U F)
               ((block n m hm \ F.1).card) : ℝ))
    = (1 / θ) * blockAvgConditional (indicator U) m hm := by
    simp only [blockAvgConditional, avg, Fintype.card_fin] at hXi ⊢
    exact hXi.symm
  -- Scale the strict inequality by (1/θ) > 0 to preserve strictness
  have hstrict_scaled : (1 / θ) * blockAvgConditional (indicator U) m hm
                        > (1 / θ) * (1 + c₀) * μ := by
    have hθinv_pos : 0 < (1 / θ : ℝ) := one_div_pos.mpr hθ_pos
    nlinarith [hstrict, hθinv_pos]
  -- Rewrite via the identity to obtain the Xi-average bound
  have hgoal : (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
                avg (fun F : Slice n (r - 1) =>
                  ((F.1 ∩ block n m hm).card : ℝ)
                  * (fiberCount hr U F : ℝ)
                  + (min (fiberCount hr U F)
                        ((block n m hm \ F.1).card) : ℝ))
                > (1 / θ) * (1 + c₀) * μ := by
    rw [heq_avg]
    exact hstrict_scaled
  exact bump_of_singleBlock_Xi_large
    hr hrn U hLC μ c₀ hc₀ m hm_pos hm hgoal

/-- **Global Xi upper bound or singleton bump**: Either a singleton bump exists, or the
doubly-averaged Xi functional (over fibers and blocks) satisfies a global upper bound
involving the minimum-tail term `avgMinTailR`.

This is a version of `avg_over_blocks_Xi_global_upper_at_muN` packaged as a disjunction. -/
lemma avg_over_blocks_Xi_global_upper_at_muN_or_bump
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (μ c₀ : ℝ)
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n)
  (hμ : μ = mean (indicator U)) :
  let N : ℕ := n - r + 1
  hasSingletonBump U c₀ μ
  ∨
  (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
   * (∑ F : Slice n (r - 1),
        (∑ A ∈ blocks n m, Xi U hr F A) / (Nat.choose n m : ℝ)))
  ≤
  ( (m : ℝ) * (r - 1 : ℝ) / (n : ℝ) ) * (μ * (N : ℝ))
  +
  avgMinTailR n r m (le_of_lt hrn) (μ * (N : ℝ)) :=
by
  classical
  -- The global upper bound holds unconditionally
  right
  exact
    avg_over_blocks_Xi_global_upper_at_muN
      hr hrn U μ hμ m hm_pos hmn

/-- **No bump implies block-average upper bound**: If no singleton bump exists, then the
average conditional mean over the first `m` coordinates is at most `(1 + c₀) * μ`.

This is the contrapositive of `bump_of_blockAvgConditional_large`, providing the upper
bound that holds when the singleton bump branch is ruled out. -/
lemma no_bump_implies_blockAvgConditional_upper
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ c₀ : ℝ) (hc₀ : 0 < c₀)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n) :
  ¬ hasSingletonBump U c₀ μ →
  blockAvgConditional (indicator U) m hm ≤ (1 + c₀) * μ :=
by
  classical
  intro hNoBump
  set θ : ℝ := (r : ℝ) / (n : ℝ) with hθ
  set N : ℕ := n - r + 1 with hN
  set A_m := block n m hm with hAm
  set T : Slice n (r - 1) → ℕ :=
    fiberCount hr U with hT

  -- Apply the singleton bump or Xi upper bound dichotomy
  have H :=
    singleBlock_Xi_upper_or_bump
      hr hrn U hLC μ c₀ hc₀ m hm_pos hm

  -- Eliminate the bump branch using hNoBump
  have H' :
    (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
        + (min (T F) ((A_m \ F.1).card) : ℝ))
    ≤ (1 / θ) * (1 + c₀) * μ :=
  by
    rcases H with Hbump | Hbound
    · exact (False.elim (hNoBump Hbump))
    · exact Hbound

  -- Single-block identity: (1/θ) * blockAvgConditional = (1/(θ² * N * m)) * Xi-average
  have Z :=
    Xi_singleBlock_controls_blockAvgConditional
      hr hrn U hLC m hm_pos hm

  -- Combine Z with H' and multiply by θ > 0 to isolate the block average
  have hθpos : 0 < θ := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    have : (0 : ℝ) < (r : ℝ) / (n : ℝ) := by
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hrn
      exact div_pos (show 0 < (r : ℝ) from this) hnpos
    simpa [hθ] using this

  -- Substitute Z into H' to get scaled block-average bound
  have :
    (1 / θ) * ( (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ) )
    ≤ (1 / θ) * (1 + c₀) * μ :=
  by
    calc (1 / θ) * ( (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ) )
        = (1 / (θ^2 * (N : ℝ) * (m : ℝ))) *
          avg (fun F : Slice n (r - 1) =>
            ((F.1 ∩ A_m).card : ℝ) * (T F : ℝ)
            + (min (T F) ((A_m \ F.1).card) : ℝ)) := Z
      _ ≤ (1 / θ) * (1 + c₀) * μ := H'

  -- Multiply by θ > 0 to cancel the 1/θ factor and recover the block-average bound
  have hθ_ne : θ ≠ 0 := ne_of_gt hθpos
  have hineq := mul_le_mul_of_nonneg_left this (le_of_lt hθpos)
  have hgoal : ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ))
            ≤ (1 + c₀) * μ := by
    calc ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ))
        = 1 * ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ)) := by ring
      _ = (θ * (1 / θ)) * ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ)) := by
          rw [mul_one_div_cancel hθ_ne]
      _ = θ * ((1 / θ) * ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ))) := by ring
      _ ≤ θ * ((1 / θ) * (1 + c₀) * μ) := hineq
      _ = (θ * (1 / θ)) * (1 + c₀) * μ := by ring
      _ = 1 * (1 + c₀) * μ := by rw [mul_one_div_cancel hθ_ne]
      _ = (1 + c₀) * μ := by ring

  calc blockAvgConditional (indicator U) m hm
      = avg (fun i : Fin m => conditionalMean (indicator U) (Fin.castLE hm i)) := rfl
    _ = ((∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (m : ℝ)) := by
        simp only [avg, Fintype.card_fin]
    _ ≤ (1 + c₀) * μ := hgoal

/-- **No bump implies block-average with epsilon slack**: In the absence of a singleton bump,
the block-average of conditional means satisfies
`blockAvgConditional ≤ μ + ((1/θ) * c₀ * μ + ε)`.

The proof uses `no_bump_implies_blockAvgConditional_upper` and `θ ≤ 1`.
The stated tail hypothesis `_hTail` is unused; this result does not establish a
tail-dependent refinement. -/
lemma no_bump_prefix_with_eps
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (c₀ ε : ℝ) (hc₀ : 0 < c₀) (hε : 0 < ε)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n)
  -- Unused tail-scale hypothesis retained in the current signature.
  (_hTail :
     let θ : ℝ := (r : ℝ) / (n : ℝ)
     let N : ℕ := n - r + 1
     avgMinTailR n r m (le_of_lt hrn) (μ * (N : ℝ)) ≤ ε * θ * (m : ℝ)) :
  let θ : ℝ := (r : ℝ) / (n : ℝ)
  ¬ hasSingletonBump U c₀ μ →
  blockAvgConditional (indicator U) m hm ≤ μ + ( (1/θ) * c₀ * μ + ε ) :=
by
  intro θ
  classical
  set N : ℕ := n - r + 1 with hN

  -- Global Xi bounds (not directly used but motivate the proof structure)
  have HμN :=
    avg_over_blocks_Xi_global_upper_at_muN
      hr hrn U μ hμ m hm_pos hm
  have Hsand :=
    (master_sandwich_for_Xi_ceiling
      hr hrn U μ hμ m hm_pos hm N rfl).1

  intro hNoBump

  -- From no_bump we get blockAvgConditional ≤ (1 + c₀) * μ
  have hbound := no_bump_implies_blockAvgConditional_upper
            hr hrn U hLC μ c₀ hc₀ m hm_pos hm hNoBump
  -- We need: (1 + c₀) * μ ≤ μ + ((1/θ) * c₀ * μ + ε), which follows from θ ≤ 1

  have hθpos : 0 < θ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hn_pos : 0 < (n : ℝ) := by
      have : 0 < n := Nat.lt_trans hr hrn
      exact Nat.cast_pos.mpr this
    exact div_pos hr_pos hn_pos

  have hμ_nonneg : 0 ≤ μ := by
    -- μ = mean (indicator U) = avg (indicator U)
    -- indicator U S is either 0 or 1, so the average is non-negative
    rw [hμ, mean, avg]
    have hsum_nonneg : 0 ≤ ∑ S, indicator U S := by
      apply Finset.sum_nonneg
      intro S _
      unfold indicator
      split_ifs <;> norm_num
    have hcard_pos : 0 < (Fintype.card (Slice n r) : ℝ) := by
      have : 0 < Fintype.card (Slice n r) := card_slice_pos (Nat.le_of_lt hrn)
      exact_mod_cast this
    exact div_nonneg hsum_nonneg (le_of_lt hcard_pos)

  have hθ_le_one : θ ≤ 1 := by
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt hrn)
    have hn_pos : 0 < (n : ℝ) := by
      have : 0 < n := Nat.lt_trans hr hrn
      exact Nat.cast_pos.mpr this
    exact (div_le_one hn_pos).mpr hr_le_n

  have key : (1 + c₀) * μ ≤ μ + ((1/θ) * c₀ * μ + ε) := by
    have eq1 : (1 + c₀) * μ = μ + c₀ * μ := by ring
    rw [eq1]
    -- Need: μ + c₀ * μ ≤ μ + ((1/θ) * c₀ * μ + ε)
    -- i.e., c₀ * μ ≤ (1/θ) * c₀ * μ + ε
    have hc0μ_nonneg : 0 ≤ c₀ * μ := mul_nonneg (le_of_lt hc₀) hμ_nonneg
    have h_inv_ge : 1 ≤ 1/θ := by
      exact one_le_one_div hθpos hθ_le_one
    have h_scale : c₀ * μ ≤ (1/θ) * c₀ * μ := by
      calc c₀ * μ
          = 1 * (c₀ * μ) := by ring
        _ ≤ (1/θ) * (c₀ * μ) := by
            exact mul_le_mul_of_nonneg_right h_inv_ge hc0μ_nonneg
        _ = (1/θ) * c₀ * μ := by ring
    calc μ + c₀ * μ
        ≤ μ + (1/θ) * c₀ * μ := by linarith
      _ ≤ μ + ((1/θ) * c₀ * μ + ε) := by linarith [hε]

  exact le_trans hbound key

/-- **Prefix average to tail pointwise bound**: If the average conditional mean over the
first `m` coordinates is at most `μ + δ`, then every coordinate in the tail (indices `≥ m`)
has conditional mean at most `μ + δ`.

For left-compressed families, coordinate conditional means are monotonically non-increasing
(by `alpha_monotone`). Thus the last coordinate in the prefix (index `m-1`) has the smallest
conditional mean among the first `m` coordinates, so its value is at most the prefix average.
Any tail coordinate `j ≥ m` then has conditional mean `≤` that of `m-1`, hence `≤ μ + δ`. -/
lemma tail_pointwise_upper_from_blockAvg
  {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ δ : ℝ)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n)
  (hAvg :
    blockAvgConditional (indicator U) m hm ≤ μ + δ) :
  ∀ j : Fin n, m ≤ (j : ℕ) →
    conditionalMean (indicator U) j ≤ μ + δ :=
by
  classical
  set α : Fin n → ℝ := conditionalMean (indicator U)

  intro j hj_ge
  -- The key index: k = m - 1, the last coordinate in the prefix
  have hm1_lt_m : m - 1 < m := Nat.pred_lt (ne_of_gt hm_pos)
  let iLast : Fin m := ⟨m - 1, hm1_lt_m⟩
  let k : Fin n := Fin.castLE hm iLast
  have hk_val : (k : ℕ) = m - 1 := by
    simp [k, iLast]

  -- Since j ≥ m > m - 1 = k, we have k < j
  have hkltj : k < j := by
    have : m - 1 < (j : ℕ) := lt_of_lt_of_le (Nat.pred_lt (ne_of_gt hm_pos)) hj_ge
    exact (Fin.lt_def).2 (by simpa [hk_val])

  -- By monotonicity (alpha_monotone): α j ≤ α k since k < j
  have h_tail : α j ≤ α k := by
    have hmono := alpha_monotone hr hrn U hLC (i:=k) (j:=j) hkltj
    simpa [α] using hmono

  -- Since α is non-increasing, α k ≤ α i for all i in the prefix (as k is the last index)
  have h_each : ∀ i : Fin m, α k ≤ α (Fin.castLE hm i) := by
    intro i
    have hile : (Fin.castLE hm i).val ≤ k.val := by
      simpa [hk_val] using Nat.le_pred_of_lt i.is_lt
    -- Either i < k (use monotonicity) or i = k (trivial)
    by_cases hlt : (Fin.castLE hm i) < k
    · have hmono_i := alpha_monotone hr hrn U hLC (i:=(Fin.castLE hm i)) (j:=k) hlt
      simpa [α] using hmono_i
    · -- i = k since i ≤ k and not i < k
      have : (Fin.castLE hm i) = k := by
        have : (Fin.castLE hm i) ≤ k := (Fin.le_iff_val_le_val).2 hile
        exact le_antisymm this (by
          have : k.val ≤ (Fin.castLE hm i).val := le_of_not_gt hlt
          exact (Fin.le_iff_val_le_val).2 this)
      simp [α, this]

  -- α k ≤ avg of α over prefix ≤ μ + δ (since avg preserves pointwise inequality)
  have h_k_le_avg :
      α k ≤ blockAvgConditional (indicator U) m hm := by
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    have havg :=
      avg_le_of_pointwise
        (α := Fin m)
        (f := fun _ : Fin m => α k)
        (g := fun i : Fin m => α (Fin.castLE hm i))
        (by intro i; exact h_each i)
    -- Average of a constant equals that constant
    have hconst :
      avg (fun _ : Fin m => α k) = (α k) := by
      have hcard : Fintype.card (Fin m) ≠ 0 := by simpa using (ne_of_gt hm_pos)
      unfold avg
      exact sum_const_div_fintype_card (α k) hcard
    simpa [blockAvgConditional, hconst] using havg

  -- Chain: α j ≤ α k ≤ blockAvgConditional ≤ μ + δ
  have : α j ≤ blockAvgConditional (indicator U) m hm :=
    le_trans h_tail h_k_le_avg
  exact le_trans this hAvg

/-- **No bump implies tail pointwise upper bound**: In the absence of a singleton bump and
with a calibrated tail hypothesis, every coordinate `j ≥ m` has conditional mean at most
`μ + ((1/θ) * c₀ * μ + ε)`.

This combines `no_bump_prefix_with_eps` (which bounds the block average) with
`tail_pointwise_upper_from_blockAvg` (which propagates prefix averages to tail coordinates
via monotonicity of conditional means for left-compressed families). -/
lemma no_bump_tail_pointwise_upper
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (c₀ ε : ℝ) (hc₀ : 0 < c₀) (hε : 0 < ε)
  (m : ℕ) (hm_pos : 0 < m) (hm : m ≤ n)
  (hTail :
     let θ : ℝ := (r : ℝ) / (n : ℝ)
     let N : ℕ := n - r + 1
     avgMinTailR n r m (le_of_lt hrn) (μ * (N : ℝ)) ≤ ε * θ * (m : ℝ))
  (hNoBump : ¬ hasSingletonBump U c₀ μ) :
  ∀ j : Fin n, m ≤ (j : ℕ) →
    conditionalMean (indicator U) j
      ≤ μ + ((1 / ((r : ℝ) / (n : ℝ))) * c₀ * μ + ε) :=
by
  intro j hj_ge
  -- First get the block-average bound from no_bump_prefix_with_eps
  have Hprefix :=
    no_bump_prefix_with_eps
      hr hrn U hLC μ hμ c₀ ε hc₀ hε m hm_pos hm hTail hNoBump
  -- Then propagate to tail coordinates via tail_pointwise_upper_from_blockAvg
  exact tail_pointwise_upper_from_blockAvg
      hr (le_of_lt hrn) U hLC μ
      ((1 / ((r : ℝ) / (n : ℝ))) * c₀ * μ + ε) m hm_pos hm
      (by exact Hprefix) j hj_ge

end Slice.UniqueTester
