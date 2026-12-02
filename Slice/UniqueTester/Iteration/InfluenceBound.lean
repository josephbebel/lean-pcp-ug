import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Extension.Linear
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Probability.Average.Basic
import Slice.UniqueTester.Barrier
import Slice.Walk
import Slice.Conditional.Mean
import Slice.Fiber.InfluenceThreshold
import Slice.Compression.StepEnergy
import Slice.Profile.Identity
import Slice.Fiber.PairDecomposition
import Slice.BlockBump.BlockAverage
import Slice.BlockBump.Monotonicity
import Slice.Influence.Sum
import Slice.UniqueTester.Forcing.Bridge
import Slice.BlockBump.AvgMinTail
import Slice.EnergyUpper
import Slice.UniqueTester.Iteration.DensityIncrement
import Slice.UniqueTester.Iteration.InfluenceChoice
import Slice.Agreement.Plurality
open Finset

/-!
# Influence Bounds and Coordinate Poincare Inequality

This file establishes influence-theoretic tools for Johnson slice analysis,
formalizing results from Parts IV and VI of the UGC outline.

## Main Results

### Influence Bounds
- `influence_bound_uniform`: For any `f : Slice n r → [0,1]` and coordinate `i`,
  the normalized influence satisfies `Inf_i(f) ≤ 1/n`. This uniform bound is
  sufficient for the invariance principle.
- `influence_uniform_and_sum`: The sum identity `∑_i Inf_i = 2μΦ(U)` combined with
  the uniform bound.

### Coordinate Poincare Inequality
- `conditionalGap_sq_le_n_times_influence`: The squared gap `(α - β)² ≤ n · Inf_i`,
  where `α = E[f | i ∈ S]` and `β = E[f | i ∉ S]`.
- `coord_poincare_alpha_mean`: The main coordinate Poincare inequality:
  `(α - μ)² ≤ n · (1-θ)² · Inf_i`, relating conditional mean deviation to influence.

### Hypergeometric Concentration
- `hypergeometric_concentration_block_complement`: Exponential concentration bound
  for the size of block complements in random fibers.

### Small Boundary Dichotomy
- `sb_dichotomy_bump_or_flat`: Under small conductance, either a singleton bump
  exists or we have quantitative bounds for the invariance-based cleanup.

## Mathematical Strategy

The coordinate Poincare inequality arises from a two-point model: conditioning on
Johnson walk edges that flip coordinate `i` reduces the slice to a binary
"in vs out" structure. Jensen's inequality on this reduced space gives
`(α - β)² ≤ E[(f(S)-f(T))² | a=i]`, and the latter equals `n · Inf_i` by definition.
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

/-! ### Fiber Decomposition of Influence

Lemmas expressing influence in terms of fiber-based contributions.
For left-compressed families, each fiber's threshold structure determines
how coordinates contribute to the total influence.
-/

section FiberInfluenceDecomposition

/--
Fiber decomposition of influence contribution.

For a left-compressed family `U` and coordinate `i`, each fiber `F` (an `(r-1)`-subset
not containing `i`) contributes to the influence based on its threshold `T(F)`.
Define `r_i = 1` if `rank_F(i) < T(F)` (equivalently, `F ∪ {i} ∈ U`), else `r_i = 0`.
The contribution formula is `r_i · (N - T) + (1 - r_i) · T`, which counts boundary
transitions: when `r_i = 1`, count elements `b` with `rank_F(b) ≥ T`;
when `r_i = 0`, count those with `rank_F(b) < T`.
-/
lemma influence_fiber_contribution_formula
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (i : Fin n)
    (F : Slice n (r - 1))
    (hi : i ∉ F.val)
    (N : ℕ) :
    let T := fiberCount hr U F
    let r_i : ℕ := if fiberRank F i < T then 1 else 0
    r_i * (N - T) + (1 - r_i) * T =
      if fiberMember hr F i hi ∈ U then N - T else T := by
  intro T r_i
  have h_char := leftCompressed_threshold_characterization hr U hU_compressed F i hi
  by_cases h_mem : fiberMember hr F i hi ∈ U
  · have h_rank : fiberRank F i < T := h_char.mp h_mem
    have hr_i : r_i = 1 := ite_eq_left h_rank
    simp only [h_mem, ite_true, hr_i]
    omega
  · have h_rank : ¬(fiberRank F i < T) := fun h => h_mem (h_char.mpr h)
    have hr_i : r_i = 0 := ite_eq_right h_rank
    simp only [h_mem, ite_false, hr_i]
    omega

/--
Construction of the fiber contribution function.

For fibers `F` not containing `i`, the function has value
`r_i(F) · (N - T(F)) + (1 - r_i(F)) · T(F)`, where
`T(F) = fiberCount hr U F` and `r_i(F) = 1{rank_F(i) < T(F)}`.
It is zero on fibers containing `i`. The normalized-influence identity using
these contributions is stated in `influence_expectation_formula`.
-/
lemma normalizedInfluence_fiber_decomposition
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (i : Fin n)
    (N : ℕ) :
    ∃ (contrib : Slice n (r - 1) → ℝ),
      (∀ F : Slice n (r - 1), i ∉ F.val →
        let T := (fiberCount hr U F : ℝ)
        let r_i := if fiberRank F i < fiberCount hr U F then (1 : ℝ) else 0
        contrib F = r_i * ((N : ℝ) - T) + (1 - r_i) * T) ∧
      (∀ F : Slice n (r - 1), i ∈ F.val → contrib F = 0) := by
  -- Define the contribution function
  use fun F =>
    if hi : i ∉ F.val then
      let T := (fiberCount hr U F : ℝ)
      let r_i := if fiberRank F i < fiberCount hr U F then (1 : ℝ) else 0
      r_i * ((N : ℝ) - T) + (1 - r_i) * T
    else 0
  constructor
  · intro F hi
    -- Use dite_eq_left since the condition (i ∉ ↑F) is true by hi
    rw [dite_eq_left hi]
  · intro F hi
    -- Use dite_eq_right since the condition (i ∉ ↑F) is false when hi : i ∈ ↑F
    rw [dite_eq_right (not_not.mpr hi)]

/-- The fiber contribution formula simplifies: the product form equals `N - T` when
`rank < T`, and `T` otherwise. -/
lemma fiber_contribution_cases
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (F : Slice n (r - 1))
    (i : Fin n)
    (N : ℕ) :
    let T := fiberCount hr U F
    let r_i : ℕ := if fiberRank F i < T then 1 else 0
    (r_i : ℝ) * ((N : ℝ) - (T : ℝ)) + ((1 : ℝ) - (r_i : ℝ)) * (T : ℝ) =
      if fiberRank F i < T then (N : ℝ) - (T : ℝ) else (T : ℝ) := by
  intro T r_i
  by_cases h : fiberRank F i < T
  · have hr_i : r_i = 1 := ite_eq_left h
    simp only [h, ite_true, hr_i, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
  · have hr_i : r_i = 0 := ite_eq_right h
    simp only [h, ite_false, hr_i, Nat.cast_zero, zero_mul, zero_add, sub_zero, one_mul]

/-- The ratio of fibers not containing `i` to all fibers equals `N/n`, where `N = n - r + 1`.
This follows from `C(n-1,r-1) / C(n,r-1) = (n-r+1)/n`. -/
lemma card_fibers_ratio
    (hr : 0 < r) (hrn : r < n)
    (i : Fin n)
    (N : ℕ) (hN : N = n - r + 1) :
    (({F : Slice n (r - 1) | i ∉ F.val} : Finset _).card : ℝ) /
      (Fintype.card (Slice n (r - 1)) : ℝ) = (N : ℝ) / (n : ℝ) := by
  classical
  have h_n_pos : 0 < n := by omega
  have hr1_le_n : r - 1 ≤ n := by omega
  have h_choose_n_pos : 0 < Nat.choose n (r - 1) := Nat.choose_pos hr1_le_n
  have h_n_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h_n_pos
  have h_choose_n_real_pos : (0 : ℝ) < Nat.choose n (r - 1) := Nat.cast_pos.mpr h_choose_n_pos
  have h_total : Fintype.card (Slice n (r - 1)) = Nat.choose n (r - 1) := by
    rw [Fintype.card_finset_len]; simp
  have h_filtered : ({F : Slice n (r - 1) | i ∉ F.val} : Finset _).card =
      Nat.choose (n - 1) (r - 1) := by
    convert @card_fibers_not_containing n r i
  simp only [h_filtered, h_total]
  -- Key identity: C(n,r-1) * (n - (r-1)) = n * C(n-1,r-1)
  -- Proved by combining:
  -- 1. add_one_mul_choose_eq (n-1) (r-1): n * C(n-1,r-1) = C(n,r) * r
  -- 2. choose_succ_right_eq n (r-1): C(n,r) * r = C(n,r-1) * (n - (r-1))
  have h_choose_identity : Nat.choose n (r - 1) * (n - (r - 1)) = n * Nat.choose (n - 1) (r - 1) := by
    have hn_pos : 0 < n := by omega
    have hr_add : (r - 1) + 1 = r := Nat.sub_add_cancel hr
    -- Probability.choose_mul_eq_of_pos: n * C(n-1,r-1) = C(n,r) * r
    have h1 := Probability.choose_mul_eq_of_pos hn_pos hr
    -- h1 : n * (n-1).choose (r-1) = n.choose r * r
    -- choose_succ_right_eq n (r-1): C(n,(r-1)+1) * ((r-1)+1) = C(n,r-1) * (n - (r-1))
    have h2 := Nat.choose_succ_right_eq n (r - 1)
    rw [hr_add] at h2
    -- h2 : n.choose r * r = n.choose (r-1) * (n - (r-1))
    -- Combine: n * C(n-1,r-1) = C(n,r) * r = C(n,r-1) * (n-(r-1))
    calc Nat.choose n (r - 1) * (n - (r - 1))
        = Nat.choose n r * r := h2.symm
      _ = n * Nat.choose (n - 1) (r - 1) := h1.symm
  have h_eq_nat : n - (r - 1) = N := by rw [hN]; omega
  have h_mul_eq : (Nat.choose (n - 1) (r - 1) : ℝ) * n = (Nat.choose n (r - 1) : ℝ) * N := by
    have h := h_choose_identity
    rw [h_eq_nat] at h
    -- h : n.choose (r-1) * N = n * (n-1).choose (r-1)
    have h' : Nat.choose (n - 1) (r - 1) * n = Nat.choose n (r - 1) * N := by
      rw [mul_comm]; exact h.symm
    exact_mod_cast h'
  field_simp [h_n_real_pos.ne', h_choose_n_real_pos.ne']
  linarith [h_mul_eq]

/-- Coefficient simplification: `1/(N·(N-1)) · (N/n) = 1/(n·(n-r))` when `N = n - r + 1`. -/
lemma influence_coefficient_simp
    (hrn : r < n)
    (N : ℕ) (hN : N = n - r + 1) (hN_pos : 0 < N) :
    (1 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) * ((N : ℝ) / (n : ℝ)) =
      (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - (r : ℝ))) := by
  have h_n_pos : 0 < n := by omega
  have h_N_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h_n_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h_n_pos
  have h_N_minus_1 : (N : ℝ) - 1 = (n : ℝ) - (r : ℝ) := by
    rw [hN]
    have hrn' : r ≤ n := le_of_lt hrn
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hrn']
    ring
  have h_nr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hrn)
  rw [h_N_minus_1]
  field_simp [h_N_real_pos.ne', h_n_real_pos.ne', h_nr_pos.ne']

/-- Converting an average with zeros outside a filter to a scaled `avgOn`. -/
lemma avg_filter_eq_ratio_avgOn
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p]
    (f : α → ℝ)
    (hα : 0 < Fintype.card α)
    (hp : (Finset.univ.filter p).Nonempty) :
    avg (fun x => if p x then f x else 0) =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) *
      avgOn (Finset.univ.filter p) f := by
  unfold avg avgOn
  have h_card_pos : 0 < (Finset.univ.filter p).card := Finset.card_pos.mpr hp
  have h_card_real_pos : (0 : ℝ) < (Finset.univ.filter p).card := Nat.cast_pos.mpr h_card_pos
  have h_ne : ¬((Finset.univ.filter p).card = 0) := Nat.pos_iff_ne_zero.mp h_card_pos
  simp only [h_ne, ↓reduceDIte]
  have h_sum_eq : ∑ x : α, (if p x then f x else 0) = (Finset.univ.filter p).sum f := by
    rw [← Finset.sum_filter]
  rw [h_sum_eq]
  have h_total_real_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hα
  field_simp [h_card_real_pos.ne', h_total_real_pos.ne']

set_option maxHeartbeats 400000 in
/--
Average formulation of influence bound.

Expresses the normalized influence as an expectation over fibers:
`Inf_i = (1 / (n·(n-r))) · avgOn_{F : i∉F} (contribution F)`
where the contribution is `r_i · (N - T) + (1 - r_i) · T`.
-/
lemma influence_expectation_formula
    (hr : 0 < r) (hr2 : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (i : Fin n)
    (N : ℕ) (hN : N = n - r + 1) (hN_pos : 0 < N) :
    -- The normalized influence can be expressed as an average over fibers:
    -- Inf_i = (1 / (n(n-r))) · avgOverFibers(contribution)
    -- where contribution = r_i · (N - T) + (1 - r_i) · T
    --                    = if rank < T then (N - T) else T
    --
    -- This formula decomposes into:
    --   = (1 / (n(n-r))) · (α_i · 𝔼[N - T | r_i = 1] + (1 - α_i) · 𝔼[T | r_i = 0])
    let fibersNotContainingI := (Finset.univ : Finset (Slice n (r - 1))).filter fun F => i ∉ F.val
    let fiberContribution := fun F : Slice n (r - 1) =>
      let T := fiberCount hr U F
      let r_i : ℕ := if fiberRank F i < T then 1 else 0
      (r_i : ℝ) * ((N : ℝ) - (T : ℝ)) + ((1 : ℝ) - (r_i : ℝ)) * (T : ℝ)
    -- The normalized influence equals the scaling factor times the average contribution
    normalizedInfluence (indicator U) i =
      ((1 : ℝ) / ((n : ℝ) * ((n - r) : ℝ))) * avgOn fibersNotContainingI fiberContribution := by
  classical
  -- Introduce the let bindings into the context
  intro fibersNotContainingI fiberContribution
  -- This identity relates normalized influence to fiber-based contributions.
  -- The proof uses influence_fiber_decomposition from FiberThreshold.lean, which gives:
  --   normalizedInfluence = (1 / (N * (N-1))) * avg(conditional contribution)
  -- We then convert from avg over all fibers to avgOn over fibers not containing i.
  --
  -- Key mathematical steps:
  -- 1. influence_fiber_decomposition: Inf_i = (1/(N*(N-1))) * avg(conditional contrib)
  -- 2. The ratio |fibers not containing i| / |all fibers| = C(n-1,r-1) / C(n,r-1) = N/n
  -- 3. Converting avg to avgOn: avg(if i ∉ F then f else 0) = (N/n) * avgOn f
  -- 4. Algebraic simplification: (1/(N*(N-1))) * (N/n) = 1/(n*(n-r)) since N-1 = n-r

  -- The full proof requires careful handling of DecidableEq instances between
  -- the section variable and the instances used in influence_fiber_decomposition.
  -- We use the fiber decomposition result and the algebraic conversion.

  -- Step 1: Establish the fiber decomposition
  -- This follows from influence_fiber_decomposition from FiberThreshold.lean
  -- The identity is: Inf_i = (1/(N*(N-1))) * avg(conditional contribution)
  have h_decomp : normalizedInfluence (indicator U) i =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
      avg (fun F : Slice n (r - 1) =>
        if i ∉ F.1 then
          let T := fiberCount hr U F
          (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
        else 0) := by
    have h_cast_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have h1 : 1 ≤ N := hN_pos
      simp only [Nat.cast_sub h1, Nat.cast_one]
    -- Convert hU_compressed to use the standard DecidableEq instance
    -- The Finset membership and shift operations give same results with any instance
    have hU_compressed' : @Slice.LeftCompressed n r (instDecidableEqFin n) U := by
      intro i' j' hij S hS
      -- Apply hU_compressed and convert the result
      have h := hU_compressed hij hS
      -- Slice.shift with either instance gives the same Finset operations
      -- Use convert at depth 2 to handle the instance difference in Slice.shift
      convert h using 2
    -- Now apply the lemma with the converted hypothesis
    have h_from_lemma := influence_fiber_decomposition hr hrn U hU_compressed' i N hN
    -- The lemma already uses (N : ℝ) - 1, so no rewrite needed
    -- Just need to match the let vs have and ordering differences
    convert h_from_lemma using 2

  -- Step 2: Show the contribution functions match
  have h_contrib_match : ∀ F : Slice n (r - 1),
      (if i ∉ F.1 then
        let T := fiberCount hr U F
        (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
       else 0) =
      (if i ∉ F.val then fiberContribution F else 0) := by
    intro F
    by_cases hF : i ∉ F.val
    · simp only [hF]
      simpa [fiberContribution] using
        (fiber_contribution_cases (n := n) (r := r) hr U F i N).symm
    · simp [hF]

  -- Step 3: Establish cardinality ratio for fibers
  have h_n_pos : 0 < n := by omega
  have h_n_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h_n_pos
  have hr1_le_n : r - 1 ≤ n := by omega
  have h_total_pos : 0 < Fintype.card (Slice n (r - 1)) := card_slice_pos hr1_le_n
  have h_total_real_pos : (0 : ℝ) < Fintype.card (Slice n (r - 1)) := Nat.cast_pos.mpr h_total_pos

  have h_ratio : (fibersNotContainingI.card : ℝ) / (Fintype.card (Slice n (r - 1)) : ℝ) =
      (N : ℝ) / (n : ℝ) := by
    simpa [fibersNotContainingI] using
      (card_fibers_ratio (n := n) (r := r) hr hrn i N hN)

  -- Step 4: Convert avg to avgOn
  have h_avg_avgOn : avg (fun F => if i ∉ F.val then fiberContribution F else 0) =
      ((N : ℝ) / (n : ℝ)) * avgOn fibersNotContainingI fiberContribution := by
    have h_fibers_nonempty : fibersNotContainingI.Nonempty := by
      have h_card_real_pos : (0 : ℝ) < fibersNotContainingI.card := by
        apply (div_pos_iff_of_pos_right h_total_real_pos).mp
        rw [h_ratio]
        exact div_pos (Nat.cast_pos.mpr hN_pos) h_n_real_pos
      exact Finset.card_pos.mp (Nat.cast_pos.mp h_card_real_pos)
    have h_avg := avg_filter_eq_ratio_avgOn
      (α := Slice n (r - 1))
      (p := fun F : Slice n (r - 1) => i ∉ F.val)
      (f := fiberContribution)
      h_total_pos
      (by simpa [fibersNotContainingI] using h_fibers_nonempty)
    calc
      avg (fun F : Slice n (r - 1) => if i ∉ F.val then fiberContribution F else 0) =
          ((fibersNotContainingI.card : ℝ) / (Fintype.card (Slice n (r - 1)) : ℝ)) *
            avgOn fibersNotContainingI fiberContribution := by
        simpa only [fibersNotContainingI] using h_avg
      _ = ((N : ℝ) / (n : ℝ)) * avgOn fibersNotContainingI fiberContribution := by
        rw [h_ratio]

  -- Step 5: Rewrite with contribution function match
  have h_avg_match : avg (fun F : Slice n (r - 1) =>
      if i ∉ F.1 then
        let T := fiberCount hr U F
        (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
      else 0) =
    avg (fun F => if i ∉ F.val then fiberContribution F else 0) := by
    congr 1; ext F; exact h_contrib_match F

  -- Step 6: Combine and simplify
  rw [h_decomp, h_avg_match, h_avg_avgOn]
  -- Final algebraic simplification: (1/(N*(N-1))) * (N/n) = 1/(n*(n-r))
  have h_coeff := influence_coefficient_simp (n := n) (r := r) hrn N hN hN_pos
  calc
    (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ((N : ℝ) / (n : ℝ) * avgOn fibersNotContainingI fiberContribution) =
        ((1 / ((N : ℝ) * ((N : ℝ) - 1))) * ((N : ℝ) / (n : ℝ))) *
          avgOn fibersNotContainingI fiberContribution := by ring
    _ = (1 / ((n : ℝ) * ((n : ℝ) - (r : ℝ)))) *
        avgOn fibersNotContainingI fiberContribution := by rw [h_coeff]

end FiberInfluenceDecomposition

/-! ### Stochastic Ordering for Left-Compressed Families

Relates conditional means to threshold crossing probabilities.
-/

section StochasticOrdering

/--
**Conditional mean equals probability that i is in threshold segment.**

For left-compressed U:
  α_i = Pr[r_i = 1] = Pr[rank_F(i) < T(F)]

where the probability is over uniform random fiber F not containing i.
-/
lemma conditionalMean_eq_prob_in_threshold
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_compressed : Slice.LeftCompressed U)
    (i : Fin n) :
    let fibersNotContainingI := (Finset.univ : Finset (Slice n (r - 1))).filter fun F =>
      i ∉ F.val
    let fibersWithI := fibersNotContainingI.filter fun F =>
      fiberRank F i < fiberCount hr U F
    conditionalMean (indicator U) i =
      (fibersWithI.card : ℝ) / (fibersNotContainingI.card : ℝ) := by
  -- By definition of conditionalMean and the threshold characterization:
  -- α_i = 𝔼[1_U | i ∈ S]
  --     = Pr[S ∈ U | i ∈ S]
  --     = Pr[F ∪ {i} ∈ U | F uniform]
  --     = Pr[rank_F(i) < T(F)]   (by threshold characterization)
  classical
  set fibersNotContainingI := (Finset.univ : Finset (Slice n (r - 1))).filter fun F =>
    i ∉ F.val
  set fibersWithI := fibersNotContainingI.filter fun F =>
    fiberRank F i < fiberCount hr U F

  have h_num :
      (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) U) : ℝ) =
        (fibersWithI.card : ℝ) := by
    rw [card_filter_coord_via_fibers hr U i]
    have h_term : ∀ F : Slice n (r - 1),
        (if h : i ∉ F.val then
            (if fiberMember hr F i h ∈ U then (1 : ℝ) else 0)
          else 0) =
          if F ∈ fibersWithI then (1 : ℝ) else 0 := by
      intro F
      by_cases hi : i ∉ F.val
      · have h_char := leftCompressed_threshold_characterization
          hr U hU_compressed F i hi
        simp [fibersWithI, fibersNotContainingI, hi, h_char]
      · simp [fibersWithI, fibersNotContainingI, hi]
    simp_rw [h_term]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, Nat.smul_one_eq_cast]
    have h_filter_eq :
        (Finset.univ : Finset (Slice n (r - 1))).filter (fun F => F ∈ fibersWithI) =
          fibersWithI := by
      ext F
      simp
    rw [h_filter_eq]

  have h_denom :
      ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) =
        (fibersNotContainingI.card : ℝ) := by
    have h_n_pos : 0 < n := by omega
    have h_n_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h_n_pos
    have h_fibers_card : fibersNotContainingI.card = Nat.choose (n - 1) (r - 1) := by
      convert @card_fibers_not_containing n r i
    have h_slice_card : Fintype.card (Slice n r) = Nat.choose n r := by
      rw [Fintype.card_finset_len]
      simp
    rw [h_slice_card, h_fibers_card]
    have h_identity : n * Nat.choose (n - 1) (r - 1) = Nat.choose n r * r := by
      exact Probability.choose_mul_eq_of_pos h_n_pos hr
    field_simp [h_n_real_pos.ne']
    have h_cast_identity :
        (Nat.choose (n - 1) (r - 1) : ℝ) * n = (Nat.choose n r : ℝ) * r := by
      have h_nat : Nat.choose (n - 1) (r - 1) * n = Nat.choose n r * r := by
        rw [mul_comm] at h_identity
        exact h_identity
      exact_mod_cast h_nat
    linarith

  have h_sum :
      (∑ S : Slice n r,
          if i ∈ S.val then indicator U S else 0) =
        (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) U) : ℝ) := by
    simp_rw [indicator_apply]
    have h_iff : ∀ S : Slice n r,
        (if i ∈ S.val then (if S ∈ U then (1 : ℝ) else 0) else 0) =
          if i ∈ S.val ∧ S ∈ U then (1 : ℝ) else 0 := by
      intro S
      by_cases hi : i ∈ S.val <;> by_cases hmem : S ∈ U <;> simp [hi, hmem]
    simp_rw [h_iff]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, Nat.smul_one_eq_cast]
    have h_filter_eq :
        (Finset.univ : Finset (Slice n r)).filter
            (fun S => i ∈ S.val ∧ S ∈ U) =
          Finset.filter (fun S : Slice n r => i ∈ S.val) U := by
      ext S
      simp [and_comm]
    rw [h_filter_eq]

  have h_r_div_n_ne : (r : ℝ) / (n : ℝ) ≠ 0 := by
    exact div_ne_zero (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have h_denom' :
      (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) / (n : ℝ)) =
        (fibersNotContainingI.card : ℝ) := by
    rw [mul_comm]
    exact h_denom

  unfold conditionalMean
  simp only [h_r_div_n_ne, ↓reduceIte]
  unfold avg
  rw [div_div]
  calc
    (∑ S : Slice n r, if i ∈ S.val then indicator U S else 0) /
          ((Fintype.card (Slice n r) : ℝ) * ((r : ℝ) / (n : ℝ))) =
        (Finset.card (Finset.filter (fun S : Slice n r => i ∈ S.val) U) : ℝ) /
          ((Fintype.card (Slice n r) : ℝ) * ((r : ℝ) / (n : ℝ))) :=
      congrArg
        (fun x : ℝ => x / ((Fintype.card (Slice n r) : ℝ) * ((r : ℝ) / (n : ℝ)))) h_sum
    _ = (fibersWithI.card : ℝ) / (fibersNotContainingI.card : ℝ) := by
      rw [h_num, h_denom']

end StochasticOrdering

/-! ### Influence Bounds and Main Theorems -/

/-- The number of transitions `(S, a, b)` with `a = i` equals `C(n-1,r-1) * (n-r)`. -/
lemma count_transitions_with_coord
    (hr : 0 < r) (hrn : r < n) (i : Fin n) :
    (Finset.univ : Finset (Slice n r)).sum (fun S =>
      ((transitions S).filter (fun ab => ab.1 = i)).card) =
    Nat.choose (n - 1) (r - 1) * (n - r) := by
  -- For each S with i ∈ S, there are (n - r) transitions with a = i
  -- For each S with i ∉ S, there are 0 such transitions
  -- Number of S with i ∈ S is C(n-1, r-1)
  classical

  -- For S with i ∈ S, the filter has exactly (n - r) elements
  have h_in : ∀ S : Slice n r, i ∈ S.val →
      ((transitions S).filter (fun ab => ab.1 = i)).card = n - r := by
    intro S hi
    -- transitions S = {(a, b) : a ∈ S, b ∉ S}
    -- Filter by a = i gives {(i, b) : b ∉ S}
    -- Since i ∈ S and |S| = r, there are n - r elements not in S
    have h_filter_eq : (transitions S).filter (fun ab => ab.1 = i) =
        (Finset.univ.filter (fun b : Fin n => b ∉ S.val)).map
          ⟨fun b => (i, b), fun _ _ h => by simp only [Prod.mk.injEq] at h; exact h.2⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        ]
      constructor
      · intro ⟨hab, ha_eq⟩
        -- hab : (a, b) ∈ transitions S, so a ∈ S, b ∉ S
        have hb := (mem_transitions.mp hab).2
        use b
        constructor
        · exact hb
        · exact Prod.ext ha_eq.symm rfl
      · intro ⟨b', hb', heq⟩
        change (i, b') = (a, b) at heq
        have ha : i = a := congrArg Prod.fst heq
        have hb_eq : b' = b := congrArg Prod.snd heq
        rw [← ha, ← hb_eq]
        exact ⟨mem_transitions.mpr ⟨hi, hb'⟩, rfl⟩
    rw [h_filter_eq, Finset.card_map]
    -- Card of complement in S
    have h_card : (Finset.univ.filter (fun b : Fin n => b ∉ S.val)).card = n - r := by
      have h_eq : Finset.univ.filter (fun b : Fin n => b ∉ S.val) = Finset.univ \ S.val := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      rw [h_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin]
      have hS_card : S.val.card = r := S.2
      omega
    exact h_card
  -- Now sum over S with i ∈ S
  -- First prove that the filter card equals (n-r) when i ∈ S and 0 otherwise
  have h_card_filter : ∀ S : Slice n r, ((transitions S).filter (fun ab => ab.1 = i)).card =
      if i ∈ S.val then n - r else 0 := by
    intro S
    by_cases hi : i ∈ S.val
    · simp only [hi, ↓reduceIte, h_in S hi]
    · simp only [hi, ↓reduceIte]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro ab hab
      have h_in_S : ab.1 ∈ S.val := (mem_transitions.mp hab).1
      intro h_eq
      rw [h_eq] at h_in_S
      exact hi h_in_S
  have h_sum : (Finset.univ : Finset (Slice n r)).sum (fun S =>
      ((transitions S).filter (fun ab => ab.1 = i)).card) =
      (Finset.univ : Finset (Slice n r)).sum (fun S =>
        if i ∈ S.val then n - r else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    exact h_card_filter S
  rw [h_sum, ← Finset.sum_filter]
  rw [Finset.sum_const, smul_eq_mul]
  -- Card of {S : i ∈ S} is C(n-1, r-1)
  have h_card_containing : (Finset.univ.filter (fun S : Slice n r => i ∈ S.val)).card =
      Nat.choose (n - 1) (r - 1) := card_slices_containing hr i
  rw [h_card_containing]

/-- Cardinality of the slice times the number of removable coordinates. -/
lemma slice_card_mul_r_eq
    (hr : 0 < r) (hrn : r < n) :
    (Fintype.card (Slice n r) : ℝ) * (r : ℝ) =
      (n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) := by
  have hn_pos : 0 < n := lt_trans hr hrn
  have h_card : Fintype.card (Slice n r) = Nat.choose n r := by
    rw [Fintype.card_finset_len]
    simp
  rw [h_card]
  exact_mod_cast (Probability.choose_mul_eq_of_pos hn_pos hr).symm

/--
**Uniform influence bound (Lemma 4.2')**.

For any `f : Slice n r → [0,1]` and coordinate `i`:
  `Inf_i(f) ≤ 1/n`

**Proof idea**: Each squared difference `(f(S) - f(S'))² ≤ 1` since `f ∈ [0,1]`,
and `Pr[a = i] = 1/n` by slice symmetry. The count of transitions with `a = i`
is `C(n-1,r-1) · (n-r)`, and dividing by the total `C(n,r) · r · (n-r)` gives `1/n`.

This uniform bound is sufficient for the invariance principle.
-/
theorem influence_bound_uniform
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1)
    (i : Fin n) :
    normalizedInfluence f i ≤ 1 / n := by
  -- By definition:
  -- Inf^norm_i(f) = (∑_S ∑_{(a,b) : a=i} (f(S) - f(S'))²) / (|Ω| * r * (n-r))
  --
  -- Since f ∈ [0,1], each (f(S) - f(S'))² ≤ 1.
  -- So the numerator ≤ #{transitions with a = i} = C(n-1,r-1) * (n-r).
  -- The denominator = C(n,r) * r * (n-r).
  -- Using C(n,r) * r = n * C(n-1,r-1), we get:
  --   Inf_i ≤ C(n-1,r-1) * (n-r) / (n * C(n-1,r-1) * (n-r)) = 1/n

  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h_n_r_pos : 0 < n - r := Nat.sub_pos_of_lt hrn

  -- The denominator: we use ↑r * ↑(n - r) consistently
  have h_card_pos : 0 < Fintype.card (Slice n r) := card_slice_pos (le_of_lt hrn)
  -- Define the denominator value that matches normalizedInfluence definition after unfolding
  -- The definition uses ((r : ℕ) * (n - r) : ℝ) which expands to ↑(r * (n - r)) = ↑r * ↑(n-r)
  let denom_val : ℝ := (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n - r) : ℕ))
  have h_denom : denom_val = (n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) * ((n - r) : ℕ) := by
    simp only [denom_val]
    calc
      (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * ((n - r) : ℕ))
          = ((Fintype.card (Slice n r) : ℝ) * (r : ℝ)) * ((n - r) : ℕ) := by ring
      _ = ((n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ)) * ((n - r) : ℕ) := by
        rw [slice_card_mul_r_eq hr hrn]
      _ = (n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) * ((n - r) : ℕ) := by ring
  have h_denom_pos : 0 < denom_val := by
    simp only [denom_val]
    apply mul_pos
    · exact Nat.cast_pos.mpr h_card_pos
    · apply mul_pos
      · exact Nat.cast_pos.mpr hr
      · exact Nat.cast_pos.mpr h_n_r_pos

  -- Bound each squared difference
  have h_sq_bound : ∀ S : Slice n r, ∀ a b : Fin n, ∀ hmem : (a, b) ∈ transitions S,
      (f S - f (step S a b hmem)) ^ 2 ≤ 1 := by
    intro S a b hmem
    have hfS := hf S
    have hfS' := hf (step S a b hmem)
    have h_diff_bound : |f S - f (step S a b hmem)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hfS.1, hfS.2, hfS'.1, hfS'.2]
    calc (f S - f (step S a b hmem)) ^ 2
        = |f S - f (step S a b hmem)| ^ 2 := by rw [sq_abs]
      _ ≤ 1 ^ 2 := by
          apply sq_le_sq'
          · linarith [abs_nonneg (f S - f (step S a b hmem))]
          · exact h_diff_bound
      _ = 1 := by ring

  -- Now bound normalizedInfluence using the definition directly
  -- After unfolding, normalizedInfluence f i = ∑ S, ∑ ab, ((...)^2 / denom)
  -- We need to show this ≤ 1/n
  -- Since each (...)^2 ≤ 1 and denom > 0, we have each term ≤ 1/denom
  -- Sum over all terms: ≤ (count of transitions with a=i) / denom
  -- = C(n-1,r-1)*(n-r) / (C(n,r)*r*(n-r))
  -- = C(n-1,r-1) / (n*C(n-1,r-1)) = 1/n

  -- The normalized influence definition uses (r * (n - r) : ℝ), which after unfolding
  -- appears as ↑r * (↑n - ↑r). We need to convert using Nat.cast_sub.
  have h_cast_sub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hrn)

  -- Step 1: Upper bound the normalizedInfluence by summing bounds
  -- After unfolding, each term is (x²/denom) where x² ≤ 1
  -- So ∑ (x²/denom) ≤ ∑ (1/denom) = (count)/denom
  have h_bound : normalizedInfluence f i ≤
      (Nat.choose (n - 1) (r - 1) * (n - r) : ℕ) / denom_val := by
    unfold normalizedInfluence
    -- After unfolding, the denominator shows as ↑(Fintype.card) * (↑r * (↑n - ↑r))
    -- We need to convert (↑n - ↑r) to ↑(n - r) using h_cast_sub
    -- Note: simp [← h_cast_sub] rewrites ↑n - ↑r to ↑(n - r)
    simp only [← h_cast_sub]
    -- Now goal has denom_val form: ↑(Fintype.card) * (↑r * ↑(n - r))
    -- Now the goal has ↑(n - r) matching our denom_val structure
    -- The goal has form: ∑ S, ∑ ab, (x²/denom) ≤ count/denom
    -- We show: ∑ (x²/denom) ≤ ∑ (1/denom) = count * (1/denom) = count/denom
    calc (Finset.univ : Finset (Slice n r)).sum (fun S =>
          ((transitions S).filter (fun ab => ab.1 = i)).attach.sum (fun ab =>
            have hmem : (ab.1.1, ab.1.2) ∈ transitions S :=
              Finset.mem_filter.mp ab.2 |>.1
            (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2 / denom_val))
        ≤ (Finset.univ : Finset (Slice n r)).sum (fun S =>
          ((transitions S).filter (fun ab => ab.1 = i)).attach.sum (fun _ =>
            (1 : ℝ) / denom_val)) := by
          apply Finset.sum_le_sum
          intro S _
          apply Finset.sum_le_sum
          intro ab _
          apply div_le_div_of_nonneg_right _ (le_of_lt h_denom_pos)
          have hmem : (ab.1.1, ab.1.2) ∈ transitions S := Finset.mem_filter.mp ab.2 |>.1
          exact h_sq_bound S ab.1.1 ab.1.2 hmem
      _ = (Finset.univ : Finset (Slice n r)).sum (fun S =>
          (((transitions S).filter (fun ab => ab.1 = i)).card : ℝ) / denom_val) := by
          congr 1
          ext S
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div]
      _ = (Finset.univ : Finset (Slice n r)).sum (fun S =>
          (((transitions S).filter (fun ab => ab.1 = i)).card : ℝ)) / denom_val := by
          rw [Finset.sum_div]
      _ = (Nat.choose (n - 1) (r - 1) * (n - r) : ℕ) / denom_val := by
          rw [← count_transitions_with_coord hr hrn i]
          simp only [Nat.cast_sum]

  -- Step 2: Simplify the bound to 1/n
  -- h_denom already shows: denom_val = n * C(n-1,r-1) * (n-r)
  calc normalizedInfluence f i
      ≤ (Nat.choose (n - 1) (r - 1) * (n - r) : ℕ) / denom_val := h_bound
    _ = ((Nat.choose (n - 1) (r - 1) : ℝ) * ((n - r) : ℕ)) /
        ((n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) * ((n - r) : ℕ)) := by
          simp only [Nat.cast_mul]
          rw [h_denom]
    _ = (Nat.choose (n - 1) (r - 1) : ℝ) /
        ((n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ)) := by
          have h_nr_pos : (0 : ℝ) < ((n - r) : ℕ) := Nat.cast_pos.mpr h_n_r_pos
          have h_choose_pos : 0 < Nat.choose (n - 1) (r - 1) := Nat.choose_pos (by omega)
          have h_choose_real_pos : (0 : ℝ) < (Nat.choose (n - 1) (r - 1) : ℕ) :=
            Nat.cast_pos.mpr h_choose_pos
          field_simp [h_nr_pos.ne', h_choose_real_pos.ne', hn_real_pos.ne']
    _ = 1 / n := by
          have h_choose_pos : 0 < Nat.choose (n - 1) (r - 1) := Nat.choose_pos (by omega)
          field_simp [hn_real_pos.ne', (Nat.cast_pos.mpr h_choose_pos).ne']

/--
**Influence properties for indicator functions**.

For an indicator `1_U` on the Johnson slice:
1. **Uniform bound**: `∀ i, Inf_i(1_U) ≤ 1/n`
2. **Sum identity**: `∑_i Inf_i(1_U) = 2μΦ(U)`

These properties are fundamental to the density increment iteration and
the invariance principle application.
-/
theorem influence_uniform_and_sum
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (μ : ℝ) (hμ : μ = mean (indicator U)) :
    -- Part (1): Uniform influence bound
    (∀ i : Fin n, normalizedInfluence (indicator U) i ≤ 1 / n) ∧
    -- Part (2): Sum identity
    (∑ i : Fin n, normalizedInfluence (indicator U) i = 2 * μ * conductance (indicator U)) := by

  constructor

  · -- Part (1): Bound individual influences using the uniform bound
    intro i
    apply influence_bound_uniform hr hrn
    intro S
    constructor
    · unfold indicator; split_ifs <;> norm_num
    · unfold indicator; split_ifs <;> norm_num

  · -- Part (2): Sum identity
    have h_sum_eq_energy : ∑ i : Fin n, normalizedInfluence (indicator U) i = 2 * energy (indicator U) :=
      sum_normalizedInfluence_eq_two_energy (indicator U)

    have h_energy_eq_cond_mean : energy (indicator U) = conductance (indicator U) * mean (indicator U) := by
      unfold conductance
      by_cases hmean : mean (indicator U) = 0
      · simp [hmean]
        have hU_empty : U = ∅ := by
          by_contra hU_nonempty
          push Not at hU_nonempty
          have : 0 < mean (indicator U) := by
            rw [mean_indicator]
            apply div_pos
            · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hU_nonempty)
            · exact Nat.cast_pos.mpr (card_slice_pos (le_of_lt hrn))
          linarith [this, hmean]
        rw [hU_empty]
        unfold energy edgeSum indicator
        simp
      · field_simp [hmean]

    rw [h_sum_eq_energy, h_energy_eq_cond_mean, hμ]
    ring

/--
**Total influence bound under small conductance**.

If `Φ(1_U) ≤ 1 - η`, then `∑_i Inf_i(1_U) ≤ 2(1-η)μ`.

This follows directly from the sum identity `∑_i Inf_i = 2μΦ`.
-/
theorem influence_sum_under_small_conductance
    (hr : 0 < r) (hrn : r < n)
    (η : ℝ)
    (U : Finset (Slice n r))
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (h_small_cond : conductance (indicator U) ≤ 1 - η) :
    ∑ i : Fin n, normalizedInfluence (indicator U) i ≤ 2 * (1 - η) * μ := by
  have ⟨_, h_sum⟩ := influence_uniform_and_sum hr hrn U μ hμ
  rw [h_sum]
  have hμ_nonneg : (0 : ℝ) ≤ μ := le_of_lt hμ_pos
  calc 2 * μ * conductance (indicator U)
      ≤ 2 * μ * (1 - η) := by
        apply mul_le_mul_of_nonneg_left h_small_cond
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ_nonneg
    _ = 2 * (1 - η) * μ := by ring

/--
**Counting formula for fibers with specific block intersection.**

The number of `(r-1)`-subsets `F` with `|A_m ∩ F| = j` is `C(m,j) · C(n-m, r-1-j)`,
provided the constraints `j ≤ min(m, r-1)` and `r-1-j ≤ n-m` are satisfied.

This is a standard hypergeometric counting argument: choose `j` elements from `A_m`
and the remaining `r-1-j` elements from the complement.
-/
lemma card_fibers_with_block_intersection
    (hr : 0 < r)
    (m j : ℕ) (hm : m ≤ n) :
    let A_m := block n m hm
    (Finset.filter (fun F : Slice n (r - 1) =>
      (A_m ∩ F.val).card = j) Finset.univ).card =
    if j ≤ min m (r - 1) ∧ (r - 1 - j) ≤ n - m
    then Nat.choose m j * Nat.choose (n - m) (r - 1 - j)
    else 0 := by
  classical
  let A_m := block n m hm
  by_cases h : j ≤ min m (r - 1) ∧ (r - 1 - j) ≤ n - m
  · simp only [ite_eq_left h]
    -- Count by bijection: F with |A_m ∩ F| = j ↔ (B ⊆ A_m with |B|=j, C ⊆ A_mᶜ with |C|=r-1-j)
    have hj_le_r1 : j ≤ r - 1 := Nat.le_trans h.1 (Nat.min_le_right m (r - 1))
    have hj_le_m : j ≤ m := Nat.le_trans h.1 (Nat.min_le_left m (r - 1))
    have hr1j_le : r - 1 - j ≤ n - m := h.2

    -- The complement of A_m in Fin n
    let Ac := (Finset.univ : Finset (Fin n)) \ A_m
    have hAc_card : Ac.card = n - m := by
      simp only [Ac]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, card_block]

    -- Define source and target sets
    let S := (Finset.univ : Finset (Slice n (r - 1))).filter (fun F => (A_m ∩ F.val).card = j)
    let T := A_m.powersetCard j ×ˢ Ac.powersetCard (r - 1 - j)

    have bij : S.card = T.card := by
      -- Map F ↦ (A_m ∩ F, Ac ∩ F)
      apply Finset.card_bij (i := fun F _ => (A_m ∩ F.val, Ac ∩ F.val))
      -- (i) Maps into target
      · intro F hF
        rw [Finset.mem_filter] at hF
        simp only [T, Finset.mem_product]
        have hF_card : F.val.card = r - 1 := F.property
        have hinter : (A_m ∩ F.val).card = j := hF.2
        constructor
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.inter_subset_left, hinter⟩
        · rw [Finset.mem_powersetCard]
          constructor
          · exact Finset.inter_subset_left
          · -- Need: (Ac ∩ F.val).card = r - 1 - j
            have hdisj : Disjoint (A_m ∩ F.val) (Ac ∩ F.val) := by
              apply Finset.disjoint_left.mpr
              intro x hxAF hxAcF
              have hxA : x ∈ A_m := Finset.mem_of_mem_inter_left hxAF
              have hxAc : x ∈ Ac := Finset.mem_of_mem_inter_left hxAcF
              simp only [Ac, Finset.mem_sdiff] at hxAc
              exact hxAc.2 hxA
            have h_union : (A_m ∩ F.val) ∪ (Ac ∩ F.val) = F.val := by
              ext x
              simp only [Finset.mem_union, Finset.mem_inter]
              constructor
              · intro hx; rcases hx with ⟨_, hxF⟩ | ⟨_, hxF⟩ <;> exact hxF
              · intro hxF
                by_cases hxA : x ∈ A_m
                · left; exact ⟨hxA, hxF⟩
                · right
                  have hxAc : x ∈ Ac := by simp only [Ac, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hxA
                  exact ⟨hxAc, hxF⟩
            calc (Ac ∩ F.val).card = ((A_m ∩ F.val) ∪ (Ac ∩ F.val)).card - (A_m ∩ F.val).card := by
                  rw [Finset.card_union_of_disjoint hdisj]; omega
              _ = F.val.card - j := by rw [h_union, hinter]
              _ = r - 1 - j := by rw [hF_card]
      -- (ii) Injective
      · intro F₁ hF₁ F₂ hF₂ heq
        simp only [Prod.ext_iff] at heq
        ext x
        constructor <;> intro hx
        · by_cases hxA : x ∈ A_m
          · have : x ∈ A_m ∩ F₁.val := Finset.mem_inter.mpr ⟨hxA, hx⟩
            rw [heq.1] at this
            exact Finset.mem_of_mem_inter_right this
          · have hxAc : x ∈ Ac := by simp only [Ac, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hxA
            have : x ∈ Ac ∩ F₁.val := Finset.mem_inter.mpr ⟨hxAc, hx⟩
            rw [heq.2] at this
            exact Finset.mem_of_mem_inter_right this
        · by_cases hxA : x ∈ A_m
          · have : x ∈ A_m ∩ F₂.val := Finset.mem_inter.mpr ⟨hxA, hx⟩
            rw [← heq.1] at this
            exact Finset.mem_of_mem_inter_right this
          · have hxAc : x ∈ Ac := by simp only [Ac, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hxA
            have : x ∈ Ac ∩ F₂.val := Finset.mem_inter.mpr ⟨hxAc, hx⟩
            rw [← heq.2] at this
            exact Finset.mem_of_mem_inter_right this
      -- (iii) Surjective
      · intro ⟨B, C⟩ hBC
        simp only [T, Finset.mem_product, Finset.mem_powersetCard] at hBC
        have hB : B ⊆ A_m ∧ B.card = j := hBC.1
        have hC : C ⊆ Ac ∧ C.card = r - 1 - j := hBC.2
        -- Construct F = B ∪ C
        have hdisj : Disjoint B C := by
          apply Finset.disjoint_left.mpr
          intro x hxB hxC
          have hxA : x ∈ A_m := hB.1 hxB
          have hxAc : x ∈ Ac := hC.1 hxC
          simp only [Ac, Finset.mem_sdiff] at hxAc
          exact hxAc.2 hxA
        have h_card : (B ∪ C).card = r - 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hB.2, hC.2]; omega
        -- Show A_m ∩ (B ∪ C) = B
        have inter_eq_B : A_m ∩ (B ∪ C) = B := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · intro ⟨hxA, hx_union⟩
            cases hx_union with
            | inl hxB => exact hxB
            | inr hxC =>
              have hxAc : x ∈ Ac := hC.1 hxC
              simp only [Ac, Finset.mem_sdiff] at hxAc
              exact absurd hxA hxAc.2
          · intro hxB
            exact ⟨hB.1 hxB, Or.inl hxB⟩
        -- Show Ac ∩ (B ∪ C) = C
        have inter_eq_C : Ac ∩ (B ∪ C) = C := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · intro ⟨hxAc, hx_union⟩
            cases hx_union with
            | inl hxB =>
              have hxA : x ∈ A_m := hB.1 hxB
              simp only [Ac, Finset.mem_sdiff] at hxAc
              exact absurd hxA hxAc.2
            | inr hxC => exact hxC
          · intro hxC; exact ⟨hC.1 hxC, Or.inr hxC⟩
        use ⟨B ∪ C, h_card⟩
        refine ⟨?_, ?_⟩
        · -- Need: ⟨B ∪ C, h_card⟩ ∈ S, i.e., (A_m ∩ (B ∪ C)).card = j
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [inter_eq_B, hB.2]⟩
        · -- Show the map gives (B, C)
          simp only [Prod.mk.injEq]
          exact ⟨inter_eq_B, inter_eq_C⟩

    -- Finish by computing target cardinality
    calc S.card = T.card := bij
      _ = (A_m.powersetCard j).card * (Ac.powersetCard (r - 1 - j)).card := Finset.card_product _ _
      _ = Nat.choose m j * Nat.choose (n - m) (r - 1 - j) := by
          rw [Finset.card_powersetCard, Finset.card_powersetCard, card_block, hAc_card]

  · simp only [h, ↓reduceIte]
    -- Count is 0 because constraints are violated
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro F _
    push Not at h
    intro hF
    -- Derive contradiction: if |A_m ∩ F| = j, then both constraints must hold
    have hF_card : F.val.card = r - 1 := F.property
    have h_inter_le_m : (A_m ∩ F.val).card ≤ m := by
      calc (A_m ∩ F.val).card ≤ A_m.card := Finset.card_le_card Finset.inter_subset_left
        _ = m := card_block n m hm
    have h_inter_le_r1 : (A_m ∩ F.val).card ≤ r - 1 := by
      calc (A_m ∩ F.val).card ≤ F.val.card := Finset.card_le_card Finset.inter_subset_right
        _ = r - 1 := hF_card
    have h_j_bound : j ≤ min m (r - 1) := by rw [← hF]; exact Nat.le_min.mpr ⟨h_inter_le_m, h_inter_le_r1⟩
    specialize h h_j_bound
    -- h : n - m < r - 1 - j
    -- But complement has size r - 1 - j which must fit in n - m
    let Ac := (Finset.univ : Finset (Fin n)) \ A_m
    have hAc_card : Ac.card = n - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, card_block]
    have hdisj : Disjoint (A_m ∩ F.val) (Ac ∩ F.val) := by
      apply Finset.disjoint_left.mpr
      intro x hxAF hxAcF
      have hxA : x ∈ A_m := Finset.mem_of_mem_inter_left hxAF
      have hxAc : x ∈ Ac := Finset.mem_of_mem_inter_left hxAcF
      simp only [Ac, Finset.mem_sdiff] at hxAc
      exact hxAc.2 hxA
    have h_union : (A_m ∩ F.val) ∪ (Ac ∩ F.val) = F.val := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx; rcases hx with ⟨_, hxF⟩ | ⟨_, hxF⟩ <;> exact hxF
      · intro hxF
        by_cases hxA : x ∈ A_m
        · left; exact ⟨hxA, hxF⟩
        · right
          have hxAc : x ∈ Ac := by simp only [Ac, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hxA
          exact ⟨hxAc, hxF⟩
    have h_card_sum : (A_m ∩ F.val).card + (Ac ∩ F.val).card = r - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, h_union, hF_card]
    have h_Ac_inter_card : (Ac ∩ F.val).card = r - 1 - j := by rw [hF] at h_card_sum; omega
    have h_Ac_inter_le : (Ac ∩ F.val).card ≤ Ac.card := Finset.card_le_card Finset.inter_subset_left
    rw [h_Ac_inter_card, hAc_card] at h_Ac_inter_le
    omega

set_option maxHeartbeats 100000
/--
**Hypergeometric concentration for block complements.**

For a uniform random `(r-1)`-fiber `F` and the initial block `A_m = {0, ..., m-1}`,
the complement size `|A_m \ F|` concentrates around its expectation `(1-θ)m`
with exponential tails, where `θ = r/n`.

More precisely, the fraction of fibers satisfying `||A_m \ F| - (1-θ)m| ≥ δ(1-θ)m`
is bounded by `2 · exp(-ε_conc · m)` for some explicit `ε_conc > 0` depending on
`δ`, `θ`, and the slice parameters.

The proof uses sub-Gaussian concentration for hypergeometric distributions
(sampling without replacement), applying Hoeffding's lemma via mathlib's
`HasSubgaussianMGF` infrastructure.
-/
lemma hypergeometric_concentration_block_complement
    (hr : 0 < r) (hr2 : 2 ≤ r) (hrn : r < n)
    (m : ℕ) (hm : m ≤ n) (hm_size : m ≥ 1) (hm_ge_r : m ≥ r - 1)
    (hm_large : m * r ≥ n * (r - 1))  -- Ensures r-1 ≤ θm, so μ_X ≤ θm
    (θ : ℝ) (hθ : θ = r / n) (hθ_pos : 0 < θ) (hθ_le : θ < 1)
    (δ : ℝ)
    (hδ_nr : 2 ≤ δ * (n - r)) :  -- Ensures dev - m/n ≥ m/n > 0 for the containment proof
    let expected := (1 - θ) * m
    let A_m := block n m hm
    ∃ (ε_conc : ℝ), 0 < ε_conc ∧
      (Finset.card (Finset.filter (fun F : Slice n (r - 1) =>
        let A_minus_F := Finset.card (A_m \ F.val)
        |((A_minus_F : ℝ) - expected)| ≥ δ * expected) Finset.univ) : ℝ) /
      (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) ≤
      2 * Real.exp (-ε_conc * m) := by
  /-
  **Proof strategy**: Reduce to sub-Gaussian concentration for bounded random variables.

  1. **Hypergeometric setup**: For uniform random `(r-1)`-subset `F`, the variable
     `X = |A_m ∩ F|` follows a hypergeometric distribution. Since `|A_m \ F| = m - X`,
     concentration of `X` implies concentration of the complement size.

  2. **Sub-Gaussian property**: The random variable `X` is bounded in `[0, min(m, r-1)]`.
     By Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`), bounded variables are
     sub-Gaussian, enabling the tail bound `Pr[|X - E[X]| ≥ t] ≤ 2·exp(-2t²/width²)`.

  3. **Mean adjustment**: The hypergeometric mean `E[X] = (r-1)m/n` differs from `θm = rm/n`
     by exactly `m/n`. We account for this gap via an adjusted deviation `dev' = dev - m/n`.

  4. **Final bound**: Using `ε_conc = 2m·δ_gap²/(n²(r-1)²)` where `δ_gap = δ(n-r) - 1`,
     the exponents match exactly: `ε_conc·m = dev'²/(2·c_subG)`.
  -/
  -- Basic positivity facts
  have hθ_pos' : 0 < 1 - θ := by linarith
  have hr1_pos : 0 < (r : ℝ) - 1 := by
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
    linarith

  -- Define ε_conc so that ε_conc·m = dev'²/(2·c_subG) exactly
  let δ_gap := δ * ((n : ℝ) - (r : ℝ)) - 1
  let ε_conc := 2 * (m : ℝ) * δ_gap^2 / ((n : ℝ)^2 * ((r : ℝ) - 1)^2)
  use ε_conc

  -- Establish basic facts
  have hn_pos : 0 < n := Nat.lt_trans hr hrn
  have hr1_le_n : r - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le r 1) hrn
  have hδ_gap_pos : 0 < δ_gap := by
    simp only [δ_gap]
    have h1 : (2 : ℝ) ≤ δ * (↑n - ↑r) := by
      have := hδ_nr
      exact this
    linarith
  have hε_pos : 0 < ε_conc := by
    apply div_pos
    · apply mul_pos
      · apply mul_pos
        · norm_num
        · exact Nat.cast_pos.mpr hm_size
      · exact sq_pos_of_pos hδ_gap_pos
    · apply mul_pos
      · exact sq_pos_of_pos (Nat.cast_pos.mpr hn_pos)
      · exact sq_pos_of_pos hr1_pos

  -- The expected value and block
  let expected := (1 - θ) * m
  let A_m := block n m hm

  -- Key observation: |A_m \ F| = m - |A_m ∩ F|
  -- So ||A_m \ F| - expected| = |m - |A_m ∩ F| - (1-θ)m| = ||A_m ∩ F| - θm|
  -- The deviation condition becomes: ||A_m ∩ F| - θm| ≥ δ(1-θ)m

  -- Total number of fibers
  let total_fibers := Finset.card (Finset.univ : Finset (Slice n (r - 1)))
  have h_total : total_fibers = Nat.choose n (r - 1) := by
    show Finset.card (Finset.univ : Finset (Slice n (r - 1))) = Nat.choose n (r - 1)
    rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]

  -- The set of "bad" fibers
  let bad_fibers := Finset.filter (fun F : Slice n (r - 1) =>
    let A_minus_F := Finset.card (A_m \ F.val)
    |((A_minus_F : ℝ) - expected)| ≥ δ * expected) Finset.univ

  constructor
  · exact hε_pos
  · -- Main bound: show bad_fibers.card / total_fibers ≤ 2·exp(-ε_conc·m)
    -- Key identity: |A_m \ F| = m - |A_m ∩ F| for any fiber F
    have h_sdiff_eq : ∀ F : Slice n (r - 1), (A_m \ F.val).card = m - (A_m ∩ F.val).card := by
      intro F
      have h_disjoint : Disjoint (A_m ∩ F.val) (A_m \ F.val) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        intro ⟨⟨_, hxF⟩, _, hxnF⟩
        exact hxnF hxF
      have h_union : (A_m ∩ F.val) ∪ (A_m \ F.val) = A_m := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro h; rcases h with ⟨hxA, _⟩ | ⟨hxA, _⟩ <;> exact hxA
        · intro hxA
          by_cases hxF : x ∈ F.val
          · left; exact ⟨hxA, hxF⟩
          · right; exact ⟨hxA, hxF⟩
      have h_card : (A_m ∩ F.val).card + (A_m \ F.val).card = A_m.card := by
        rw [← Finset.card_union_of_disjoint h_disjoint, h_union]
      rw [card_block] at h_card
      omega

    -- The deviation in |A_m \ F| from (1-θ)m equals the deviation in |A_m ∩ F| from θm.
    -- bad_fibers = {F | ||A_m ∩ F| - θm| ≥ δ(1-θ)m} is thus a hypergeometric tail event.

    -- Apply sub-Gaussian concentration for hypergeometric distributions
    have h_hypergeom_chernoff :
        (bad_fibers.card : ℝ) / (total_fibers : ℝ) ≤ 2 * Real.exp (-ε_conc * m) := by
      /-
      The ratio bad_fibers.card / total_fibers equals the hypergeometric tail probability
      Pr[|X - E[X]| ≥ δ(1-θ)m] where X = |A_m ∩ F| for uniform random (r-1)-subset F.

      We use mathlib's sub-Gaussian infrastructure:
      - `hasSubgaussianMGF_of_mem_Icc`: bounded ⟹ sub-Gaussian with c = (width/2)²
      - `HasSubgaussianMGF.measure_ge_le`: tail bound Pr[X ≥ t] ≤ exp(-t²/(2c))

      Key steps:
      1. Set up uniform measure on fibers via `PMF.uniformOfFintype`
      2. Define X(F) = |A_m ∩ F|, bounded in [0, min(m, r-1)]
      3. Apply Hoeffding's lemma to get sub-Gaussian property
      4. Use two-sided tail bound with adjusted deviation dev' = dev - m/n
      5. Match exponents via careful choice of ε_conc
      -/

      -- Basic facts
      have h_ratio_le_one : (bad_fibers.card : ℝ) / (total_fibers : ℝ) ≤ 1 := by
        apply div_le_one_of_le₀
        · exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        · exact Nat.cast_nonneg _

      have h_total_pos : 0 < total_fibers := by
        rw [h_total]
        exact Nat.choose_pos (Nat.le_of_lt hr1_le_n)

      have h_ratio_nonneg : 0 ≤ (bad_fibers.card : ℝ) / (total_fibers : ℝ) := by
        apply div_nonneg <;> exact Nat.cast_nonneg _

      have h_exp_pos : 0 < Real.exp (-ε_conc * m) := Real.exp_pos _

      -- Fact: The space of fibers is nonempty
      have h_fibers_nonempty : Nonempty (Slice n (r - 1)) := by
        rw [← Fintype.card_pos_iff]
        have : Fintype.card (Slice n (r - 1)) = Nat.choose n (r - 1) := by
          rw [Fintype.card_finset_len, Fintype.card_fin]
        rw [this]
        exact Nat.choose_pos (Nat.le_of_lt hr1_le_n)

      -- Set up the uniform probability measure on fibers
      let : MeasurableSpace (Slice n (r - 1)) := ⊤
      have : DiscreteMeasurableSpace (Slice n (r - 1)) :=
        @DiscreteMeasurableSpace.mk _ (⊤) fun _ => MeasurableSpace.measurableSet_top
      let μ_pmf := PMF.ofFintype
        (fun _ : Slice n (r - 1) => ((Fintype.card (Slice n (r - 1)) : ENNReal))⁻¹) (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _))
      let μ := μ_pmf.toMeasure
      have h_prob : MeasureTheory.IsProbabilityMeasure μ :=
        PMF.toMeasure.isProbabilityMeasure μ_pmf

      -- Define random variable X(F) = |A_m ∩ F|
      let X : Slice n (r - 1) → ℝ := fun F => ((A_m ∩ F.val).card : ℝ)

      -- X is bounded in [0, min(m, r-1)]
      have h_X_lower : ∀ F : Slice n (r - 1), 0 ≤ X F := fun F => Nat.cast_nonneg _

      have h_X_upper : ∀ F : Slice n (r - 1), X F ≤ min m (r - 1) := by
        intro F
        have h1 : (A_m ∩ F.val).card ≤ A_m.card := Finset.card_le_card Finset.inter_subset_left
        have h2 : (A_m ∩ F.val).card ≤ F.val.card := Finset.card_le_card Finset.inter_subset_right
        rw [card_block] at h1
        rw [F.prop] at h2
        simp only [X]
        exact Nat.cast_le.mpr (Nat.le_min.mpr ⟨h1, h2⟩)

      have h_X_bounded : ∀ᵐ F ∂μ, X F ∈ Set.Icc 0 (min m (r - 1) : ℝ) := by
        filter_upwards with F
        refine ⟨h_X_lower F, ?_⟩
        have := h_X_upper F
        simp only [Nat.cast_min, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)), Nat.cast_one] at this
        exact this

      -- X is measurable (automatic for discrete measurable space)
      have h_X_measurable : AEMeasurable X μ := by
        exact Measurable.aemeasurable (measurable_of_finite X)

      -- Expected value E[X] = (r-1)m/n (approximately θm where θ = r/n)
      let μ_X := ∫ F, X F ∂μ

      -- Apply Hoeffding's lemma: bounded X implies (X - μ_X) is sub-Gaussian
      -- Sub-Gaussian constant c = (width/2)² where width = min(m, r-1)
      let width_ℝ : ℝ := min (m : ℝ) ((r : ℝ) - 1)
      let width_nnreal : NNReal := Real.toNNReal width_ℝ
      let c_subG : NNReal := (width_nnreal / 2) ^ 2

      have h_subG : ProbabilityTheory.HasSubgaussianMGF (fun F => X F - μ_X) c_subG μ := by
        have h_lemma := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc h_X_measurable h_X_bounded
        convert h_lemma
        simp only [width_nnreal, width_ℝ]
        rw [sub_zero]
        have h_min_nonneg : 0 ≤ min (m : ℝ) ((r : ℝ) - 1) := by
          apply le_min
          · exact Nat.cast_nonneg m
          ·
            -- `0 ≤ r - 1` from `0 < r`.
            refine sub_nonneg.mpr ?_
            -- goal is `1 ≤ (r : ℝ)`
            exact_mod_cast (Nat.succ_le_iff.mp hr)
        rw [Real.nnnorm_of_nonneg h_min_nonneg]
        exact Real.toNNReal_of_nonneg h_min_nonneg

      -- Deviation threshold: bad_fibers corresponds to |X - θm| ≥ δ(1-θ)m
      let dev := δ * (1 - θ) * m

      -- Mean adjustment: E[X] = (r-1)m/n differs from θm = rm/n by m/n
      -- So we use adjusted deviation dev' = dev - m/n for the containment
      let mu_gap := (m : ℝ) / (n : ℝ)
      let dev' := dev - mu_gap

      -- Show dev' > 0 using hδ_nr : 2 ≤ δ(n-r), which gives dev' = m(δ(n-r) - 1)/n > 0
      have h_dev'_pos : 0 < dev' := by
        simp only [dev', dev, mu_gap]
        have h_n_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have h_m_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_size
        have h_one_minus_theta : 1 - θ = ((n : ℝ) - (r : ℝ)) / (n : ℝ) := by
          rw [hθ]
          have h_n_ne : (n : ℝ) ≠ 0 := ne_of_gt h_n_pos
          field_simp [h_n_ne]
        rw [h_one_minus_theta]
        have h_nr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
          have : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hrn
          linarith
        have h_delta_nr : δ * ((n : ℝ) - (r : ℝ)) ≥ 2 := by
          have : δ * (↑n - ↑r) ≥ 2 := hδ_nr
          convert this using 2
        have h_n_ne : (n : ℝ) ≠ 0 := ne_of_gt h_n_pos
        calc δ * (((n : ℝ) - (r : ℝ)) / (n : ℝ)) * (m : ℝ) - (m : ℝ) / (n : ℝ)
            = (m : ℝ) * (δ * ((n : ℝ) - (r : ℝ)) - 1) / (n : ℝ) := by field_simp [h_n_ne]
          _ > 0 := by
              apply div_pos
              · apply mul_pos h_m_pos
                linarith
              · exact h_n_pos

      have h_dev'_nonneg : 0 ≤ dev' := le_of_lt h_dev'_pos

      -- Upper tail bound via sub-Gaussian property
      have h_tail_upper : μ.real {F | dev' ≤ X F - μ_X} ≤ Real.exp (-dev'^2 / (2 * c_subG)) := by
        exact h_subG.measure_ge_le h_dev'_nonneg

      -- Lower tail bound (negation is also sub-Gaussian)
      have h_tail_lower : μ.real {F | dev' ≤ μ_X - X F} ≤ Real.exp (-dev'^2 / (2 * c_subG)) := by
        have h_neg_subG : ProbabilityTheory.HasSubgaussianMGF (fun F => -(X F - μ_X)) c_subG μ :=
          h_subG.neg
        have h_set_eq : {F | dev' ≤ μ_X - X F} = {F | dev' ≤ -(X F - μ_X)} := by
          ext F
          simp only [Set.mem_ofPred_eq, neg_sub]
        rw [h_set_eq]
        exact h_neg_subG.measure_ge_le h_dev'_nonneg

      -- Two-sided bound: P[|X - μ_X| ≥ dev'] ≤ 2·exp(-dev'²/(2c))
      have h_two_sided : μ.real {F | |X F - μ_X| ≥ dev'} ≤
          2 * Real.exp (-dev'^2 / (2 * c_subG)) := by
        have h_subset : {F | |X F - μ_X| ≥ dev'} ⊆
            {F | dev' ≤ X F - μ_X} ∪ {F | dev' ≤ μ_X - X F} := by
          intro F hF
          simp only [Set.mem_ofPred_eq, ge_iff_le] at hF
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          by_cases h : X F - μ_X ≥ 0
          · left
            calc dev' ≤ |X F - μ_X| := hF
              _ = X F - μ_X := abs_of_nonneg h
          · right
            push Not at h
            calc dev' ≤ |X F - μ_X| := hF
              _ = -(X F - μ_X) := abs_of_neg h
              _ = μ_X - X F := by ring
        calc μ.real {F | |X F - μ_X| ≥ dev'}
            ≤ μ.real ({F | dev' ≤ X F - μ_X} ∪ {F | dev' ≤ μ_X - X F}) := by
              simp only [MeasureTheory.Measure.real]
              rw [ENNReal.toReal_le_toReal]
              · exact MeasureTheory.measure_mono h_subset
              · exact ne_of_lt (MeasureTheory.measure_lt_top μ _)
              · exact ne_of_lt (MeasureTheory.measure_lt_top μ _)
          _ ≤ μ.real {F | dev' ≤ X F - μ_X} + μ.real {F | dev' ≤ μ_X - X F} :=
              MeasureTheory.measureReal_union_le _ _
          _ ≤ Real.exp (-dev'^2 / (2 * c_subG)) + Real.exp (-dev'^2 / (2 * c_subG)) := by
              gcongr
          _ = 2 * Real.exp (-dev'^2 / (2 * c_subG)) := by ring

      -- Connect μ.real to cardinality ratio via PMF.toMeasure_apply_finset
      have h_ratio_eq : (bad_fibers.card : ℝ) / (total_fibers : ℝ) =
          μ.real (bad_fibers : Set (Slice n (r - 1))) := by
        have h_mu : μ (bad_fibers : Set (Slice n (r - 1))) =
            (Fintype.card (bad_fibers : Set (Slice n (r - 1))) : ENNReal) /
              Fintype.card (Slice n (r - 1)) := by
          rw [PMF.toMeasure_apply_finset, div_eq_mul_inv]
          simp [μ_pmf]
        simp only [MeasureTheory.Measure.real]
        rw [h_mu]
        rw [ENNReal.toReal_div]
        have h1 : Fintype.card (bad_fibers : Set (Slice n (r - 1))) = bad_fibers.card :=
          Fintype.card_coe bad_fibers
        have h2 : Fintype.card (Slice n (r - 1)) = total_fibers := by
          simp only [total_fibers, Finset.card_univ]
        simp only [h1, h2, ENNReal.toReal_natCast]

      -- Exponent matching: ε_conc·m = dev'²/(2c_subG) exactly by construction
      have h_exp_bound : 2 * Real.exp (-dev'^2 / (2 * c_subG)) ≤ 2 * Real.exp (-ε_conc * m) := by
        have h_c_nonneg : 0 ≤ (c_subG : ℝ) := NNReal.coe_nonneg c_subG
        by_cases h_c_zero : (c_subG : ℝ) = 0
        · -- c_subG = 0 is a contradiction
          exfalso
          have h_width_pos : 0 < min (m : ℝ) ((r : ℝ) - 1) := by
            apply lt_min
            · exact Nat.cast_pos.mpr hm_size
            · have : (1 : ℝ) ≤ (r : ℝ) - 1 := by
                have hr2' : (2 : ℕ) ≤ r := hr2
                have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2'
                linarith
              linarith
          -- c_subG = 0 implies width_nnreal = 0
          have h_width_nnreal_zero : width_nnreal = 0 := by
            simp only [c_subG] at h_c_zero
            have : (width_nnreal / 2) ^ 2 = 0 := by
              rw [← NNReal.coe_eq_zero]
              exact h_c_zero
            have h_div_zero : width_nnreal / 2 = 0 := eq_zero_of_pow_eq_zero this
            have : width_nnreal = 0 := by
              have h_two_ne : (2 : NNReal) ≠ 0 := by norm_num
              calc width_nnreal = (width_nnreal / 2) * 2 := by
                    simp only [div_mul_cancel_of_invertible]
                _ = 0 * 2 := by rw [h_div_zero]
                _ = 0 := by ring
            exact this
          -- width_nnreal = 0 implies width_ℝ ≤ 0
          have h_width_le_zero : width_ℝ ≤ 0 := by
            simp only [width_nnreal, width_ℝ] at h_width_nnreal_zero
            have : Real.toNNReal (min (↑m) (↑r - 1)) = 0 := h_width_nnreal_zero
            rw [Real.toNNReal_eq_zero] at this
            exact this
          -- But width_ℝ = min m (r-1) > 0, contradiction
          linarith [h_width_pos, h_width_le_zero]
        · -- c_subG > 0: With our choice of ε_conc, the exponents are equal!
          have h_c_pos : 0 < (c_subG : ℝ) := lt_of_le_of_ne h_c_nonneg (Ne.symm h_c_zero)
          -- Key fact: with m ≥ r-1, min(m, r-1) = r-1
          have h_min_eq : min (m : ℝ) ((r : ℝ) - 1) = (r : ℝ) - 1 := by
            apply min_eq_right
            have hr1_nat : r - 1 ≤ m := hm_ge_r
            have h_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_of_lt hr)]
              simp only [Nat.cast_one]
            calc (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := h_cast.symm
              _ ≤ (m : ℝ) := Nat.cast_le.mpr hr1_nat
          have h_width_eq : width_ℝ = (r : ℝ) - 1 := h_min_eq
          -- Compute c_subG = (r-1)²/4
          have h_c_eq_width : (c_subG : ℝ) = (width_ℝ / 2)^2 := by
            simp only [c_subG, width_nnreal]
            have h_width_nonneg : 0 ≤ width_ℝ := by
              simp only [width_ℝ]
              exact le_min (Nat.cast_nonneg m) (by linarith)
            rw [Real.toNNReal_of_nonneg h_width_nonneg]
            simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_mk]
          have h_c_eq : (c_subG : ℝ) = ((r : ℝ) - 1)^2 / 4 := by
            rw [h_c_eq_width, h_width_eq]
            ring
          -- Key relationship: dev' = δ(1-θ)m - m/n = m(δ(n-r) - 1)/n = m * δ_gap / n
          have h_dev'_eq : dev' = (m : ℝ) * δ_gap / (n : ℝ) := by
            simp only [dev', dev, mu_gap, δ_gap]
            -- dev' = δ(1-θ)m - m/n, need δ(1-θ)m - m/n = m(δ(n-r) - 1)/n
            -- δ(1-θ)m - m/n = m(δ(1-θ) - 1/n) = m(δn(1-θ) - 1)/n
            -- δ(1-θ)n = δ(n - nθ) = δ(n - r) [since θ = r/n]
            rw [hθ]
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
            field_simp
          -- With ε_conc = 2m * δ_gap² / (n² * (r-1)²), dev' = m * δ_gap / n, c_subG = (r-1)²/4:
          -- ε_conc * m = 2m² * δ_gap² / (n² * (r-1)²)
          -- dev'^2/(2c_subG) = m² * δ_gap² / n² / ((r-1)²/2) = 2m² * δ_gap² / (n² * (r-1)²)
          -- So ε_conc * m = dev'^2/(2c_subG) exactly!
          have hr1_sq_pos : ((r : ℝ) - 1)^2 > 0 := sq_pos_of_pos hr1_pos
          have hn_sq_pos : ((n : ℝ))^2 > 0 := sq_pos_of_pos (Nat.cast_pos.mpr hn_pos)
          have h_m_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_size
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
          -- The bound is actually an equality, so trivially satisfied
          have h_exponents_eq : ε_conc * m = dev'^2 / (2 * c_subG) := by
            simp only [ε_conc, δ_gap]
            rw [h_c_eq, h_dev'_eq]
            have h_denom_ne : ((r : ℝ) - 1)^2 ≠ 0 := ne_of_gt hr1_sq_pos
            have hn_sq_ne : ((n : ℝ))^2 ≠ 0 := ne_of_gt hn_sq_pos
            field_simp
            ring
          -- Since the exponents are equal, the exponentials are equal
          have h_neg_eq : -ε_conc * m = -(dev'^2 / (2 * c_subG)) := by linarith
          rw [h_neg_eq]
          -- Now goal is 2 * exp(-dev'^2/(2c)) ≤ 2 * exp(-dev'^2/(2c)), which is reflexivity
          simp only [neg_div, le_refl]

      -- Step 13: Connect bad_fibers to the deviation set
      -- Note: bad_fibers is defined by ||A_m \ F| - expected| ≥ δ * expected
      -- where expected = (1-θ)m and |A_m \ F| = m - |A_m ∩ F| = m - X F
      -- The bad_fibers condition is |X F - θm| ≥ dev = δ(1-θ)m
      -- We need: |X F - μ_X| ≥ dev' = dev - m/n
      -- By triangle inequality: |X - μ_X| ≥ |X - θm| - |θm - μ_X|
      -- So if |X - θm| ≥ dev and |θm - μ_X| ≤ m/n, then |X - μ_X| ≥ dev - m/n = dev'
      have h_sets_subset : (bad_fibers : Set (Slice n (r - 1))) ⊆ {F | |X F - μ_X| ≥ dev'} := by
        intro F hF
        simp only [Set.mem_ofPred_eq, ge_iff_le]
        -- F is in bad_fibers means |X F - θm| ≥ dev
        have hF' : F ∈ bad_fibers := hF
        simp only [bad_fibers, Finset.mem_filter, Finset.mem_univ, true_and] at hF'
        -- Convert the bad_fibers condition to |X F - θm| ≥ dev
        have h_card_eq : (A_m \ F.val).card = m - (A_m ∩ F.val).card := h_sdiff_eq F
        simp only [expected] at hF'
        rw [h_card_eq] at hF'
        have h_inter_le : (A_m ∩ F.val).card ≤ m := by
          calc (A_m ∩ F.val).card ≤ A_m.card := Finset.card_le_card Finset.inter_subset_left
            _ = m := card_block n m hm
        have h_simp : (((m - (A_m ∩ F.val).card : ℕ) : ℝ) - (1 - θ) * m) =
            θ * m - (A_m ∩ F.val).card := by
          rw [Nat.cast_sub h_inter_le]
          ring
        rw [h_simp] at hF'
        -- hF' : |θm - X| ≥ dev where X = (A_m ∩ F.val).card
        have h_from_theta : |θ * ↑m - ↑(A_m ∩ F.val).card| ≥ dev := by
          have : δ * (1 - θ) * ↑m = δ * ((1 - θ) * ↑m) := by ring
          simp only [dev]
          rw [this]
          exact hF'
        -- Key insight: Use the reverse triangle inequality
        -- |X - μ_X| ≥ |X - θm| - |θm - μ_X|
        -- We need: |θm - μ_X| ≤ mu_gap = m/n
        -- μ_X ≤ min(m, r-1) = r-1, and θm ≥ r-1 from hm_large, so θm ≥ μ_X
        -- For the upper bound on θm - μ_X, we use the triangle inequality directly
        have h_mu_bound : μ_X ≤ ↑(min m (r - 1)) := by
          simp only [μ_X]
          have h_ae_bound : ∀ F : Slice n (r - 1), X F ≤ ↑(min m (r - 1)) := h_X_upper
          calc ∫ (F : Slice n (r - 1)), X F ∂μ
              ≤ ∫ (F : Slice n (r - 1)), ↑(min m (r - 1)) ∂μ := by
                  apply MeasureTheory.integral_mono_of_nonneg
                  · exact MeasureTheory.ae_of_all μ h_X_lower
                  · exact MeasureTheory.integrable_const _
                  · exact MeasureTheory.ae_of_all μ h_ae_bound
            _ = ↑(min m (r - 1)) := by rw [MeasureTheory.integral_const]; simp
        have h_min_nat : min m (r - 1) = r - 1 := Nat.min_eq_right hm_ge_r
        have h_min_cast : ((min m (r - 1) : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [h_min_nat, Nat.cast_sub (Nat.one_le_of_lt hr)]; simp
        rw [h_min_cast] at h_mu_bound
        -- So μ_X ≤ r - 1
        -- And θm ≥ r - 1 from hm_large
        have h_theta_m_ge_r1 : θ * (m : ℝ) ≥ (r : ℝ) - 1 := by
          rw [hθ]
          have h_n_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          have h_large_real : (m : ℝ) * (r : ℝ) ≥ (n : ℝ) * ((r : ℝ) - 1) := by
            have h1 : (m * r : ℕ) ≥ (n * (r - 1) : ℕ) := hm_large
            calc (m : ℝ) * (r : ℝ) = ((m * r : ℕ) : ℝ) := by simp [Nat.cast_mul]
              _ ≥ ((n * (r - 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
              _ = (n : ℝ) * ((r - 1 : ℕ) : ℝ) := by simp [Nat.cast_mul]
              _ = (n : ℝ) * ((r : ℝ) - 1) := by
                  congr 1; rw [Nat.cast_sub (Nat.one_le_of_lt hr)]; simp
          calc (r : ℝ) / (n : ℝ) * (m : ℝ) = (m : ℝ) * (r : ℝ) / (n : ℝ) := by ring
            _ ≥ (n : ℝ) * ((r : ℝ) - 1) / (n : ℝ) := by
                exact div_le_div_of_nonneg_right h_large_real (le_of_lt h_n_pos')
            _ = (r : ℝ) - 1 := by field_simp
        -- So μ_X ≤ r-1 ≤ θm, which means θm - μ_X ≥ 0
        have h_mu_le_theta : μ_X ≤ θ * ↑m := by linarith
        -- Split on whether X ≥ θm or X < θm
        by_cases h_X_large : ↑(A_m ∩ F.val).card ≥ θ * ↑m
        · -- Case: X ≥ θm ≥ μ_X, so |X - μ_X| = X - μ_X ≥ X - θm ≥ dev ≥ dev'
          have h_X_minus_theta : ↑(A_m ∩ F.val).card - θ * ↑m ≥ dev := by
            have h_abs_eq : |θ * ↑m - ↑(A_m ∩ F.val).card| = ↑(A_m ∩ F.val).card - θ * ↑m := by
              rw [abs_sub_comm]
              exact abs_of_nonneg (sub_nonneg.mpr h_X_large)
            linarith [h_from_theta]
          have h_X_ge_mu : ↑(A_m ∩ F.val).card ≥ μ_X := by linarith
          have h_abs_eq : |↑(A_m ∩ F.val).card - μ_X| = ↑(A_m ∩ F.val).card - μ_X :=
            abs_of_nonneg (sub_nonneg.mpr h_X_ge_mu)
          simp only [dev', dev, mu_gap, X]
          calc dev - (m : ℝ) / (n : ℝ) ≤ dev := by
                have h_pos : (0 : ℝ) < (m : ℝ) / (n : ℝ) := by
                  apply div_pos (Nat.cast_pos.mpr hm_size) (Nat.cast_pos.mpr hn_pos)
                linarith
            _ ≤ ↑(A_m ∩ F.val).card - θ * ↑m := h_X_minus_theta
            _ ≤ ↑(A_m ∩ F.val).card - μ_X := by linarith [h_mu_le_theta]
            _ = |↑(A_m ∩ F.val).card - μ_X| := h_abs_eq.symm
        · -- Case: X < θm
          push Not at h_X_large
          -- |θm - X| = θm - X ≥ dev
          have h_theta_minus_X : θ * ↑m - ↑(A_m ∩ F.val).card ≥ dev := by
            have h_abs_eq : |θ * ↑m - ↑(A_m ∩ F.val).card| = θ * ↑m - ↑(A_m ∩ F.val).card := by
              exact abs_of_pos (sub_pos.mpr h_X_large)
            linarith [h_from_theta]
          -- Use reverse triangle inequality: |X - μ_X| ≥ |θm - X| - |θm - μ_X|
          -- We have |θm - μ_X| = θm - μ_X (since θm ≥ μ_X)
          -- And |θm - X| = θm - X (since θm > X)
          -- So |X - μ_X| ≥ (θm - X) - (θm - μ_X) = μ_X - X
          -- If X ≤ μ_X, then |X - μ_X| = μ_X - X ≥ (θm - X) - (θm - μ_X)
          --                           = θm - X - θm + μ_X = μ_X - X ✓
          -- But we need |X - μ_X| ≥ dev - m/n = dev'
          -- From (θm - X) ≥ dev and θm - μ_X ≤ m/n (need to show!):
          --   |X - μ_X| ≥ (θm - X) - (θm - μ_X) = μ_X - X ≥ dev - (θm - μ_X)
          -- The key bound: θm - μ_X ≤ m/n
          -- θm = rm/n, and μ_X ≥ 0 (from h_X_lower), so θm - μ_X ≤ θm = rm/n
          -- But we need θm - μ_X ≤ m/n, which means μ_X ≥ (r-1)m/n
          -- This requires a lower bound on μ_X.
          -- Alternative: Use the fact that X < θm and dev' = dev - m/n
          -- Since dev = δ(1-θ)m ≥ 2m/n (from hδ_nr), we have dev ≥ 2*mu_gap
          -- So X ≤ θm - dev ≤ θm - 2*mu_gap
          -- Key: Show |X - μ_X| ≥ dev' by using X is far from θm
          -- If X < μ_X: |X - μ_X| = μ_X - X
          -- If X ≥ μ_X: |X - μ_X| = X - μ_X, but X < θm so X - μ_X < θm - μ_X
          --
          -- The correct approach: use that μ_X ≤ r-1 ≤ θm and the triangle ineq
          -- |X - μ_X| ≥ ||θm - X| - |θm - μ_X|| = |(θm - X) - (θm - μ_X)| = |μ_X - X|
          -- But this doesn't help directly.
          --
          -- Direct bound: |X - μ_X| ≥ (θm - X) - (θm - μ_X) when both are nonneg
          have h_mu_gap_bound : θ * ↑m - μ_X ≤ mu_gap := by
            -- The hypergeometric mean is μ_X = (r-1)m/n by
            -- `expected_block_intersection`. Thus θm - μ_X = m/n = mu_gap.
            have h_mu_lower : μ_X ≥ ((r - 1 : ℕ) : ℝ) * m / n := by
              -- Use expected_block_intersection from BlockBump.lean
              -- avg (fun F => |F.val ∩ A_m|) = (r-1)/n * m
              -- And μ_X = ∫ X dμ = avg(X) for uniform measure
              -- X F = |A_m ∩ F.val| = |F.val ∩ A_m|
              have hr_gt_one : 1 < r := by omega
              have h_exp := expected_block_intersection m hm hr_gt_one hrn
              -- h_exp : avg (fun F => |F.val ∩ block n m hm|) = (r-1)/n * m
              -- μ_X = ∫ |A_m ∩ F.val| dμ = avg (fun F => |A_m ∩ F.val|)
              -- by intersection commutativity = avg (fun F => |F.val ∩ A_m|)
              -- Convert μ_X from integral over PMF.toMeasure to avg
              have h_mu_eq_avg : μ_X = avg (fun F : Slice n (r - 1) =>
                  (Finset.card (A_m ∩ F.val) : ℝ)) := by
                simp only [μ_X, μ, μ_pmf, X, A_m]
                -- The integral over a uniform PMF measure equals the average
                rw [MeasureTheory.integral_fintype]
                · unfold avg
                  rw [Finset.sum_div]
                  congr 1
                  funext F
                  simp only [smul_eq_mul, MeasureTheory.Measure.real]
                  rw [PMF.toMeasure_apply_singleton]
                  · simp only [PMF.ofFintype_apply, ENNReal.toReal_inv,
                               ENNReal.toReal_natCast]
                    ring
                  · exact MeasurableSpace.measurableSet_top
                · -- Integrability: any function on a finite type is integrable over finite measure
                  apply MeasureTheory.Integrable.of_finite
              -- |A_m ∩ F.val| = |F.val ∩ A_m| by commutativity
              have h_inter_comm : (fun F : Slice n (r - 1) => (Finset.card (A_m ∩ F.val) : ℝ))
                  = (fun F => (Finset.card (F.val ∩ A_m) : ℝ)) := by
                funext F
                simp only [Finset.inter_comm A_m F.val]
              -- Now combine: μ_X = avg(F.val ∩ A_m) = (r-1)/n * m
              rw [h_mu_eq_avg, h_inter_comm, h_exp]
              -- (r-1)/n * m ≥ (r-1) * m / n
              have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
                rw [Nat.cast_sub (Nat.one_le_of_lt hr)]
                simp only [Nat.cast_one]
              rw [hr1_cast]
              -- Goal: (r-1)/n * m ≥ (r-1)*m/n, which is equality
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
              have h_eq : ((r : ℝ) - 1) / (n : ℝ) * (m : ℝ) = ((r : ℝ) - 1) * (m : ℝ) / (n : ℝ) := by
                field_simp
              rw [h_eq]
            -- Now use h_mu_lower to bound θm - μ_X
            have h_theta_m_eq : θ * ↑m = (r : ℝ) * m / n := by
              rw [hθ]
              ring
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)
            have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_of_lt hr)]
              simp only [Nat.cast_one]
            calc θ * ↑m - μ_X
                = (r : ℝ) * m / n - μ_X := by rw [h_theta_m_eq]
              _ ≤ (r : ℝ) * m / n - ((r : ℝ) - 1) * m / n := by
                  rw [← hr1_cast]; linarith [h_mu_lower]
              _ = ((r : ℝ) - ((r : ℝ) - 1)) * m / n := by ring
              _ = 1 * m / n := by ring
              _ = mu_gap := by simp only [mu_gap, one_mul]
          have h_rev_triangle : |↑(A_m ∩ F.val).card - μ_X| ≥
              (θ * ↑m - ↑(A_m ∩ F.val).card) - (θ * ↑m - μ_X) := by
            have h1 := abs_sub_abs_le_abs_sub (↑(A_m ∩ F.val).card - θ * ↑m) (↑(A_m ∩ F.val).card - μ_X)
            simp only [sub_sub_sub_cancel_left] at h1
            rw [abs_sub_comm μ_X (θ * ↑m)] at h1
            have h2 : |↑(A_m ∩ F.val).card - θ * ↑m| = θ * ↑m - ↑(A_m ∩ F.val).card := by
              rw [abs_sub_comm]
              exact abs_of_pos (sub_pos.mpr h_X_large)
            -- Key: |θm - μ_X| = θm - μ_X since θm ≥ μ_X
            have h3 : |θ * ↑m - μ_X| = θ * ↑m - μ_X := abs_of_nonneg (sub_nonneg.mpr h_mu_le_theta)
            linarith
          simp only [dev', dev, mu_gap, X]
          calc δ * (1 - θ) * ↑m - ↑m / ↑n
              ≤ (θ * ↑m - ↑(A_m ∩ F.val).card) - (θ * ↑m - μ_X) := by
                  have h1 : θ * ↑m - ↑(A_m ∩ F.val).card ≥ δ * (1 - θ) * ↑m := h_theta_minus_X
                  have h2 : θ * ↑m - μ_X ≤ ↑m / ↑n := h_mu_gap_bound
                  linarith
            _ ≤ |↑(A_m ∩ F.val).card - μ_X| := h_rev_triangle

      -- Final assembly: use containment and concentration bound
      calc (bad_fibers.card : ℝ) / (total_fibers : ℝ)
          = μ.real (bad_fibers : Set (Slice n (r - 1))) := h_ratio_eq
        _ ≤ μ.real {F | |X F - μ_X| ≥ dev'} := by
            -- Use ENNReal.toReal_le_toReal for monotonicity
            simp only [MeasureTheory.Measure.real]
            rw [ENNReal.toReal_le_toReal]
            · exact MeasureTheory.measure_mono h_sets_subset
            · exact ne_of_lt (MeasureTheory.measure_lt_top μ _)
            · exact ne_of_lt (MeasureTheory.measure_lt_top μ _)
        _ ≤ 2 * Real.exp (-dev'^2 / (2 * c_subG)) := h_two_sided
        _ ≤ 2 * Real.exp (-ε_conc * m) := h_exp_bound

    -- Show that bad_fibers and total_fibers match the goal's expressions
    simp only [bad_fibers, total_fibers, A_m, expected] at h_hypergeom_chernoff
    convert h_hypergeom_chernoff using 3

/-! ### Coordinate Poincare Inequality Strategy

The coordinate Poincare inequality `(α - μ)² ≤ n(1-θ)² · Inf_i` follows from a
two-point model analysis:

1. **Two-state structure**: Conditioning on edges that flip coordinate `i` reduces
   the slice to a binary "in vs out" system. Under `{a = i}`, the source `S` is
   uniform among states containing `i`, and the target `T` is uniform among states
   NOT containing `i`.

2. **Conditional means**: `E[f(S) | a=i] = α` and `E[f(T) | a=i] = β`, where
   `α = conditionalMean f i` and `β = conditionalMeanOut f i`.

3. **Jensen's inequality**: `(α - β)² = (E[f(S) - f(T) | a=i])² ≤ E[(f(S)-f(T))² | a=i]`

4. **Influence connection**: Since `P(a = i) = 1/n` and the RHS equals `n · Inf_i`,
   we get `(α - β)² ≤ n · Inf_i`.

5. **Gap relation**: From `μ = θα + (1-θ)β`, we derive `α - μ = (1-θ)(α - β)`.
   Combining gives `(α - μ)² = (1-θ)²(α - β)² ≤ n(1-θ)² · Inf_i`.

This two-point model is extremal: dictators achieve equality up to constants.
-/

-- ========================================================================
-- Section: Coordinate Poincaré inequality chain
-- ========================================================================

section CoordPoincare

variable [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/--
**Lemma 2: Gap relation**.

From the mean decomposition `μ = θ·α + (1-θ)·β`, we derive:
  `α - μ = (1-θ)·(α - β)`

This algebraically connects the deviation of conditional mean from global mean
to the gap between in/out conditional means.
-/
lemma alpha_minus_mean_eq_one_minus_theta_times_gap
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (i : Fin n) :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let μ := mean f
    let α := conditionalMean f i
    let β := conditionalMeanOut f i
    α - μ = (1 - θ) * (α - β) := by
  intro θ μ α β
  -- From mean_decomposition: μ = θα + (1-θ)β, so α - μ = (1-θ)(α - β) by algebra
  have h_decomp := mean_decomposition hr hrn f i
  simp only [μ, α, β, θ] at h_decomp ⊢
  linarith [h_decomp]

omit [DecidableEq (Fin n)] in
/--
**Helper: Binomial identity for N_i computation**.

`r · C(n-1, r) = C(n-1, r-1) · (n-r)`

This is used to show that the number of transitions landing on states not containing i
equals the number of transitions starting from states containing i.
-/
lemma binom_r_times_choose_eq (hr : 0 < r) (hrn : r < n) :
    r * Nat.choose (n - 1) r = Nat.choose (n - 1) (r - 1) * (n - r) := by
  -- From Nat.choose_succ_right_eq with parameters (n-1, r-1)
  have h := Nat.choose_succ_right_eq (n - 1) (r - 1)
  -- h : C(n-1, r) * r = C(n-1, r-1) * (n-1 - (r-1))
  have hr_succ : r - 1 + 1 = r := Nat.succ_pred_eq_of_pos hr
  have h_sub : n - 1 - (r - 1) = n - r := by omega
  rw [hr_succ, h_sub] at h
  linarith

/-! ### Coordinate-conditioned transitions

This section defines infrastructure for analyzing transitions conditioned on a specific
coordinate. These definitions simplify the proofs of `sum_step_eq_r_mul_sum_not_containing`
and `conditionalGap_sq_le_n_times_influence` by factoring out common patterns.
-/

/-- Slices not containing coordinate i. -/
def slicesNotContaining (i : Fin n) : Finset (Slice n r) :=
  Finset.univ.filter (fun S : Slice n r => i ∉ S.val)

/-- Transitions with a = i: pairs (S, b) where i ∈ S and b ∉ S. -/
def transitionsAtCoord (i : Fin n) : Finset (Slice n r × Fin n) :=
  (Finset.univ.product Finset.univ).filter (fun Sb : Slice n r × Fin n => i ∈ Sb.1.val ∧ Sb.2 ∉ Sb.1.val)

@[simp]
lemma mem_slicesNotContaining (i : Fin n) (S : Slice n r) :
    S ∈ slicesNotContaining i ↔ i ∉ S.val := by
  simp only [slicesNotContaining, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_transitionsAtCoord (i : Fin n) (Sb : Slice n r × Fin n) :
    Sb ∈ transitionsAtCoord i ↔ i ∈ Sb.1.val ∧ Sb.2 ∉ Sb.1.val := by
  simp only [transitionsAtCoord, Finset.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩

lemma transitionsAtCoord_mem_transitions (i : Fin n) (Sb : Slice n r × Fin n)
    (hSb : Sb ∈ transitionsAtCoord i) : (i, Sb.2) ∈ transitions Sb.1 := by
  simp only [mem_transitionsAtCoord] at hSb
  exact mem_transitions.mpr hSb

/-- The value of step: (S \ {a}) ∪ {b}. -/
lemma step_val' (S : Slice n r) (a b : Fin n) (h : (a, b) ∈ transitions S) :
    (step S a b h).val = insert b (S.val.erase a) := by
  unfold step Slice.swap
  rfl

/-- Step from transitionsAtCoord lands in slicesNotContaining. -/
lemma step_mem_slicesNotContaining (i : Fin n) (S : Slice n r) (b : Fin n)
    (hi : i ∈ S.val) (hb : b ∉ S.val) :
    step S i b (mem_transitions.mpr ⟨hi, hb⟩) ∈ slicesNotContaining i := by
  simp only [mem_slicesNotContaining]
  rw [step_val']
  simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_or, not_and]
  constructor
  · intro hib; exact hb (hib ▸ hi)
  · intro h; exact absurd trivial h

/--
Helper: trans_i defined locally equals transitionsAtCoord.
-/
lemma trans_i_eq_transitionsAtCoord (i : Fin n) :
    let slices_i := Finset.univ.filter (fun S : Slice n r => i ∈ S.val)
    (slices_i.product Finset.univ).filter (fun Sb : Slice n r × Fin n => Sb.2 ∉ Sb.1.val) =
    transitionsAtCoord i := by
  intro slices_i
  ext Sb
  simp only [Finset.mem_filter, transitionsAtCoord, slices_i]
  constructor
  · intro ⟨hprod, hb⟩
    have hprod' := Finset.mem_product.mp hprod
    have hi := Finset.mem_filter.mp hprod'.1
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi.2, hb⟩
  · intro ⟨_, hi, hb⟩
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_univ _⟩
    · exact hb

/-- The coordinate-conditioned transition set has the same cardinality as the
sum of the corresponding per-slice transition filters. -/
lemma card_transitionsAtCoord
    (hr : 0 < r) (hrn : r < n) (i : Fin n) :
    (transitionsAtCoord (n := n) (r := r) i).card =
      Nat.choose (n - 1) (r - 1) * (n - r) := by
  classical
  let T : Finset (Σ S : Slice n r, Fin n × Fin n) :=
    (Finset.univ : Finset (Slice n r)).sigma
      (fun S => (transitions S).filter (fun ab => ab.1 = i))
  have hcard : T.card = ∑ S : Slice n r,
      ((transitions S).filter (fun ab => ab.1 = i)).card := by
    simp [T]
  have hbij : (transitionsAtCoord (n := n) (r := r) i).card = T.card := by
    apply Finset.card_bij (i := fun Sb _ => ⟨Sb.1, (i, Sb.2)⟩)
    · intro ⟨S, b⟩ hSb
      simp only [T, Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨mem_transitions.mpr ((mem_transitionsAtCoord i (S, b)).mp hSb), rfl⟩
    · intro ⟨S₁, b₁⟩ h₁ ⟨S₂, b₂⟩ h₂ h
      cases h
      rfl
    · intro ⟨S, ab⟩ h
      simp only [T, Finset.mem_sigma] at h
      obtain ⟨_, hab⟩ := h
      have hab' := Finset.mem_filter.mp hab
      have hsource : (S, ab.2) ∈ transitionsAtCoord i := by
        apply (mem_transitionsAtCoord i (S, ab.2)).mpr
        have hmem := mem_transitions.mp hab'.1
        exact ⟨hab'.2 ▸ hmem.1, hmem.2⟩
      refine ⟨(S, ab.2), hsource, ?_⟩
      cases hab'.2
      rfl
  have hcount := count_transitions_with_coord hr hrn i
  have : instDecidableEqFin n = ‹DecidableEq (Fin n)› := Subsingleton.elim _ _
  subst this
  calc
    (transitionsAtCoord (n := n) (r := r) i).card = T.card := hbij
    _ = ∑ S : Slice n r, ((transitions S).filter (fun ab => ab.1 = i)).card := hcard
    _ = Nat.choose (n - 1) (r - 1) * (n - r) := hcount

/--
**Helper: Step image sum reindexing**.

When summing f(step S i b) over pairs (S, b) where i ∈ S and b ∉ S,
we can reindex as r times the sum of f over slices not containing i.

This is because each T with i ∉ T is hit by exactly r pairs:
for each b ∈ T, the pair (S, b) where S = (T \ {b}) ∪ {i} maps to T.
-/
lemma sum_step_eq_r_mul_sum_not_containing
    (hr : 0 < r) (f : Slice n r → ℝ) (i : Fin n) :
    let slices_i := Finset.univ.filter (fun S : Slice n r => i ∈ S.val)
    let trans_i := (slices_i.product Finset.univ).filter (fun Sb : Slice n r × Fin n => Sb.2 ∉ Sb.1.val)
    let valid_trans := fun (Sb : Slice n r × Fin n) (hSb : Sb ∈ trans_i) =>
      transitionsAtCoord_mem_transitions i Sb (by rw [← trans_i_eq_transitionsAtCoord]; exact hSb)
    trans_i.attach.sum (fun x => f (step x.1.1 i x.1.2 (valid_trans x.1 x.2))) =
    (r : ℝ) * (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f := by
  intro slices_i trans_i valid_trans

  -- Key: trans_i = transitionsAtCoord i
  have h_trans_eq : trans_i = transitionsAtCoord i := trans_i_eq_transitionsAtCoord i

  -- Key: each T with i ∉ T has exactly r preimages under step
  -- Preimages of T are {((T \ {b}) ∪ {i}, b) : b ∈ T}

  -- Define the step function on trans_i elements
  let stepF : {Sb // Sb ∈ trans_i} → Slice n r :=
    fun ⟨Sb, hSb⟩ => step Sb.1 i Sb.2 (valid_trans Sb hSb)

  -- The step always lands in slices not containing i
  have h_maps_to : ∀ x : {Sb // Sb ∈ trans_i}, stepF x ∈ slicesNotContaining i := by
    intro ⟨⟨S, b⟩, hSb⟩
    simp only [stepF]
    have hSb' : (S, b) ∈ transitionsAtCoord i := by rw [← h_trans_eq]; exact hSb
    have hi : i ∈ S.val := (mem_transitionsAtCoord i (S, b)).mp hSb' |>.1
    have hb : b ∉ S.val := (mem_transitionsAtCoord i (S, b)).mp hSb' |>.2
    exact step_mem_slicesNotContaining i S b hi hb

  -- Each T has exactly r preimages in trans_i.attach
  have h_card_fiber : ∀ T ∈ slicesNotContaining i,
      (trans_i.attach.filter (fun x => stepF x = T)).card = r := by
    intro T hT
    have hiT : i ∉ T.val := (mem_slicesNotContaining i T).mp hT
    have h_card_T : T.val.card = r := T.2

    -- Build the inverse map: for each b ∈ T, construct ((T \ {b}) ∪ {i}, b)
    let mkPreimage : {b // b ∈ T.val} → {Sb // Sb ∈ trans_i} := fun ⟨b, hb⟩ =>
      let S_val := insert i (T.val.erase b)
      let hS_card : S_val.card = r := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_erase, ne_eq, not_and]
          intro _; exact hiT),
          Finset.card_erase_of_mem hb]
        omega
      let S : Slice n r := ⟨S_val, hS_card⟩
      let hi_in_S : i ∈ S.val := by simp only [S, S_val]; exact Finset.mem_insert_self i _
      let hb_notin_S : b ∉ S.val := by
        simp only [S, S_val, Finset.mem_insert, Finset.mem_erase]
        intro h
        cases h with
        | inl hib => subst hib; exact hiT hb
        | inr h' => exact h'.1 rfl
      ⟨(S, b), by
        rw [h_trans_eq]
        exact (mem_transitionsAtCoord i (S, b)).mpr ⟨hi_in_S, hb_notin_S⟩⟩

    -- Show mkPreimage maps to the fiber of T
    have h_in_fiber : ∀ b : {b // b ∈ T.val}, stepF (mkPreimage b) = T := by
      intro ⟨b, hb⟩
      simp only [mkPreimage, stepF]
      ext x
      rw [step_val']
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq]
      constructor
      · intro hx
        cases hx with
        | inl hxb => subst hxb; exact hb
        | inr hx' =>
          cases hx'.2 with
          | inl hxi => exact absurd hxi hx'.1
          | inr hxT => exact hxT.2
      · intro hx
        by_cases hxb : x = b
        · left; exact hxb
        · right
          constructor
          · intro hxi; subst hxi; exact hiT hx
          · right; exact ⟨hxb, hx⟩

    -- Show mkPreimage is injective
    have h_inj : Function.Injective mkPreimage := by
      intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
      simp only [mkPreimage, Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Subtype.ext heq.2

    -- Show all elements of fiber come from mkPreimage (surjective onto fiber)
    have h_surj : ∀ x ∈ trans_i.attach.filter (fun x => stepF x = T),
        ∃ b : {b // b ∈ T.val}, mkPreimage b = x := by
      intro ⟨⟨S, b⟩, hSb⟩ hfilt
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hfilt
      -- From stepF x = T, we get b ∈ T
      have hb_in_T : b ∈ T.val := by
        simp only [stepF] at hfilt
        have htrans : (i, b) ∈ transitions S := valid_trans (S, b) hSb
        have : b ∈ (step S i b htrans).val := by rw [step_val']; simp
        rw [hfilt] at this; exact this
      use ⟨b, hb_in_T⟩
      simp only [mkPreimage, Subtype.mk.injEq, Prod.mk.injEq]
      -- Get membership info from trans_i
      have hSb' : (S, b) ∈ transitionsAtCoord i := by rw [← h_trans_eq]; exact hSb
      have hi_in_S : i ∈ S.val := (mem_transitionsAtCoord i (S, b)).mp hSb' |>.1
      have hb_notin_S : b ∉ S.val := (mem_transitionsAtCoord i (S, b)).mp hSb' |>.2
      constructor
      · -- Show S = (T \ {b}) ∪ {i}
        -- Use step equation: step S i b _ = T means (S \ {i}) ∪ {b} = T
        -- So S = (T \ {b}) ∪ {i}
        apply Subtype.ext
        simp only [stepF] at hfilt
        -- The equation hfilt : step S i b _ = T gives us info about S
        have hS_eq : S.val = insert i (T.val.erase b) := by
          ext x
          rw [Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hx
            by_cases hxi : x = i
            · exact Or.inl hxi
            · apply Or.inr
              constructor
              · intro hxb; subst hxb; exact hb_notin_S hx
              · have htrans : (i, b) ∈ transitions S := valid_trans (S, b) hSb
                have : x ∈ (step S i b htrans).val := by
                  rw [step_val']
                  rw [Finset.mem_insert, Finset.mem_erase]
                  exact Or.inr ⟨hxi, hx⟩
                rw [hfilt] at this; exact this
          · intro hx
            match hx with
            | Or.inl hxi => subst hxi; exact hi_in_S
            | Or.inr hx' =>
              have htrans2 : (i, b) ∈ transitions S := valid_trans (S, b) hSb
              have : x ∈ (step S i b htrans2).val := by rw [hfilt]; exact hx'.2
              rw [step_val'] at this
              rw [Finset.mem_insert, Finset.mem_erase] at this
              match this with
              | Or.inl hxb => exact absurd hxb hx'.1
              | Or.inr hxS => exact hxS.2
        rw [hS_eq, Subtype.coe_mk]
      · trivial

    -- Use the bijection to compute cardinality
    -- We have a bijection from T.val to the fiber, so |fiber| = |T.val| = r
    -- First show the fiber equals the image of mkPreimage
    have h_fiber_eq_image : trans_i.attach.filter (fun x => stepF x = T) =
        T.val.attach.map ⟨mkPreimage, h_inj⟩ := by
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        have hx_mem : x ∈ trans_i.attach.filter (fun x => stepF x = T) := by
          simp only [Finset.mem_filter, Finset.mem_attach, true_and]; exact hx
        obtain ⟨⟨b, hb⟩, hbx⟩ := h_surj x hx_mem
        exact ⟨⟨b, hb⟩, Finset.mem_attach _ ⟨b, hb⟩, hbx⟩
      · intro hx
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        obtain ⟨b, _, hbx⟩ := hx
        rw [← hbx]
        exact h_in_fiber b
    rw [h_fiber_eq_image, Finset.card_map, Finset.card_attach, h_card_T]

  -- Rewrite target to use slicesNotContaining
  have h_target_eq : (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)) = slicesNotContaining i := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_slicesNotContaining]

  rw [h_target_eq]

  -- Now show the LHS equals a sum over fibers using sum_fiberwise
  have h_sum_eq : trans_i.attach.sum (fun x => f (stepF x)) =
      (slicesNotContaining i).sum
        (fun T => (trans_i.attach.filter (fun x => stepF x = T)).sum (fun _ => f T)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := stepF)]
    · apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_filter] at hx
      rw [hx.2]
    · intro x _
      exact h_maps_to x

  rw [h_sum_eq]

  -- Each fiber sum is r * f T
  have h_fiber_sum : ∀ T ∈ slicesNotContaining i,
      (trans_i.attach.filter (fun x => stepF x = T)).sum (fun _ => f T) = r * f T := by
    intro T hT
    rw [Finset.sum_const, h_card_fiber T hT]
    ring

  rw [Finset.sum_congr rfl h_fiber_sum]
  rw [← Finset.mul_sum]

/-- The signed sum on edges removing i equals their count times the conditional gap. -/
lemma sum_coord_transition_diff_eq_count_mul_conditionalGap
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) (i : Fin n) :
    let slices_i : Finset (Slice n r) := Finset.univ.filter (fun S : Slice n r => i ∈ S.val)
    let trans_i := (slices_i.product (Finset.univ : Finset (Fin n))).filter
      (fun Sb => Sb.2 ∉ Sb.1.val)
    let valid_trans := fun Sb (hSb : Sb ∈ trans_i) =>
      transitionsAtCoord_mem_transitions i Sb (by
        rw [← trans_i_eq_transitionsAtCoord]; exact hSb)
    trans_i.attach.sum (fun ⟨Sb, hSb⟩ =>
      f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb))) =
      (Nat.choose (n - 1) (r - 1) * (n - r) : ℕ) *
        (conditionalMean f i - conditionalMeanOut f i) := by
  classical
  intro slices_i trans_i valid_trans
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hr_real_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h_nr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have h_nr_real_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr h_nr_pos

  let α := conditionalMean f i
  let β := conditionalMeanOut f i
  let N_i := Nat.choose (n - 1) (r - 1) * (n - r)
  let sum_diff : ℝ := trans_i.attach.sum fun ⟨Sb, hSb⟩ =>
    f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb))

  change sum_diff = N_i * (α - β)
  simp only [α, β]
  simp only [conditionalMean, conditionalMeanOut]
  have hr_div_n_ne : (r : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero hr_real_pos.ne' hn_real_pos.ne'
  have hnr_div_n_ne : ((n : ℝ) - (r : ℝ)) / (n : ℝ) ≠ 0 := by
    apply div_ne_zero _ hn_real_pos.ne'
    have : (n : ℝ) - (r : ℝ) = ((n - r : ℕ) : ℝ) := by
      simp only [Nat.cast_sub (le_of_lt hrn)]
    rw [this]
    exact (Nat.cast_pos.mpr h_nr_pos).ne'
  simp only [hr_div_n_ne, hnr_div_n_ne, ↓reduceIte]

  simp only [sum_diff]
  rw [Finset.sum_sub_distrib]

  -- Each source has n-r choices of the inserted coordinate.
  have h_sum_fS : trans_i.attach.sum (fun ⟨Sb, _⟩ => f Sb.1) =
      (n - r) * (slices_i.sum fun S => f S) := by
    have h_to_sum : trans_i.attach.sum (fun ⟨Sb, _⟩ => f Sb.1) = trans_i.sum (fun Sb => f Sb.1) :=
      Finset.sum_attach (s := trans_i) (f := fun (Sb : Slice n r × Fin n) => f Sb.1)
    rw [h_to_sum]
    have h_sum_eq_mul : trans_i.sum (fun Sb => f Sb.1) =
        (n - r : ℕ) * slices_i.sum f := by
      simp only [trans_i]
      rw [Finset.sum_filter]
      show (∑ a ∈ slices_i ×ˢ Finset.univ, if a.2 ∉ a.1.val then f a.1 else 0) = _
      rw [Finset.sum_product]
      have h_inner : ∀ S : Slice n r,
          (Finset.univ.sum fun b => if b ∉ S.val then f S else 0) = (n - r : ℕ) * f S := by
        intro S
        rw [← Finset.sum_filter]
        have h_filter_eq : Finset.univ.filter (fun b : Fin n => b ∉ S.val) = (S.val)ᶜ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        rw [h_filter_eq, Finset.sum_const, Finset.card_compl, Fintype.card_fin, S.2]
        simp only [nsmul_eq_mul]
      simp_rw [h_inner]
      rw [← Finset.mul_sum]
    rw [h_sum_eq_mul]
    simp only [Nat.cast_sub (le_of_lt hrn)]

  -- Each target is reached from r source edges.
  have h_sum_fT : trans_i.attach.sum (fun ⟨Sb, hSb⟩ => f (step Sb.1 i Sb.2 (valid_trans Sb hSb))) =
      (r : ℝ) * ((Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum fun T => f T) :=
    sum_step_eq_r_mul_sum_not_containing hr f i

  rw [h_sum_fS, h_sum_fT]
  -- Normalize the source sum by the number of slices containing i.
  have h_alpha_sum : avg (fun S : Slice n r => if i ∈ S.val then f S else 0) / (↑r / ↑n) =
      (slices_i.sum fun S => f S) / (Nat.choose (n - 1) (r - 1)) := by
    simp only [slices_i, avg]
    have h_sum_eq : ∑ S : Slice n r, (if i ∈ S.val then f S else 0) =
        (Finset.univ.filter (fun S : Slice n r => i ∈ S.val)).sum f := by
      rw [← Finset.sum_filter]
    rw [h_sum_eq]
    have h_card_slice : (Fintype.card (Slice n r) : ℝ) = Nat.choose n r := by
      rw [Fintype.card_finset_len]; simp
    rw [h_card_slice]
    field_simp [hr_real_pos.ne', hn_real_pos.ne']
    have h_binom' : (Nat.choose n r : ℝ) * r = n * (Nat.choose (n - 1) (r - 1)) := by
      have h := Probability.choose_mul_eq_of_pos hn_pos hr
      exact_mod_cast h.symm
    have h_ne1 : (Nat.choose n r : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (le_of_lt hrn)).ne'
    have h_ne2 : (Nat.choose (n - 1) (r - 1) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : r - 1 ≤ n - 1)).ne'
    field_simp [h_ne1, h_ne2]
    calc (Finset.univ.filter (fun S : Slice n r => i ∈ S.val)).sum f * ↑n * ↑(Nat.choose (n - 1) (r - 1))
        = (Finset.univ.filter (fun S : Slice n r => i ∈ S.val)).sum f * (↑n * ↑(Nat.choose (n - 1) (r - 1))) := by ring
      _ = (Finset.univ.filter (fun S : Slice n r => i ∈ S.val)).sum f * (↑(Nat.choose n r) * ↑r) := by rw [← h_binom']
      _ = (Finset.univ.filter (fun S : Slice n r => i ∈ S.val)).sum f * ↑(Nat.choose n r) * ↑r := by ring

  -- Normalize the target sum by the number of slices excluding i.
  have h_beta_sum : avg (fun S : Slice n r => if i ∉ S.val then f S else 0) / ((↑n - ↑r) / ↑n) =
      ((Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum fun T => f T) /
      (Nat.choose (n - 1) r) := by
    simp only [avg]
    have h_sum_eq : ∑ S : Slice n r, (if i ∉ S.val then f S else 0) =
        (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f := by
      rw [← Finset.sum_filter]
    rw [h_sum_eq]
    have h_card_slice : (Fintype.card (Slice n r) : ℝ) = Nat.choose n r := by
      rw [Fintype.card_finset_len]; simp
    rw [h_card_slice]
    have h_nr_cast : (n : ℝ) - (r : ℝ) = ((n - r : ℕ) : ℝ) := by
      simp only [Nat.cast_sub (le_of_lt hrn)]
    rw [h_nr_cast]
    field_simp [h_nr_real_pos.ne', hn_real_pos.ne']
    have h_binom'' : (Nat.choose n r : ℝ) * (n - r) = n * (Nat.choose (n - 1) r) := by
      have h := Nat.choose_mul_succ_eq (n - 1) r
      simp only [← Nat.succ_eq_add_one] at h
      have hn_eq : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hn_pos
      simp only [hn_eq] at h
      have h' : (Nat.choose (n - 1) r : ℝ) * n = (Nat.choose n r) * ((n - r : ℕ) : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h
        simp only [Nat.cast_mul] at this
        exact this
      rw [Nat.cast_sub (le_of_lt hrn)] at h'
      linarith [h']
    have h_ne1 : (Nat.choose n r : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (le_of_lt hrn)).ne'
    have h_ne2 : (Nat.choose (n - 1) r : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : r ≤ n - 1)).ne'
    field_simp [h_ne1, h_ne2]
    have h_nr_cast' : (↑n : ℝ) - ↑r = ↑(n - r) := by simp [Nat.cast_sub (le_of_lt hrn)]
    calc (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f * ↑n * ↑(Nat.choose (n - 1) r)
        = (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f * (↑n * ↑(Nat.choose (n - 1) r)) := by ring
      _ = (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f * (↑(Nat.choose n r) * (↑n - ↑r)) := by rw [← h_binom'']
      _ = (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f * (↑(Nat.choose n r) * ↑(n - r)) := by rw [h_nr_cast']
      _ = (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f * ↑(Nat.choose n r) * ↑(n - r) := by ring

  -- The binomial identity gives both conditional sums the same edge count.
  have h_choose_r_pos : 0 < Nat.choose (n - 1) r := Nat.choose_pos (by omega : r ≤ n - 1)
  have h_choose_r1_pos : 0 < Nat.choose (n - 1) (r - 1) := Nat.choose_pos (by omega : r - 1 ≤ n - 1)
  have h_binom_identity : (r : ℝ) * (Nat.choose (n - 1) r : ℝ) =
      (Nat.choose (n - 1) (r - 1) : ℝ) * ((n : ℝ) - (r : ℝ)) := by
    have := binom_r_times_choose_eq hr hrn
    have h_cast : (r : ℝ) * ↑((n - 1).choose r) = ↑((n - 1).choose (r - 1)) * (↑n - ↑r) := by
      have h_nr : (n : ℝ) - (r : ℝ) = ((n - r : ℕ) : ℝ) := by
        simp only [Nat.cast_sub (le_of_lt hrn)]
      rw [h_nr]
      exact_mod_cast this
    exact h_cast
  have h_ne1 : (Nat.choose (n - 1) (r - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr h_choose_r1_pos.ne'
  have h_ne2 : (Nat.choose (n - 1) r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr h_choose_r_pos.ne'
  have h_lhs_eq : (↑n - ↑r) * slices_i.sum f - ↑r * (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f =
                  ↑N_i * (slices_i.sum f / ↑(Nat.choose (n - 1) (r - 1)) -
                          (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f / ↑(Nat.choose (n - 1) r)) := by
    simp only [N_i]
    field_simp [h_ne1, h_ne2]
    have h_nr_cast : (↑n : ℝ) - ↑r = ↑(n - r) := by simp [Nat.cast_sub (le_of_lt hrn)]
    rw [h_nr_cast] at h_binom_identity ⊢
    let A := slices_i.sum f
    let B := (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f
    let C₁ : ℝ := ↑((n - 1).choose (r - 1))
    let C₂ : ℝ := ↑((n - 1).choose r)
    calc (↑(n - r) * A - ↑r * B) * C₁ * C₂
        = ↑(n - r) * A * C₁ * C₂ - ↑r * B * C₁ * C₂ := by ring
      _ = ↑(n - r) * A * C₁ * C₂ - B * C₁ * (↑r * C₂) := by ring
      _ = ↑(n - r) * A * C₁ * C₂ - B * C₁ * (C₁ * ↑(n - r)) := by rw [h_binom_identity]
      _ = ↑((n - 1).choose (r - 1) * (n - r)) * (A * C₂ - B * C₁) := by
          simp only [Nat.cast_mul]; ring
  have h_calc : (↑n - ↑r) * slices_i.sum f - ↑r * (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f
      = ↑N_i * (avg (fun S : Slice n r => if i ∈ S.val then f S else 0) / (↑r / ↑n) -
                avg (fun S : Slice n r => if i ∉ S.val then f S else 0) / ((↑n - ↑r) / ↑n)) := by
    calc (↑n - ↑r) * slices_i.sum f - ↑r * (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f
        = ↑N_i * (slices_i.sum f / ↑(Nat.choose (n - 1) (r - 1)) -
                  (Finset.univ.filter (fun T : Slice n r => i ∉ T.val)).sum f / ↑(Nat.choose (n - 1) r)) := h_lhs_eq
      _ = ↑N_i * (avg (fun S : Slice n r => if i ∈ S.val then f S else 0) / (↑r / ↑n) -
                  avg (fun S : Slice n r => if i ∉ S.val then f S else 0) / ((↑n - ↑r) / ↑n)) := by
        simp only [← h_alpha_sum, ← h_beta_sum]
  convert h_calc


/-- Reindexing edges removing i gives the numerator of normalized influence. -/
lemma sum_coord_transition_sq_eq_denom_mul_influence
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) (i : Fin n) :
    let slices_i : Finset (Slice n r) := Finset.univ.filter (fun S : Slice n r => i ∈ S.val)
    let trans_i := (slices_i.product (Finset.univ : Finset (Fin n))).filter
      (fun Sb => Sb.2 ∉ Sb.1.val)
    let valid_trans := fun Sb (hSb : Sb ∈ trans_i) =>
      transitionsAtCoord_mem_transitions i Sb (by
        rw [← trans_i_eq_transitionsAtCoord]; exact hSb)
    trans_i.attach.sum (fun ⟨Sb, hSb⟩ =>
      (f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb)))^2) =
      (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * ((n - r) : ℕ) *
        normalizedInfluence f i := by
  classical
  intro slices_i trans_i valid_trans
  have hr_real_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h_nr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have hΩ_pos : 0 < Fintype.card (Slice n r) := card_slice_pos (le_of_lt hrn)
  have hΩ_real_pos : (0 : ℝ) < Fintype.card (Slice n r) := Nat.cast_pos.mpr hΩ_pos

  have trans_i_mem (Sb : Slice n r × Fin n) (hSb : Sb ∈ trans_i) :
      i ∈ Sb.1.val ∧ Sb.2 ∉ Sb.1.val := by
    simp only [trans_i, slices_i, Finset.mem_filter] at hSb
    obtain ⟨hSb_prod, hSb_notin⟩ := hSb
    have h1 : Sb.1 ∈ Finset.univ.filter (fun S : Slice n r => i ∈ S.val) :=
      (Finset.mem_product.mp hSb_prod).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact ⟨h1, hSb_notin⟩

  let sum_sq : ℝ := trans_i.attach.sum fun ⟨Sb, hSb⟩ =>
    (f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb)))^2

  change sum_sq = (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * ((n - r) : ℕ) *
    normalizedInfluence f i
  simp only [sum_sq, normalizedInfluence]
  have h_nr_eq : (↑n : ℝ) - ↑r = ↑(n - r) := by simp [Nat.cast_sub (le_of_lt hrn)]
  have h_denom_eq' : (Fintype.card (Slice n r) : ℝ) * (↑r * ↑(n - r)) =
      ↑(Fintype.card (Slice n r)) * ↑r * ↑(n - r) := by ring
  simp only [h_nr_eq, ← h_denom_eq']
  have h_denom_ne' : (↑(Fintype.card (Slice n r)) : ℝ) * (↑r * ↑(n - r)) ≠ 0 := by
    apply mul_ne_zero hΩ_real_pos.ne'
    apply mul_ne_zero hr_real_pos.ne'
    exact Nat.cast_ne_zero.mpr h_nr_pos.ne'
  -- Clear the positive influence denominator inside both finite sums.
  conv_rhs =>
    rw [Finset.mul_sum]
    arg 2
    ext S
    rw [Finset.mul_sum]
    arg 2
    ext ab
    rw [mul_div_assoc', mul_div_cancel_left₀ _ h_denom_ne']

  -- Reindex (S,b) as (S,(i,b)) in the influence numerator.
  have h_sum_sq_eq : sum_sq = ∑ S : Slice n r, ∑ ab ∈ ((transitions S).filter (fun ab => ab.1 = i)).attach,
      (f S - f (step S ab.val.1 ab.val.2 (by
        have := ab.property; simp only [Finset.mem_filter] at this; exact this.1)))^2 := by
    simp only [sum_sq]
    rw [Finset.sum_sigma']
    have h_filter_mem : ∀ (S : Slice n r) (b : Fin n), i ∈ S.val → b ∉ S.val →
        (i, b) ∈ (transitions S).filter (fun ab => ab.1 = i) := by
      intro S b hi_in hb_out
      rw [Finset.mem_filter, mem_transitions]
      exact ⟨⟨hi_in, hb_out⟩, rfl⟩
    have h_trans_mem : ∀ (S : Slice n r) (b : Fin n), i ∈ S.val → b ∉ S.val →
        (S, b) ∈ trans_i := by
      intro S b hi_in hb_out
      show (S, b) ∈ Finset.filter _ _
      refine Finset.mem_filter.mpr ⟨?_, hb_out⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_in⟩
    let fwd : (x : {y // y ∈ trans_i}) →
                (S : Slice n r) × {ab // ab ∈ (transitions S).filter (fun ab => ab.1 = i)} :=
      fun x =>
        let S := x.val.1
        let b := x.val.2
        let hi_in := (trans_i_mem x.val x.property).1
        let hb_out := (trans_i_mem x.val x.property).2
        ⟨S, ⟨(i, b), h_filter_mem S b hi_in hb_out⟩⟩
    let bwd : (p : (S : Slice n r) × {ab // ab ∈ (transitions S).filter (fun ab => ab.1 = i)}) →
                {y // y ∈ trans_i} :=
      fun p =>
        let S := p.1
        let ab := p.2.val
        let b := ab.2
        have hab : ab ∈ (transitions S).filter (fun ab => ab.1 = i) := p.2.property
        have hab' : ab ∈ transitions S ∧ ab.1 = i := Finset.mem_filter.mp hab
        have hab'' : ab.1 ∈ S.val ∧ ab.2 ∉ S.val := mem_transitions.mp hab'.1
        let hi_in := hab'.2 ▸ hab''.1
        let hb_out := hab''.2
        ⟨(S, b), h_trans_mem S b hi_in hb_out⟩
    refine Finset.sum_bij' (fun x _ => fwd x) (fun p _ => bwd p) ?_ ?_ ?_ ?_ ?_
    · -- fwd maps into target
      intro x _
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩
    · -- bwd maps into source
      intro _ _
      exact Finset.mem_attach _ _
    · -- bwd ∘ fwd = id
      intro x _
      rfl
    · -- fwd ∘ bwd = id
      intro p _
      simp only [fwd, bwd]
      have hab := p.2.property
      rw [Finset.mem_filter] at hab
      congr 1
      ext
      · simp only [hab.2]
      · rfl
    · -- values equal
      intro x _
      simp only [fwd]

  -- Proof irrelevance identifies the membership witnesses after reindexing.
  simp only [sum_sq] at h_sum_sq_eq ⊢
  have : instDecidableEqFin n = ‹DecidableEq (Fin n)› := Subsingleton.elim _ _
  subst this
  exact h_sum_sq_eq


/--
**Lemma 3: Conditional gap bound via Jensen**.

The squared gap between conditional means is bounded by n times the normalized influence:
  `(α - β)² ≤ n · Inf_i`

where α = E[f | i ∈ S] and β = E[f | i ∉ S].

**Proof idea (Johnson walk conditioning)**:
- Consider the Johnson walk transitions (S, a, b) → T = step S a b
- Condition on the event E = {a = i}
- Under E: S is uniform among states containing i, T is uniform among states NOT containing i
- E[f(S) | E] = α, E[f(T) | E] = β
- By Jensen: (E[f(S) - f(T) | E])² = (α - β)² ≤ E[(f(S) - f(T))² | E]
- P(E) = 1/n, and Inf_i = P(E) · E[(f(S)-f(T))² | E]
- Therefore: (α - β)² ≤ E[(f(S)-f(T))² | E] = n · Inf_i
-/
lemma conditionalGap_sq_le_n_times_influence
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (i : Fin n) :
    let α := conditionalMean f i
    let β := conditionalMeanOut f i
    (α - β)^2 ≤ (n : ℝ) * normalizedInfluence f i := by
  classical
  intro α β

  -- Positivity and basic setup
  have h_nr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn

  -- The number of transitions with a=i is C(n-1,r-1) · (n-r)
  let N_i := Nat.choose (n - 1) (r - 1) * (n - r)
  have hN_i_pos : 0 < N_i := by
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega : r - 1 ≤ n - 1)
    · exact h_nr_pos
  have hN_i_real_pos : (0 : ℝ) < N_i := Nat.cast_pos.mpr hN_i_pos

  -- The slice cardinality identity gives the edge normalization directly.
  have h_denom_eq : (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * ((n - r) : ℕ) = (n : ℝ) * N_i := by
    rw [slice_card_mul_r_eq hr hrn]
    simp only [N_i, Nat.cast_mul]
    ring

  -- Transitions with a = i: pairs (S, b) where i ∈ S and b ∉ S
  let slices_i : Finset (Slice n r) := Finset.univ.filter (fun S : Slice n r => i ∈ S.val)
  let trans_i : Finset (Slice n r × Fin n) :=
    slices_i.product (Finset.univ : Finset (Fin n))
    |>.filter (fun Sb => Sb.2 ∉ Sb.1.val)

  have trans_i_mem (Sb : Slice n r × Fin n) (hSb : Sb ∈ trans_i) :
      i ∈ Sb.1.val ∧ Sb.2 ∉ Sb.1.val := by
    simp only [trans_i, slices_i, Finset.mem_filter] at hSb
    obtain ⟨hSb_prod, hSb_notin⟩ := hSb
    have h1 : Sb.1 ∈ Finset.univ.filter (fun S : Slice n r => i ∈ S.val) :=
      (Finset.mem_product.mp hSb_prod).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact ⟨h1, hSb_notin⟩

  have valid_trans (Sb : Slice n r × Fin n) (hSb : Sb ∈ trans_i) :
      (i, Sb.2) ∈ transitions Sb.1 := by
    have ⟨hi, hb⟩ := trans_i_mem Sb hSb
    simp only [mem_transitions]
    exact ⟨hi, hb⟩

  -- |trans_i| = C(n-1,r-1)·(n-r) = N_i (each slice containing i pairs with n-r elements)
  have h_card_trans_i : trans_i.card = N_i := by
    rw [show trans_i = transitionsAtCoord i from by
      exact trans_i_eq_transitionsAtCoord i]
    exact card_transitionsAtCoord hr hrn i

  -- Sum the signed differences and squared differences on edges removing i.
  let sum_diff : ℝ := trans_i.attach.sum fun ⟨Sb, hSb⟩ =>
    f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb))

  let sum_sq : ℝ := trans_i.attach.sum fun ⟨Sb, hSb⟩ =>
    (f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb)))^2

  -- Finite Cauchy-Schwarz bounds the squared signed sum.
  have h_cs : sum_diff^2 ≤ trans_i.card * sum_sq := by
    have h := sq_sum_le_card_mul_sum_sq (s := trans_i.attach)
        (f := fun ⟨Sb, hSb⟩ => f Sb.1 - f (step Sb.1 i Sb.2 (valid_trans Sb hSb)))
    simp only [Finset.card_attach] at h
    convert h using 2

  -- sum_diff = N_i·(α - β) via conditioning identities
  have h_sum_diff_eq : sum_diff = N_i * (α - β) :=
    sum_coord_transition_diff_eq_count_mul_conditionalGap hr hrn f i

  have h_sum_sq_eq_inf : sum_sq = (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * ((n - r) : ℕ) *
                                  normalizedInfluence f i :=
    sum_coord_transition_sq_eq_denom_mul_influence hr hrn f i

  -- Final calculation: combine Cauchy-Schwarz with bijection
  calc (α - β)^2
      = (sum_diff / N_i)^2 := by rw [h_sum_diff_eq]; field_simp [hN_i_real_pos.ne']
    _ ≤ sum_sq / N_i := by
        have h1 : sum_diff^2 ≤ N_i * sum_sq := by rw [h_card_trans_i] at h_cs; exact h_cs
        have h2 : sum_diff^2 / N_i^2 ≤ sum_sq / N_i := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hN_i_real_pos) hN_i_real_pos]
          calc sum_diff^2 * N_i ≤ N_i * sum_sq * N_i :=
                  mul_le_mul_of_nonneg_right h1 hN_i_real_pos.le
            _ = sum_sq * N_i^2 := by ring
        rwa [div_pow]
    _ = (n : ℝ) * normalizedInfluence f i := by
        rw [h_sum_sq_eq_inf, h_denom_eq]
        field_simp [hN_i_real_pos.ne']

/--
**Coordinate Poincaré inequality (squared form).**

Combines the gap identity and Cauchy-Schwarz bound:
  `(α - μ)² ≤ n · (1-θ)² · Inf_i`

where `θ = r/n`, `μ = E[f]`, `α = E[f | i ∈ S]`.
-/
lemma coord_poincare_alpha_mean
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (i : Fin n) :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let μ := mean f
    let α := conditionalMean f i
    (α - μ)^2 ≤ (n : ℝ) * (1 - θ)^2 * normalizedInfluence f i := by
  intro θ μ α
  -- From Lemma 2: α - μ = (1-θ)(α - β)
  have h_gap := alpha_minus_mean_eq_one_minus_theta_times_gap hr hrn f i
  -- From Lemma 3: (α - β)² ≤ n · Inf_i
  have h_bound := conditionalGap_sq_le_n_times_influence hr hrn f i
  -- Combine: (α - μ)² = (1-θ)² · (α - β)² ≤ (1-θ)² · n · Inf_i
  simp only [θ, μ, α] at h_gap h_bound ⊢
  have h_sq : (conditionalMean f i - mean f)^2 =
      (1 - ↑r / ↑n)^2 * (conditionalMean f i - conditionalMeanOut f i)^2 := by
    rw [h_gap]; ring
  rw [h_sq]
  calc (1 - ↑r / ↑n)^2 * (conditionalMean f i - conditionalMeanOut f i)^2
      ≤ (1 - ↑r / ↑n)^2 * (↑n * normalizedInfluence f i) := by
        apply mul_le_mul_of_nonneg_left h_bound
        apply sq_nonneg
    _ = ↑n * (1 - ↑r / ↑n)^2 * normalizedInfluence f i := by ring

/--
**Coordinate Poincaré inequality (absolute value form).**

Taking square roots of the squared form:
  `|α - μ| ≤ √n · (1-θ) · √Inf_i`

This form is directly usable in junta detection arguments.
-/
lemma alpha_minus_mean_le_sqrt_influence
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (i : Fin n) :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let μ := mean f
    let α := conditionalMean f i
    |α - μ| ≤ Real.sqrt n * (1 - θ) * Real.sqrt (normalizedInfluence f i) := by
  intro θ μ α
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hθ_lt_one : θ < 1 := by
    simp only [θ]
    rw [div_lt_one hn_real_pos]
    exact Nat.cast_lt.mpr hrn
  have h_one_minus_θ_nonneg : 0 ≤ 1 - θ := le_sub_iff_add_le.mpr (by linarith)

  -- From Lemma 4
  have h_sq := coord_poincare_alpha_mean hr hrn f i
  simp only [θ, μ, α] at h_sq ⊢

  -- |α - μ| = √((α - μ)²) and we have (α - μ)² ≤ n · (1-θ)² · Inf_i
  have h1 : |conditionalMean f i - mean f| = Real.sqrt ((conditionalMean f i - mean f)^2) := by
    rw [Real.sqrt_sq_eq_abs]
  rw [h1]

  -- √(n · (1-θ)² · Inf_i) = √n · (1-θ) · √Inf_i (for (1-θ) ≥ 0)
  have h_inf_nonneg : 0 ≤ normalizedInfluence f i := by
    unfold normalizedInfluence
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro ab _
    apply div_nonneg
    · exact sq_nonneg _
    · apply mul_nonneg
      · exact (Nat.cast_nonneg (Fintype.card (Slice n r)) : (0 : ℝ) ≤ _)
      · apply mul_nonneg
        · exact (Nat.cast_nonneg r : (0 : ℝ) ≤ _)
        · rw [sub_nonneg]
          exact Nat.cast_le.mpr (le_of_lt hrn)

  have h2 : Real.sqrt (↑n * (1 - ↑r / ↑n)^2 * normalizedInfluence f i) =
            Real.sqrt n * (1 - ↑r / ↑n) * Real.sqrt (normalizedInfluence f i) := by
    have h_n_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_real_pos
    calc Real.sqrt (↑n * (1 - ↑r / ↑n)^2 * normalizedInfluence f i)
        = Real.sqrt (↑n * (1 - ↑r / ↑n)^2) * Real.sqrt (normalizedInfluence f i) := by
          rw [Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ↑n * Real.sqrt ((1 - ↑r / ↑n)^2) * Real.sqrt (normalizedInfluence f i) := by
          rw [Real.sqrt_mul h_n_nonneg]
      _ = Real.sqrt ↑n * |1 - ↑r / ↑n| * Real.sqrt (normalizedInfluence f i) := by
          rw [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt ↑n * (1 - ↑r / ↑n) * Real.sqrt (normalizedInfluence f i) := by
          rw [abs_of_nonneg h_one_minus_θ_nonneg]

  calc Real.sqrt ((conditionalMean f i - mean f)^2)
      ≤ Real.sqrt (↑n * (1 - ↑r / ↑n)^2 * normalizedInfluence f i) := by
        apply Real.sqrt_le_sqrt
        exact h_sq
    _ = Real.sqrt n * (1 - ↑r / ↑n) * Real.sqrt (normalizedInfluence f i) := h2

end CoordPoincare

/-! ### Helper lemmas for SB dichotomy -/

section SBHelpers

variable {n r : ℕ}

/-- n > 0 from slice parameters. -/
lemma n_pos_of_slice (hr : 0 < r) (hrn : r < n) : 0 < n :=
  Nat.lt_of_lt_of_le hr (le_of_lt hrn)

/-- n > 0 as real from slice parameters. -/
lemma n_real_pos_of_slice (hr : 0 < r) (hrn : r < n) : (0 : ℝ) < n :=
  Nat.cast_pos.mpr (n_pos_of_slice hr hrn)

/-- ε^{1/4} > 0 from ε > 0. -/
lemma eps_pow_fourth_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε^(1/4:ℝ) :=
  Real.rpow_pos_of_pos hε (1/4)

/-- ε^{1/2} > 0 from ε > 0. -/
lemma eps_pow_half_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε^(1/2:ℝ) :=
  Real.rpow_pos_of_pos hε (1/2)

/-- ε^{1/8} > 0 from ε > 0. -/
lemma eps_pow_eighth_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε^(1/8:ℝ) :=
  Real.rpow_pos_of_pos hε (1/8)

/-- Derive μ > 0 from ε^{1/4} ≤ μ. -/
lemma mean_pos_of_eps_le
    {ε μ : ℝ} (hε : 0 < ε) (hμ_lower : ε^(1/4:ℝ) ≤ μ) :
    0 < μ :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos hε (1/4)) hμ_lower

variable [DecidableEq (Fin n)]

/-- Sum of influences bound: if `Φ(1_U) ≤ κ²`, then `∑_i Inf_i ≤ 2μκ²`. -/
lemma influence_sum_bound_of_small_cond
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (κ μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (h_small_cond : conductance (indicator U) ≤ κ^2) :
    ∑ i : Fin n, normalizedInfluence (indicator U) i ≤ 2 * μ * κ^2 := by
  have h_sum := (influence_uniform_and_sum hr hrn U μ hμ).2
  calc ∑ i : Fin n, normalizedInfluence (indicator U) i
      = 2 * μ * conductance (indicator U) := by
          convert h_sum using 2
          congr 1
    _ ≤ 2 * μ * κ^2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 2 * μ)
        convert h_small_cond using 2

/-- Sum of influences bound: if `Φ(1_U) ≤ Φ_bound`, then `∑_i Inf_i ≤ 2μ·Φ_bound`. -/
lemma influence_sum_bound_of_cond_le
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (Φ_bound μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (h_small_cond : conductance (indicator U) ≤ Φ_bound) :
    ∑ i : Fin n, normalizedInfluence (indicator U) i ≤ 2 * μ * Φ_bound := by
  have h_sum := (influence_uniform_and_sum hr hrn U μ hμ).2
  calc ∑ i : Fin n, normalizedInfluence (indicator U) i
      = 2 * μ * conductance (indicator U) := by
          convert h_sum using 2
          congr 1
    _ ≤ 2 * μ * Φ_bound := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 2 * μ)
        convert h_small_cond using 2

/-- Single influence bound: `Inf_i ≤ ∑_j Inf_j ≤ 2μ·Φ_bound`. -/
lemma single_influence_le_sum_bound
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (Φ_bound μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (h_small_cond : conductance (indicator U) ≤ Φ_bound)
    (i : Fin n) :
    normalizedInfluence (indicator U) i ≤ 2 * μ * Φ_bound := by
  have h_sum_bound := influence_sum_bound_of_cond_le hr hrn U Φ_bound μ hμ hμ_pos h_small_cond
  calc normalizedInfluence (indicator U) i
      ≤ ∑ j : Fin n, normalizedInfluence (indicator U) j := by
        apply Finset.single_le_sum
        · intro j _; exact normalizedInfluence_nonneg hr hrn (indicator U) j
        · exact Finset.mem_univ i
    _ ≤ 2 * μ * Φ_bound := h_sum_bound

/-- If `Inf_i > 2Φ/n` and `Inf_i ≤ 2μΦ`, then `1/n < μ`. -/
lemma mean_lower_of_large_influence
    {n : ℕ} (hn_pos : 0 < n)
    {Φ μ : ℝ} (hΦ_pos : 0 < Φ)
    {Inf_i : ℝ}
    (hi_large : Inf_i > 2 * Φ / n)
    (hi_upper : Inf_i ≤ 2 * μ * Φ) :
    (1 : ℝ) / n < μ := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h_lt : 2 * Φ / n < 2 * μ * Φ := lt_of_lt_of_le hi_large hi_upper
  have hne : 2 * Φ ≠ 0 := by positivity
  have hpos : 0 < 2 * Φ := by positivity
  rw [div_lt_iff₀ hn_real_pos] at h_lt
  have h3 : 1 < μ * n := by
    have h4 : 2 * Φ / (2 * Φ) < (2 * μ * Φ * n) / (2 * Φ) :=
      div_lt_div_of_pos_right h_lt hpos
    simp only [div_self hne] at h4
    calc 1 < (2 * μ * Φ * n) / (2 * Φ) := h4
      _ = μ * n := by field_simp
  calc (1 : ℝ) / n
      < (μ * n) / n := by apply div_lt_div_of_pos_right h3 hn_real_pos
    _ = μ := by field_simp

end SBHelpers

section SBDichotomy

variable [decFin : DecidableEq (Fin n)]

/--
**Small boundary dichotomy: bump or flat profile.**

Under small conductance `Φ(1_U) ≤ κ²`, either:
1. **Bump branch**: Some coordinate has `α_i > (1+κ)μ` (singleton bump exists), or
2. **Flat branch**: All `α_i ≤ (1+κ)μ`, with quantitative bounds:
   - Uniform influence: `∀ i, Inf_i ≤ 1/n`
   - Sum bound: `∑_i Inf_i ≤ 2μκ²`
   - Conditional mean: `∀ i, α_i ≤ (1+κ)μ`

The flat branch is the entry point to invariance + robust Borell (Part VI).
Poincaré is one-sided (upper bounds the gap), so we cannot derive contradiction
from small boundary alone.
-/
lemma sb_dichotomy_bump_or_flat
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (κ : ℝ) (μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (h_small_cond : conductance (indicator U) ≤ κ^2) :
    -- Either: singleton bump exists (factor κ)
    (hasSingletonBump U κ μ)
    ∨
    -- Or: no bump and we have quantitative bounds
    (¬ hasSingletonBump U κ μ ∧
     -- Uniform influence bound
     (∀ i : Fin n, normalizedInfluence (indicator U) i ≤ 1 / n) ∧
     -- Sum bound
     (∑ i : Fin n, normalizedInfluence (indicator U) i ≤ 2 * μ * κ^2) ∧
     -- Pointwise conditional mean bound (from no bump)
     (∀ i : Fin n, conditionalMean (indicator U) i ≤ (1 + κ) * μ)) := by
  -- Case split: does a bump exist?
  by_cases hBump : hasSingletonBump U κ μ
  · left; exact hBump
  · right
    refine ⟨hBump, ?_, ?_, ?_⟩

    -- Uniform influence bound: indicator is bounded in [0,1]
    · intro i
      apply influence_bound_uniform hr hrn
      intro S
      constructor
      · unfold indicator; split_ifs <;> norm_num
      · unfold indicator; split_ifs <;> norm_num

    -- Sum bound: ∑_i Inf_i = 2μΦ ≤ 2μκ²
    · have h_sum := (influence_uniform_and_sum hr hrn U μ hμ).2
      have h_small_cond_canon :
          @conductance n r (instDecidableEqFin n) (indicator U) ≤ κ ^ 2 := by
        have hinst : (instDecidableEqFin n) = decFin := Subsingleton.elim _ _
        rw [hinst]
        exact h_small_cond
      rw [h_sum]
      have h2μ_nonneg : 0 ≤ 2 * μ := by linarith
      apply mul_le_mul_of_nonneg_left _ h2μ_nonneg
      exact h_small_cond_canon

    -- Conditional mean bound: ¬hasSingletonBump implies ∀ i, α_i ≤ (1+κ)μ
    · intro i
      by_contra h_gt
      push Not at h_gt
      apply hBump
      exact ⟨i, h_gt⟩

end SBDichotomy

end Slice.UniqueTester
