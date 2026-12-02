import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import Slice.BlockBump
import Probability.Average.Basic
import Slice.Basic
import Slice.Walk
import Slice.Compression.StepEnergy
import Slice.Fiber.PairDecomposition
import Slice.BlockBump.AvgMinTail
import Slice.Restrict
open Finset

/-!
# Part V: Density Increment Iteration

This file develops conductance-persistence bounds and abstract density-increment
sequence lemmas for notes/archive/status-2026-01/UGC_outline.md Part V. Connecting the
sequence lemmas to an actual sequence of restrictions remains a separate step.

## Main Results

* `persistence_under_restriction_cond` (Lemma 5.2): Restriction to a coordinate with
  density bump preserves key properties—conductance increases by at most a factor of 1/(θ·(μ_in/μ)).

* `persistence_under_restriction_simple`: Simplified bound Φ_in ≤ (1/θ)·Φ when μ_in ≥ μ.

* `density_increment_iteration` (Lemma 5.3): The quadratic iteration μ_{t+1} ≥ μ_t + κμ_t²
  reaches μ ≥ 1 - γ in T = O(1/μ₀) steps, with γ = Θ(ε^{1/4}).

* `reach_one_of_multiplicative_increment`: Under multiplicative growth μ_{t+1} ≥ (1+κ)μ_t,
  the sequence eventually exceeds 1.

## Strategy

Restriction to a coordinate with a density bump gives an increased conditional
mean and the conductance bounds stated above. Influence persistence is not
established in this module.

For an abstract positive sequence satisfying μ_{t+1} ≥ μ_t + κμ_t², the reciprocal
decreases by at least κ/(1+κ) while the sequence stays below 1.
`reciprocal_after_T_steps` telescopes this estimate under that boundedness
hypothesis; `density_increment_iteration` gives the corresponding reaching bound.
Applying it to restrictions requires a sequence satisfying the recurrence.

## References

See notes/archive/status-2026-01/UGC_outline.md Part V for the mathematical development.
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-- **Telescoping lower bound for additive increments.**
If `μ(t+1) ≥ μ(t) + Δ` for all `t`, then `μ(t) ≥ μ(0) + t·Δ`. -/
lemma seq_additive_lower_bound
    (μ : ℕ → ℝ) (Δ : ℝ)
    (hstep : ∀ t : ℕ, μ (t+1) ≥ μ t + Δ) :
    ∀ t : ℕ, μ t ≥ μ 0 + (t : ℝ) * Δ := by
  intro t
  induction' t with t ht
  · simp
  · have h := hstep t
    calc
      μ (Nat.succ t)
          ≥ μ t + Δ := h
      _ ≥ (μ 0 + (t : ℝ) * Δ) + Δ := by gcongr
      _ = μ 0 + (((t : ℝ) + 1) * Δ) := by ring
      _ = μ 0 + ((Nat.succ t : ℝ) * Δ) := by
        norm_cast

/-- **Density reaches 1 under uniform additive increments.**
Given `Δ > 0` with `μ(t+1) ≥ μ(t) + Δ` for all `t`, there exists `T` such that `μ(T) ≥ 1`.
The witness is `T = ⌈(1 - μ(0))/Δ⌉`, found via the Archimedean property of ℝ.

**Application**: Instantiate with `μ(t) := mean(1_{U_t})` where `Δ` comes from
a per-step density bump (e.g., from restriction to a coordinate with singleton bump). -/
lemma reach_one_of_constant_increment
    (μ : ℕ → ℝ) (Δ : ℝ)
    (hΔpos : 0 < Δ)
    (hstep : ∀ t : ℕ, μ (t+1) ≥ μ t + Δ) :
    ∃ T : ℕ, μ T ≥ 1 := by
  classical
  obtain ⟨T, hT⟩ := exists_nat_ge ((1 - μ 0) / Δ)
  have hTel := seq_additive_lower_bound μ Δ hstep T
  have hCast : ((T : ℝ) * Δ) ≥ ((1 - μ 0) / Δ) * Δ := by
    have hmul := mul_le_mul_of_nonneg_right hT (le_of_lt hΔpos)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hLower : μ T ≥ μ 0 + ((1 - μ 0) / Δ) * Δ := by
    have h1 : μ 0 + ((1 - μ 0) / Δ) * Δ ≤ μ 0 + (T : ℝ) * Δ := by gcongr
    exact le_trans h1 hTel
  have hΔne : Δ ≠ 0 := ne_of_gt hΔpos
  have hdivmul : ((1 - μ 0) / Δ) * Δ = 1 - μ 0 := div_mul_cancel₀ (1 - μ 0) hΔne
  have : μ T ≥ 1 := by
    calc μ T ≥ μ 0 + ((1 - μ 0) / Δ) * Δ := hLower
      _ = μ 0 + (1 - μ 0) := by rw [hdivmul]
      _ = μ 0 + 1 - μ 0 := by ring
      _ = 1 := by ring
  exact ⟨T, this⟩

/-- **Monotonicity and floor under multiplicative growth.**
If `μ(t+1) ≥ (1+κ)·μ(t)` with `κ > 0` and `μ(0) ≥ μ₀ > 0`, then the sequence is
monotonically nondecreasing and bounded below by `μ₀` for all `t`. -/
lemma mono_and_floor_under_multiplicative
  (μ : ℕ → ℝ) (μ0 κ : ℝ)
  (hμ0pos : 0 < μ0) (hκpos : 0 < κ)
  (h0 : μ 0 ≥ μ0)
  (hstep : ∀ t : ℕ, μ (t+1) ≥ (1 + κ) * μ t) :
  ( (∀ t, μ (t+1) ≥ μ t) ∧ (∀ t, μ t ≥ μ0) ) := by
  -- Positivity by induction: μ(0) ≥ μ₀ > 0 and multiplication by (1+κ) > 0 preserves positivity
  have hpos : ∀ t, 0 ≤ μ t := by
    have hfacpos : 0 < 1 + κ := by linarith
    intro t
    induction' t with t ht
    · exact le_of_lt (hμ0pos.trans_le h0)
    · have : μ (t+1) ≥ (1 + κ) * μ t := hstep t
      have hμt0 : 0 ≤ μ t := ht
      have : 0 ≤ μ (t+1) := by
        have hnonneg : 0 ≤ (1 + κ) * μ t := mul_nonneg (le_of_lt hfacpos) hμt0
        exact le_trans hnonneg (hstep t)
      exact this
  -- Monotonicity: (1+κ)·μ(t) ≥ μ(t) when μ(t) ≥ 0 and κ > 0
  have hmono : ∀ t, μ (t+1) ≥ μ t := by
    intro t
    have hμt0 : 0 ≤ μ t := hpos t
    have hκμt_nonneg : 0 ≤ κ * μ t := mul_nonneg (le_of_lt hκpos) hμt0
    have h_mult_ge : (1 + κ) * μ t ≥ μ t := by
      calc (1 + κ) * μ t
          = μ t + κ * μ t := by ring
        _ ≥ μ t + 0 := by gcongr
        _ = μ t := by ring
    exact le_trans h_mult_ge (hstep t)
  have hfloor : ∀ t, μ t ≥ μ0 := by
    intro t
    induction' t with t ht
    · exact h0
    · exact (le_trans ht (hmono t))
  exact ⟨hmono, hfloor⟩

/-- **Extracting a constant additive increment from multiplicative growth.**
If `μ(t+1) ≥ (1+κ)·μ(t)` with `κ > 0` and `μ(0) ≥ μ₀ > 0`, then `μ(t+1) ≥ μ(t) + κ·μ₀`.
This converts multiplicative growth into a uniform additive lower bound. -/
lemma multiplicative_step_gives_constant_increment
  (μ : ℕ → ℝ) (μ0 κ : ℝ)
  (hμ0pos : 0 < μ0) (hκpos : 0 < κ)
  (h0 : μ 0 ≥ μ0)
  (hstep : ∀ t, μ (t+1) ≥ (1 + κ) * μ t) :
  ∀ t, μ (t+1) ≥ μ t + κ * μ0 := by
  intro t
  have ⟨_, hfloor⟩ := mono_and_floor_under_multiplicative μ μ0 κ hμ0pos hκpos h0 hstep
  have hμt_ge_μ0 : μ t ≥ μ0 := hfloor t
  -- Since μ(t) ≥ μ₀ and κ ≥ 0, we have (1+κ)·μ(t) ≥ μ(t) + κ·μ₀
  have : (1 + κ) * μ t ≥ μ t + κ * μ0 := by
    calc (1 + κ) * μ t = μ t + κ * μ t := by ring
      _ ≥ μ t + κ * μ0 := by gcongr
  exact le_trans this (hstep t)

/-- **Density reaches 1 under multiplicative increments.**
If `μ(t+1) ≥ (1+κ)·μ(t)` with `κ > 0` and `μ(0) ≥ μ₀ > 0`, then there exists `T` with `μ(T) ≥ 1`.
Combines `multiplicative_step_gives_constant_increment` with `reach_one_of_constant_increment`. -/
lemma reach_one_of_multiplicative_increment
  (μ : ℕ → ℝ) (μ0 κ : ℝ)
  (hμ0pos : 0 < μ0) (hκpos : 0 < κ)
  (h0 : μ 0 ≥ μ0)
  (hstep : ∀ t, μ (t+1) ≥ (1 + κ) * μ t) :
  ∃ T : ℕ, μ T ≥ 1 := by
  have hconst : ∀ t, μ (t+1) ≥ μ t + (κ * μ0) :=
    multiplicative_step_gives_constant_increment μ μ0 κ hμ0pos hκpos h0 hstep
  have hΔpos : 0 < κ * μ0 := mul_pos hκpos hμ0pos
  exact Slice.UniqueTester.reach_one_of_constant_increment (μ := μ) (Δ := κ * μ0) hΔpos hconst

/- **Conductance persistence under coordinate restriction.**

This section establishes that restricting to a cylinder `{S | i ∈ S}` preserves
conductance up to a factor of 1/θ, where θ = r/n. We work with conditional energy
on the cylinder rather than introducing a new walk on (n-1, r-1). -/

/-- Conditional conductance on the cylinder `{S | i ∈ S}` for the indicator of `U`:
`Φ_in := condEnergy(1_U, i∈S) / μ_in`, where `μ_in` is the conditional mean at `i`. -/
def condConductanceIn
    (U : Finset (Slice n r)) (i : Fin n) : ℝ :=
  let f := indicator U
  let μin := conditionalMean f i
  let Ein := condEnergy f (fun S => i ∈ S.1)
  Ein / μin

/-- Mean of `f` conditioned on `i ∉ S`, i.e., `E[f | i ∉ S]`. -/
noncomputable def conditionalMeanOut (f : Slice n r → ℝ) (i : Fin n) : ℝ := by
  classical
  let denom : ℝ := (n - r) / n
  exact if denom = 0 then 0 else
    avg (fun S : Slice n r => if i ∉ S.val then f S else 0) / denom

/-! ### Helper lemmas for positivity and existence -/

/-- θ = r/n is positive when 0 < r < n. -/
lemma theta_pos (hr : 0 < r) (hrn : r < n) : 0 < (r : ℝ) / (n : ℝ) :=
  div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn))

/-- μ + κμ² is positive when μ > 0 and κ > 0. -/
lemma quadratic_bump_pos' {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) : 0 < μ + κ * μ^2 := by
  have : 0 ≤ κ * μ^2 := mul_nonneg hκ.le (sq_nonneg μ)
  linarith

/-- Algebraic identity: (μ + κμ²)/μ = 1 + κμ when μ ≠ 0. -/
lemma quadratic_sum_div_self {μ κ : ℝ} (hμ_ne : μ ≠ 0) : (μ + κ * μ^2) / μ = 1 + κ * μ := by
  field_simp [hμ_ne]

/-- There exists an r-subset containing a given element i. -/
lemma exists_slice_mem (i : Fin n) (hr : 0 < r) (hrn : r < n) :
    ∃ S : Slice n r, i ∈ S.val := by
  have hr_le_n : r ≤ n := le_of_lt hrn
  let base : Finset (Fin n) := Finset.image (Fin.castLE hr_le_n) (Finset.univ : Finset (Fin r))
  have hbase_card : base.card = r := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin r
    · intro x y hxy; exact Fin.castLE_injective hr_le_n hxy
  by_cases hi_in_base : i ∈ base
  · exact ⟨⟨base, hbase_card⟩, hi_in_base⟩
  · -- Swap element 0 with i
    have hn_pos : 0 < n := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le hr (le_of_lt hrn))
    let first : Fin n := ⟨0, hn_pos⟩
    have hfirst_in_base : first ∈ base := by simp [base]; use ⟨0, hr⟩; rfl
    let S := insert i (base.erase first)
    have hi_in_S : i ∈ S := Finset.mem_insert_self i (base.erase first)
    have hS_card : S.card = r := by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_erase_of_mem hfirst_in_base, hbase_card]; omega
      · simp only [Finset.mem_erase, ne_eq]; push Not; intro; exact hi_in_base
    exact ⟨⟨S, hS_card⟩, hi_in_S⟩

/-- There exists an r-subset not containing a given element i (requires r ≥ 1). -/
lemma exists_slice_not_mem (i : Fin n) (hr : 1 < r) (hrn : r < n) :
    ∃ S : Slice n r, i ∉ S.val := by
  have hr_pos : 0 < r := Nat.zero_lt_of_lt hr
  have hr_le_n : r ≤ n := le_of_lt hrn
  let base : Finset (Fin n) := Finset.image (Fin.castLE hr_le_n) (Finset.univ : Finset (Fin r))
  have hbase_card : base.card = r := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin r
    · intro x y hxy; exact Fin.castLE_injective hr_le_n hxy
  by_cases hi_not_in_base : i ∉ base
  · exact ⟨⟨base, hbase_card⟩, hi_not_in_base⟩
  · -- If i ∈ base, replace i with element r (which exists since r < n)
    push Not at hi_not_in_base
    let alt : Fin n := ⟨r, hrn⟩
    have halt_not_in_base : alt ∉ base := by
      simp [alt, base]
      intro x hcontra
      have : r = x.val := by
        have := Fin.ext_iff.mp hcontra
        simp [Fin.castLE] at this
        exact this.symm
      omega
    let S := insert alt (base.erase i)
    have halt_ne_i : alt ≠ i := by
      intro h
      have hi_in_base_val : (i : ℕ) < r := by
        have := hi_not_in_base
        simp only [base, Finset.mem_image, Finset.mem_univ, true_and] at this
        obtain ⟨x, rfl⟩ := this
        simp only [Fin.castLE]
        exact x.isLt
      have : (i : ℕ) = r := by
        have := Fin.ext_iff.mp h
        simp [alt] at this
        exact this.symm
      omega
    have hi_not_in_S : i ∉ S := by
      intro hi_in_S
      simp only [S, Finset.mem_insert, Finset.mem_erase] at hi_in_S
      cases hi_in_S with
      | inl h => exact halt_ne_i h.symm
      | inr h => exact h.1 rfl
    have hS_card : S.card = r := by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_erase_of_mem hi_not_in_base, hbase_card]; omega
      · simp only [Finset.mem_erase, ne_eq]; push Not; intro; exact halt_not_in_base
    exact ⟨⟨S, hS_card⟩, hi_not_in_S⟩

/-- Conditional energy is nonnegative for any predicate with a nonempty filter. -/
lemma condEnergy_nonneg
    (hr : 1 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (pred : Slice n r → Prop) [DecidablePred pred]
    (hFilter : ∃ S : Slice n r, pred S) :
    0 ≤ condEnergy f pred := by
  unfold condEnergy
  apply div_nonneg
  · -- Numerator: sum of squares
    unfold condEdgeSum
    apply Finset.sum_nonneg
    intro S _
    split_ifs with h
    · apply Finset.sum_nonneg; intro _ _; exact sq_nonneg _
    · exact le_rfl
  · -- Denominator: 2 * |{S | P S}| * r * (n-r) > 0
    apply le_of_lt
    apply mul_pos
    apply mul_pos
    · norm_num
    · -- Filter is nonempty by hypothesis
      apply Nat.cast_pos.mpr
      apply Finset.card_pos.mpr
      simp only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
      exact hFilter
    · -- r * (n - r) > 0
      apply mul_pos
      · exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
      · exact sub_pos.mpr (Nat.cast_lt.mpr hrn)

/-- **Mean decomposition by coordinate membership.**
The mean decomposes as `μ = θ·μ_in + (1-θ)·μ_out` where θ = r/n is the probability
that a uniformly random r-subset contains coordinate i. This follows from partitioning
the slice into `{S | i ∈ S}` and `{S | i ∉ S}`. -/
lemma mean_decomposition
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ)
    (i : Fin n) :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let μ := mean f
    let μin := conditionalMean f i
    let μout := conditionalMeanOut f i
    μ = θ * μin + (1 - θ) * μout := by
  classical
  intro θ μ μin μout
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hΩ_pos : 0 < Fintype.card (Slice n r) := card_slice_pos (le_of_lt hrn)
  have hΩ_real_pos : (0 : ℝ) < Fintype.card (Slice n r) := Nat.cast_pos.mpr hΩ_pos
  have hΩ_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := ne_of_gt hΩ_real_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos

  -- The denominators in conditionalMean and conditionalMeanOut are nonzero
  have hθ_ne : θ ≠ 0 := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    exact ne_of_gt (div_pos hr_pos hn_real_pos)
  have hone_minus_θ_ne : 1 - θ ≠ 0 := by
    have hlt : (r : ℝ) < n := Nat.cast_lt.mpr hrn
    have hθ_lt_one : θ < 1 := (div_lt_one hn_real_pos).mpr hlt
    exact ne_of_gt (sub_pos.mpr hθ_lt_one)
  have hdenom_out_ne : ((n - r : ℕ) : ℝ) / n ≠ 0 := by
    have h_nr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
    have h_nr_real_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr h_nr_pos
    exact ne_of_gt (div_pos h_nr_real_pos hn_real_pos)

  -- Partition the sum: ∑ S, f S = ∑_{i∈S} f S + ∑_{i∉S} f S
  have h_partition : (∑ S : Slice n r, f S) =
      (∑ S : Slice n r, if i ∈ S.1 then f S else 0) +
      (∑ S : Slice n r, if i ∉ S.1 then f S else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : i ∈ S.1
    · simp [h]
    · simp [h]

  -- Unfold conditionalMean and conditionalMeanOut
  have h_μin : μin = avg (fun S : Slice n r => if i ∈ S.val then f S else 0) / θ := by
    simp only [μin, conditionalMean]
    rw [ite_eq_right hθ_ne]
  -- The denominator in conditionalMeanOut is (n - r : ℕ) / n cast to ℝ
  -- which equals (↑n - ↑r) / ↑n when r ≤ n
  have h_denom_eq : ((n - r : ℕ) : ℝ) / n = ((n : ℝ) - (r : ℝ)) / n := by
    rw [Nat.cast_sub (le_of_lt hrn)]
  have hdenom_out_ne' : ((n : ℝ) - (r : ℝ)) / n ≠ 0 := by
    rw [← h_denom_eq]; exact hdenom_out_ne
  have h_μout : μout = avg (fun S : Slice n r => if i ∉ S.val then f S else 0) / ((n - r : ℕ) / n) := by
    simp only [μout, conditionalMeanOut]
    rw [ite_eq_right hdenom_out_ne']
    rw [h_denom_eq]

  -- Express (1 - θ) = (n - r) / n
  have h_one_minus_θ : 1 - θ = ((n - r : ℕ) : ℝ) / n := by
    have hrn_le : r ≤ n := le_of_lt hrn
    simp only [θ]
    rw [Nat.cast_sub hrn_le]
    field_simp [hn_ne]

  -- Now compute θ * μin
  have h_θ_μin : θ * μin = (∑ S : Slice n r, if i ∈ S.val then f S else 0) / (Fintype.card (Slice n r) : ℝ) := by
    rw [h_μin]
    simp only [avg]
    field_simp [hθ_ne, hΩ_ne]

  -- And (1 - θ) * μout
  have h_one_minus_θ_μout : (1 - θ) * μout =
      (∑ S : Slice n r, if i ∉ S.val then f S else 0) / (Fintype.card (Slice n r) : ℝ) := by
    rw [h_μout, h_one_minus_θ]
    simp only [avg]
    have h_nr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
    have h_nr_real_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr h_nr_pos
    field_simp [h_nr_real_pos.ne', hΩ_ne, hn_ne]

  -- Combine: show μ = θ * μin + (1 - θ) * μout
  simp only [μ, mean, avg]
  rw [h_θ_μin, h_one_minus_θ_μout, ← add_div, ← h_partition]

/-- **Conductance persistence (conditional form, Lemma 5.2).**

Let `θ = r/n`, `μ = E[1_U]`, `μ_in = E[1_U | i ∈ S]`. The sharp bound is:

  `Φ_in(U; i) ≤ (1 / (θ · (μ_in / μ))) · Φ(U)`

This follows from the energy decomposition `E = θ·E_in + (1-θ)·E_out`, which gives
`E_in ≤ E/θ`. Dividing by `μ_in` and using `Φ = E/μ` yields the result.

When `μ_in ≥ μ` (density bump), this simplifies to `Φ_in ≤ (1/θ)·Φ`.
See `persistence_under_restriction_simple` for that corollary. -/
theorem persistence_under_restriction_cond
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (_hU_nonempty : U.Nonempty) :
  let f : Slice n r → ℝ := indicator U
  let μ : ℝ := mean f
  ∀ (i : Fin n),
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    let μin : ℝ := conditionalMean f i
    let Φ  : ℝ := conductance f
    let Φin : ℝ := condConductanceIn U i;
    (0 < μ) → (0 < μin) →
    Φin ≤ (1 / (θ * (μin / μ))) * Φ := by
  classical
  intro f μ i θ μin Φ Φin hμpos hμinpos
  have hr_pos : 0 < r := Nat.zero_lt_of_lt hr
  have hr_pos' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hθ : θ = (r : ℝ) / (n : ℝ) := rfl
  have hE_nonneg : 0 ≤ energy f :=
    energy_nonneg (hr := by exact lt_trans (by decide : 0 < 1) hr) (hrn := hrn) f
  let Ein : ℝ := condEnergy f (fun S => i ∈ S.1)
  let Eout : ℝ := condEnergy f (fun S => i ∉ S.1)
  have θ_pos : 0 < θ := theta_pos hr_pos hrn
  have one_minus_θ_pos : 0 < 1 - θ := by
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
    have hlt : (r : ℝ) < (n : ℝ) := by exact_mod_cast hrn
    have : (r : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
    exact sub_pos.mpr this
  -- Energy decomposition: E = θ·E_in + (1-θ)·E_out
  have hdec :
      energy f
        = θ * Ein + (1 - θ) * Eout :=
    energy_decomposition_by_coordinate
      (hr := by exact lt_trans (by decide : 0 < 1) hr) (hrn := hrn) f i
  -- Nonnegativity of conditional energies via extracted helper
  have Ein_ge0 : 0 ≤ Ein :=
    condEnergy_nonneg hr hrn f (fun S => i ∈ S.1) (exists_slice_mem i hr_pos hrn)
  have Eout_ge0 : 0 ≤ Eout :=
    condEnergy_nonneg hr hrn f (fun S => i ∉ S.1) (exists_slice_not_mem i hr hrn)
  -- From E = θ·Ein + (1-θ)·Eout ≥ θ·Ein, we get Ein ≤ E/θ
  have Ein_le_E_over_θ : Ein ≤ energy f / θ := by
    have h1 : θ * Ein ≤ energy f := by
      calc θ * Ein
          ≤ θ * Ein + (1 - θ) * Eout := by
            have : 0 ≤ (1 - θ) * Eout := mul_nonneg (le_of_lt one_minus_θ_pos) Eout_ge0
            linarith
        _ = energy f := hdec.symm
    rw [le_div_iff₀ θ_pos]
    rw [mul_comm] at h1
    exact h1
  -- Algebraic manipulation: Φ_in = Ein/μ_in ≤ (E/θ)/μ_in = (1/(θ·(μ_in/μ)))·Φ
  have Φin_bound : (Ein / μin) ≤ ((energy f) / θ) / μin :=
    div_le_div_of_nonneg_right Ein_le_E_over_θ (le_of_lt hμinpos)
  have Φ_def : Φ = (energy f) / μ := rfl
  have Φin_def : Φin = Ein / μin := rfl
  have main_bd : (Ein / μin) ≤ (1 / (θ * (μin / μ))) * ((energy f) / μ) := by
    have : ((energy f) / θ) / μin
           = (1 / (θ * (μin / μ))) * ((energy f) / μ) := by
      field_simp [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv]
    exact le_trans Φin_bound (by simp [this])
  simpa [Φ_def, Φin_def] using main_bd

/-- **Corollary (simple form).**
When `μ_in ≥ μ` (i.e., the conditional mean is at least the global mean), the conductance
bound simplifies to `Φ_in ≤ (1/θ)·Φ`. This is the typical case when restricting to a
coordinate with a density bump. -/
lemma persistence_under_restriction_simple
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (i : Fin n) :
  let f  : Slice n r → ℝ := indicator U
  let μ  : ℝ := mean f
  let θ  : ℝ := (r : ℝ) / (n : ℝ)
  let μin : ℝ := conditionalMean f i
  (0 < μ) → (μin ≥ μ) →
  condConductanceIn U i ≤ (1 / θ) * conductance f := by
  intro f μ θ μin hμpos h_bump
  have hμinpos : 0 < μin := lt_of_lt_of_le hμpos h_bump
  have main_bd := persistence_under_restriction_cond (hr:=hr) (hrn:=hrn)
    U hU_nonempty i hμpos hμinpos
  have hr_pos : 0 < r := Nat.zero_lt_of_lt hr
  have θ_pos : 0 < θ := theta_pos hr_pos hrn
  -- Since μ_in/μ ≥ 1, the factor 1/(θ·(μ_in/μ)) ≤ 1/θ
  have : μin / μ ≥ 1 := by
    rw [ge_iff_le, le_div_iff₀ hμpos]
    simpa using h_bump
  have : θ * (μin / μ) ≥ θ * 1 := by
    apply mul_le_mul_of_nonneg_left this (le_of_lt θ_pos)
  have : θ * (μin / μ) ≥ θ := by simpa using this
  have hden : 0 < θ * (μin / μ) := mul_pos θ_pos (div_pos hμinpos hμpos)
  have hinv : (1 / (θ * (μin / μ))) ≤ (1 / θ) := by
    have := inv_anti₀ θ_pos this
    simpa [one_div] using this
  calc condConductanceIn U i
      ≤ (1 / (θ * (μin / μ))) * conductance f := main_bd
    _ ≤ (1 / θ) * conductance f := by
        apply mul_le_mul_of_nonneg_right hinv
        have hr0 : 0 < r := Nat.zero_lt_of_lt hr
        have hrle : r ≤ n := le_of_lt hrn
        exact conductance_indicator_nonneg hr0 hrle hrn U

/-- **Corollary (quadratic bump form).**
If `μ_in ≥ μ + κ·μ²` with `κ > 0`, then `Φ_in(U;i) ≤ (1/(θ·(1+κ·μ)))·Φ(U)`.
This is the form needed for the density increment iteration, where the bump
comes from the block bump lemma. -/
lemma persistence_under_restriction_cond_with_bump
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hU_nonempty : U.Nonempty)
    (i : Fin n)
    (κ : ℝ) (hκpos : 0 < κ) :
  let f  : Slice n r → ℝ := indicator U
  let μ  : ℝ := mean f
  let θ  : ℝ := (r : ℝ) / (n : ℝ)
  let μin : ℝ := conditionalMean f i
  (0 < μ) →
  (μin ≥ μ + κ * μ^2) →
  condConductanceIn U i ≤ (1 / (θ * (1 + κ * μ))) * conductance f := by
  classical
  intro f μ θ μin hμpos hBump
  have hμinpos : 0 < μin := lt_of_lt_of_le (quadratic_bump_pos' hμpos hκpos) hBump
  have main_bd := persistence_under_restriction_cond (hr:=hr) (hrn:=hrn)
    U hU_nonempty i hμpos hμinpos
  -- Key: μ_in/μ ≥ 1 + κ·μ from the bump condition
  have μin_over_μ_ge : (μin / μ) ≥ 1 + κ * μ := by
    have h1 : μin ≥ μ * (1 + κ * μ) := by
      have : μ + κ * μ^2 = μ * (1 + κ * μ) := by ring
      linarith [hBump, this]
    rw [ge_iff_le, le_div_iff₀ hμpos, mul_comm]
    exact h1
  -- Use antitonicity of 1/x to get 1/(θ·(μ_in/μ)) ≤ 1/(θ·(1+κ·μ))
  have hr_pos : 0 < r := Nat.zero_lt_of_lt hr
  have θ_pos : 0 < θ := theta_pos hr_pos hrn
  have hfac :
      (1 / (θ * (μin / μ))) ≤ (1 / (θ * (1 + κ * μ))) := by
    have den1 : 0 < θ * (μin / μ) := by
      apply mul_pos θ_pos
      apply div_pos
      · exact lt_of_lt_of_le (quadratic_bump_pos' hμpos hκpos) hBump
      · exact hμpos
    have den2 : 0 < θ * (1 + κ * μ) := by
      apply mul_pos θ_pos
      have : 0 ≤ κ * μ := by
        have hμ2 : 0 ≤ μ := le_of_lt hμpos
        exact mul_nonneg hκpos.le hμ2
      linarith
    have : θ * (1 + κ * μ) ≤ θ * (μin / μ) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt θ_pos)
      exact μin_over_μ_ge
    have hinv := inv_anti₀ den2 this
    simp only [one_div] at hinv ⊢
    exact hinv
  have hΦ_nonneg : 0 ≤ conductance f := by
    have hr0 : 0 < r := Nat.zero_lt_of_lt hr
    have hrle : r ≤ n := le_of_lt hrn
    exact conductance_indicator_nonneg hr0 hrle hrn U
  exact le_trans main_bd (mul_le_mul_of_nonneg_right hfac hΦ_nonneg)

/-- **Mean ratio lower bound under a density bump.**
If the conditional mean at coordinate i satisfies `E[1_U | i ∈ S] ≥ μ + κ·μ²`,
then the ratio `μ'/μ ≥ 1 + κ·μ` where `μ' = E[1_U | i ∈ S]`. This is immediate
from dividing the bump inequality by `μ > 0`. -/
lemma mean_ratio_lower_bound
    {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r))
    (μ : ℝ)
    (hμ_pos : 0 < μ)
    (κ : ℝ)
    (i : Fin n)
    (h_bump : conditionalMean (indicator U) i ≥ μ + κ * μ^2) :
    let μ' := avg (indicatorRestrictAt hr U i)
    μ' / μ ≥ 1 + κ * μ := by
  intro μ'
  have hμ' : μ' = conditionalMean (indicator U) i :=
    mean_indicator_restrictAt_eq_conditionalMean hr hrn U i
  have hdiv : (μ' / μ) ≥ (μ + κ * μ^2) / μ := by
    have : μ' ≥ μ + κ * μ^2 := by rw [hμ']; exact h_bump
    exact div_le_div_of_nonneg_right this (le_of_lt hμ_pos)
  calc μ' / μ ≥ (μ + κ * μ^2) / μ := hdiv
    _ = 1 + κ * μ := quadratic_sum_div_self hμ_pos.ne'

/-- **Reciprocal decrease (discrete differential inequality).**
From `μ' ≥ μ + κ·μ²` with `0 < μ < 1` and `κ > 0`, we derive `1/μ' ≤ 1/μ - κ/(1+κ·μ)`.
This is the key step for the telescoping argument in density increment.

Note: The continuous ODE bound `1/μ' ≤ 1/μ - κ` is too strong; the discrete version
picks up the correction factor `1/(1+κ·μ)`. -/
lemma reciprocal_decrease
    (μ μ' : ℝ) (hμ : 0 < μ ∧ μ < 1)
    (κ : ℝ) (hκ : 0 < κ)
    (h_incr : μ' ≥ μ + κ * μ^2) :
    1 / μ' ≤ 1 / μ - κ / (1 + κ * μ) := by
  -- Antitonicity of 1/x gives the first bound
  have h1 : 1 / μ' ≤ 1 / (μ + κ * μ^2) := by
    have hpos : 0 < μ + κ * μ^2 := by
      have : 0 ≤ κ * μ^2 := mul_nonneg hκ.le (sq_nonneg μ)
      linarith [hμ.1]
    exact one_div_le_one_div_of_le hpos h_incr
  -- Key identity: 1/(μ + κ·μ²) = 1/(μ·(1+κ·μ)) = 1/μ - κ/(1+κ·μ) via partial fractions
  have h2 : 1 / (μ + κ * μ^2) = 1 / μ - κ / (1 + κ * μ) := by
    have hμ_ne : μ ≠ 0 := hμ.1.ne'
    have hfac_pos : 0 < 1 + κ * μ := by
      have : 0 ≤ κ * μ := mul_nonneg hκ.le hμ.1.le
      linarith
    have hfac_ne : 1 + κ * μ ≠ 0 := hfac_pos.ne'
    have hfactor : μ + κ * μ^2 = μ * (1 + κ * μ) := by ring
    rw [hfactor, div_sub_div _ _ hμ_ne hfac_ne]
    congr 1; ring
  rw [h2] at h1
  exact h1

/-- **Telescoping reciprocal bound after T steps.**
Iterating `reciprocal_decrease` gives `1/μ(T) ≤ 1/μ(0) - T·κ/(1+κ)`.

The bound uses the weaker decrement `κ/(1+κ)` (valid since `μ(t) < 1` implies
`κ/(1+κ·μ(t)) ≥ κ/(1+κ)`). This relaxed form only requires hypotheses to hold up to T. -/
lemma reciprocal_after_T_steps
    (κ : ℝ) (hκ : 0 < κ)
    (μ : ℕ → ℝ)
    (T : ℕ)
    (hμ_pos : ∀ t ≤ T, 0 < μ t)
    (hμ_bounded : ∀ t ≤ T, μ t < 1)
    (h_incr : ∀ t < T, μ (t + 1) ≥ μ t + κ * (μ t)^2) :
    1 / μ T ≤ 1 / μ 0 - (T : ℝ) * (κ / (1 + κ)) := by
  induction' T with T ih
  · simp
  · -- Inductive step: get the per-step bound, then weaken and telescope
    have hstep : μ (T + 1) ≥ μ T + κ * (μ T)^2 := h_incr T (Nat.lt_succ_self T)
    have hdec : 1 / μ (T + 1) ≤ 1 / μ T - κ / (1 + κ * μ T) := by
      apply reciprocal_decrease
      · exact ⟨hμ_pos T (Nat.le_succ T), hμ_bounded T (Nat.le_succ T)⟩
      · exact hκ
      · exact hstep
    -- Weaken κ/(1+κ·μ(T)) to κ/(1+κ) using μ(T) < 1
    have hden_bd : 1 + κ * μ T ≤ 1 + κ := by
      have : μ T ≤ 1 := le_of_lt (hμ_bounded T (Nat.le_succ T))
      have : κ * μ T ≤ κ * 1 := mul_le_mul_of_nonneg_left this hκ.le
      linarith
    have hκ_bd : κ / (1 + κ) ≤ κ / (1 + κ * μ T) := by
      have hpos1 : 0 < 1 + κ := by linarith [hκ]
      have hpos2 : 0 < 1 + κ * μ T := by
        have : 0 ≤ κ * μ T := mul_nonneg hκ.le (hμ_pos T (Nat.le_succ T)).le
        linarith
      exact div_le_div_of_nonneg_left hκ.le hpos2 hden_bd
    have hdec' : 1 / μ (T + 1) ≤ 1 / μ T - κ / (1 + κ) := by linarith [hdec, hκ_bd]
    have ih_applied : 1 / μ T ≤ 1 / μ 0 - (T : ℝ) * (κ / (1 + κ)) := by
      apply ih
      · intro t ht; exact hμ_pos t (Nat.le_succ_of_le ht)
      · intro t ht; exact hμ_bounded t (Nat.le_succ_of_le ht)
      · intro t ht; exact h_incr t (Nat.lt_succ_of_lt ht)
    calc 1 / μ (Nat.succ T)
        ≤ 1 / μ T - κ / (1 + κ) := hdec'
      _ ≤ (1 / μ 0 - (T : ℝ) * (κ / (1 + κ))) - κ / (1 + κ) := by linarith [ih_applied]
      _ = 1 / μ 0 - ((T : ℝ) + 1) * (κ / (1 + κ)) := by ring
      _ = 1 / μ 0 - (Nat.succ T : ℝ) * (κ / (1 + κ)) := by norm_cast

/-- **Lemma 5.3: Density increment iteration (logistic form).**

Starting from `μ₀ ≥ ε^{1/4}` with the quadratic recursion `μ(t+1) ≥ μ(t) + κ·μ(t)²`,
we reach `μ(T) ≥ 1 - γ` in `T = O(1/μ₀)` steps, where `γ = Θ(ε^{1/4})`.

**Proof strategy:**
1. The recursion `μ(t+1) ≥ μ(t) + κ·μ(t)²` gives `1/μ(t+1) ≤ 1/μ(t) - κ/(1+κ)`
2. Telescoping: `1/μ(T) ≤ 1/μ₀ - T·κ/(1+κ)`
3. Choose `T = ⌈(1+κ)/(κ·μ₀)⌉` to drive the RHS to zero, forcing `μ(T) ≥ 1 - γ`

**Returns:** Witnesses `(T, γ, c)` with `γ = c·ε^{1/4}` such that any sequence `μ`
satisfying the quadratic recursion on `[0, T)` achieves `μ(T) ≥ 1 - γ`. -/
theorem density_increment_iteration
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (κ : ℝ) (hκ : 0 < κ)
    (μ₀ : ℝ) (hμ₀_lower : ε ^ (1/4 : ℝ) ≤ μ₀) :
    ∃ (T : ℕ) (γ : ℝ) (c : ℝ),
      c = 1/4 ∧ 0 < c ∧ c < 1 ∧ 0 < γ ∧ γ = c * ε ^ (1/4 : ℝ) ∧
      T ≤ ⌈ (1 + κ) / (κ * μ₀) ⌉₊ ∧
      (∀ (μ : ℕ → ℝ),
        μ 0 = μ₀ →
        (∀ t < T, μ (t + 1) ≥ μ t + κ * (μ t)^2) →
        μ T ≥ 1 - γ) := by
  classical
  refine ⟨Nat.ceil ((1 + κ) / (κ * μ₀)),
          ((1 : ℝ) / 4) * ε ^ (1/4 : ℝ),
          (1 : ℝ) / 4, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · norm_num  -- c > 0
  · norm_num  -- c < 1
  · -- γ > 0
    have : 0 < ε ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hε.1 _
    exact mul_pos (by norm_num) this
  · exact le_rfl  -- T bound is trivial
  · -- Main: any μ obeying the recursion satisfies μ(T) ≥ 1 - γ
    intro μ hμ0 hstep
    set T := Nat.ceil ((1 + κ) / (κ * μ₀)) with hT_def
    have mono : ∀ t < T, μ (t+1) ≥ μ t := by
      intro t ht
      have hnonneg : 0 ≤ κ * (μ t)^2 := mul_nonneg hκ.le (sq_nonneg _)
      linarith [hstep t ht]
    have hμ0_pos : 0 < μ₀ := by
      have hpow_pos : 0 < ε ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hε.1 _
      exact lt_of_lt_of_le hpow_pos hμ₀_lower
    -- Case split: either μ reaches 1 by time T, or stays below 1
    by_cases hexists : ∃ s ≤ T, μ s ≥ (1 : ℝ)
    · -- Case 1: μ reaches 1, so μ(T) ≥ 1 ≥ 1 - γ by monotonicity
      obtain ⟨s, hs_le, hs_ge⟩ := hexists
      have hμT_ge_μs : μ T ≥ μ s := by
        by_cases hs_eq : s = T
        · simp [hs_eq]
        · have hs_lt : s < T := Nat.lt_of_le_of_ne hs_le hs_eq
          suffices ∀ k, s < k → k ≤ T → μ k ≥ μ s by exact this T hs_lt (le_rfl)
          intro k
          induction k with
          | zero => intro h; omega
          | succ k ih =>
            intro hsk hkT
            by_cases hk : k < s
            · omega
            · push Not at hk
              by_cases heq : k = s
              · simp [heq]; exact mono s (by omega)
              · -- s < k < k+1
                have hsk' : s < k := Nat.lt_of_le_of_ne hk (Ne.symm heq)
                have hkT' : k < T := by omega
                calc μ (k + 1)
                    ≥ μ k := mono k hkT'
                  _ ≥ μ s := ih hsk' (by omega)
      have : μ T ≥ 1 := le_trans hs_ge hμT_ge_μs
      have hγ_pos : 0 < ((1 : ℝ) / 4) * ε ^ (1/4 : ℝ) := by
        have : 0 < ε ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hε.1 _
        exact mul_pos (by norm_num) this
      linarith
    · -- Case 2: μ stays below 1; use reciprocal bound to derive contradiction
      push Not at hexists
      have hμ_pos_bounded : ∀ t ≤ T, 0 < μ t := by
        intro t ht
        have hpos0 : 0 < μ 0 := by simpa [← hμ0] using hμ0_pos
        by_cases ht0 : t = 0
        · simp [ht0, hpos0]
        · -- For t > 0: μ(t) ≥ μ(0) > 0 by monotonicity
          have : μ t ≥ μ 0 := by
            have H : ∀ k, k ≤ T → μ k ≥ μ 0 := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k ih =>
                intro hkT
                by_cases hk : k < T
                · calc μ (k + 1) ≥ μ k := mono k hk
                    _ ≥ μ 0 := ih (by omega)
                · omega
            exact H t ht
          linarith
      have hrec : 1 / μ T ≤ 1 / μ 0 - (T : ℝ) * (κ / (1 + κ)) := by
        apply reciprocal_after_T_steps κ hκ μ T hμ_pos_bounded
        · intro t ht; exact hexists t ht
        · intro t ht; exact hstep t ht
      -- T ≥ (1+κ)/(κ·μ₀) forces RHS ≤ 0, contradicting 1/μ(T) > 0
      have hceil : ((1 + κ) / (κ * μ₀)) ≤ (T : ℝ) := Nat.le_ceil _
      have hμ0_ne : μ₀ ≠ 0 := ne_of_gt hμ0_pos
      have hκ_ne : κ ≠ 0 := hκ.ne'
      have h1κ_ne : 1 + κ ≠ 0 := by linarith
      have hrhs_le_zero : 1 / μ 0 - (T : ℝ) * (κ / (1 + κ)) ≤ 0 := by
        have h1 : (T : ℝ) * (κ / (1 + κ)) ≥ ((1 + κ) / (κ * μ₀)) * (κ / (1 + κ)) := by
          apply mul_le_mul_of_nonneg_right hceil
          have : 0 < κ / (1 + κ) := by
            apply div_pos hκ
            linarith
          linarith
        have h2 : 1 / μ₀ - (T : ℝ) * (κ / (1 + κ))
              ≤ 1 / μ₀ - ((1 + κ) / (κ * μ₀)) * (κ / (1 + κ)) := by linarith
        have h3 : ((1 + κ) / (κ * μ₀)) * (κ / (1 + κ)) = 1 / μ₀ := by
          field_simp [hμ0_ne, hκ_ne, h1κ_ne]
        rw [h3] at h2
        simp only [sub_self] at h2
        rw [← hμ0] at h2
        exact h2
      have hμT_pos : 0 < 1 / μ T := by
        apply one_div_pos.mpr
        exact hμ_pos_bounded T (le_refl T)
      linarith

/-- **Density increment iteration (multiplicative version).**
If `μ(t+1) ≥ (1+κ)·μ(t)` with `κ > 0` and `μ(0) ≥ μ₀_min > 0`, then there exists
`T` with `μ(T) ≥ 1`. Direct wrapper around `reach_one_of_multiplicative_increment`. -/
lemma density_increment_iteration_mult
    (μ : ℕ → ℝ) (κ μ0_min : ℝ)
    (hκ : 0 < κ)
    (hμ0min_pos : 0 < μ0_min)
    (h0lb : μ 0 ≥ μ0_min)
    (hstep : ∀ t : ℕ, μ (t+1) ≥ (1 + κ) * μ t) :
    ∃ T : ℕ, μ T ≥ 1 :=
  reach_one_of_multiplicative_increment μ μ0_min κ hμ0min_pos hκ h0lb hstep

/-- **Density lower bound from reciprocal bound.**
Given `T·κ ≥ 1/μ₀ - 1/(1-γ)` and `1/μ_T ≤ 1/μ₀ - T·κ`, deduce `μ_T ≥ 1 - γ`.
This converts the telescoped reciprocal bound into the desired density bound. -/
lemma density_lower_bound_from_reciprocal
    (μ₀ : ℝ) (κ : ℝ) (T : ℕ)
    (γ : ℝ) (hγ : 0 < γ ∧ γ < 1)
    (hT : T * κ ≥ 1 / μ₀ - 1 / (1 - γ))
    (μ_T : ℝ) (hμ_T_pos : 0 < μ_T)
    (h_recip : 1 / μ_T ≤ 1 / μ₀ - T * κ) :
    μ_T ≥ 1 - γ := by
  have h1 : 1 / μ₀ - (T : ℝ) * κ ≤ 1 / (1 - γ) := by linarith
  have h2 : 1 / μ_T ≤ 1 / (1 - γ) := le_trans h_recip h1
  have h_gamma_pos : 0 < 1 - γ := by linarith [hγ.1, hγ.2]
  -- Take reciprocals: 1/μ_T ≤ 1/(1-γ) implies μ_T ≥ 1 - γ
  have h3 : μ_T ≥ 1 - γ := by
    rw [ge_iff_le]
    calc 1 - γ
        ≤ 1 / (1 / (1 - γ)) := by
            rw [one_div_one_div]
      _ ≤ 1 / (1 / μ_T) := by
            apply one_div_le_one_div_of_le
            · exact one_div_pos.mpr hμ_T_pos
            · exact h2
      _ = μ_T := by rw [one_div_one_div]
  exact h3

end -- noncomputable section

end Slice.UniqueTester
