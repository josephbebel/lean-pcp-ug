import Slice.Compression.StepEnergy
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
open Finset

/-!
# Part III: Fiberwise Barrier and Minimal Violator Mass

This file formalizes the barrier argument from Part III of the UGC proof outline.

## Main Results

* `noViolator_implies_large_conductance` (Proposition 3.1): If all fiber counts satisfy
  `fiberCount(F) ≤ t₀ = (1+c)μN`, then the conductance is bounded below by `(N - t₀)/(N - 1)`.

* `minimalViolator_mass_bound`: Universal lower bound `p ≥ max(0, (μN - t₀)/(N - t₀))` on
  the fraction of violating fibers.

* `minimalViolator_mass_piecewise` (Lemma 3.2): Piecewise sharp bound on violator mass at
  the barrier threshold.

* `energy_zero_iff_trivial`: Characterization of families with zero energy via Johnson graph
  connectivity.

## Mathematical Strategy

The analysis exploits concavity of the quadratic `g(x) = x(N-x)` appearing in the energy
identity. Among distributions on `[0, N]` with fixed mean `μN`:

1. **Bounded support** (`T ≤ t₀`): The minimum of `𝔼[g(T)]` is achieved by the two-point
   distribution on `{0, t₀}`, giving the barrier bound.

2. **Tail probability bounds**: Sharp extremals are two-point distributions:
   - Lower bound `{t₀, N}` when `t₀ < μN`
   - Upper bound `{0, t₀}` (Markov)

These extremal characterizations yield tight bounds on both conductance and violator mass.
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

/--
The barrier threshold `t₀ = (1 + c) · μ · N`.

This is the critical fiber count above which a fiber is considered a "violator".
If all fiber counts are bounded by this threshold, Proposition 3.1 guarantees
that the conductance is large.
-/
def barrierThreshold (c μ : ℝ) (N : ℕ) : ℝ := (1 + c) * μ * N

/--
The quadratic function `g(x) = x(N - x)` appearing in the energy identity for indicators.

The expectation `𝔼_F[g(T(F))]` over fibers gives the energy of an indicator function,
up to normalization.
-/
def quadraticTerm (N : ℕ) (x : ℝ) : ℝ := x * (N - x)

/--
The quadratic `g(x) = x(N-x)` is concave on `[0, N]`.

This is the key analytical fact underlying the barrier argument: Jensen's inequality
applied to this concave function relates expected fiber energy to fiber count distribution.
-/
lemma quadraticTerm_concave (N : ℕ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) (quadraticTerm N) := by
  -- Rewrite as Nx - x², which is linear minus convex, hence concave
  have h_eq : quadraticTerm N = fun x => (N : ℝ) * x - x * x := by
    ext x
    simp [quadraticTerm]
    ring
  rw [h_eq]
  -- Linear functions are concave
  have h_linear : ConcaveOn ℝ (Set.Icc 0 (N : ℝ)) (fun x => (N : ℝ) * x) := by
    refine ⟨convex_Icc (0 : ℝ) (N : ℝ), fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    ring_nf
    rfl
  -- The square function is convex
  have h_square : ConvexOn ℝ (Set.Icc 0 (N : ℝ)) (fun x => x * x) := by
    have : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x ^ 2) := convexOn_pow 2
    simp only [sq] at this
    exact this.subset Set.Icc_subset_Ici_self (convex_Icc (0 : ℝ) (N : ℝ))
  exact ConcaveOn.sub h_linear h_square

/--
For a two-point distribution on `{0, t₀}` with mean `μN`, the mass at `t₀` equals
`μN/t₀ = 1/(1+c)` when `t₀ = (1+c)μN`.
-/
lemma twoPoint_mass_at_threshold
    (c μ : ℝ) (hc : 0 < c) (hμ : 0 < μ) (N : ℕ) (hN : 0 < N)
    (t₀ : ℝ) (ht₀ : t₀ = barrierThreshold c μ N) :
    μ * N / t₀ = 1 / (1 + c) := by
  rw [ht₀, barrierThreshold]
  have h_c : (1 + c) ≠ 0 := by linarith
  have h_mu : μ ≠ 0 := by linarith
  have h_N : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  field_simp

/--
Among all distributions on `[0, t₀]` with mean `μN`, the expectation of `g(T) = T(N-T)`
is minimized by the two-point distribution on `{0, t₀}`.

This is the key extremal result for the barrier argument: by bounding `𝔼[g(T)]` from below,
we obtain a lower bound on conductance when all fiber counts lie below the threshold.
-/
lemma twoPoint_minimizes_quadratic
    (c μ : ℝ) (hc : 0 < c) (hμ : 0 < μ)
    (N : ℕ) (hN : 0 < N)
    (t₀ : ℝ) (ht₀ : t₀ = barrierThreshold c μ N)
    (T : Slice n (r - 1) → ℝ)
    (hT_nonneg : ∀ F, 0 ≤ T F)
    (hT_bound : ∀ F, T F ≤ t₀)
    (hT_mean : avg T = μ * N) :
    avg (fun F => quadraticTerm N (T F)) ≥
      (1 / (1 + c)) * t₀ * (N - t₀) := by
  -- Rewrite RHS using t₀ = (1+c)μN to get μN(N - t₀)
  rw [ht₀, barrierThreshold]
  have h_c : (1 + c) ≠ 0 := by linarith
  have h_goal : (1 / (1 + c)) * ((1 + c) * μ * N) * (N - (1 + c) * μ * N) =
                μ * N * (N - (1 + c) * μ * N) := by field_simp
  rw [h_goal]
  -- Expand quadraticTerm and simplify to T F * (N - T F)
  have h_quad : ∀ F, quadraticTerm N (T F) = T F * (N - T F) := fun F => by simp [quadraticTerm]
  simp only [h_quad]
  -- Key: Since T F ≤ t₀, we have N - T F ≥ N - t₀, so T F * (N - T F) ≥ T F * (N - t₀)
  calc avg (fun F => T F * (N - T F))
      ≥ avg (fun F => T F * (N - (1 + c) * μ * N)) := by
        -- Pointwise inequality
        unfold avg
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro F _
        rw [ht₀, barrierThreshold] at hT_bound
        have h_ge : N - T F ≥ N - (1 + c) * μ * N := by linarith [hT_bound F]
        exact mul_le_mul_of_nonneg_left h_ge (hT_nonneg F)
    _ = (N - (1 + c) * μ * N) * avg T := by
        -- Pull out constant factor: avg (T F * c) = c * avg T
        unfold avg
        rw [← Finset.sum_mul]
        rw [mul_comm (Finset.univ.sum T), mul_div_assoc]
    _ = (N - (1 + c) * μ * N) * (μ * N) := by rw [hT_mean]
    _ = μ * N * (N - (1 + c) * μ * N) := by ring

/--
**Proposition 3.1** (Barrier bound): No violating fibers implies large conductance.

If all fiber counts satisfy `fiberCount(F) ≤ t₀ = (1+c)μN`, then:
```
Φ(U) ≥ (N - t₀) / (N - 1)
```

**Proof outline**:
1. Express energy via the fiber identity: `E(1_U) ∝ 𝔼_F[T(F) · (N - T(F))]`
2. Apply concavity of `x(N-x)` to bound `𝔼[T(N-T)] ≥ μN · (N - t₀)`
3. Divide by mean `μ` to obtain the conductance bound
-/
theorem noViolator_implies_large_conductance
    (hr : 0 < r) (hrn : r < n)
    (c : ℝ) (hc : 0 < c)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (N : ℕ) (hN : N = n - r + 1)
    (hN_pos : 0 < N)
    (t₀ : ℝ) (ht₀ : t₀ = barrierThreshold c μ N)
    (h_no_violator : ∀ F : Slice n (r - 1), (fiberCount hr U F : ℝ) ≤ t₀) :
    conductance (indicator U) ≥ ((N : ℝ) - t₀) / ((N : ℝ) - 1) := by
  -- Expand conductance = energy / mean
  unfold conductance
  rw [← hμ]
  -- Establish denominator positivity for energy formula
  have h_denom_ne_zero : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 := by
    apply ne_of_gt
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      obtain ⟨S, _⟩ := hU_nonempty
      exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨S⟩)
    have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have h_nr_pos_nat : 0 < n - r := by omega
    have h_nr_pos : (0 : ℝ) < (n : ℝ) - r := by
      exact sub_pos.mpr (by exact_mod_cast hrn)
    positivity
  rw [energy_eq_of_denom_ne_zero _ h_denom_ne_zero]
  -- Express edgeSum in terms of fiber counts
  rw [edgeSum_indicator_via_fibers hr U]
  simp only [Fintype.card_fin]
  -- Establish n - (r - 1) = N
  have hN_simp : (n : ℝ) - (r - 1 : ℝ) = (N : ℝ) := by
    have hr1 : 1 ≤ r := hr
    have hrn' : r ≤ n := Nat.le_of_lt hrn
    calc (n : ℝ) - (r - 1 : ℝ)
        = (n : ℝ) - ((r : ℝ) - 1) := by norm_cast
      _ = (n : ℝ) - (r : ℝ) + 1 := by ring
      _ = (N : ℝ) := by
          rw [hN]
          have : r ≤ n := Nat.le_of_lt hrn
          norm_cast
  simp_rw [hN_simp]
  -- Cancel the factor of 2 in numerator and denominator
  have h_energy_form :
    (∑ F : Slice n (r - 1), (2 : ℝ) * (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ))) /
    ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) =
    (∑ F : Slice n (r - 1), (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ))) /
    ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by
      have : Nonempty (Slice n r) := by
        obtain ⟨S, hS⟩ := hU_nonempty
        exact ⟨S⟩
      have h_factor : ∑ F : Slice n (r - 1), (2 : ℝ) * (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)) =
                      2 * ∑ F : Slice n (r - 1), (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)) := by
        rw [Finset.mul_sum]
        congr 1
        ext F
        ring
      rw [h_factor]
      have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := Nat.cast_pos.mpr Fintype.card_pos
      have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have h_nr_pos : (0 : ℝ) < n - r := by
        exact sub_pos.mpr (by exact_mod_cast hrn)
      field_simp
  rw [h_energy_form]
  -- Express sum as |Slice(n,r-1)| * avg
  have h_avg_form : ∑ F : Slice n (r - 1), (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)) =
                    (Fintype.card (Slice n (r - 1))) *
                    avg (fun F => (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ))) := by
    unfold avg
    have : Nonempty (Slice n (r - 1)) := by
      have hr1_le_n : r - 1 ≤ n := by omega
      classical
      let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr1_le_n)
      have hS : S.card = r - 1 := by
        simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr1_le_n)]
        exact Fintype.card_fin (r - 1)
      exact ⟨⟨S, hS⟩⟩
    have : (0 : ℝ) < Fintype.card (Slice n (r - 1)) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp
  rw [h_avg_form]
  -- Use binomial identity to simplify denominator
  have h_binom : (Fintype.card (Slice n (r - 1)) : ℝ) * (n - (r - 1) : ℝ) = (r : ℝ) * (Fintype.card (Slice n r) : ℝ) := by
    have h := slice_card_mul_identity (n := n) hr
    have hr1 : r - 1 ≤ n := by omega
    have hr_pos' : 1 ≤ r := hr
    -- Simplify (n - (r - 1) : ℝ)
    have h_cast : (n - (r - 1) : ℝ) = ((n - (r - 1)) : ℕ) := by
      rw [Nat.cast_sub hr1]
      have : ((r - 1) : ℝ) = (r - 1 : ℕ) := by norm_cast
      rw [this]
    rw [h_cast]
    norm_cast
  -- Apply binomial identity to simplify: |Slice(n,r-1)|/(|Slice(n,r)|*r) = 1/N
  have h_denom_simp : ((Fintype.card (Slice n (r - 1)) : ℝ) *
                       avg (fun F => (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)))) /
                      ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) / μ =
                      avg (fun F => (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ))) /
                      ((n - (r - 1) : ℝ) * (n - r : ℝ) * μ) := by
    have : Nonempty (Slice n r) := by
      obtain ⟨S, hS⟩ := hU_nonempty
      exact ⟨S⟩
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := Nat.cast_pos.mpr Fintype.card_pos
    have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have h_nr_pos : (0 : ℝ) < n - r := by
      exact sub_pos.mpr (by exact_mod_cast hrn)
    have h_nr1_pos : (0 : ℝ) < n - (r - 1) := by rw [hN_simp]; exact Nat.cast_pos.mpr hN_pos
    have h_mu_pos : μ ≠ 0 := by linarith
    have h_nr_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by linarith
    have h_nr1_ne : (n : ℝ) - ((r : ℝ) - 1) ≠ 0 := by linarith
    field_simp [h_card_pos.ne', h_r_pos.ne', h_mu_pos, h_nr_ne, h_nr1_ne]
    calc _ = avg _ * (Fintype.card (Slice n (r - 1)) : ℝ) * ((n : ℝ) - ((r : ℝ) - 1)) := by ring
         _ = avg _ * ((r : ℝ) * (Fintype.card (Slice n r) : ℝ)) := by rw [← h_binom]; ring
         _ = _ := by ring
  rw [h_denom_simp, hN_simp]
  -- Derive avg(fiberCount) = μN from the mean identity
  have h_avg_fiberCount : avg (fun F => (fiberCount hr U F : ℝ)) = μ * N := by
    have h_mean := mean_indicator_via_fibers hr U
    unfold avg
    rw [← hμ] at h_mean
    rw [Fintype.card_fin, hN_simp] at h_mean
    have : Nonempty (Slice n (r - 1)) := by
      have hr1_le_n : r - 1 ≤ n := by omega
      classical
      let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr1_le_n)
      have hS : S.card = r - 1 := by
        simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr1_le_n)]
        exact Fintype.card_fin (r - 1)
      exact ⟨⟨S, hS⟩⟩
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n (r - 1)) := Nat.cast_pos.mpr Fintype.card_pos
    have h_N_pos' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
    field_simp [h_card_pos.ne', h_N_pos'] at h_mean ⊢
    linarith

  -- Apply two-point extremal bound
  have h_twopoint := twoPoint_minimizes_quadratic c μ hc hμ_pos N hN_pos t₀ ht₀
    (fun F => (fiberCount hr U F : ℝ))
    (fun F => Nat.cast_nonneg _)
    h_no_violator
    h_avg_fiberCount
  have h_quad_simp : ∀ F, quadraticTerm N (fiberCount hr U F : ℝ) =
                           (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)) := by
    intro F
    simp [quadraticTerm]
  simp_rw [h_quad_simp] at h_twopoint
  -- Derive: avg[T(N-T)] ≥ μN(N - t₀)
  have h_avg_lower : avg (fun F => (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)))
                     ≥ μ * N * ((N : ℝ) - t₀) := by
    rw [ht₀, barrierThreshold] at h_twopoint
    have h_simp : 1 / (1 + c) * ((1 + c) * μ * N) = μ * N := by
      have : (1 + c) ≠ 0 := by linarith
      field_simp
    calc avg (fun F => (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ)))
        ≥ 1 / (1 + c) * ((1 + c) * μ * N) * (N - (1 + c) * μ * N) := h_twopoint
      _ = μ * N * (N - (1 + c) * μ * N) := by rw [h_simp]
      _ = μ * N * ((N : ℝ) - t₀) := by rw [ht₀, barrierThreshold]
  -- Use n - r = N - 1 to complete the calculation
  have hN_ge_2 : 2 ≤ N := by rw [hN]; omega
  have hN_minus_1 : (n : ℝ) - (r : ℝ) = (N : ℝ) - 1 := by
    rw [hN]
    have h_r_le : r ≤ n := Nat.le_of_lt hrn
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_sub h_r_le]
    ring
  have h_N_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h_nr_pos : 0 < (n : ℝ) - (r : ℝ) := by
    rw [hN_minus_1]
    have : (1 : ℝ) < N := by
      have : 1 < N := hN_ge_2
      exact Nat.one_lt_cast.mpr this
    linarith
  have h_mu_ne : μ ≠ 0 := hμ_pos.ne'

  calc avg (fun F => (fiberCount hr U F : ℝ) * ((N : ℝ) - (fiberCount hr U F : ℝ))) /
           ((N : ℝ) * ((n : ℝ) - (r : ℝ)) * μ)
      ≥ (μ * N * ((N : ℝ) - t₀)) / ((N : ℝ) * ((n : ℝ) - (r : ℝ)) * μ) := by
          apply div_le_div_of_nonneg_right h_avg_lower
          positivity
    _ = ((N : ℝ) - t₀) / ((n : ℝ) - (r : ℝ)) := by
          field_simp [h_N_pos.ne', h_nr_pos.ne', h_mu_ne]
    _ = ((N : ℝ) - t₀) / ((N : ℝ) - 1) := by rw [hN_minus_1]

/--
Universal lower bound on violator fraction from the mean constraint alone.

Let `p = Pr[fiberCount(F) ≥ t₀]`. The mean constraint `avg(fiberCount) = μN` implies:
```
p ≥ max(0, (μN - t₀)/(N - t₀))
```

**Proof**: Split fibers into violators (count `≥ t₀`) and non-violators (count `< t₀`).
Since violators contribute at most `N` and non-violators at most `t₀`, we have
`μN ≤ p·N + (1-p)·t₀`, which rearranges to give the bound.

The bound is sharp, achieved by two-point distributions on `{t₀, N}`.
-/
theorem minimalViolator_mass_bound
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1)
    (N : ℕ) (hN : N = n - r + 1)
    (hN_pos : 0 < N)
    (t₀ : ℝ) (ht₀_nonneg : 0 ≤ t₀) (ht₀_le_N : t₀ ≤ N) :
    let violators := Finset.filter (fun F : Slice n (r - 1) =>
      t₀ ≤ (fiberCount hr U F : ℝ)) Finset.univ
    let p := (Finset.card violators : ℝ) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ)
    p ≥ max 0 ((μ * N - t₀) / (N - t₀)) := by
  intro violators p
  have hrn : r ≤ n := by
    obtain ⟨S, _⟩ := hU_nonempty
    have : S.val.card = r := S.property
    have : S.val ⊆ Finset.univ (α := Fin n) := Finset.subset_univ _
    have : S.val.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card this
    rw [Finset.card_fin] at this
    rw [S.property] at this
    exact this
  -- The mean identity gives avg(fiberCount) = μN
  have h_avg_fiberCount : avg (fun F => (fiberCount hr U F : ℝ)) = μ * N := by
    have h_mean := mean_indicator_via_fibers hr U
    unfold avg
    rw [← hμ] at h_mean
    rw [Fintype.card_fin] at h_mean
    have hN_simp : (n : ℝ) - (r - 1 : ℝ) = (N : ℝ) := by
      have hr1 : 1 ≤ r := hr
      calc (n : ℝ) - (r - 1 : ℝ)
          = (n : ℝ) - ((r : ℝ) - 1) := by norm_cast
        _ = (n : ℝ) - (r : ℝ) + 1 := by ring
        _ = (N : ℝ) := by rw [hN]; norm_cast
    rw [hN_simp] at h_mean
    have : Nonempty (Slice n (r - 1)) := by
      have hr1_le_n : r - 1 ≤ n := Nat.le_trans (Nat.sub_le r 1) hrn
      classical
      let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr1_le_n)
      have hS : S.card = r - 1 := by
        simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr1_le_n)]
        exact Fintype.card_fin (r - 1)
      exact ⟨⟨S, hS⟩⟩
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n (r - 1)) := Nat.cast_pos.mpr Fintype.card_pos
    have h_N_pos' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
    field_simp [h_card_pos.ne', h_N_pos'] at h_mean ⊢
    linarith
  -- Fiber counts are bounded by N
  have h_fiberCount_le_N : ∀ F : Slice n (r - 1), (fiberCount hr U F : ℝ) ≤ N := by
    intro F
    have h_le := fiberCount_le hr U F
    have h2 := card_fiberChoices F
    rw [Fintype.card_fin] at h2
    have h_eq : n - (r - 1) = N := by rw [hN]; omega
    calc (fiberCount hr U F : ℝ)
        ≤ ((fiberChoices F).card : ℝ) := Nat.cast_le.mpr h_le
      _ = (n - (r - 1) : ℕ) := by rw [h2]
      _ = N := by rw [h_eq]
  have h_N_pos_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have : Nonempty (Slice n (r - 1)) := by
    have hr1_le_n : r - 1 ≤ n := Nat.le_trans (Nat.sub_le r 1) hrn
    classical
    let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr1_le_n)
    have hS : S.card = r - 1 := by
      simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr1_le_n)]
      exact Fintype.card_fin (r - 1)
    exact ⟨⟨S, hS⟩⟩
  -- Case t₀ = N: bound is trivially p ≥ 0
  by_cases ht₀_eq_N : t₀ = N
  · rw [ht₀_eq_N]
    simp only [sub_self, div_zero, max_self]
    positivity
  -- Case t₀ < N: use weighted average argument
  · have ht₀_lt_N : t₀ < N := by
      cases' ht₀_le_N.lt_or_eq with h h
      · exact h
      · contradiction
    -- Weighted average bound: μN ≤ p·N + (1-p)·t₀
    have h_weighted : μ * N ≤ p * N + (1 - p) * t₀ := by
      let non_violators := Finset.filter (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ) < t₀) Finset.univ
      have h_non_viol : ∀ F ∈ non_violators, (fiberCount hr U F : ℝ) < t₀ := by
        intro F hF
        simp [non_violators] at hF
        exact hF
      have h_avg_split : avg (fun F => (fiberCount hr U F : ℝ)) ≤
          p * N + (1 - p) * t₀ := by
        unfold avg p
        have h_viol_bound : ∀ F ∈ violators, (fiberCount hr U F : ℝ) ≤ N := by
          intro F _
          exact h_fiberCount_le_N F
        have h_non_viol_bound : ∀ F ∈ non_violators, (fiberCount hr U F : ℝ) ≤ t₀ := by
          intro F hF
          exact le_of_lt (h_non_viol F hF)
        have h_partition : violators ∪ non_violators = Finset.univ := by
          ext F
          simp [violators, non_violators]
          exact le_or_gt t₀ (fiberCount hr U F)

        have h_disj : Disjoint violators non_violators := by
          rw [Finset.disjoint_left]
          intro F hF_v hF_nv
          simp [violators] at hF_v
          simp [non_violators] at hF_nv
          linarith
        -- Partition sum and bound each part
        have h_sum_split : ∑ F, (fiberCount hr U F : ℝ) =
            ∑ F ∈ violators, (fiberCount hr U F : ℝ) + ∑ F ∈ non_violators, (fiberCount hr U F : ℝ) := by
          rw [← Finset.sum_union h_disj, h_partition]
        have h_viol_sum : ∑ F ∈ violators, (fiberCount hr U F : ℝ) ≤ (Finset.card violators : ℝ) * N := by
          calc ∑ F ∈ violators, (fiberCount hr U F : ℝ)
              ≤ ∑ F ∈ violators, (N : ℝ) := Finset.sum_le_sum (fun F hF => h_viol_bound F hF)
            _ = (Finset.card violators : ℝ) * N := by
                rw [Finset.sum_const]
                simp only [nsmul_eq_mul]

        have h_non_viol_sum : ∑ F ∈ non_violators, (fiberCount hr U F : ℝ) ≤ (Finset.card non_violators : ℝ) * t₀ := by
          calc ∑ F ∈ non_violators, (fiberCount hr U F : ℝ)
              ≤ ∑ F ∈ non_violators, t₀ := Finset.sum_le_sum (fun F hF => h_non_viol_bound F hF)
            _ = (Finset.card non_violators : ℝ) * t₀ := by
                rw [Finset.sum_const]
                simp only [nsmul_eq_mul]
        have h_total_card : Finset.card (Finset.univ : Finset (Slice n (r - 1))) = Finset.card violators + Finset.card non_violators := by
          rw [← h_partition, Finset.card_union_of_disjoint h_disj]

        calc (∑ F, (fiberCount hr U F : ℝ)) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ)
            = (∑ F ∈ violators, (fiberCount hr U F : ℝ) + ∑ F ∈ non_violators, (fiberCount hr U F : ℝ)) /
              (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) := by rw [h_sum_split]
          _ ≤ ((Finset.card violators : ℝ) * N + (Finset.card non_violators : ℝ) * t₀) /
              (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) := by
                apply div_le_div_of_nonneg_right
                · linarith [h_viol_sum, h_non_viol_sum]
                · positivity
          _ = (Finset.card violators : ℝ) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) * N +
              (Finset.card non_violators : ℝ) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) * t₀ := by
                have h_card_pos : (0 : ℝ) < Finset.card (Finset.univ : Finset (Slice n (r - 1))) := Nat.cast_pos.mpr Fintype.card_pos
                field_simp [h_card_pos.ne']
          _ = (Finset.card violators : ℝ) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) * N +
              (1 - (Finset.card violators : ℝ) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ)) * t₀ := by
                have h_card_pos : (0 : ℝ) < Finset.card (Finset.univ : Finset (Slice n (r - 1))) := Nat.cast_pos.mpr Fintype.card_pos
                congr 1
                have : (Finset.card non_violators : ℝ) = (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ) - (Finset.card violators : ℝ) := by
                  rw [h_total_card]
                  simp [Nat.cast_add]
                rw [this]
                field_simp [h_card_pos.ne']

      rw [h_avg_fiberCount] at h_avg_split
      exact h_avg_split
    -- Rearrange to get p ≥ (μN - t₀)/(N - t₀)
    have h_denom_pos : (N : ℝ) - t₀ > 0 := by linarith
    have h_p_lower : p ≥ (μ * N - t₀) / (N - t₀) := by
      have h1 : μ * N - t₀ ≤ p * (N - t₀) := by
        calc μ * N - t₀
            ≤ p * N + (1 - p) * t₀ - t₀ := by linarith [h_weighted]
          _ = p * N + t₀ - p * t₀ - t₀ := by ring
          _ = p * N - p * t₀ := by ring
          _ = p * (N - t₀) := by ring
      have h2 : (μ * N - t₀) / (N - t₀) ≤ p * (N - t₀) / (N - t₀) :=
        div_le_div_of_nonneg_right h1 h_denom_pos.le
      have h3 : p * (N - t₀) / (N - t₀) = p := mul_div_cancel_right₀ p h_denom_pos.ne'
      linarith [h2, h3]
    -- Combine with p ≥ 0 to get p ≥ max(0, ...)
    have h_p_nonneg : 0 ≤ p := by positivity
    exact max_le h_p_nonneg h_p_lower

/--
**Johnson graph connectivity**: Edge-constant functions are globally constant.

If `f : Slice n r → ℝ` satisfies `f(S) = f(S')` whenever `S` and `S'` differ by a single
element swap, then `f` is constant. This follows from connectivity of the Johnson graph
on `Slice(n, r)` for `0 < r < n`.
-/
lemma constant_on_edges_imp_constant
    (hrn : r < n)
    (f : Slice n r → ℝ)
    (h_const_edges : ∀ S : Slice n r, ∀ a b : Fin n, ∀ (hab : (a, b) ∈ transitions S),
        f S = f (step S a b hab)) :
    ∃ v : ℝ, ∀ T : Slice n r, f T = v := by
  classical
  have : Nonempty (Slice n r) := by
    have hr_le : r ≤ n := Nat.le_of_lt hrn
    let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr_le)
    have hS : S.card = r := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hr_le)]
      exact Fintype.card_fin r
    exact ⟨⟨S, hS⟩⟩
  -- Fix a base vertex S₀ and prove f(T) = f(S₀) for all T
  let S₀ := Classical.arbitrary (Slice n r)
  use f S₀
  intro T
  -- Well-founded induction on swap distance |U \ S₀|
  let dist := fun (U : Slice n r) => (U.val \ S₀.val).card
  -- Key: any U ≠ S₀ has a neighbor closer to S₀
  have h_reduce : ∀ U : Slice n r, U ≠ S₀ →
      ∃ (a b : Fin n) (hab : (a, b) ∈ transitions U),
        dist (step U a b hab) < dist U := by
    intro U hne
    have h_diff_nonempty : (U.val \ S₀.val).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
      have h_eq : U.val = S₀.val := by
        apply Finset.eq_of_subset_of_card_le h_empty
        rw [U.property, S₀.property]
      have : U = S₀ := Subtype.ext h_eq
      exact hne this
    obtain ⟨a, ha⟩ := h_diff_nonempty
    rw [Finset.mem_sdiff] at ha
    -- By equal cardinalities, S₀ \ U is also nonempty
    have h_diff_rev : (S₀.val \ U.val).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
      have h_eq : S₀.val = U.val := by
        apply Finset.eq_of_subset_of_card_le h_empty
        rw [S₀.property, U.property]
      have : S₀ = U := Subtype.ext h_eq
      exact hne this.symm
    obtain ⟨b, hb⟩ := h_diff_rev
    rw [Finset.mem_sdiff] at hb
    have hab : (a, b) ∈ transitions U := by
      unfold transitions
      simp
      exact ⟨ha.1, hb.2⟩
    use a, b, hab
    -- Swapping a out and b in reduces distance since a ∈ U \ S₀ and b ∈ S₀
    have h_step_val : (step U a b hab).val = (U.val \ ({a} : Finset (Fin n))) ∪ ({b} : Finset (Fin n)) := by
      unfold step Slice.swap
      simp only []
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      tauto
    unfold dist
    rw [h_step_val]
    have h_a_in_diff : a ∈ U.val \ S₀.val := by
      rw [Finset.mem_sdiff]
      exact ha
    have h_b_in_S₀ : b ∈ S₀.val := hb.1
    -- New difference: ((U \ {a}) ∪ {b}) \ S₀ = (U \ S₀) \ {a}
    have : ((U.val \ ({a} : Finset (Fin n))) ∪ ({b} : Finset (Fin n))) \ S₀.val = (U.val \ S₀.val) \ ({a} : Finset (Fin n)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hin => exact ⟨⟨hin.1, h2⟩, hin.2⟩
        | inr heq => rw [heq] at h2; exact absurd h_b_in_S₀ h2
      · intro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
    rw [this]
    have h_card : ((U.val \ S₀.val) \ ({a} : Finset (Fin n))).card < (U.val \ S₀.val).card := by
      have h_ssubset : (U.val \ S₀.val) \ ({a} : Finset (Fin n)) ⊂ U.val \ S₀.val := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro x hx
          simp only [Finset.mem_sdiff] at hx ⊢
          exact hx.1
        · intro h_sets_eq
          have ha_mem : a ∈ U.val \ S₀.val := h_a_in_diff
          have ha_not_mem : a ∉ (U.val \ S₀.val) \ ({a} : Finset (Fin n)) := by
            simp [Finset.mem_sdiff, Finset.mem_singleton]
          rw [← h_sets_eq] at ha_mem
          contradiction
      exact Finset.card_lt_card h_ssubset
    exact h_card

  -- Main proof by well-founded induction on distance
  have h_all_eq : ∀ U : Slice n r, f U = f S₀ := by
    intro U
    let rel := fun (U V : Slice n r) => dist U < dist V
    have hwf : WellFounded rel := InvImage.wf dist wellFounded_lt
    apply hwf.recursion U
    intro U ih
    by_cases h : U = S₀
    · rw [h]
    · obtain ⟨a, b, hab, h_closer⟩ := h_reduce U h
      have h_step_eq : f (step U a b hab) = f S₀ := ih (step U a b hab) h_closer
      have h_edge : f U = f (step U a b hab) := h_const_edges U a b hab
      rw [h_edge, h_step_eq]
  exact h_all_eq T


/--
**Energy zero characterization**: Zero energy implies trivial family.

For `0 < r < n`, if `energy(1_U) = 0` then `U = ∅` or `U = Finset.univ`. This follows
from Johnson graph connectivity: zero energy means the indicator is constant on edges,
hence constant everywhere.

This result shows that the "union of fibers" extremal distribution (which would have
zero energy) cannot be realized by any genuine set family except in the trivial cases.
-/
theorem energy_zero_iff_trivial
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    energy (indicator U) = 0 ↔ (U = ∅ ∨ U = Finset.univ) := by
  classical
  constructor
  · intro hE
    have h_denom_pos : (0 : ℝ) < (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
      have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
        have : Nonempty (Slice n r) := by
          have hr_le : r ≤ n := Nat.le_of_lt hrn
          let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr_le)
          have hS : S.card = r := by
            simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr_le)]
            exact Fintype.card_fin r
          exact ⟨⟨S, hS⟩⟩
        exact Nat.cast_pos.mpr Fintype.card_pos
      have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have h_nr_pos : (0 : ℝ) < n - r := by
        exact sub_pos.mpr (by exact_mod_cast hrn)
      positivity
    rw [energy_eq_of_denom_ne_zero _ h_denom_pos.ne'] at hE
    have h_edgeSum : edgeSum (indicator U) = 0 := by
      have : edgeSum (indicator U) / (2 * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) = 0 := hE
      rw [div_eq_zero_iff] at this
      cases this with
      | inl h => exact h
      | inr h => exact (h_denom_pos.ne' h).elim
    -- edgeSum = 0 implies indicator is constant on each edge
    have h_const_edges : ∀ S : Slice n r, ∀ a b : Fin n, ∀ (hab : (a, b) ∈ transitions S),
        indicator U S = indicator U (step S a b hab) := by
      intro S a b hab
      unfold edgeSum at h_edgeSum
      -- Sum of nonnegative squares is zero, so each term is zero
      have h_sq_zero : (indicator U S - indicator U (step S a b hab)) ^ 2 = 0 := by
        have h_all_nonneg : ∀ T : Slice n r, ∀ ab' ∈ (transitions T).attach,
            0 ≤ (indicator U T - indicator U (step T ab'.val.1 ab'.val.2 ab'.property)) ^ 2 := by
          intro T ab' _
          exact sq_nonneg _
        have h_outer_zero : ∀ T : Slice n r, ∑ ab' ∈ (transitions T).attach,
            (indicator U T - indicator U (step T ab'.val.1 ab'.val.2 ab'.property)) ^ 2 = 0 := by
          intro T
          have h_outer_nonneg : ∀ T' : Slice n r, 0 ≤ ∑ ab' ∈ (transitions T').attach,
              (indicator U T' - indicator U (step T' ab'.val.1 ab'.val.2 ab'.property)) ^ 2 := by
            intro T'
            apply Finset.sum_nonneg
            exact h_all_nonneg T'
          have h_single : ∑ ab' ∈ (transitions T).attach,
              (indicator U T - indicator U (step T ab'.val.1 ab'.val.2 ab'.property)) ^ 2 ≤
            ∑ T' : Slice n r, ∑ ab' ∈ (transitions T').attach,
              (indicator U T' - indicator U (step T' ab'.val.1 ab'.val.2 ab'.property)) ^ 2 := by
            calc ∑ ab' ∈ (transitions T).attach, (indicator U T - indicator U (step T ab'.val.1 ab'.val.2 ab'.property)) ^ 2
              _ = ∑ T' ∈ ({T} : Finset (Slice n r)), ∑ ab' ∈ (transitions T').attach,
                    (indicator U T' - indicator U (step T' ab'.val.1 ab'.val.2 ab'.property)) ^ 2 := by simp
              _ ≤ ∑ T' : Slice n r, ∑ ab' ∈ (transitions T').attach,
                    (indicator U T' - indicator U (step T' ab'.val.1 ab'.val.2 ab'.property)) ^ 2 := by
                apply Finset.sum_le_univ_sum_of_nonneg
                exact h_outer_nonneg
          rw [h_edgeSum] at h_single
          linarith [h_outer_nonneg T]
        -- Now our specific term is in the sum for T = S
        have h_inner_zero := h_outer_zero S
        have h_single_term : (indicator U S - indicator U (step S a b hab)) ^ 2 ≤
            ∑ ab' ∈ (transitions S).attach,
              (indicator U S - indicator U (step S ab'.val.1 ab'.val.2 ab'.property)) ^ 2 := by
          have h_mem : ⟨(a, b), hab⟩ ∈ (transitions S).attach := by simp
          apply Finset.single_le_sum (h_all_nonneg S) h_mem
        rw [h_inner_zero] at h_single_term
        linarith [sq_nonneg (indicator U S - indicator U (step S a b hab))]
      have : indicator U S - indicator U (step S a b hab) = 0 := sq_eq_zero_iff.mp h_sq_zero
      linarith
    -- By Johnson graph connectivity, indicator is globally constant
    have h_const : ∃ v : ℝ, ∀ T : Slice n r, indicator U T = v :=
      constant_on_edges_imp_constant hrn (indicator U) h_const_edges
    -- Constant {0,1}-valued indicator means U = ∅ or U = univ
    obtain ⟨v, hv⟩ := h_const
    by_cases hv0 : v = 0
    · left
      ext S
      simp only [Finset.notMem_empty, iff_false]
      intro hS
      have : indicator U S = 1 := by unfold indicator; simp [hS]
      rw [hv] at this
      linarith
    · right
      have hv1 : v = 1 := by
        have : Nonempty (Slice n r) := by
          have hr_le : r ≤ n := Nat.le_of_lt hrn
          let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr_le)
          have hS : S.card = r := by
            simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr_le)]
            exact Fintype.card_fin r
          exact ⟨⟨S, hS⟩⟩
        have : v = 0 ∨ v = 1 := by
          have := hv (Classical.arbitrary (Slice n r))
          unfold indicator at this
          split_ifs at this with h
          · right; exact this.symm
          · left; exact this.symm
        cases this with
        | inl h => exact (hv0 h).elim
        | inr h => exact h
      ext S
      simp only [Finset.mem_univ, iff_true]
      by_contra hS
      have : indicator U S = 0 := by unfold indicator; simp [hS]
      rw [hv, hv1] at this
      norm_num at this

  · intro hU
    cases hU with
    | inl h =>
      rw [h]
      unfold energy edgeSum indicator
      simp
    | inr h =>
      rw [h]
      unfold energy edgeSum indicator
      simp

/--
**Impossibility of nontrivial union-of-fibers extremal**.

There is no family `U` with `0 < mean(1_U) < 1`, `energy(1_U) = 0`, and all-or-nothing
fiber counts. This follows directly from `energy_zero_iff_trivial`: zero energy forces
`U` to be either empty (mean 0) or full (mean 1).
-/
lemma no_unionOfFibers_extremal
    (hr : 0 < r) (hrn : r < n)
    (μ : ℝ) (hμ : 0 < μ ∧ μ < 1) :
    ¬ ∃ (U : Finset (Slice n r)),
      mean (indicator U) = μ ∧
      energy (indicator U) = 0 ∧
      (∀ F : Slice n (r - 1), fiberCount hr U F = 0 ∨ fiberCount hr U F = n - r + 1) := by
  classical
  rintro ⟨U, hμU, hE0, _⟩
  have := (energy_zero_iff_trivial hr hrn U).1 hE0
  cases this with
  | inl hU =>
    rw [hU] at hμU
    have : mean (indicator (∅ : Finset (Slice n r))) = 0 := by
      unfold mean indicator avg
      simp
    rw [this] at hμU
    linarith [hμ.1]
  | inr hU =>
    rw [hU] at hμU
    have : mean (indicator (Finset.univ : Finset (Slice n r))) = 1 := by
      unfold mean indicator avg
      simp only [Finset.mem_univ, ↓reduceIte]
      have : Nonempty (Slice n r) := by
        have hr_le : r ≤ n := Nat.le_of_lt hrn
        let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hr_le)
        have hS : S.card = r := by
          simp only [S, Finset.card_image_of_injective _ (Fin.castLE_injective hr_le)]
          exact Fintype.card_fin r
        exact ⟨⟨S, hS⟩⟩
      have : (∑ _x : Slice n r, (1 : ℝ)) = (Fintype.card (Slice n r) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp
      rw [this]
      have h_pos : (0 : ℝ) < Fintype.card (Slice n r) := Nat.cast_pos.mpr Fintype.card_pos
      exact div_self h_pos.ne'
    rw [this] at hμU
    linarith [hμ.2]

/--
**Corollary**: Small conductance implies violating fibers exist.

If `conductance(1_U) ≤ 1 - η` and the barrier bound `(N - t₀)/(N - 1) > 1 - η`, then
there must exist at least one fiber `F` with `fiberCount(F) ≥ t₀`.

This is the contrapositive of `noViolator_implies_large_conductance`.
-/
theorem small_conductance_implies_violators
    (hr : 0 < r) (hrn : r < n)
    (c : ℝ) (hc : 0 < c)
    (η : ℝ)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_bound : ∃ μ₀ > 0, μ ≥ μ₀)
    (N : ℕ) (hN : N = n - r + 1)
    (hN_pos : 0 < N)
    (h_small_conductance : conductance (indicator U) ≤ 1 - η)
    -- Choose c so that the barrier bound exceeds 1 - η (corrected version)
    (hc_choice : ((N : ℝ) - barrierThreshold c μ N) / ((N : ℝ) - 1) > 1 - η) :
    let t₀ := barrierThreshold c μ N
    let violators := Finset.filter (fun F : Slice n (r - 1) =>
      t₀ ≤ (fiberCount hr U F : ℝ)) Finset.univ
    violators.Nonempty := by
  classical
  intro t₀ violators
  have : Nonempty (Slice n r) := by
    obtain ⟨S, _⟩ := hU_nonempty
    exact ⟨S⟩
  rcases hμ_bound with ⟨μ0, hμ0_pos, hμ_ge⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ0_pos hμ_ge
  have hμ_le_one : μ ≤ 1 := by
    have h_ind_le : ∀ S : Slice n r, indicator U S ≤ 1 := by
      intro S
      by_cases hS : S ∈ U
      · simp [indicator, hS]
      · simp [indicator, hS]
    calc μ = mean (indicator U) := hμ
         _ = avg (indicator U) := rfl
         _ ≤ 1 := by
           unfold avg
           have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := Nat.cast_pos.mpr Fintype.card_pos
           have : (∑ S : Slice n r, indicator U S) ≤ (∑ _S : Slice n r, (1 : ℝ)) := by
             apply Finset.sum_le_sum
             intro S _
             exact h_ind_le S
           have : (∑ _S : Slice n r, (1 : ℝ)) = Fintype.card (Slice n r) := by simp
           calc (∑ S : Slice n r, indicator U S) / (Fintype.card (Slice n r) : ℝ)
               ≤ (Fintype.card (Slice n r) : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
                 apply div_le_div_of_nonneg_right _ (le_of_lt h_card_pos)
                 exact le_trans (by assumption) (by simp [this])
             _ = 1 := div_self h_card_pos.ne'
  -- Derive contradiction: if no violators exist, barrier bound contradicts small conductance
  by_contra hne
  have hEmpty : violators = (∅ : Finset (Slice n (r - 1))) :=
    Finset.not_nonempty_iff_eq_empty.mp hne
  have h_no_violator : ∀ F : Slice n (r - 1),
      (fiberCount hr U F : ℝ) ≤ t₀ := by
    intro F
    have : F ∉ violators := by simp [hEmpty]
    have hlt : (¬ t₀ ≤ (fiberCount hr U F : ℝ)) := by
      simpa [violators] using this
    exact le_of_lt (lt_of_not_ge hlt)
  have h_barrier :
      conductance (indicator U) ≥
      ((N : ℝ) - t₀) / ((N : ℝ) - 1) :=
    noViolator_implies_large_conductance
      hr hrn c hc U hU_nonempty
      (μ:=μ) (hμ:=hμ) (hμ_pos:=hμ_pos)
      (N:=N) (hN:=hN) (hN_pos:=hN_pos)
      (t₀:=t₀) (ht₀:=rfl)
      (h_no_violator:=h_no_violator)
  have := lt_of_le_of_lt h_small_conductance hc_choice
  linarith

/--
Lower bound on tail probability when `t₀ < μN`.

For distributions with mean `μN` on `[0, N]`, the tail probability `P(T ≥ t₀) ≥ (μN - t₀)/(N - t₀)`.
This bound is sharp, achieved by the two-point distribution on `{t₀, N}`.
-/
lemma twoPoint_extremal_tail
    (μ : ℝ) (N : ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀ ∧ t₀ < N)
    (hμt₀ : t₀ < μ * N)
    (T : Slice n (r - 1) → ℝ)
    (hT_range : ∀ F, 0 ≤ T F ∧ T F ≤ N)
    (hT_mean : avg T = μ * N) :
    let p_actual := avg (fun F => if t₀ ≤ T F then (1 : ℝ) else 0)
    (μ * N - t₀) / (N - t₀) ≤ p_actual := by
  intro p_actual
  -- Pointwise: T ≤ t₀·1{T < t₀} + N·1{T ≥ t₀}
  have h_bound : ∀ F, T F ≤ t₀ * (if T F < t₀ then 1 else 0) + N * (if t₀ ≤ T F then 1 else 0) := by
    intro F
    by_cases h : T F < t₀
    · simp only [h, ite_true, mul_one, not_le.mpr h, ite_false, mul_zero, add_zero]
      exact le_of_lt h
    · push Not at h
      simp only [not_lt.mpr h, ite_false, mul_zero, zero_add, h, ite_true, mul_one]
      exact (hT_range F).2
  have h_avg : avg T ≤ avg (fun F => t₀ * (if T F < t₀ then 1 else 0) + N * (if t₀ ≤ T F then 1 else 0)) := by
    unfold avg
    apply div_le_div_of_nonneg_right
    · apply Finset.sum_le_sum
      intro F _
      exact h_bound F
    · exact Nat.cast_nonneg _

  -- Simplify RHS using linearity of avg
  have h_rhs : avg (fun F => t₀ * (if T F < t₀ then 1 else 0) + N * (if t₀ ≤ T F then 1 else 0)) =
               t₀ * avg (fun F => if T F < t₀ then 1 else 0) + N * avg (fun F => if t₀ ≤ T F then 1 else 0) := by
    unfold avg
    rw [Finset.sum_add_distrib, add_div]
    congr 1
    · conv_lhs => rw [← Finset.mul_sum]
      rw [mul_div_assoc]
    · conv_lhs => rw [← Finset.mul_sum]
      rw [mul_div_assoc]
  -- Use partition 1{T < t₀} + 1{T ≥ t₀} = 1
  have h_partition : avg (fun F => if T F < t₀ then (1:ℝ) else 0) + p_actual = 1 := by
    have h_pointwise : ∀ F, (if T F < t₀ then (1:ℝ) else 0) + (if t₀ ≤ T F then 1 else 0) = 1 := by
      intro F
      by_cases h : T F < t₀
      · simp [h, not_le.mpr h]
      · push Not at h
        simp [not_lt.mpr h, h]
    have h_sum_eq : (∑ F, if T F < t₀ then (1:ℝ) else 0) + (∑ F, if t₀ ≤ T F then 1 else 0) = Fintype.card (Slice n (r - 1)) := by
      rw [← Finset.sum_add_distrib]
      simp only [h_pointwise, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    show (∑ F, if T F < t₀ then (1:ℝ) else 0) / Fintype.card (Slice n (r - 1)) +
         (∑ F, if t₀ ≤ T F then 1 else 0) / Fintype.card (Slice n (r - 1)) = 1
    rw [← add_div, h_sum_eq]
    have h_card_ne_zero : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 := by
      intro h
      rw [Nat.cast_eq_zero] at h
      have : avg T = 0 := by
        unfold avg
        rw [h]
        simp
      rw [this] at hT_mean
      linarith
    exact div_self h_card_ne_zero
  -- Combine: μN ≤ t₀(1-p) + Np, then rearrange to get p ≥ (μN - t₀)/(N - t₀)
  rw [h_rhs] at h_avg
  rw [hT_mean] at h_avg
  have h_complement : avg (fun F => if T F < t₀ then (1:ℝ) else 0) = 1 - p_actual := by
    linarith [h_partition]
  rw [h_complement] at h_avg
  have h_ineq : μ * N ≤ t₀ * (1 - p_actual) + N * p_actual := h_avg
  have h_expand : t₀ * (1 - p_actual) + N * p_actual = t₀ + (N - t₀) * p_actual := by ring
  rw [h_expand] at h_ineq
  have h_sub : μ * N - t₀ ≤ (N - t₀) * p_actual := by linarith
  have h_N_t₀_pos : 0 < N - t₀ := by linarith [ht₀.2]
  calc (μ * N - t₀) / (N - t₀)
      ≤ ((N - t₀) * p_actual) / (N - t₀) := div_le_div_of_nonneg_right h_sub (le_of_lt h_N_t₀_pos)
    _ = p_actual := by rw [mul_div_cancel_left₀]; linarith [h_N_t₀_pos]

/--
**Markov upper bound** on tail probability.

For distributions with mean `μN` on `[0, N]`, we have `P(T ≥ t₀) ≤ μN/t₀`.
This bound is sharp, achieved by the two-point distribution on `{0, t₀}`.
-/
lemma tail_upper_markov
    (μ : ℝ) (N : ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀ ∧ t₀ ≤ N)
    (T : Slice n (r - 1) → ℝ)
    (hT_range : ∀ F, 0 ≤ T F ∧ T F ≤ N)
    (hT_mean : avg T = μ * N) :
  let p := avg (fun F => if t₀ ≤ T F then (1 : ℝ) else 0)
  p ≤ (μ * N) / t₀ := by
  intro p
  -- Pointwise: t₀·1{T≥t₀} ≤ T
  have hpt : ∀ F, t₀ * (if t₀ ≤ T F then (1:ℝ) else 0) ≤ T F := by
    intro F
    by_cases h : t₀ ≤ T F
    · simp only [h, ite_true, mul_one]
    · simp only [h, ite_false, mul_zero]
      exact (hT_range F).1
  have : t₀ * p ≤ avg T := by
    unfold p avg
    have h_sum := Finset.sum_le_sum (fun F (_ : F ∈ Finset.univ) => hpt F)
    have card_nonneg : 0 ≤ (Fintype.card (Slice n (r - 1)) : ℝ) := Nat.cast_nonneg _
    have h_mul : (∑ F, t₀ * (if t₀ ≤ T F then (1:ℝ) else 0)) = t₀ * (∑ F, if t₀ ≤ T F then (1:ℝ) else 0) := by
      rw [← Finset.mul_sum]
    have h_div : (∑ F, t₀ * (if t₀ ≤ T F then (1:ℝ) else 0)) /
              (Fintype.card (Slice n (r - 1)) : ℝ)
            ≤ (∑ F, T F) /
              (Fintype.card (Slice n (r - 1)) : ℝ) :=
      div_le_div_of_nonneg_right h_sum card_nonneg
    rw [h_mul, mul_div_assoc] at h_div
    exact h_div
  have ht0pos : 0 < t₀ := ht₀.1
  have : p ≤ (avg T) / t₀ := (le_div_iff₀ ht0pos).mpr (by simpa [mul_comm] using this)
  simpa [hT_mean] using this

/--
**Piecewise sharp lower bound** on tail probability.

For distributions with mean `μN` on `[0, N]`:
- When `t₀ < μN`: `P(T ≥ t₀) ≥ (μN - t₀)/(N - t₀)`, achieved by two-point `{t₀, N}`
- When `t₀ ≥ μN`: `P(T ≥ t₀) ≥ 0`, achieved by point mass at `μN`
-/
lemma tail_lower_piecewise
    (μ : ℝ) (N : ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀ ∧ t₀ < N)
    (T : Slice n (r - 1) → ℝ)
    (hT_range : ∀ F, 0 ≤ T F ∧ T F ≤ N)
    (hT_mean : avg T = μ * N) :
  let p := avg (fun F => if t₀ ≤ T F then (1 : ℝ) else 0)
  max ((μ * N - t₀) / (N - t₀)) 0 ≤ p := by
  intro p
  by_cases h : t₀ < μ * N
  · -- Use twoPoint_extremal_tail for the t₀ < μN case
    have := twoPoint_extremal_tail μ N t₀ ht₀ h T hT_range hT_mean
    have denom_pos : 0 < (N : ℝ) - t₀ := by linarith [ht₀.2]
    have num_pos : 0 < μ * N - t₀ := by linarith
    simpa [max_eq_left_of_lt (div_pos num_pos denom_pos)] using this
  · -- Trivial case: μN ≤ t₀, so max(..., 0) = 0 ≤ p
    have num_nonpos : μ * N - t₀ ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
    have denom_pos : 0 < (N : ℝ) - t₀ := by linarith [ht₀.2]
    have frac_le_zero : (μ * N - t₀) / (N - t₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg num_nonpos (le_of_lt denom_pos)
    have p_nonneg : 0 ≤ p := by
      unfold p avg
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      refine Finset.sum_nonneg ?_
      intro F _
      by_cases hF : t₀ ≤ T F <;> simp [hF]
    simpa [max_eq_right frac_le_zero] using p_nonneg

/--
**Combined sharp bounds** on tail probability.

For distributions with mean `μN` on `[0, N]`:
```
max(0, (μN - t₀)/(N - t₀)) ≤ P(T ≥ t₀) ≤ μN/t₀
```
Both bounds are sharp, attained by two-point distributions.
-/
lemma tail_bounds_interval
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (N : ℕ) (hN : 0 < N)
    (t₀ : ℝ) (ht₀ : 0 < t₀ ∧ t₀ < N)
    (T : Slice n (r - 1) → ℝ)
    (hT_range : ∀ F, 0 ≤ T F ∧ T F ≤ N)
    (hT_mean : avg T = μ * N) :
  let p := avg (fun F => if t₀ ≤ T F then (1 : ℝ) else 0)
  max ((μ * N - t₀) / (N - t₀)) 0 ≤ p ∧ p ≤ (μ * N) / t₀ := by
  intro p
  constructor
  · -- Lower bound
    by_cases hμpos : 0 < μ ∧ μ < 1
    · exact tail_lower_piecewise μ N t₀ ht₀ T hT_range hT_mean
    · -- Edge cases μ = 0 or μ = 1
      have p_nonneg : 0 ≤ p := by
        unfold p avg
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        refine Finset.sum_nonneg ?_
        intro F _
        by_cases hF : t₀ ≤ T F <;> simp [hF]
      by_cases hμ_zero : μ = 0
      · have frac_neg : (μ * N - t₀) / (N - t₀) < 0 := by
          rw [hμ_zero]
          simp
          have denom_pos : 0 < (N : ℝ) - t₀ := by linarith [ht₀.2]
          exact div_neg_of_neg_of_pos (by linarith [ht₀.1]) denom_pos
        simpa [max_eq_right (le_of_lt frac_neg)] using p_nonneg
      · have hμ_one : μ = 1 := by
          push Not at hμpos
          have hμ_pos : 0 < μ := by
            cases' (hμ0.lt_or_eq) with h h
            · exact h
            · exact absurd h.symm hμ_zero
          have : 1 ≤ μ := hμpos hμ_pos
          exact le_antisymm hμ1 this
        simp [hμ_one]
        by_cases h : t₀ < N
        · have : (N : ℝ) - t₀ > 0 := by linarith
          have : ((N : ℝ) - t₀) / ((N : ℝ) - t₀) = 1 := div_self (ne_of_gt this)
          simp [this]
          -- When μ = 1, avg T = N forces all T F = N, so p = 1
          have h_all_eq_N : ∀ F, T F = N := by
            intro F
            have h_avg : avg T = N := by simp [hT_mean, hμ_one]
            have h_le : T F ≤ N := (hT_range F).2
            have h_ge : N ≤ T F := by
              by_contra h_not
              push Not at h_not
              unfold avg at h_avg
              have h_card_pos : (0 : ℝ) < Fintype.card (Slice n (r - 1)) := by
                have : Nonempty (Slice n (r - 1)) := ⟨F⟩
                exact Nat.cast_pos.mpr Fintype.card_pos
              have h_sum_eq : (∑ F' : Slice n (r - 1), T F') = N * Fintype.card (Slice n (r - 1)) := by
                field_simp [ne_of_gt h_card_pos] at h_avg
                linarith
              have h_all_le : ∀ F', T F' ≤ N := fun F' => (hT_range F').2
              have h_exists_lt : ∃ F', T F' < N := ⟨F, h_not⟩
              have h_sum_lt : (∑ F' : Slice n (r - 1), T F') < (∑ F' : Slice n (r - 1), (N : ℝ)) := by
                obtain ⟨F₀, hF₀⟩ := h_exists_lt
                apply Finset.sum_lt_sum (fun F' _ => h_all_le F')
                exact ⟨F₀, Finset.mem_univ F₀, hF₀⟩
              have h_sum_N : (∑ F' : Slice n (r - 1), (N : ℝ)) = N * Fintype.card (Slice n (r - 1)) := by
                simp [Finset.sum_const, Finset.card_univ]
                ring
              linarith
            linarith
          -- Since all T F = N and t₀ < N, all indicators are 1, so p = 1
          -- And (N - t₀) / (N - t₀) = 1, so we get 1 ≤ p
          have h_p_eq_one : p = 1 := by
            unfold p avg
            have h_indicator : ∀ F, (if t₀ ≤ T F then (1:ℝ) else 0) = 1 := by
              intro F
              have h_bound : t₀ ≤ N := le_of_lt ht₀.2
              rw [h_all_eq_N F]
              rw [ite_eq_left h_bound]
            have h_sum_ones : (∑ F : Slice n (r - 1), if t₀ ≤ T F then (1:ℝ) else 0) =
                Fintype.card (Slice n (r - 1)) := by
              calc (∑ F : Slice n (r - 1), if t₀ ≤ T F then (1:ℝ) else 0)
                  = (∑ F : Slice n (r - 1), (1:ℝ)) := by
                    congr 1; ext F; exact h_indicator F
                _ = Fintype.card (Slice n (r - 1)) := by
                    simp [Finset.sum_const, Finset.card_univ]
            rw [h_sum_ones]
            have h_card_ne_zero : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 := by
              intro h_eq
              rw [Nat.cast_eq_zero] at h_eq
              have : avg T = 0 := by unfold avg; rw [h_eq]; simp
              rw [hT_mean, hμ_one] at this
              simp at this
              exact absurd this (Nat.cast_ne_zero.mpr (ne_of_gt hN))
            exact div_self h_card_ne_zero
          rw [h_p_eq_one]
          simp
        · linarith [ht₀.2]
  · -- Upper bound
    exact tail_upper_markov μ N t₀ ⟨ht₀.1, le_of_lt ht₀.2⟩ T hT_range hT_mean

/--
**Lemma 3.2**: Minimal violator mass bound at the barrier threshold.

For the barrier threshold `t₀ = (1+c)μN`, the violator fraction `p` satisfies:
```
p ≥ max(0, (μN - t₀)/(N - t₀))
```

Since `c > 0` implies `t₀ > μN`, the numerator is negative and this reduces to `p ≥ 0`.
This is sharp: the point mass at `μN` achieves `p = 0` when `t₀ > μN`.

**Note**: The naive claim `p ≥ μ` is false for `t₀ > μN`. Stronger bounds require
additional constraints (e.g., on energy/conductance) beyond the mean constraint.
-/
theorem minimalViolator_mass_piecewise
    (hr : 0 < r)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (μ : ℝ) (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1)
    (N : ℕ) (hN : N = n - r + 1) (hN_pos : 0 < N)
    (c : ℝ) (hc : 0 < c)
    (h_barrier : (1 + c) * μ ≤ 1)  -- Ensures t₀ ≤ N
    (t₀ : ℝ) (ht₀ : t₀ = barrierThreshold c μ N) :
    let violators := Finset.filter (fun F : Slice n (r - 1) =>
      t₀ ≤ (fiberCount hr U F : ℝ)) Finset.univ
    let p := (Finset.card violators : ℝ) / (Finset.card (Finset.univ : Finset (Slice n (r - 1))) : ℝ)
    p ≥ max 0 ((μ * N - t₀) / (N - t₀)) := by
  intro violators p
  have ht₀_le_N : t₀ ≤ N := by
    rw [ht₀, barrierThreshold]
    calc (1 + c) * μ * N
        ≤ 1 * N := mul_le_mul_of_nonneg_right h_barrier (Nat.cast_nonneg N)
      _ = N := one_mul (N : ℝ)
  refine minimalViolator_mass_bound hr U hU_nonempty μ hμ hμ_pos hμ_le N hN hN_pos t₀ ?_ ht₀_le_N
  rw [ht₀, barrierThreshold]
  apply mul_nonneg
  · apply mul_nonneg
    · linarith [hc]
    · exact hμ_pos.le
  · exact Nat.cast_nonneg N

end Slice.UniqueTester
