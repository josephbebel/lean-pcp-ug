import Slice.Walk
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean    -- for `normalizedInfluence`
import Slice.Restrict           -- for `sum_indicator_eq_card_filter`

import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# Influence sum identity for the Johnson slice

This file proves the identity relating the coordinate-wise normalized influences
`normalizedInfluence f i` to the Dirichlet energy `energy f` of the slice walk on the Johnson slice
`Slice n r`:
```
∑_{i : Fin n} Inf_i^norm(f) = 2 ℰ(f)
```
It follows that the average influence over coordinates is `(2/n) ℰ(f)`, so at least one
coordinate has influence at most this average.

## Main results

* `sum_normalizedInfluence_eq_two_energy`: the sum of normalized influences equals `2 ℰ(f)`.
* `exists_coord_with_influence_le_avg`: for `n ≥ 1`, some coordinate has influence at most
  `(2/n) ℰ(f)`.
* `avg_normalizedInfluence_eq_two_over_n_energy`: the average influence is `(2/n) ℰ(f)`.

## Proof outline

When the normalizing denominator `|Slice n r| · r(n - r)` vanishes both sides are zero. Otherwise
the division factors out of the sum, the sums over coordinates and states are swapped, and the
transitions out of each state, partitioned by the removed coordinate, give `edgeSum f`, which is
`2 |Slice n r| r(n - r) ℰ(f)` by definition of `energy`.
-/

noncomputable section
open BigOperators

namespace Slice
open Probability

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Summing `g` over the transitions out of `S`, grouped by the first coordinate `ab.1 = i`, gives
the sum of `g` over all transitions out of `S`. -/
lemma sum_over_coordinate_filters
  (S : Slice n r) (g : Fin n × Fin n → ℝ) :
  (∑ i : Fin n,
    ((transitions S).filter (fun ab => ab.1 = i)).sum (fun ab => g ab))
  = (transitions S).sum (fun ab => g ab) := by
  classical
  -- The filters by first coordinate partition the transitions
  rw [← Finset.sum_biUnion]
  · congr 1
    ext ab
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    tauto
  · -- Filters are disjoint
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro ab hab hab'
    simp only [Finset.mem_filter] at hab hab'
    have h1 : ab.1 = i := hab.2
    have h2 : ab.1 = j := hab'.2
    exact hij (h1.symm.trans h2)

/-- When `|Slice n r| · r(n - r) = 0`, both the sum of normalized influences and the energy are
zero. -/
lemma sum_normalizedInfluence_eq_zero_when_denom_zero
  (f : Slice n r → ℝ)
  (h_denom : (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) = 0) :
  (∑ i : Fin n, normalizedInfluence f i) = 0 ∧
  energy f = 0 := by
  classical
  constructor
  · -- LHS: sum of normalizedInfluences is 0
    apply Finset.sum_eq_zero
    intro i _
    unfold normalizedInfluence
    simp only [h_denom, div_zero]
    simp
  · -- RHS: energy is 0
    unfold energy
    have h_2denom : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) = 0 := by
      linear_combination 2 * h_denom
    simp only [h_2denom, ↓reduceIte]

/-- For a fixed state `S`, summing the squared differences `(f S - f S')²` over the transitions
out of `S` grouped by first coordinate gives the sum over all transitions out of `S`. This is
`sum_over_coordinate_filters` applied to the squared difference, extended by zero off the
transitions. -/
lemma sum_coord_filter_contributions_eq_transitions
  (S : Slice n r) (f : Slice n r → ℝ) :
  ∑ i : Fin n,
      ((transitions S).filter (fun ab => ab.1 = i)).attach.sum
        (fun ab =>
          let hmem : (ab.1.1, ab.1.2) ∈ transitions S :=
             (Finset.mem_filter.mp ab.2).1
          (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2)
   =
   (transitions S).attach.sum
     (fun ab =>
       let hmem : (ab.1.1, ab.1.2) ∈ transitions S := ab.2
       (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2) := by
  classical
  set g : (Fin n × Fin n) → ℝ := fun ab =>
    if h : ab ∈ transitions S then
      (f S - f (step S ab.1 ab.2 h)) ^ 2
    else 0
  calc ∑ i : Fin n,
      ((transitions S).filter (fun ab => ab.1 = i)).attach.sum
        (fun ab =>
          let hmem : (ab.1.1, ab.1.2) ∈ transitions S :=
             (Finset.mem_filter.mp ab.2).1
          (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2)
    = ∑ i : Fin n, ((transitions S).filter (fun ab => ab.1 = i)).sum g := by
        congr 1; ext i
        have : ∀ ab : {x // x ∈ (transitions S).filter (fun ab => ab.1 = i)},
          let hmem : (ab.1.1, ab.1.2) ∈ transitions S :=
             (Finset.mem_filter.mp ab.2).1
          (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2 = g ab.1 := by
          intro ⟨ab, hab⟩
          simp only [g]
          have hmem : ab ∈ transitions S := (Finset.mem_filter.mp hab).1
          simp [hmem]
        simp [Finset.sum_attach, this]
    _ = (transitions S).sum g := sum_over_coordinate_filters S g
    _ = (transitions S).attach.sum
         (fun ab =>
           let hmem : (ab.1.1, ab.1.2) ∈ transitions S := ab.2
           (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2) := by
        apply (Finset.sum_attach _ _).symm.trans
        apply Finset.sum_congr rfl
        intro ab hab
        simp only [dite_eq_left ab.2]

/-- The double sum over coordinates and states of the squared differences along transitions
removing that coordinate equals `edgeSum f`. -/
lemma sum_coordinate_contributions_eq_edgeSum
  (f : Slice n r → ℝ) :
  (∑ i : Fin n,
    (Finset.univ : Finset (Slice n r)).sum fun S =>
      ((transitions S).filter (fun ab => ab.1 = i)).attach.sum fun ab =>
        by
          have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
            have : ab.1 ∈ (transitions S).filter (fun ab => ab.1 = i) := ab.2
            exact Finset.mem_filter.mp this |>.1
          exact (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2)
  = edgeSum f := by
  classical
  unfold edgeSum
  rw [Finset.sum_comm]
  congr 1
  ext S
  exact sum_coord_filter_contributions_eq_transitions S f

/-- `x / d = 2 * (x / (2d))` for `d ≠ 0`. -/
lemma div_eq_two_mul_div_two
  (x d : ℝ) (hd : d ≠ 0) :
  x / d = 2 * (x / (2 * d)) := by
  field_simp [hd]

set_option maxHeartbeats 5000
/-- The sum of the normalized influences over all coordinates equals twice the Dirichlet energy:
```
∑_{i : Fin n} Inf_i^norm(f) = 2 ℰ(f)
```
-/
lemma sum_normalizedInfluence_eq_two_energy
  (f : Slice n r → ℝ) :
  (∑ i : Fin n, normalizedInfluence f i)
  = 2 * energy f := by
  classical
  by_cases h_denom : (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) = 0
  · -- Degenerate case: both sides are 0
    have ⟨h_lhs, h_rhs⟩ := sum_normalizedInfluence_eq_zero_when_denom_zero f h_denom
    rw [h_lhs, h_rhs]
    ring

  -- Main case, with `d = |Slice n r| · r(n - r) ≠ 0`:
  --   ∑ᵢ Inf_i = (∑ᵢ numerator_i) / d = edgeSum(f) / d = 2 (edgeSum(f) / (2d)) = 2 ℰ(f).


  have h_sum_eq : (∑ i : Fin n, normalizedInfluence f i) =
      edgeSum f / ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by
    have h_num := sum_coordinate_contributions_eq_edgeSum f
    show (∑ i : Fin n, normalizedInfluence f i) =
        edgeSum f / ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))
    unfold normalizedInfluence
    simp only [← Finset.sum_div]
    convert congr_arg (· / ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))) h_num

  rw [h_sum_eq]

  have h_2denom : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h_card_ne : (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 := h_denom
    calc (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)
        = (2 : ℝ) * ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by ring
      _ ≠ 0 := mul_ne_zero h2 h_card_ne

  have h_energy := energy_eq_of_denom_ne_zero f h_2denom
  rw [h_energy]

  have h_alg : edgeSum f / ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) =
      2 * (edgeSum f / ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))) := by
    have h_eq : (2 : ℝ) * ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) =
        (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by ring
    rw [← h_eq]
    exact div_eq_two_mul_div_two (edgeSum f)
      ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) h_denom

  exact h_alg

/-- For `n ≥ 1`, some coordinate has normalized influence at most the average `(2/n) ℰ(f)`.
Otherwise every influence would exceed the average and the sum would exceed `2 ℰ(f)`,
contradicting `sum_normalizedInfluence_eq_two_energy`. -/
lemma exists_coord_with_influence_le_avg
  (f : Slice n r → ℝ) (hn : 0 < n) :
  ∃ i : Fin n, normalizedInfluence f i
      ≤ (2 / (n : ℝ)) * energy f := by
  classical
  -- Average over i is (2/n) * energy by the preceding identity.
  have hsum := sum_normalizedInfluence_eq_two_energy f
  -- Suppose, for contradiction, all coordinates were strictly larger than the average.
  -- Then the sum would be > n * average = 2 * energy, contradicting `hsum`.
  by_contra h
  have hforall : ∀ i : Fin n,
    normalizedInfluence f i
      > (2 / (n : ℝ)) * energy f := by
    intro i; by_contra hi; exact h ⟨i, le_of_not_gt hi⟩
  have hsum_gt :
    (∑ i : Fin n, normalizedInfluence f i)
      >
    (∑ i : Fin n, (2 / (n : ℝ)) * energy f) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact le_of_lt (hforall i)
    · use ⟨0, hn⟩
      constructor
      · exact Finset.mem_univ _
      · exact hforall ⟨0, hn⟩
  -- Right-hand side simplifies to `n * (2/n) * energy = 2 * energy`.
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by
    simp
  have hrhs :
    (∑ _i : Fin n, (2 / (n : ℝ)) * energy f)
      = 2 * energy f := by
    rw [Finset.sum_const, Finset.card_univ]
    rw [nsmul_eq_mul, hcard]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [ne_of_gt hn_pos]
  -- Contradiction with the exact identity
  have : (∑ i : Fin n, normalizedInfluence f i)
          = 2 * energy f := sum_normalizedInfluence_eq_two_energy f
  have : False := by
    rw [this, hrhs] at hsum_gt
    exact lt_irrefl _ hsum_gt
  exact this.elim

/-- The average over coordinates of the normalized influence is `(2/n) ℰ(f)`. -/
lemma avg_normalizedInfluence_eq_two_over_n_energy
    {n r : ℕ} (f : Slice n r → ℝ) :
  avg (fun i : Fin n => normalizedInfluence f i)
    = (2 / (n : ℝ)) * energy f := by
  classical
  -- Average over `Fin n` is sum divided by `n`.
  have havg :
      avg (fun i : Fin n => normalizedInfluence f i)
        = (∑ i : Fin n, normalizedInfluence f i) / (n : ℝ) := by
    simp

  -- The sum identity: ∑ᵢ Infᶰᵒʳᵐ_i(f) = 2 · energy(f).
  have hsum :
      (∑ i : Fin n, normalizedInfluence f i)
        = 2 * energy f := by
    simpa using (sum_normalizedInfluence_eq_two_energy f)

  calc
    avg (fun i : Fin n => normalizedInfluence f i)
        = (∑ i : Fin n, normalizedInfluence f i) / (n : ℝ) := havg
    _ = (2 * energy f) / (n : ℝ) := by simp [hsum]
    _ = (2 / (n : ℝ)) * energy f := by
          simp [div_eq_mul_inv, mul_comm, mul_assoc]

end Slice
