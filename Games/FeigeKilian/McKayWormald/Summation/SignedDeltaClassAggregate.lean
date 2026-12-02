import Games.FeigeKilian.McKayWormald.Summation.SignedDeltaEndpoint
import Games.FeigeKilian.McKayWormald.SwitchingRatios

/-!
# McKay--Wormald: signed `delta` class-mass aggregate

The reverse half of Lemma 4.4 of McKay--Wormald gives a signed lower endpoint for the ratio of
consecutive double-link classes.  This file multiplies those endpoints (after proving that they
are nonnegative), telescopes the class masses, and sums the resulting prefixes.  The endpoint
products keep the current double-link count `delta`, so the factorial moment estimate can use the
signed correction rather than a uniform absolute rectangle error.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

set_option maxHeartbeats 2400000 in
/-- Along a chain of classes with no loops and no triple links, each obtained from the next by
removing one double link, the product of the first `m` signed reverse endpoints is a lower bound
for the class-mass ratio `|C_{idx m}| / |C_{idx 0}|`, for every `m ≤ D`. -/
theorem mckayWormaldDSwitching_signedEndpoint_prefix_product_le_class_ratio
    {n d D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hdoublepred : ∀ j < D,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j)
    (hdelta_pos : ∀ j < D, 0 < (idx (j + 1)).2.1.1)
    (hloop : ∀ j ≤ D, (idx j).1.1 = 0)
    (htriple : ∀ j ≤ D, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ D,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hforward : ∀ j < D,
      0 < 4 * (idx (j + 1)).2.1.1 *
        (n * d - 4 * (idx (j + 1)).2.1.1) ^ 2)
    (hres : ∀ j < D, 4 * (idx (j + 1)).2.1.1 < n * d)
    (hnum : ∀ j < D,
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * ((idx (j + 1)).2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * ((idx (j + 1)).2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1))) :
    ∀ m ≤ D,
      (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d
          (idx (j + 1)).2.1.1) ≤
        (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d
      (idx (j + 1)).2.1.1
  let upper : ℕ → ℝ := fun j => classMass (j + 1) / classMass j
  intro m hm
  have hcard' : ∀ j ≤ m, 0 < classMass j := by
    intro j hj
    dsimp [classMass]
    exact_mod_cast hcard j (le_trans hj hm)
  have hlower : ∀ j < m, lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    have hstep :=
      mckayWormaldDSwitching_signedReverseEndpoint_lower_nonneg
        (idx (j + 1))
        (hdelta_pos j (by omega))
        (hloop (j + 1) (by omega))
        (htriple (j + 1) (by omega))
        (by
          rw [hdoublepred j (by omega)]
          exact hcard j (by omega))
        (hforward j (by omega))
        (hres j (by omega))
        (hnum j (by omega))
    rw [hdoublepred j (by omega)] at hstep
    dsimp [lower, classMass]
    exact hstep.1
  have hupper : ∀ j < m, classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    rfl
  have hlower_nonneg : ∀ j < m, 0 ≤ lower j := by
    intro j hj
    have hstep :=
      mckayWormaldDSwitching_signedReverseEndpoint_lower_nonneg
        (idx (j + 1))
        (hdelta_pos j (by omega))
        (hloop (j + 1) (by omega))
        (htriple (j + 1) (by omega))
        (by
          rw [hdoublepred j (by omega)]
          exact hcard j (by omega))
        (hforward j (by omega))
        (hres j (by omega))
        (hnum j (by omega))
    exact hstep.2
  have hupper_nonneg : ∀ j < m, 0 ≤ upper j := by
    intro j hj
    dsimp [upper]
    exact le_of_lt (div_pos (by
      dsimp [classMass]
      exact_mod_cast hcard (j + 1) (by omega)) (by
      dsimp [classMass]
      exact_mod_cast hcard j (by omega)))
  have hchain :=
    mckayWormaldLSwitching_class_ratio_chain_bounds
      (ell := m) classMass lower upper hcard' hlower hupper
        hlower_nonneg hupper_nonneg
  dsimp [classMass, lower] at hchain
  exact hchain.1

/-- The product of the signed reverse endpoints for `delta = 1, …, m` factors as the factorial
main term `((d - 1)² / 4)^m / m!` times the product of the normalized endpoints
`endpoint(j + 1) · 4 (j + 1) / (d - 1)²`. -/
theorem mckayWormaldDSwitching_signedEndpoint_prefix_product_eq_factorial
    {n d m : ℕ} (hd : 2 ≤ d) :
    (∏ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1) *
            (4 * ((j + 1 : ℕ) : ℝ)) / ((d : ℝ) - 1) ^ 2) := by
  let a : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let f : ℕ → ℝ := fun j =>
    mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1) *
      (4 * ((j + 1 : ℕ) : ℝ)) / ((d : ℝ) - 1) ^ 2
  have hfactor :
      (∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j) =
        a ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, f j :=
    mckayWormald_prod_const_div_succ_mul a f m
  have hpoint : ∀ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1) =
        a / ((j + 1 : ℕ) : ℝ) * f j := by
    intro j hj
    have hjpos : 0 < (j + 1 : ℕ) := by omega
    have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hjpos)
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have hd1n : 1 < d := by omega
      have hd1c : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd1n
      linarith
    have hd1ne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hd1
    dsimp [a, f]
    field_simp [hjne, hd1ne]
  calc
    (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) =
        ∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hpoint j hj
    _ = a ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, f j := hfactor
    _ = _ := by rfl

set_option maxHeartbeats 2400000 in
/-- The factorization of `mckayWormaldDSwitching_signedEndpoint_prefix_product_eq_factorial`
with each normalized endpoint written as an explicit rational function of `delta = j + 1`; the
residual denominator `(nd - 4 delta)²` and the dependence on `delta` are kept for the signed moment
estimate. -/
theorem mckayWormaldDSwitching_signedEndpoint_prefix_product_eq_factorial_mul_affine_correction
    {n d m : ℕ} (hd : 2 ≤ d)
    (hres : ∀ j < m, 4 * (j + 1) < n * d) :
    (∏ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m,
          ((((n * d : ℕ) : ℝ)^2
            - (((n * d : ℕ) : ℝ) / ((d : ℝ) - 1)) *
              (3 * (d : ℝ)^3 + 9 * (d : ℝ)^2 - 25 * (d : ℝ) + 32
                + (24 * (d : ℝ) - 32) * ((j + 1 : ℕ) : ℝ))) /
            (((n * d : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ))^2)) := by
  calc
    (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) =
        (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
          (∏ j ∈ Finset.range m,
            mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1) *
              (4 * ((j + 1 : ℕ) : ℝ)) / ((d : ℝ) - 1) ^ 2) :=
      mckayWormaldDSwitching_signedEndpoint_prefix_product_eq_factorial hd
    _ = (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
          (∏ j ∈ Finset.range m,
            ((((n * d : ℕ) : ℝ)^2
              - (((n * d : ℕ) : ℝ) / ((d : ℝ) - 1)) *
                (3 * (d : ℝ)^3 + 9 * (d : ℝ)^2 - 25 * (d : ℝ) + 32
                  + (24 * (d : ℝ) - 32) * ((j + 1 : ℕ) : ℝ))) /
              (((n * d : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ))^2)) := by
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      exact mckayWormaldDSwitching_cleanReverseEndpointSigned_normalized_affine_delta
        hd (by omega) (hres j (Finset.mem_range.mp hj))

set_option maxHeartbeats 2400000 in
/-- Summing `mckayWormaldDSwitching_signedEndpoint_prefix_product_le_class_ratio` over
`m = 0, …, D`: the sum of the signed endpoint prefix products is at most the sum of the
class-mass ratios `|C_{idx m}| / |C_{idx 0}|`. -/
theorem mckayWormaldDSwitching_signedEndpoint_class_ratio_sum_lower
    {n d D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hdoublepred : ∀ j < D,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j)
    (hdelta_pos : ∀ j < D, 0 < (idx (j + 1)).2.1.1)
    (hloop : ∀ j ≤ D, (idx j).1.1 = 0)
    (htriple : ∀ j ≤ D, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ D,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hforward : ∀ j < D,
      0 < 4 * (idx (j + 1)).2.1.1 *
        (n * d - 4 * (idx (j + 1)).2.1.1) ^ 2)
    (hres : ∀ j < D, 4 * (idx (j + 1)).2.1.1 < n * d)
    (hnum : ∀ j < D,
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * ((idx (j + 1)).2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * ((idx (j + 1)).2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1))) :
    (∑ m ∈ Finset.range (D + 1),
      ∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d
          (idx (j + 1)).2.1.1) ≤
      ∑ m ∈ Finset.range (D + 1),
        (Fintype.card (mckayWormaldConfigurationClass (idx m)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) := by
  have hprefix :=
    mckayWormaldDSwitching_signedEndpoint_prefix_product_le_class_ratio
      idx hdoublepred hdelta_pos hloop htriple hcard hforward hres hnum
  apply Finset.sum_le_sum
  intro m hm
  exact hprefix m (by
    have hm' : m < D + 1 := Finset.mem_range.mp hm
    omega)

end
end
end Games.FeigeKilian
