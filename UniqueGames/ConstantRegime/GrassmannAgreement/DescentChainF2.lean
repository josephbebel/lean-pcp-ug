import UniqueGames.ConstantRegime.GrassmannAgreement.RobustChainF2

/-!
# Binary high-consistency descent error chains

This file packages the binary high-consistency descent-chain arithmetic.

The one-step theorem in `HighConsistencyDecodeF2` gives the binary crude estimate

`ε' ≤ highConsistencyDescentError Δ ε ≤ 3ε`.

Here we prove the iterated consequence for a whole descent chain: after `t` descent steps, the
error is at most `3^t ξ`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/--
Iterated crude descent bound for binary high-consistency errors.

`ε 0` is the starting error, `ε (t+1)` is the next descended error, and `j t` is the dimension
whose diagonal mass appears in the `t`th descent step.
-/
theorem descentErrorChain_le_pow_three
    {steps : ℕ} {ξ : ℝ}
    (ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hbase : ε 0 ≤ ξ)
    (hε_nonneg : ∀ t, t ≤ steps → 0 ≤ ε t)
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hstep :
      ∀ t, t < steps →
        ε (t + 1) ≤
          highConsistencyDescentError (grassmannDiagonalMass 2 (j t)) (ε t)) :
    ∀ t, t ≤ steps → ε t ≤ (3 : ℝ) ^ t * ξ := by
  intro t ht
  induction t with
  | zero =>
      simpa using hbase
  | succ t ih =>
      have ht_lt : t < steps := Nat.lt_of_succ_le ht
      have ih_t : ε t ≤ (3 : ℝ) ^ t * ξ := ih (Nat.le_of_lt ht_lt)
      have hstep_bound :
          highConsistencyDescentError (grassmannDiagonalMass 2 (j t)) (ε t) ≤
            3 * ε t :=
        highConsistencyDescentError_F2_le_three_mul
          (hj t ht_lt) (hε_nonneg t (Nat.le_of_lt ht_lt))
      have hnonneg_pow : 0 ≤ (3 : ℝ) ^ t := by positivity
      calc
        ε (t + 1) ≤
            highConsistencyDescentError (grassmannDiagonalMass 2 (j t)) (ε t) :=
          hstep t ht_lt
        _ ≤ 3 * ε t := hstep_bound
        _ ≤ 3 * ((3 : ℝ) ^ t * ξ) := by
          nlinarith
        _ = (3 : ℝ) ^ (t + 1) * ξ := by
          ring

/--
Endpoint version used for descent to planes.  If the descent has at most `r - 2` steps, then the
descended error is bounded by the note's common quantity `3^(r - 2) ξ`.
-/
theorem descentErrorChain_endpoint_le_planeError
    {r steps : ℕ} {ξ : ℝ}
    (ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hbase : ε 0 ≤ ξ)
    (hε_nonneg : ∀ t, t ≤ steps → 0 ≤ ε t)
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hstep :
      ∀ t, t < steps →
        ε (t + 1) ≤
          highConsistencyDescentError (grassmannDiagonalMass 2 (j t)) (ε t))
    (hsteps : steps ≤ r - 2) :
    ε steps ≤ (3 : ℝ) ^ (r - 2) * ξ := by
  have hchain :=
    descentErrorChain_le_pow_three
      ε j hbase hε_nonneg hj hstep steps (le_rfl)
  have hpow : (3 : ℝ) ^ steps ≤ (3 : ℝ) ^ (r - 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hsteps
  have hmul :
      (3 : ℝ) ^ steps * ξ ≤ (3 : ℝ) ^ (r - 2) * ξ :=
    mul_le_mul_of_nonneg_right hpow hξ0
  exact le_trans hchain hmul

/--
Composition of the descent-chain and full lift-chain arithmetic endpoints.  This is the pure
quantitative core of Section 6: if the planar decoded miss is `8ε₂`, `ε₂` comes from a valid
descent chain, and the lift chain is valid, then the final miss is bounded by
`robustGrassmannErrorF2`.
-/
theorem descent_and_lift_error_chains_endpoint_le_robustGrassmannErrorF2
    {r descentSteps liftSteps : ℕ} {ξ ε₂ : ℝ}
    (descentError : ℕ → ℝ) (descentDim : ℕ → ℕ)
    (miss liftError : ℕ → ℝ) (liftDim : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hdescent_base : descentError 0 ≤ ξ)
    (hdescent_nonneg : ∀ t, t ≤ descentSteps → 0 ≤ descentError t)
    (hdescent_dim : ∀ t, t < descentSteps → 2 ≤ descentDim t)
    (hdescent_step :
      ∀ t, t < descentSteps →
        descentError (t + 1) ≤
          highConsistencyDescentError
            (grassmannDiagonalMass 2 (descentDim t)) (descentError t))
    (hε₂ : ε₂ ≤ descentError descentSteps)
    (hmiss_base : miss 0 ≤ 8 * ε₂)
    (hlift_dim : ∀ t, t < liftSteps → 2 ≤ liftDim t)
    (hlift_error :
      ∀ t, t < liftSteps → liftError t ≤ (3 : ℝ) ^ (r - 2) * ξ)
    (hlift_add_nonneg : ∀ t, t < liftSteps → 0 ≤ liftError t + miss t)
    (hlift_step :
      ∀ t, t < liftSteps →
        miss (t + 1) ≤
          highConsistencyLiftError
            (grassmannDiagonalMass 2 (liftDim t)) (liftError t) (miss t))
    (hdescentSteps : descentSteps ≤ r - 2)
    (hliftSteps : liftSteps ≤ r - 2) :
    miss liftSteps ≤ robustGrassmannErrorF2 r ξ := by
  have hε₂_bound :
      ε₂ ≤ (3 : ℝ) ^ (r - 2) * ξ :=
    le_trans hε₂
      (descentErrorChain_endpoint_le_planeError
        descentError descentDim hξ0 hdescent_base hdescent_nonneg hdescent_dim
        hdescent_step hdescentSteps)
  have hbase :
      miss 0 ≤ 8 * ((3 : ℝ) ^ (r - 2) * ξ) := by
    nlinarith
  exact liftErrorChain_endpoint_le_robustGrassmannErrorF2
    miss liftError liftDim hξ0 hbase hlift_dim hlift_error
    hlift_add_nonneg hlift_step hliftSteps

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
