import UniqueGames.ConstantRegime.GrassmannAgreement.RobustErrorF2

/-!
# Robust binary Grassmann error chains

This file packages the Section 6 arithmetic as an induction over a whole lift-back chain.

`RobustErrorF2` proves the one-step estimate.  The theorem here says that if the planar miss is
at most `8E` and every subsequent lift step has descent error at most `E`, then after `t` lift
steps the miss is at most `crudeLiftCoeffF2 t * E`.  The final theorem specializes
`E = 3^(r - 2) * ξ` and absorbs the result into `robustGrassmannErrorF2`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/--
Full lift-chain induction for the crude binary high-consistency error recurrence.

Here `μ t` is the miss after `t` lift steps above the planar decoded family, `ε t` is the
descent/incidence error used at step `t`, and `j t` is the ambient dimension for that lift.
-/
theorem liftErrorChain_le_crudeLiftCoeffF2
    {steps : ℕ} {E : ℝ}
    (μ ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hbase : μ 0 ≤ 8 * E)
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hε : ∀ t, t < steps → ε t ≤ E)
    (hadd : ∀ t, t < steps → 0 ≤ ε t + μ t)
    (hstep :
      ∀ t, t < steps →
        μ (t + 1) ≤
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t)) :
    ∀ t, t ≤ steps → μ t ≤ crudeLiftCoeffF2 t * E := by
  intro t ht
  induction t with
  | zero =>
      simpa [crudeLiftCoeffF2] using hbase
  | succ t ih =>
      have ht_lt : t < steps := Nat.lt_of_succ_le ht
      have ih_t : μ t ≤ crudeLiftCoeffF2 t * E := ih (Nat.le_of_lt ht_lt)
      have hlift :
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t) ≤
            crudeLiftCoeffF2 (t + 1) * E :=
        highConsistencyLiftError_le_crudeLiftCoeffF2_succ
          (hj t ht_lt) (hε t ht_lt) ih_t (hadd t ht_lt)
      exact le_trans (hstep t ht_lt) hlift

lemma crudeLiftCoeffF2_le_succ (t : ℕ) :
    crudeLiftCoeffF2 t ≤ crudeLiftCoeffF2 (t + 1) := by
  simp [crudeLiftCoeffF2]
  have ht_nonneg := crudeLiftCoeffF2_nonneg t
  nlinarith

lemma crudeLiftCoeffF2_mono {m n : ℕ} (hmn : m ≤ n) :
    crudeLiftCoeffF2 m ≤ crudeLiftCoeffF2 n := by
  induction hmn with
  | refl =>
      exact le_rfl
  | step hmn ih =>
      exact le_trans ih (crudeLiftCoeffF2_le_succ _)

/--
Endpoint form of the crude lift-chain induction with the note's choice
`E = 3^(r - 2) * ξ`.
-/
theorem liftErrorChain_endpoint_le_fullHighConsistencyErrorCrudeF2
    {r steps : ℕ} {ξ : ℝ}
    (μ ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hbase : μ 0 ≤ 8 * ((3 : ℝ) ^ (r - 2) * ξ))
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hε : ∀ t, t < steps → ε t ≤ (3 : ℝ) ^ (r - 2) * ξ)
    (hadd : ∀ t, t < steps → 0 ≤ ε t + μ t)
    (hstep :
      ∀ t, t < steps →
        μ (t + 1) ≤
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t))
    (hsteps : steps ≤ r - 2) :
    μ steps ≤ fullHighConsistencyErrorCrudeF2 r ξ := by
  have hchain :=
    liftErrorChain_le_crudeLiftCoeffF2
      (steps := steps) (E := (3 : ℝ) ^ (r - 2) * ξ)
      μ ε j hbase hj hε hadd hstep steps (le_rfl)
  unfold fullHighConsistencyErrorCrudeF2
  have hcoeff :
      crudeLiftCoeffF2 steps ≤ crudeLiftCoeffF2 (r - 2) :=
    crudeLiftCoeffF2_mono hsteps
  have hE0 : 0 ≤ (3 : ℝ) ^ (r - 2) * ξ := by
    positivity
  have hmul :
      crudeLiftCoeffF2 steps * ((3 : ℝ) ^ (r - 2) * ξ) ≤
        crudeLiftCoeffF2 (r - 2) * ((3 : ℝ) ^ (r - 2) * ξ) :=
    mul_le_mul_of_nonneg_right hcoeff hE0
  exact le_trans hchain hmul

/--
Public-budget endpoint for a whole lift chain.  This is the arithmetic shell around the final
binary robust vertexwise theorem: once geometry supplies the chain hypotheses, the miss is
bounded by `robustGrassmannErrorF2`.
-/
theorem liftErrorChain_endpoint_le_robustGrassmannErrorF2
    {r steps : ℕ} {ξ : ℝ}
    (μ ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hbase : μ 0 ≤ 8 * ((3 : ℝ) ^ (r - 2) * ξ))
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hε : ∀ t, t < steps → ε t ≤ (3 : ℝ) ^ (r - 2) * ξ)
    (hadd : ∀ t, t < steps → 0 ≤ ε t + μ t)
    (hstep :
      ∀ t, t < steps →
        μ (t + 1) ≤
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t))
    (hsteps : steps ≤ r - 2) :
    μ steps ≤ robustGrassmannErrorF2 r ξ := by
  exact le_trans
    (liftErrorChain_endpoint_le_fullHighConsistencyErrorCrudeF2
      μ ε j hξ0 hbase hj hε hadd hstep hsteps)
    (fullHighConsistencyErrorCrudeF2_le_robustGrassmannErrorF2 hξ0)

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
