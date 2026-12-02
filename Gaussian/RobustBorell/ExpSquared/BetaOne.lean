import Gaussian.RobustBorell.ExpSquared.ScaledD0

/-!
# The explicit exponential-moment bound at `β = 1`

This file records the case `β = 1` of
`Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_simplified`.

Lemma 6.4 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, bounds
`E_ρ exp(β Q)` by `C * exp(M²/2)`. In the explicit bound `oneFuncExpSquared_bound_paper_simplified`
the coefficient of `M²` in the exponent depends on `ρ` and on the Lipschitz smallness parameter
`A`; at `β = 1` it reads `E_ρ exp(Q) ≤ sqrt(2/(1-A)) * exp(M²/((1+ρ)(1-A)))`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

-- The scalar algebra below needs more heartbeats.
set_option maxHeartbeats 600000

variable {n : ℕ}

/--
The case `β = 1` of `oneFuncExpSquared_bound_paper_simplified`: if `v` is `L`-Lipschitz on
`GaussianSpaceEuc n`, `M` is a median of `v` and `A := (4/(1+ρ)) * L² < 1`, then
`E_ρ exp(Q(v(X), v(Y), ρ)) ≤ sqrt(2/(1-A)) * exp(M² / ((1+ρ) * (1-A)))`.
-/
lemma oneFuncExpSquared_bound_beta_one_simplified
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hA : (4 / (1 + ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (quadraticFormQ (v x) (v y) ρ)) ≤
      Real.sqrt (2 / (1 - (4 / (1 + ρ)) * L ^ 2)) *
        Real.exp (M ^ 2 / ((1 + ρ) * (1 - (4 / (1 + ρ)) * L ^ 2))) := by
  -- This is exactly the simplification lemma, with `β = 1`.
  simpa using
    (Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := (1 : ℝ)) (L := L) (M := M)
      hρ (by norm_num : (0 : ℝ) ≤ 1) v hL hv_lip_euc h_median_le h_median_ge (by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA))

end

end Gaussian.RobustBorell
