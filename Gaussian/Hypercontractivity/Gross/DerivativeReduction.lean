import Gaussian.Hypercontractivity.Gross.Semigroup
import Gaussian.Hypercontractivity.Gross.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# From a moment inequality to the Gross–Nelson derivative sign

For a nonnegative `f` and `ε > 0`, write `q(t) = 1 + e^{2t}`,
`A_ε(t) = E[(P_t f + ε)^{q(t)}]` and `Φ_ε(t) = log(A_ε(t)) / q(t)`, where `P_t` is the
Ornstein–Uhlenbeck semigroup. Since

`Φ_ε'(t) = (q(t) A_ε'(t) / A_ε(t) - q'(t) log A_ε(t)) / q(t)²`,

the differential inequality

`q(t) * A_ε'(t) ≤ q'(t) * A_ε(t) * log A_ε(t)`

on `(0, log √2)` implies `Φ_ε'(t) ≤ 0` there. This file proves that implication
(`mooGaussianGrossNelsonDerivNonpos_of_AεLogBound`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The differential inequality `q(t) A_ε'(t) ≤ q'(t) A_ε(t) log A_ε(t)` for the regularized
moment `A_ε = gaussianAε n f ε`: for every dimension `n`, every nonnegative `f`, every `ε > 0`
and every `t ∈ (0, log √2)`, `A_ε` has a derivative `A'` at `t`, `A_ε(t) > 0`, and
`q(t) A' ≤ q'(t) A_ε(t) log A_ε(t)` with `q = gaussianGrossQ`. This is a universal statement,
used as a hypothesis. -/
def MooGaussianGrossNelsonAεLogBound : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      ∃ A',
        HasDerivAt (gaussianAε n f ε) A' t ∧
        0 < gaussianAε n f ε t ∧
        gaussianGrossQ t * A' ≤
          deriv gaussianGrossQ t * gaussianAε n f ε t * Real.log (gaussianAε n f ε t)

/-- The moment inequality `MooGaussianGrossNelsonAεLogBound` implies the derivative-sign
condition `MooGaussianGrossNelsonDerivNonpos`: `Φ_ε' ≤ 0` on `(0, log √2)`. -/
theorem mooGaussianGrossNelsonDerivNonpos_of_AεLogBound
    (hAineq : MooGaussianGrossNelsonAεLogBound) :
    MooGaussianGrossNelsonDerivNonpos := by
  intro n f ε hf_nonneg hε _ _ t ht
  rcases hAineq (n := n) f ε hf_nonneg hε t ht with ⟨A', hA', hApos, hineq⟩
  have hΦ' := deriv_gaussianΦε_eq_of_hasDerivAt_gaussianAε
    (n := n) (f := f) (ε := ε) (t := t) (A' := A') hApos hA'
  have hq_pos : 0 < gaussianGrossQ t := by
    exact lt_trans zero_lt_one (gaussianGrossQ_one_lt t)
  rw [hΦ']
  have hden_pos : 0 < (gaussianGrossQ t)^2 := sq_pos_of_pos hq_pos
  have hAinv_nonneg : 0 ≤ (gaussianAε n f ε t)⁻¹ := by positivity
  have hmul_le :
      (A' / gaussianAε n f ε t) * gaussianGrossQ t ≤
        Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t := by
    have := mul_le_mul_of_nonneg_right hineq hAinv_nonneg
    have hAinv_mul : gaussianGrossQ t * A' * (gaussianAε n f ε t)⁻¹ =
        (A' / gaussianAε n f ε t) * gaussianGrossQ t := by
      field_simp [hApos.ne']
    have hright_mul :
        deriv gaussianGrossQ t * gaussianAε n f ε t * Real.log (gaussianAε n f ε t) *
            (gaussianAε n f ε t)⁻¹ =
          Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t := by
      field_simp [hApos.ne']
    rw [hAinv_mul, hright_mul] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hnum_nonpos :
      ((A' / gaussianAε n f ε t) * gaussianGrossQ t -
        Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t) ≤ 0 := by
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (show 0 ≤ (gaussianGrossQ t)^2 by positivity)

end

end Gaussian
