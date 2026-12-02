import Gaussian.RobustBorell.ExpSquared.ScaledD0
import Gaussian.RobustBorell.Vt.Median

/-!
# Scaled exponential moment of `Q(v_t(X), v_t(Y), ρ)`

A specialization of `Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_scaledD0_of_numeric` to
`v_t = Φ⁻¹ ∘ P_t f` (Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*),
with `β = r/(1-r)` and Lipschitz constant `k_t t`, for some median `M` of `v_t`.

The bound assumes two scalar hypotheses, the prefactor bound `h_pref` and the `M²`-coefficient
bound `h_M2`. As stated, `h_M2` is false: with `A = 4β k_t(t)²/(1+ρ) ∈ (0,1)` one has
`(1+ρ)(1-A) < 2`, so `h_M2` fails at `M = 1`. The lemma is therefore vacuous.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
For `0 < ρ < 1`, `t > 0`, `0 < r < 1` and `v_t t f` that is `k_t t`-Lipschitz in the Euclidean
metric, under the scalar hypotheses `hA`, `h_pref` and `h_M2` there is a median `M` of `v_t t f`
with `E_ρ[exp(β Q(v_t(X), v_t(Y), ρ))] ≤ (16π)^(β(1 + k_t t)²) exp(β M²/2)`, where `β = r/(1-r)`.

This is the moment bound that `Gaussian.RobustBorell.vt_h_weight_section6` assumes (there at every
median). The hypothesis `h_M2` fails at `M = 1`, so the lemma is vacuous (see the module
docstring).
-/
lemma vt_scaled_moment_bound_of_numeric
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r : ℝ)
    (hf_meas : Measurable f)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (hr0 : 0 < r) (hr1 : r < 1)
    -- `v_t` is `k_t t`-Lipschitz in the Euclidean metric.
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    -- Scalar hypotheses, with `β = r/(1-r)`.
    (hA :
      (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (h_pref :
      Real.sqrt (2 / (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) ≤
        (16 * Real.pi) ^ ((r / (1 - r)) * (1 + k_t t) ^ 2))
    (h_M2 :
      ∀ M : ℝ,
        (r / (1 - r)) * M ^ 2 /
              ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) ≤
            (r / (1 - r)) * M ^ 2 / 2) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} ∧
        gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
          (16 * Real.pi) ^ ((r / (1 - r)) * (1 + k_t t) ^ 2) *
            Real.exp ((r / (1 - r)) * M ^ 2 / 2) := by
  -- A median `M` of `v_t`.
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f) hf_meas
  refine ⟨M, hMle, hMge, ?_⟩
  have hβ0 : 0 ≤ (r / (1 - r)) := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le this.le
  have hA' : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 < 1 := hA
  have hA'' : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 < 1 := hA'
  -- Apply `oneFuncExpSquared_bound_paper_scaledD0_of_numeric` with `β = r/(1-r)`, `L = k_t t`.
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_scaledD0_of_numeric (n := n)
      (ρ := ρ) (β := (r / (1 - r))) (L := k_t t) (M := M) (v := v_t t f)
      (hρ := hρ) (hβ := hβ0) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
      (h_median_le := hMle) (h_median_ge := hMge)
      (hA := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA'')
      (h_pref := by simpa using h_pref)
      (h_M2 := by simpa using h_M2 M))

end

end Gaussian.RobustBorell
