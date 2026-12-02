import Gaussian.RobustBorell.ExpSquared.PaperBound
import Gaussian.RobustBorell.Vt.Median

/-!
# Exponential moment of `Q(v_t(X), v_t(Y), ρ)` at `β = 1`

This file specializes `Gaussian.RobustBorell.oneFuncExpSquared_bound_borellTex_of_numeric` to
`v_t = Φ⁻¹ ∘ P_t f` (Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*)
at `β = 1`, with Lipschitz constant `k_t t`. For a median `M` of `v_t` it gives

`E_ρ exp(Q(v_t(X), v_t(Y), ρ)) ≤ 2 * exp(M^2/2)`

under the scalar hypothesis `hcoef`.

The lemmas are vacuous. With `A = 4 k_t(t)² / (1+ρ)`, the hypothesis `hA` gives `0 < A < 1`,
and `hcoef` says `(1+ρ)(1-A) ≥ 2`, which fails for `ρ < 1`. In particular `hcoef` does not
follow from the Section 6 smallness constraint of the paper. Both lemmas are marked
`deprecated`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- For `0 < ρ < 1`, `t > 0` and `v_t t f` that is `k_t t`-Lipschitz in the Euclidean metric, under
the scalar hypotheses `hA`, `hA_le`, `hcoef` there is a median `M` of `v_t t f` with
`E_ρ exp(Q(v_t(X), v_t(Y), ρ)) ≤ 2 exp(M²/2)`. The hypotheses `hA` and `hcoef` are
contradictory for `ρ < 1` (see the module docstring), so the lemma is vacuous. -/
@[deprecated
  "Deprecated/optional: the hypothesis `hcoef` is not derived from borell.tex's Section 6 numerics \
and is incompatible with the intended parameter range for β=1. Prefer the β-scaled `D0` route \
(`.../OneFuncExpSquaredBorellTex/ScaledD0.lean` + `Section6WeightBridge.lean`)."
  (since := "2026-03-29")]
lemma vt_oneFuncExpSquared_bound_beta_one_sharp_exists_median_core
    (f : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf_meas : Measurable f)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    -- `v_t t f` is `k_t t`-Lipschitz in the Euclidean metric.
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    -- Scalar hypotheses at `β = 1`, with `A = 4 k_t(t)² / (1+ρ)`.
    (hA : (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (hA_le : (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    (hcoef :
      (1 : ℝ) / ((1 + ρ) * (1 - (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2)) ≤ (1 / 2 : ℝ)) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} ∧
        gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
          2 * Real.exp (M ^ 2 / 2) := by
  classical
  -- A median `M` of `v_t`.
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f) hf_meas
  refine ⟨M, hMle, hMge, ?_⟩
  -- Apply the β=1 specialization of `oneFuncExpSquared_bound_borellTex_of_numeric`.
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (Gaussian.RobustBorell.oneFuncExpSquared_bound_borellTex_of_numeric (n := n) (ρ := ρ) (β := (1 : ℝ))
      (L := k_t t) (M := M)
      (hρ := hρ) (hβ := (by norm_num : (0 : ℝ) ≤ (1 : ℝ)))
      (v := v_t t f) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
      (h_median_le := hMle) (h_median_ge := hMge)
      (hA := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA)
      (hA_le := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA_le)
      (hcoef := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hcoef))

/-- The same statement as `vt_oneFuncExpSquared_bound_beta_one_sharp_exists_median_core`, and
equally vacuous. -/
@[deprecated
  "Deprecated/optional: the hypothesis `hcoef` is not derived from borell.tex's Section 6 numerics \
and is incompatible with the intended parameter range for β=1. Prefer the β-scaled `D0` route \
(`.../OneFuncExpSquaredBorellTex/ScaledD0.lean` + `Section6WeightBridge.lean`)."
  (since := "2026-03-17")]
lemma vt_oneFuncExpSquared_bound_beta_one_sharp_exists_median
    (f : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf_meas : Measurable f)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (hA : (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (hA_le : (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    (hcoef :
      (1 : ℝ) / ((1 + ρ) * (1 - (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2)) ≤ (1 / 2 : ℝ)) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} ∧
        gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
          2 * Real.exp (M ^ 2 / 2) := by
  set_option linter.deprecated false in
    exact vt_oneFuncExpSquared_bound_beta_one_sharp_exists_median_core
      (n := n) (f := f) (t := t) (ρ := ρ) (hf_meas := hf_meas) (hρ := hρ) (ht := ht)
      (hv_lip_euc := hv_lip_euc) (hA := hA) (hA_le := hA_le) (hcoef := hcoef)

end

end Gaussian.RobustBorell
