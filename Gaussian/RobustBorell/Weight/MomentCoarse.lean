import Gaussian.RobustBorell.ExpSquared.PaperBound
import Gaussian.RobustBorell.Vt.Median

/-!
# Exponential moment of `Q(v_t(X), v_t(Y), ρ)` with a coarse constant

The coarse exponential moment bound `oneFuncExpSquared_bound_borellTex_coarse`, specialized to
`v_t = Φ⁻¹ ∘ P_t f` with Lipschitz constant `k_t t` (Section 6 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*):

`E_ρ exp(β * Q(v_t(X), v_t(Y), ρ)) ≤ 2 * exp(β * M^2 / ((1+ρ)(1-A)))`

for some median `M` of `v_t`, where `A = 4β k_t(t)² / (1+ρ) ≤ 1/2`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- For `0 < ρ < 1`, `t > 0`, `β ≥ 0`, and `v_t t f` that is `k_t t`-Lipschitz in the Euclidean
metric, if `A = 4β k_t(t)² / (1+ρ)` satisfies `A < 1` and `A ≤ 1/2`, then there is a median `M` of
`v_t t f` under the standard Gaussian measure with
`E_ρ exp(β Q(v_t(X), v_t(Y), ρ)) ≤ 2 exp(β M² / ((1+ρ)(1-A)))`. -/
lemma vt_oneFuncExpSquared_bound_borellTex_coarse_exists_median
    (f : (Fin n → ℝ) → ℝ) (t ρ β : ℝ)
    (hf_meas : Measurable f)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (hβ : 0 ≤ β)
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (hA : (4 * β / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (hA_le : (4 * β / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ)) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} ∧
        gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
          2 *
            Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * (k_t t) ^ 2))) := by
  classical
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f) hf_meas
  refine ⟨M, hMle, hMge, ?_⟩
  -- Apply `oneFuncExpSquared_bound_borellTex_coarse` with `v = v_t t f` and `L = k_t t`.
  have hL : 0 < k_t t := k_t_pos t ht
  simpa using
    (Gaussian.RobustBorell.oneFuncExpSquared_bound_borellTex_coarse (n := n) (ρ := ρ) (β := β) (L := k_t t) (M := M)
      (hρ := hρ) (hβ := hβ) (v := v_t t f) (hL := hL) (hv_lip_euc := by
        simpa using hv_lip_euc)
      (h_median_le := hMle) (h_median_ge := hMge) (hA := by simpa using hA) (hA_le := by simpa using hA_le))

end

end Gaussian.RobustBorell
