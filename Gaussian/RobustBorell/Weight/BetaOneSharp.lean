import Gaussian.RobustBorell.Weight.MomentBetaOneSharp
import Gaussian.RobustBorell.Weight.Bridge.BetaOne

/-!
# Robust Borell (one function): the β = 1 weight input with constant `2` (vacuous)

`vt_h_weight_section6_beta_one_sharp` turns the β = 1 exp-moment bound in the form stated by
Mossel–Neeman,

`E_ρ exp(Q(v_t(X), v_t(Y), ρ)) ≤ 2 * exp(M^2/2)`,

into the corresponding reverse-Hölder weight lower bound

`(E_ρ exp(Q))⁻¹ ≥ (1/2) * (c * Var(f))^((1 + k_t t)^2)`.

The constant `1/2` comes from the numeric hypothesis `hcoef`.

The hypotheses of the lemma are inconsistent, so it is vacuous. Write `A = 4 k_t(t)² / (1+ρ)`.
The hypothesis `hA` gives `0 < A < 1`, and `hcoef` says `1/((1+ρ)(1-A)) ≤ 1/2`, i.e.
`(1+ρ)(1-A) ≥ 2`; but `ρ < 1` gives `(1+ρ)(1-A) < 2`. The lemma is deprecated. The weight input
at general β is `vt_h_weight_of_scaled_D0` (module `Gaussian.RobustBorell.Weight.Bridge.Basic`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The β = 1 weight input with constant `2`, from the exp-moment bound
`E_ρ exp(Q) ≤ 2 exp(M²/2)`. Its hypotheses `hA`, `hcoef` and `0 < ρ < 1` are inconsistent (see
the module docstring), so the lemma is vacuous. -/
@[deprecated
  "Deprecated/optional: depends on the β=1 `hcoef` hypothesis, which is not derived from borell.tex \
Section 6 numerics and is incompatible with the intended parameter range. Prefer the β-scaled `D0` \
route (`.../OneFuncExpSquaredBorellTex/ScaledD0.lean` + `Section6WeightBridge.lean`)."
  (since := "2026-03-29")]
lemma vt_h_weight_section6_beta_one_sharp
    (f : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    -- Numeric hypotheses for the β = 1 bound (jointly inconsistent; see the module docstring).
    (hA : (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (hA_le : (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    (hcoef :
      (1 : ℝ) / ((1 + ρ) * (1 - (4 * (1 : ℝ) / (1 + ρ)) * (k_t t) ^ 2)) ≤ (1 / 2 : ℝ))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (quadraticFormQ
            (v_t t f (fun i => (xy i).1))
            (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)))⁻¹ ≥
      (1 / 2 : ℝ) * (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) := by
  classical
  set_option linter.deprecated false in
    obtain ⟨M, hMle, hMge, h_moment⟩ :=
      vt_oneFuncExpSquared_bound_beta_one_sharp_exists_median (n := n)
        (f := f) (t := t) (ρ := ρ) (hf_meas := hf_meas) (hρ := hρ) (ht := ht)
        (hv_lip_euc := hv_lip_euc) (hA := hA) (hA_le := hA_le) (hcoef := hcoef)
  -- The β = 1 weight input with `C = 2`.
  have h :=
    vt_h_weight_beta_one_of_moment_upper (n := n)
      (f := f) (t := t) (ρ := ρ)
      (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (ht := ht)
      (L := k_t t) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := hMle) (h_median_ge := hMge)
      (hf_interior := hf_interior)
      (C := (2 : ℝ)) (hC := by norm_num)
      (h_int := h_int)
      (h_moment := by simpa using h_moment)
  simpa [one_div] using h

end

end Gaussian.RobustBorell
