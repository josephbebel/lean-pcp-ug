import Gaussian.RobustBorell.Weight.Bridge.Paper
import Gaussian.RobustBorell.Weight.MomentCoarse
import Gaussian.RobustBorell.Weight.MedianToVariance
import Gaussian.RobustBorell.Weight.Algebra

/-!
# Robust Borell (one function): the weight input from the coarse exp-moment bound

This file combines the coarse exp-moment bound for `v_t`,
`E_ρ[exp(β Q)] ≤ 2 exp(β M² / ((1+ρ)(1-A)))` with `A = (4β/(1+ρ)) k_t(t)² ≤ 1/2`
(`vt_oneFuncExpSquared_bound_borellTex_coarse_exists_median`, from
`oneFuncExpSquared_bound_borellTex_coarse`, which keeps the exact `M^2` coefficient), with the
weight input `vt_h_weight_paper_moment`, giving the reverse-Hölder weight inequality used by the
derivative lower bound of Section 6 of Mossel–Neeman.

The resulting constant depends on the median `M`. A uniform comparison of the exact `M^2`
coefficient with `1/2` would remove this dependence.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- For measurable `f` with values in `[0,1]`, `t > 0`, `0 < ρ < 1`, `0 < r < 1`, `β = r/(1-r)`,
`v_t t f` Euclidean `k_t(t)`-Lipschitz, `A = (4β/(1+ρ)) k_t(t)² ≤ 1/2`, `P_t f ∈ (0,1)` and the
weight integrand integrable, there is a median `M` of `v_t t f` with
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ (2 exp(β M²/((1+ρ)(1-A)) - M²/2))^(-(1-r)/r) · S`, where
`S = (c Var(f))^((1+k_t t)² (1-r)/r)`. -/
lemma vt_h_weight_from_coarse_moment
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r : ℝ)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (hA : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (hA_le : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} ∧
        (gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
            (-(1 - r) / r) ≥
          ((2 : ℝ) * Real.exp ((r / (1 - r)) * M ^ 2 /
              ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) - M ^ 2 / 2)) ^
              (-(1 - r) / r) *
            (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)) := by
  classical
  -- The coarse exp-moment upper bound, for some median `M`.
  have hβ0 : 0 ≤ (r / (1 - r)) := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le this.le
  obtain ⟨M, hMle, hMge, h_moment⟩ :=
    vt_oneFuncExpSquared_bound_borellTex_coarse_exists_median (n := n)
      (f := f) (t := t) (ρ := ρ) (β := (r / (1 - r))) hf_meas hρ ht hβ0 hv_lip_euc
      (hA := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA)
      (hA_le := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA_le)
  refine ⟨M, hMle, hMge, ?_⟩

  -- Write the bound as `C * exp(M^2/2)` with `C = 2 exp(β M²/D - M²/2)`.
  set β : ℝ := r / (1 - r)
  set D : ℝ := (1 + ρ) * (1 - (4 * β / (1 + ρ)) * (k_t t) ^ 2)
  have hCpos : 0 < (2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2) := by
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have h_moment' :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        ((2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) * Real.exp (M ^ 2 / 2) := by
    have hexp :
        Real.exp (β * M ^ 2 / D) =
          Real.exp (M ^ 2 / 2) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2) := by
      have h := Real.exp_add (M ^ 2 / 2) (β * M ^ 2 / D - M ^ 2 / 2)
      simpa [add_sub_cancel, add_comm, add_left_comm, add_assoc] using h
    have hrewrite :
        (2 : ℝ) * Real.exp (β * M ^ 2 / D) =
          ((2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) * Real.exp (M ^ 2 / 2) := by
      calc
        (2 : ℝ) * Real.exp (β * M ^ 2 / D)
            = (2 : ℝ) * (Real.exp (M ^ 2 / 2) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) := by
                simp [hexp]
        _ = ((2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) * Real.exp (M ^ 2 / 2) := by
              ring_nf
    have h0 : gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤ (2 : ℝ) * Real.exp (β * M ^ 2 / D) := by
      simpa [β, D] using h_moment
    exact le_trans h0 (by simp [hrewrite])

  -- Apply `vt_h_weight_paper_moment` with this `C`.
  have h_weight :=
    vt_h_weight_paper_moment (n := n)
      (f := f) (t := t) (ρ := ρ) (r := r) (β := β)
      (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (ht := ht) (_hρ := hρ) (hr0 := hr0) (hr1 := hr1) (_hβ := rfl)
      (L := k_t t) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := hMle) (h_median_ge := hMge)
      (hf_interior := hf_interior)
      (C := (2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) (hC := hCpos)
      (h_int := by simpa [β] using h_int)
      (h_moment := by simpa [β] using h_moment')

  -- Rewrite `β` and `D` back into the statement.
  have hconst :
      ((2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) ^ (-(1 - r) / r) =
        ((2 : ℝ) * Real.exp (β * M ^ 2 / D - M ^ 2 / 2)) ^ (-(1 - r) / r) := rfl
  simpa [β, D, mul_assoc, mul_left_comm, mul_comm, hconst] using h_weight

end

end Gaussian.RobustBorell
