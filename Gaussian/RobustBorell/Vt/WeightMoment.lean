import Gaussian.RobustBorell.DerivativeBound.WeightMomentBound
import Gaussian.RobustBorell.Vt.SharpLipschitz
import Gaussian.RobustBorell.Vt.Median
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

/-!
# Weight moment bounds specialized to `v_t`

Weight moment bounds for `v_t = Φ⁻¹ ∘ P_t f`, given a Euclidean `L`-Lipschitz bound with
`L > 0` and the smallness condition `2β L² / (1 - ρ) < 1`, where `β = r/(1 - r)`.

These theorems instantiate `Gaussian.RobustBorell.weight_moment_bound` with the parameters of
the reverse-Hölder inequality for `v_t`. The first theorem takes a median `M` of `v_t`; the
second obtains one from measurability of `f`. The Lipschitz constant `L` is a hypothesis.
-/

/-- For `0 < ρ < 1`, `0 < r < 1`, `β = r/(1 - r)`, an `L`-Lipschitz (Euclidean) `v_t` with median
`M`, and `λ = 2β L²/(1 - ρ) < 1`: the weight moment `E_ρ[exp(β Q(v_t(x), v_t(y); ρ))]` is at
most `(2/√(1 - λ)) exp(2β M² / ((1 - ρ) · 2(1 - λ)))`. -/
theorem vt_weight_moment_bound
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t ρ r L M : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) {x | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) {x | v_t t f x ≥ M})
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
      (2 / Real.sqrt (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2)) *
        Real.exp ((2 * (r / (1 - r)) / (1 - ρ)) * M ^ 2 / (2 * (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2))) := by
  set β : ℝ := r / (1 - r)
  have hβ : 0 ≤ β := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact (div_nonneg hr0.le this.le)
  have h :=
    Gaussian.RobustBorell.weight_moment_bound (n := n) (ρ := ρ) (β := β)
      hρ hβ (v := v_t t f) (L := L) hL hv_lip_euc
      (M := M) h_median_le h_median_ge (by
        simpa [β] using hlam)
  simpa [β] using h

/-- The bound of `vt_weight_moment_bound` for some median `M` of `v_t`, which exists when `f` is
measurable. -/
theorem vt_weight_moment_bound_exists_median
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t ρ r L : ℝ)
    (hf_meas : Measurable f)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2 < 1) :
    ∃ M : ℝ,
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        (2 / Real.sqrt (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2)) *
          Real.exp
            ((2 * (r / (1 - r)) / (1 - ρ)) * M ^ 2 /
              (2 * (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2))) := by
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t (n := n) (t := t) (f := f) hf_meas
  refine ⟨M, ?_⟩
  exact vt_weight_moment_bound (n := n) f t ρ r L M hρ hr0 hr1 hL hv_lip_euc hMle hMge hlam

end

end Gaussian.RobustBorell
