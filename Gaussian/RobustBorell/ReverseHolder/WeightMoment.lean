import Gaussian.RobustBorell.ReverseHolder.WeightInput
import Gaussian.RobustBorell.Vt.WeightMoment
import Gaussian.Measure.Variance

/-!
# Reverse-Hölder bound with the explicit weight-moment constant

The reverse-Hölder derivative bound `reverse_holder_derivative_bound`, with the weight-moment
bound `D0` supplied by `vt_weight_moment_bound`: when `v_t t f` is `L`-Lipschitz with median `M`,
the exponential moment of `β·Q` is at most an explicit function of `L`, `M`, `ρ` and `r`.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- `reverse_holder_derivative_bound` with `D0` the explicit constant
`2/√(1-λL²) · exp(λM²/(2(1-λL²)))`, `λ = 2(r/(1-r))/(1-ρ)`, given by `vt_weight_moment_bound`
for `L`-Lipschitz `v_t t f` with median `M` and `λL² < 1`. The remaining hypothesis is that this
constant raised to `-(1-r)/r` is at least `(c·Var(f))^{(1+k_t)²}`. -/
theorem reverse_holder_derivative_bound_of_vt_weight_moment_bound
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
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2 < 1)
    (hD0_pow :
      ((2 / Real.sqrt (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2)) *
          Real.exp ((2 * (r / (1 - r)) / (1 - ρ)) * M ^ 2 /
            (2 * (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2)))) ^ (-(1 - r) / r) ≥
        (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2))
    (h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    gaussianExpectation ρ (fun x y =>
          Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
      (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) ≥
    (c * gaussianVariance' n f)^((1 + k_t t)^2) *
    (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by
  -- Define the explicit constant from `vt_weight_moment_bound`.
  set D0 : ℝ :=
    (2 / Real.sqrt (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2)) *
      Real.exp ((2 * (r / (1 - r)) / (1 - ρ)) * M ^ 2 /
        (2 * (1 - (2 * (r / (1 - r)) / (1 - ρ)) * L ^ 2))) with hD0_def
  have hD0 :
      gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤ D0 := by
    simpa [D0, hD0_def] using
      vt_weight_moment_bound (n := n) f t ρ r L M hρ hr0 hr1 hL hv_lip_euc h_median_le h_median_ge hlam
  refine reverse_holder_derivative_bound (n := n) f t ρ r hr0 hr1 D0 hD0 ?_ h_memlp_f h_memlp_g
  simpa [D0, hD0_def] using hD0_pow


end Gaussian.RobustBorell
