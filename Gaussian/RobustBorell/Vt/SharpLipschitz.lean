import Gaussian.RobustBorell.BakryLedouxF.Basic
import Gaussian.RobustBorell.FirstMoment.HalfspaceGradient
import Gaussian.OU.PointwiseComparison
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

/-!
# Lipschitz estimates for `v_t`

Mossel–Neeman bound the Euclidean gradient of `v_t = Φ⁻¹ ∘ P_t f` by
`k_t(t) = (e^(2t)-1)^(-1/2)`, independently of dimension.

`lipschitzWith_v_t_smooth` gives `LipschitzWith (n * k_t t) (v_t t f)` for the sup norm on
`Fin n → ℝ`. It assumes `t > 0`, `ContDiff ℝ 2 f`, values in `[0,1]`, polynomial growth of the
coordinate derivatives, and `P_t f(x) ∈ (0,1)` at every point. This estimate is weaker than the
dimension-free Euclidean statement of the paper.

`bakryLedouxF_nonpos_of_subsolution` is the comparison (maximum-principle) step of the
Bakry–Ledoux argument: it derives `bakryLedouxF f t x ≤ 0` from integrability, continuity, a
derivative identity, and the subsolution inequality `∂ₛF ≤ L F` for the Ornstein–Uhlenbeck
generator `L`, all taken as hypotheses.
-/

namespace VtSharpLipschitz

variable {n : ℕ}

/-- Comparison step of the Bakry–Ledoux argument: if `s ↦ P_s (F(t - s)) x` is continuous on
`[0, t]` with derivative `P_s (L F(t-s) - dF(t-s)) x` on `(0, t)`, `F(t)` is Gaussian-integrable,
and `dF s ≤ L F(s)` pointwise for `s ∈ (0, t)`, where `F = bakryLedouxF f` and `L = ouGenerator`,
then `bakryLedouxF f t x ≤ 0`. -/
theorem bakryLedouxF_nonpos_of_subsolution
    (f : (Fin n → ℝ) → ℝ) (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ)
    (dF : ℝ → (Fin n → ℝ) → ℝ)
    (hFt_int :
      let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      Integrable (Gaussian.RobustBorell.bakryLedouxF (n := n) f t) γn)
    (h_cont :
      ContinuousOn (fun s : ℝ => ornsteinUhlenbeck' n s (Gaussian.RobustBorell.bakryLedouxF (n := n) f (t - s)) x)
        (Set.Icc (0 : ℝ) t))
    (h_deriv :
      ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt (fun r => ornsteinUhlenbeck' n r (Gaussian.RobustBorell.bakryLedouxF (n := n) f (t - r)) x)
          (ornsteinUhlenbeck' n s (fun y =>
              ouGenerator (Gaussian.RobustBorell.bakryLedouxF (n := n) f (t - s)) y - dF (t - s) y) x) s)
    (h_subsol :
      ∀ s ∈ Set.Ioo (0 : ℝ) t, ∀ y, dF s y ≤ ouGenerator (Gaussian.RobustBorell.bakryLedouxF (n := n) f s) y) :
    Gaussian.RobustBorell.bakryLedouxF (n := n) f t x ≤ 0 := by
  have hcomp :
      Gaussian.RobustBorell.bakryLedouxF (n := n) f t x ≤ ornsteinUhlenbeck' n t (Gaussian.RobustBorell.bakryLedouxF (n := n) f 0) x :=
    Gaussian.ornsteinUhlenbeck'_comparison_subsolution_of_hasDerivAt
      (n := n) (t := t) ht (F := fun s => Gaussian.RobustBorell.bakryLedouxF (n := n) f s) (dF := dF) (x := x)
      hFt_int h_cont h_deriv h_subsol
  have hOU0 : ornsteinUhlenbeck' n t (Gaussian.RobustBorell.bakryLedouxF (n := n) f 0) x ≤ 0 :=
    Gaussian.RobustBorell.ornsteinUhlenbeck'_bakryLedouxF0_nonpos (n := n) (f := f) t x
  exact le_trans hcomp hOU0

/-- Lipschitz bound for `v_t` with smooth input and dimension factor `n`.

For `t > 0` and a `C²` function `f` with values in `[0,1]`, polynomially growing gradient and
`P_t f ∈ (0,1)`, `v_t t f` is `n k_t(t)`-Lipschitz for the sup norm on `Fin n → ℝ`. This is
`HalfspaceFirstMoment.lipschitzWith_v_t_of_halfspace_extremality_smooth`.

The sharp bound `LipschitzWith (k_t t) (v_t t f)` would require the Euclidean norm on the domain,
where the Bakry–Ledoux analysis gives `‖∇v_t‖₂ ≤ k_t(t)` directly. For a halfspace
`f = 1_{⟨a,x⟩ ≤ b}` with `‖a‖₂ = 1`, `v_t(x) = (b - e^{-t}⟨a,x⟩)/√(1-e^{-2t})` is affine with
`‖∇v_t‖₂ = k_t(t)`, so the Euclidean constant is attained. -/
theorem lipschitzWith_v_t_smooth
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1) :
    LipschitzWith ⟨(n : ℝ) * k_t t, mul_nonneg (Nat.cast_nonneg n) (k_t_pos t ht).le⟩ (v_t t f) :=
  HalfspaceFirstMoment.lipschitzWith_v_t_of_halfspace_extremality_smooth t ht f
    hf_smooth hf_bound hf_grad_growth hf_interior

end VtSharpLipschitz

end

end Gaussian.RobustBorell
