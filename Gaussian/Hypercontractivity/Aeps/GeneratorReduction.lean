import Gaussian.Hypercontractivity.Aeps.DominationReduction
import Gaussian.BakryLedoux.Generator

/-!
# The generator bound from a time-derivative bound

This file reduces the generator growth bound `MooGaussianAεSmoothLocalGeneratorPolyBound` to a
local bound on the time derivative of the regularized Ornstein–Uhlenbeck orbit: polynomial
growth in `x` of `∂_s (P_s f + ε)(x)`, uniformly for `s` in the ball of radius
`gaussianGrossLocalRadius T t` around `t`. Since `∂_s P_s f = L P_s f`, the two bounds are the
same estimate.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- Polynomial domination of the time derivative of the regularized orbit: for every smooth
input `f`, `ε > 0` and `t ∈ (0, T)` there are `C` and `m ≥ 0` with
`|∂_s (P_s f + ε)(x)| ≤ C (1 + ‖x‖^m)` for all `x` and all `s` in the ball of radius
`gaussianGrossLocalRadius T t` around `t`. Proved as
`mooGaussianAεSmoothLocalTimeDerivativePolyBound_theorem`. -/
def MooGaussianAεSmoothLocalTimeDerivativePolyBound (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ C m : ℝ, 0 ≤ m ∧
        ∀ x : Gaussian.GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (gaussianGrossLocalRadius T t),
          |deriv (fun r => gaussianUεEuc n f ε r x) s| ≤ C * (1 + ‖x.ofLp‖ ^ m)

theorem mooGaussianAεSmoothLocalGeneratorPolyBound_of_timeDerivative
    (hderiv : MooGaussianAεSmoothLocalTimeDerivativePolyBound T) :
    MooGaussianAεSmoothLocalGeneratorPolyBound T := by
  intro n f ε hsmooth hε t ht
  obtain ⟨C, m, hm, hC⟩ := hderiv (n := n) f ε hsmooth hε t ht
  refine ⟨C, m, hm, ?_⟩
  intro x s hs
  have hsIoo : s ∈ Set.Ioo (0 : ℝ) T :=
    mem_Ioo_of_mem_gaussianGrossLocalBall ht hs
  have hs_pos : 0 < s := hsIoo.1
  let g : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  have hf_growth : ∃ Cg mg : ℝ, 0 < Cg ∧ 0 ≤ mg ∧
      ∀ y, ‖f y‖ ≤ Cg * (1 + ‖y‖ ^ mg) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro y
    have hy := hsmooth.range y
    have hnorm : ‖f y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      linarith
    have hpow : ‖y‖ ^ (0 : ℝ) = 1 := by simp
    rw [hpow]
    nlinarith
  have hPt_c2_coord : ContDiff ℝ 2 (ornsteinUhlenbeck' n s f) :=
    ornsteinUhlenbeck'_contDiff f s hsmooth.smooth hf_growth hsmooth.grad_growth
      hsmooth.hess_growth
  have hPt_c2 : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n s g) := by
    change ContDiff ℝ 2 (ornsteinUhlenbeck' n s f ∘ WithLp.ofLp)
    exact hPt_c2_coord.comp PiLp.contDiff_ofLp
  have hderiv_eq :
      deriv (fun r => gaussianUεEuc n f ε r x) s =
        Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x := by
    have hsemigroup :
        HasDerivAt (fun r => Gaussian.ornsteinUhlenbeckEuc n r g x)
          (Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s g) x) s := by
      exact
        Gaussian.ornsteinUhlenbeckEuc_hasDerivAt g
          (gaussianInputEuc_range_of_smoothInput hsmooth)
          (gaussianInputEuc_smooth_of_smoothInput hsmooth)
          (gaussianInputEuc_grad_growth_of_smoothInput hsmooth)
          (gaussianInputEuc_hess_growth_of_smoothInput hsmooth)
          (gaussianInputEuc_third_growth_of_smoothInput hsmooth)
          s hs_pos x
    have hu' :
        HasDerivAt (fun r => gaussianUεEuc n f ε r x)
          (Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x) s := by
      have hgen :
          Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x =
            Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s g) x := by
        change Gaussian.ouGeneratorEuc
            (fun y : Gaussian.GaussianSpaceEuc n => ornsteinUhlenbeck' n s (fun y => f y) y.ofLp + ε) x =
          Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s fun y => f y.ofLp) x
        exact ouGeneratorEuc_add_const (u := Gaussian.ornsteinUhlenbeckEuc n s g) (c := ε) x hPt_c2
      rw [hgen]
      change HasDerivAt (fun r => Gaussian.ornsteinUhlenbeckEuc n r g x + ε)
        (Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s g) x) s
      exact hsemigroup.add_const ε
    exact hu'.deriv
  calc
    |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x|
        = |deriv (fun r => gaussianUεEuc n f ε r x) s| := by rw [← hderiv_eq]
    _ ≤ C * (1 + ‖x.ofLp‖ ^ m) := hC x s hs

end

end Gaussian
