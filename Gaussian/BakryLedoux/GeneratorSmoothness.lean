import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.Calculus.Gradient.Bridge
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Smoothness of the Ornstein–Uhlenbeck generator

If `f` is `C^{k+2}`, then `Lf = Δf - x·∇f` is `C^k` (`ouGeneratorEuc_contDiff`).
-/

/-- The Ornstein–Uhlenbeck generator loses two derivatives: if `f` is `C^{k+2}`, then
`Lf = Δf - x·∇f` is `C^k`. -/
lemma ouGeneratorEuc_contDiff {n : ℕ} {k : ℕ∞} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ (k + 2) f) :
    ContDiff ℝ k (fun x => ouGeneratorEuc f x) := by
  -- The `OrderTop (WithTop ℕ∞)` instance used by `ContDiff.of_le le_top` is installed explicitly.
  let : OrderTop (WithTop ℕ∞) := WithTop.instOrderTop
  unfold ouGeneratorEuc ouGenerator
  -- `L g(x) = ∑ᵢ (∂ᵢ²g(x) - xᵢ ∂ᵢg(x))`; the Laplacian term needs `C^{k+2}`, the drift `C^{k+1}`.
  let ofLpEquiv : GaussianSpaceEuc n ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let toLpEquiv : (Fin n → ℝ) ≃L[ℝ] GaussianSpaceEuc n := ofLpEquiv.symm
  have hg : ContDiff ℝ (k + 2) (fun y => f (WithLp.toLp 2 y)) :=
    hf.comp (toLpEquiv.contDiff.of_le le_top)
  apply ContDiff.sum
  intro i _
  apply ContDiff.sub
  · -- the second-derivative term `∂ᵢ²g`
    have h_iter : ContDiff ℝ k (iteratedFDeriv ℝ 2 (fun y => f (WithLp.toLp 2 y))) := by
      have : k + 2 = k + (2 : ℕ) := by ring
      exact hg.iteratedFDeriv_right' (i := 2)
    have h_comp : ContDiff ℝ k (fun x : GaussianSpaceEuc n =>
        iteratedFDeriv ℝ 2 (fun y => f (WithLp.toLp 2 y)) x.ofLp) :=
      h_iter.comp (ofLpEquiv.contDiff.of_le le_top)
    let ei : Fin n → ℝ := Pi.single i 1
    have h_apply : ContDiff ℝ k (fun x : GaussianSpaceEuc n =>
        (iteratedFDeriv ℝ 2 (fun y => f (WithLp.toLp 2 y)) x.ofLp) ![ei, ei]) := by
      have hclm : ContDiff ℝ ⊤ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin n → ℝ) ℝ ![ei, ei]) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin n → ℝ) ℝ ![ei, ei]).contDiff
      exact (hclm.of_le le_top).comp h_comp
    exact h_apply
  · -- the drift term `xᵢ ∂ᵢg`
    have h_coord : ContDiff ℝ k (fun x : GaussianSpaceEuc n => x.ofLp i) :=
      (contDiff_apply ℝ (fun _ => ℝ) i).comp (ofLpEquiv.contDiff.of_le le_top)
    have h_grad_i : ContDiff ℝ (k + 1) (fun x : GaussianSpaceEuc n =>
        gradient' (fun y => f (WithLp.toLp 2 y)) x.ofLp i) := by
      have h_fderiv : ContDiff ℝ (k + 1) (fderiv ℝ (fun y => f (WithLp.toLp 2 y))) := by
        apply hg.fderiv_right
        simp only [add_assoc]
        exact le_refl _
      have h_fderiv_comp : ContDiff ℝ (k + 1) (fun x : GaussianSpaceEuc n =>
          fderiv ℝ (fun y => f (WithLp.toLp 2 y)) x.ofLp) :=
        h_fderiv.comp (ofLpEquiv.contDiff.of_le le_top)
      let ei : Fin n → ℝ := Pi.single i 1
      have h_const_ei : ContDiff ℝ (k + 1) (fun _ : GaussianSpaceEuc n => ei) :=
        contDiff_const
      have h_eval : ContDiff ℝ (k + 1) (fun x : GaussianSpaceEuc n =>
          (fderiv ℝ (fun y => f (WithLp.toLp 2 y)) x.ofLp) ei) :=
        h_fderiv_comp.clm_apply h_const_ei
      convert h_eval using 1
      ext x
      unfold gradient'
      have h_update_val : Function.update x.ofLp i (x.ofLp i) = x.ofLp := Function.update_eq_self i x.ofLp
      have h_diff_update : DifferentiableAt ℝ (Function.update x.ofLp i) (x.ofLp i) :=
        (hasFDerivAt_update x.ofLp (x.ofLp i)).differentiableAt
      have h_diff_g : DifferentiableAt ℝ (fun y => f (WithLp.toLp 2 y)) (x.ofLp) :=
        (hg.differentiable
            (by
              -- `k + 2 ≠ 0` in `ℕ∞`, including the `top` case.
              intro h
              cases k using WithTop.recTopCoe
              · simp at h
              · simp at h
                )).differentiableAt
      have h_diff_at_update : DifferentiableAt ℝ (fun y => f (WithLp.toLp 2 y))
          (Function.update x.ofLp i (x.ofLp i)) := by rw [h_update_val]; exact h_diff_g
      rw [fderiv_comp (x.ofLp i) h_diff_at_update h_diff_update]
      rw [h_update_val, fderiv_update]
      simp only [ContinuousLinearMap.comp_apply]
      have h_pi_apply : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ) = ei := by
        ext j
        simp only [ContinuousLinearMap.pi_apply, ei]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, ContinuousLinearMap.id_apply]
        · simp only [Pi.single_eq_of_ne hji, zero_apply]
      rw [h_pi_apply]
    exact h_coord.mul (h_grad_i.of_le (by simp))

end Gaussian
