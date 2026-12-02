import Gaussian.OU.KernelDensity.FirstDeriv

/-!
# Joint continuity of the second derivative of the Ornstein–Uhlenbeck kernel

For `t > 0`, `(y, x) ↦ D²_x K_t(x, y)` is jointly continuous, where
`K_t(x, y) = ouKernelDensity t x y`. The proof writes `D_x K_t = K_t • L` and applies the product
rule.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 400000

/-- For `t > 0`, `(y, x) ↦ D²_x K_t(x, y)` is jointly continuous. -/
lemma ouKernelDensity_fderiv_fderiv_continuous_uncurry {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' p.1)) p.2) := by
  have h_eq :
      ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' p.1)) p.2 =
          (fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2).smulRight
              (ouKernelDensity_L_func t p.2 p.1) +
            ouKernelDensity t p.2 p.1 •
              fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2 := by
    intro p
    have hK_diff :
        DifferentiableAt ℝ (fun x' : Fin n → ℝ => ouKernelDensity t x' p.1) p.2 :=
      (ouKernelDensity_contDiff_fst (n := n) (t := t) p.1).differentiable (by norm_num) p.2
    have hL_diff :
        DifferentiableAt ℝ (fun x' : Fin n → ℝ => ouKernelDensity_L_func t x' p.1) p.2 :=
      (ouKernelDensity_L_func_differentiable (n := n) (t := t) p.1) p.2
    have h_fderiv_eq :
        (fun x' : Fin n → ℝ =>
            fderiv ℝ (fun x'' : Fin n → ℝ => ouKernelDensity t x'' p.1) x') =
          fun x' => ouKernelDensity t x' p.1 • ouKernelDensity_L_func t x' p.1 := by
      funext x'
      simp [ouKernelDensity_fderiv_eq ht x' p.1, ouKernelDensity_L_func]
    have h1 :
        fderiv ℝ (fderiv ℝ (fun x'' : Fin n → ℝ => ouKernelDensity t x'' p.1)) p.2 =
          fderiv ℝ (fun x' => ouKernelDensity t x' p.1 • ouKernelDensity_L_func t x' p.1) p.2 := by
      simp [h_fderiv_eq]
    -- Product rule: fderiv (K • L) = (fderiv K).smulRight L + K • fderiv L.
    have h_prod := fderiv_smul hK_diff hL_diff
    -- The first derivative of the kernel is `K • L_func`.
    have hDK : fderiv ℝ (fun x' : Fin n → ℝ => ouKernelDensity t x' p.1) p.2 =
        ouKernelDensity t p.2 p.1 • ouKernelDensity_L_func t p.2 p.1 := by
      simp [ouKernelDensity_fderiv_eq ht p.2 p.1, ouKernelDensity_L_func]
    rw [h1]
    have h_comm :
        ouKernelDensity t p.2 p.1 • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2 +
            (fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2).smulRight
                (ouKernelDensity_L_func t p.2 p.1) =
          (fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2).smulRight
              (ouKernelDensity_L_func t p.2 p.1) +
            ouKernelDensity t p.2 p.1 • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2 := by
      simp [add_comm]
    change fderiv ℝ
        (((fun x' : Fin n → ℝ => ouKernelDensity t x' p.1) •
          fun x' : Fin n → ℝ => ouKernelDensity_L_func t x' p.1)) p.2 =
      (fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2).smulRight
          (ouKernelDensity_L_func t p.2 p.1) +
        ouKernelDensity t p.2 p.1 •
          fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2
    simpa [hDK] using (h_prod.trans h_comm)
  simp_rw [h_eq]
  have hDK : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2) :=
    ouKernelDensity_fderiv_continuous_uncurry (n := n) (t := t) ht
  have hL : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ouKernelDensity_L_func t p.2 p.1) :=
    ouKernelDensity_L_func_continuous_uncurry (n := n) (t := t)
  have h_smulRight :
      Continuous fun q :
        ((Fin n → ℝ) →L[ℝ] ℝ) × ((Fin n → ℝ) →L[ℝ] ℝ) =>
          q.1.smulRight q.2 := by
    -- `smulRightL` gives continuity for the uncurried map.
    change Continuous
      (Function.uncurry fun (x : StrongDual ℝ (Fin n → ℝ))
        (y : (Fin n → ℝ) →L[ℝ] ℝ) => x.smulRight y)
    simpa [Function.uncurry] using
      ContinuousLinearMap.continuous₂ (𝕜 := ℝ) (E := StrongDual ℝ (Fin n → ℝ))
        (F := (Fin n → ℝ) →L[ℝ] ℝ) (G := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
        (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℝ))
  have hterm1 :
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2).smulRight
          (ouKernelDensity_L_func t p.2 p.1)) :=
    h_smulRight.comp (hDK.prodMk hL)
  have hK : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ouKernelDensity t p.2 p.1) :=
    ouKernelDensity_continuous_uncurry (n := n) (t := t)
  have hDL : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2) := by
    have hconst :
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2) =
          fun _p : (Fin n → ℝ) × (Fin n → ℝ) =>
            (-(ouRho t)^2 / (ouSigma t)^2) • innerProductBilinear n := by
      funext p
      simpa using ouKernelDensity_L_func_fderiv_eq (n := n) (t := t) p.2 p.1
    simpa [hconst] using continuous_const
  have hterm2 :
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ouKernelDensity t p.2 p.1 • fderiv ℝ (fun x' => ouKernelDensity_L_func t x' p.1) p.2) :=
    hK.smul hDL
  simpa [Pi.add_def] using hterm1.add hterm2

end Regularization

end
end Gaussian
