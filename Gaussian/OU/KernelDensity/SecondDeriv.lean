import Gaussian.OU.KernelDensity.FirstDeriv
import Gaussian.OU.KernelDensity.SecondDerivContinuity
import Gaussian.OU.KernelDensity.SecondDerivNorms

/-!
# The second derivative of the Ornstein–Uhlenbeck kernel

For `t > 0`, an explicit formula `D²K(v, w) = K · (L(v) L(w) + DL(v, w))` for the
Ornstein–Uhlenbeck (OU) kernel density `K(x, y) = ouKernelDensity t x y`, where `DK = K · L` with
`L = ouKernelDensity_L_func t x y`, together with the bound `‖L‖² ≤ C₁² (1 + ‖x‖ + ‖y‖)²`. The file
also registers the normed-group and normed-space instances on triply curried continuous linear
maps.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
/-- `‖c • L‖ ≤ c ‖L‖` for `c ≥ 0`. -/
lemma norm_smul_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (hc : 0 ≤ c) (L : E →L[ℝ] F) :
    ‖c • L‖ ≤ c * ‖L‖ := by
  calc ‖c • L‖ ≤ ‖c‖ * ‖L‖ := ContinuousLinearMap.opNorm_smul_le c L
    _ = c * ‖L‖ := by rw [Real.norm_of_nonneg hc]

/-- For `t > 0`, `‖L‖² ≤ C₁² (1 + ‖x‖ + ‖y‖)²` with `C₁ = n(ρ + 1)/σ² + 1`. -/
lemma ouKernelDensity_L_func_norm_sq_bound {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ) :
    let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
    ‖ouKernelDensity_L_func t x y‖^2 ≤ C₁^2 * (1 + ‖x‖ + ‖y‖)^2 := by
  intro C₁
  have hL_bound := ouKernelDensity_L_func_norm_bound ht x y
  have hsq := sq_le_sq' (by linarith [norm_nonneg (ouKernelDensity_L_func t x y)]) hL_bound
  calc ‖ouKernelDensity_L_func t x y‖^2 ≤ (C₁ * (1 + ‖x‖ + ‖y‖))^2 := hsq
    _ = C₁^2 * (1 + ‖x‖ + ‖y‖)^2 := by ring

/-- For `t > 0`, the second derivative of the OU kernel applied to `(v, w)` is
`K · (L(v) L(w) + DL(v, w))`, where `K = ouKernelDensity t x y`, `L = ouKernelDensity_L_func t x y`
and `DL = fderiv L = -(ρ²/σ²) • innerProductBilinear n`.

Proof: `D(DK) = D(K • L) = DK ⊗ L + K • DL = K • L ⊗ L + K • DL`, since `DK = K • L`. -/
lemma ouKernelDensity_iteratedFDeriv_two_apply {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) (m : Fin 2 → (Fin n → ℝ)) :
    iteratedFDeriv ℝ 2 (fun x' => ouKernelDensity t x' y) x m =
      ouKernelDensity t x y * (ouKernelDensity_L_func t x y (m 0) *
        ouKernelDensity_L_func t x y (m 1) +
        fderiv ℝ (fun x' => ouKernelDensity_L_func t x' y) x (m 0) (m 1)) := by
  -- Step 1: iteratedFDeriv 2 K x m = fderiv (fderiv K) x (m 0) (m 1)
  rw [iteratedFDeriv_two_apply]
  -- Step 2: fderiv K = K • L, so fderiv (fderiv K) = fderiv (K • L)
  have hK : ∀ x', fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x' =
      ouKernelDensity t x' y • ouKernelDensity_L_func t x' y := by
    intro x'
    rw [ouKernelDensity_fderiv_eq ht x' y]
    rfl
  -- The second fderiv is fderiv of (K • L)
  have h_eq : fderiv ℝ (fderiv ℝ (fun x'' => ouKernelDensity t x'' y)) x =
      fderiv ℝ (fun x' => ouKernelDensity t x' y • ouKernelDensity_L_func t x' y) x := by
    congr 1
    ext x' v
    rw [hK x']
  rw [h_eq]
  -- Step 3: Use product rule: fderiv (K • L) = K • fderiv(L) + smulRight (fderiv K) L
  have hK_diff : Differentiable ℝ (fun x' => ouKernelDensity t x' y) :=
    (ouKernelDensity_contDiff_fst y).differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have hL_diff : Differentiable ℝ (fun x' => ouKernelDensity_L_func t x' y) :=
    ouKernelDensity_L_func_differentiable y
  have h_func_eq : (fun x' => ouKernelDensity t x' y • ouKernelDensity_L_func t x' y) =
      ((fun x' => ouKernelDensity t x' y) • fun x' => ouKernelDensity_L_func t x' y) := rfl
  rw [h_func_eq]
  have h_prod := fderiv_smul (hK_diff x) (hL_diff x)
  rw [h_prod]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  -- fderiv K x = K • L, so (fderiv K x (m 0)) = K • L (m 0)
  have hDK_app : fderiv ℝ (fun x' => ouKernelDensity t x' y) x (m 0) =
      ouKernelDensity t x y * ouKernelDensity_L_func t x y (m 0) := by
    rw [ouKernelDensity_fderiv_eq ht x y]
    simp only [smul_apply, smul_eq_mul]
    rfl
  rw [hDK_app]
  -- `K · DL(v, w) + K · L(v) · L(w)`
  simp only [smul_eq_mul]
  ring

/-- `NormedAddCommGroup` on triply curried continuous linear maps, registered explicitly because
instance search does not find it; `instNormedSpace_clm3` provides the matching `NormedSpace`
instance. -/
instance instNormedAddCommGroup_clm3 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := by
  simpa using
    (ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := E) (F := E →L[ℝ] E →L[ℝ] F) (σ₁₂ := RingHom.id ℝ))

instance instNormedSpace_clm3 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := by
  simpa using
    (ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := E) (F := E →L[ℝ] E →L[ℝ] F)
      (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ))


end Regularization

end
end Gaussian
