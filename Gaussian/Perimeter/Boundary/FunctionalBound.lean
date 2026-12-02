import Gaussian.Perimeter.DistributionalDerivative
import Gaussian.Perimeter.TestField.Normed

/-!
Bounds for `gaussianBoundaryFunctional` on general `C¹_c` fields by scaling to a test field.

This is a convenience lemma for BV-DD-3 and the Gauss–Green packaging: it lets us treat
`F ↦ gaussianBoundaryFunctional A F` as a continuous linear functional (when perimeter is finite).
-/

namespace Gaussian

open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace BoundaryFunctional

lemma abs_le_gaussianPerimeter_mul_norm
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (F : C1cField n) :
    ENNReal.ofReal |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      gaussianPerimeter (n := n) A * ENNReal.ofReal (Real.sqrt n * ‖F‖) := by
  classical
  set C : ℝ := Real.sqrt n * ‖F‖
  have hC_nonneg : 0 ≤ C := by
    simp [C, mul_nonneg, Real.sqrt_nonneg, norm_nonneg]
  by_cases hC0 : C = 0
  · -- In dimension `0` the claim is trivial. In dimension `n+1`, `C = 0` forces `‖F‖ = 0`.
    cases n with
    | zero =>
        -- Here `Fin 0 → ℝ` is the trivial space, so the divergence is a sum over the empty index.
        have : gaussianBoundaryFunctional (n := 0) (A := A) (F := (F : (Fin 0 → ℝ) → (Fin 0 → ℝ))) = 0 := by
          simp [gaussianBoundaryFunctional, gaussianDiv, euclideanDiv]
        simp [C, this]
    | succ n =>
        have hsqrt_pos : 0 < Real.sqrt (Nat.succ n) := by
          have : (0 : ℝ) < (Nat.succ n : ℝ) := by exact_mod_cast Nat.succ_pos n
          exact Real.sqrt_pos.2 this
        have hsqrt_ne0 : Real.sqrt (Nat.succ n) ≠ 0 := ne_of_gt hsqrt_pos
        have hFnorm0 : ‖F‖ = 0 := by
          have : Real.sqrt (Nat.succ n) * ‖F‖ = 0 := by simpa [C] using hC0
          exact (mul_eq_zero.mp this).resolve_left hsqrt_ne0
        have hF0 : F = (0 : C1cField (Nat.succ n)) := by
          -- Avoid elaboration issues with `norm_eq_zero` on `C1cField` by reducing to `toBCF`.
          apply C1cField.toBCF_injective (n := Nat.succ n)
          have h0 : ‖C1cField.toBCF (n := Nat.succ n) F‖ = 0 := by
            simpa [C1cField.norm_toBCF_eq_norm] using hFnorm0
          exact norm_eq_zero.1 h0
        subst hF0
        have htoFun0 :
            (C1cField.toFun (0 : C1cField (Nat.succ n))) =
              (fun _ : Fin (Nat.succ n) → ℝ => (0 : Fin (Nat.succ n) → ℝ)) := rfl
        simp [C, hC0, gaussianBoundaryFunctional, htoFun0, gaussianDiv_zero]
  · have hCpos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    let ψ : C1cField n := (C⁻¹ : ℝ) • F
    have hψ : ∀ x, l2Norm (n := n) ((ψ : (Fin n → ℝ) → (Fin n → ℝ)) x) ≤ 1 := by
      intro x
      -- `l2Norm (C⁻¹ • F x) = |C⁻¹| * l2Norm (F x) ≤ (C⁻¹) * (√n * ‖F‖) = 1`.
      have hx : ‖(F : (Fin n → ℝ) → (Fin n → ℝ)) x‖ ≤ ‖C1cField.toBCF (n := n) F‖ := by
        -- pointwise bounded by the BCF norm
        simpa [C1cField.toBCF] using (BoundedContinuousFunction.norm_coe_le_norm (C1cField.toBCF (n := n) F) x)
      have hnorm : ‖C1cField.toBCF (n := n) F‖ = ‖F‖ := by
        simpa using (C1cField.norm_toBCF_eq_norm (n := n) F)
      have hCinvs : 0 ≤ (C⁻¹ : ℝ) := le_of_lt (inv_pos.2 hCpos)
      have hl2Fx : l2Norm (n := n) (F x) ≤ Real.sqrt n * ‖F x‖ :=
        l2Norm_le_sqrt_card_mul_norm (n := n) (v := F x)
      have hl2Fx' : l2Norm (n := n) (F x) ≤ C := by
        -- `‖F x‖ ≤ ‖F‖` and `C = √n * ‖F‖`.
        have hxF : ‖(F : (Fin n → ℝ) → (Fin n → ℝ)) x‖ ≤ ‖F‖ := by simpa [hnorm] using hx
        have hxmul : Real.sqrt n * ‖F x‖ ≤ Real.sqrt n * ‖F‖ :=
          mul_le_mul_of_nonneg_left hxF (Real.sqrt_nonneg _)
        exact le_trans hl2Fx (by simpa [C] using hxmul)
      calc
        l2Norm (n := n) (ψ x) = |(C⁻¹ : ℝ)| * l2Norm (n := n) (F x) := by
          -- `ψ x = C⁻¹ • F x`.
          simpa [ψ, l2Norm_smul]
        _ = (C⁻¹ : ℝ) * l2Norm (n := n) (F x) := by simp [abs_of_nonneg hCinvs]
        _ ≤ (C⁻¹ : ℝ) * C := by exact mul_le_mul_of_nonneg_left hl2Fx' hCinvs
        _ = 1 := by simpa [mul_assoc] using (inv_mul_cancel₀ (a := C) hC0)
    -- Make an admissible test field from `ψ`.
    let TF : GaussianTestField n :=
      { field := (ψ : (Fin n → ℝ) → (Fin n → ℝ))
        contDiff := ψ.contDiff
        hasCompactSupport := ψ.hasCompactSupport
        l2Norm_le_one := by
          intro x
          simpa using hψ x }
    have hbase :
        ENNReal.ofReal |distDerivFunctional (n := n) (A := A) TF| ≤ gaussianPerimeter (n := n) A :=
      abs_distDerivFunctional_le_gaussianPerimeter (n := n) (A := A) TF
    -- Unscale.
    have hsmul :
        gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
          C * gaussianBoundaryFunctional (n := n) (A := A) (F := (ψ : (Fin n → ℝ) → (Fin n → ℝ))) := by
      -- `F = C • ψ`
      have hFψ : (C : ℝ) • ψ = F := by
        ext x i
        simp [ψ, smul_smul, hC0]
      -- use linearity of the boundary functional
      -- (note: `gaussianBoundaryFunctional_smul_of_measurable` is proved in `FinitePerimeter.lean`)
      have :=
        gaussianBoundaryFunctional_smul_of_measurable (n := n) (A := A) hA C
          (F := (ψ : (Fin n → ℝ) → (Fin n → ℝ))) ψ.contDiff ψ.hasCompactSupport
      have hFψ_fun : (C • (ψ : (Fin n → ℝ) → (Fin n → ℝ))) = (F : (Fin n → ℝ) → (Fin n → ℝ)) := by
        funext x
        ext i
        -- unfold the definition of `ψ = C⁻¹ • F` and cancel
        simp [ψ, smul_smul, hC0, mul_assoc]
      -- Rewrite `C • ψ` as `F`.
      simpa [hFψ_fun] using this
    -- convert base bound to the desired scaled bound
    have habs :
        ENNReal.ofReal |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| =
          ENNReal.ofReal C * ENNReal.ofReal
            |gaussianBoundaryFunctional (n := n) (A := A) (F := (ψ : (Fin n → ℝ) → (Fin n → ℝ)))| := by
      have hCabs : |C| = C := abs_of_nonneg hC_nonneg
      -- use `hsmul` and `abs_mul`
      simp [hsmul, abs_mul, hCabs, ENNReal.ofReal_mul, hC_nonneg]
    have hmul :
        ENNReal.ofReal C * ENNReal.ofReal |distDerivFunctional (n := n) (A := A) TF| ≤
          ENNReal.ofReal C * gaussianPerimeter (n := n) A := by
      exact mul_le_mul_right hbase _
    -- `distDerivFunctional A TF = boundaryFunctional A ψ`
    have hTF :
        distDerivFunctional (n := n) (A := A) TF =
          gaussianBoundaryFunctional (n := n) (A := A) (F := (ψ : (Fin n → ℝ) → (Fin n → ℝ))) := by
      rfl
    -- rearrange to match the goal
    simpa [habs, hTF, C, mul_left_comm, mul_assoc, mul_comm] using hmul

lemma abs_le_gaussianPerimeter_toReal_mul_norm
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (F : C1cField n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      (gaussianPerimeter (n := n) A).toReal * (Real.sqrt n * ‖F‖) := by
  set E : ENNReal := ENNReal.ofReal (Real.sqrt n * ‖F‖)
  have hE : E ≠ ⊤ := by
    simpa [E] using (ENNReal.ofReal_ne_top : ENNReal.ofReal (Real.sqrt n * ‖F‖) ≠ ⊤)
  have hENN :=
    abs_le_gaussianPerimeter_mul_norm (n := n) (A := A) hA F
  have hleft : ENNReal.ofReal |gaussianBoundaryFunctional (n := n) (A := A)
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≠ ⊤ := by simp
  have hright :
      gaussianPerimeter (n := n) A * E ≠ ⊤ := by
    simpa [hfin] using (ENNReal.mul_ne_top hfin hE)
  have htoReal :
      (ENNReal.ofReal |gaussianBoundaryFunctional (n := n) (A := A)
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|).toReal ≤
        (gaussianPerimeter (n := n) A * E).toReal :=
    (ENNReal.toReal_le_toReal hleft hright).2 hENN
  -- simplify the `toReal`s.
  have habs : (ENNReal.ofReal |gaussianBoundaryFunctional (n := n) (A := A)
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|).toReal =
      |gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| := by
    simpa using (ENNReal.toReal_ofReal (abs_nonneg _))
  have hnorm :
      E.toReal = Real.sqrt n * ‖F‖ := by
    simpa [E] using (ENNReal.toReal_ofReal (by nlinarith [Real.sqrt_nonneg (n : ℝ), norm_nonneg F]))
  -- Avoid side goals from `ENNReal.toReal_mul` by providing finiteness explicitly.
  have hmul_toReal :
      (gaussianPerimeter (n := n) A * E).toReal =
        (gaussianPerimeter (n := n) A).toReal * E.toReal := by
    simp [ENNReal.toReal_mul, hfin, hE]
  -- Now rewrite the RHS.
  simpa [habs, hmul_toReal, hnorm, mul_assoc] using htoReal

noncomputable def lin
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) : C1cField n →ₗ[ℝ] ℝ where
  toFun F :=
    gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
  map_add' F G := by
    exact
      (gaussianBoundaryFunctional_add_of_measurable (n := n) (A := A) hA
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) (G := (G : (Fin n → ℝ) → (Fin n → ℝ)))
        F.contDiff G.contDiff F.hasCompactSupport G.hasCompactSupport)
  map_smul' c F := by
    exact
      (gaussianBoundaryFunctional_smul_of_measurable (n := n) (A := A) hA c
        (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) F.contDiff F.hasCompactSupport)

noncomputable def clm
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    C1cField n →L[ℝ] ℝ :=
  (lin (n := n) (A := A) hA).mkContinuous ((gaussianPerimeter (n := n) A).toReal * Real.sqrt n) (by
    intro F
    simpa [lin, Real.norm_eq_abs, mul_assoc] using
      abs_le_gaussianPerimeter_toReal_mul_norm (n := n) (A := A) hA F hfin)

@[simp] lemma clm_apply
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hfin : gaussianPerimeter (n := n) A ≠ ⊤)
    (F : C1cField n) :
    clm (n := n) (A := A) hA hfin F =
      gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := rfl

lemma opNorm_clm_le
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ‖clm (n := n) (A := A) hA hfin‖ ≤ (gaussianPerimeter (n := n) A).toReal * Real.sqrt n := by
  refine ContinuousLinearMap.opNorm_le_bound (clm (n := n) (A := A) hA hfin)
    (hMp := by
      have : 0 ≤ (gaussianPerimeter (n := n) A).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      nlinarith) ?_
  intro F
  have :=
    abs_le_gaussianPerimeter_toReal_mul_norm (n := n) (A := A) hA F hfin
  simpa [Real.norm_eq_abs, mul_assoc] using this

end BoundaryFunctional

end

end Gaussian
