import Gaussian.BakryLedoux.Derivatives.EFourthDeriv
import Gaussian.BakryLedoux.Derivatives.NestedThirdIterated

/-!
# Fourth partial derivatives as an iterated derivative

`eFourthDeriv_eq_iteratedFDeriv`: for a `C⁴` function, `eFourthDeriv f x i j k l` is the fourth
iterated Fréchet derivative evaluated on the unit vectors `eₗ, eₖ, eⱼ, eᵢ`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- For a `C⁴` function `f`, `eFourthDeriv f x i j k l` equals the fourth iterated derivative
`iteratedFDeriv ℝ 4 g x.ofLp ![eₗ, eₖ, eⱼ, eᵢ]`, where `g = f ∘ toLp` and `eₘ = Pi.single m 1`.

This extends `eThirdDeriv_eq_iteratedFDeriv` by one derivative: the inner three derivatives
are identified with `iteratedFDeriv ℝ 3 g` by `nested_thirdDeriv_eq_iteratedFDeriv3`, and the
outer one by the chain rule and `fderiv_iteratedFDeriv`. -/
lemma eFourthDeriv_eq_iteratedFDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f) (x : GaussianSpaceEuc n) (i j k l : Fin n) :
    eFourthDeriv f x i j k l =
      iteratedFDeriv ℝ 4 (fun y => f (WithLp.toLp 2 y)) x.ofLp
        ![Pi.single l 1, Pi.single k 1, Pi.single j 1, Pi.single i 1] := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 4 g := hf.comp PiLp.contDiff_toLp
  have hg3 : ContDiff ℝ 3 g := by
    have h3le4 : (3 : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
      change @LE.le (WithTop ℕ∞) WithTop.instLE (3 : WithTop ℕ∞) (4 : WithTop ℕ∞)
      rw [WithTop.le_def]
      refine Or.inr ?_
      exact ⟨(3 : ℕ∞), (4 : ℕ∞), (by decide), rfl, rfl⟩
    exact hg.of_le h3le4

  -- Step 1: Unfold eFourthDeriv and relate inner form to iteratedFDeriv 3
  simp only [eFourthDeriv]
  have h_inner : ∀ t, fderiv ℝ (fun s =>
      fderiv ℝ (fun r => gradient' g (Function.update (Function.update (Function.update coords l t) k s) j r) i)
        ((Function.update (Function.update coords l t) k s) j) 1)
      ((Function.update coords l t) k) 1 =
      iteratedFDeriv ℝ 3 g (Function.update coords l t) ![Pi.single k 1, Pi.single j 1, Pi.single i 1] := fun t =>
    nested_thirdDeriv_eq_iteratedFDeriv3 g hg3 coords i j k l t

  have h_fun_eq : (fun t => fderiv ℝ (fun s =>
      fderiv ℝ (fun r => gradient' g (Function.update (Function.update (Function.update coords l t) k s) j r) i)
        ((Function.update (Function.update coords l t) k s) j) 1)
      ((Function.update coords l t) k) 1) =
      (fun t => iteratedFDeriv ℝ 3 g (Function.update coords l t) ![Pi.single k 1, Pi.single j 1, Pi.single i 1]) := by
    ext t; exact h_inner t
  rw [h_fun_eq]

  -- Step 2: Differentiate iteratedFDeriv 3 at updated point
  -- `iteratedFDeriv ℝ 3 g` is `C¹` because `g` is `C⁴`
  have h_iter3_diff : ContDiff ℝ 1 (iteratedFDeriv ℝ 3 g) :=
    hg.iteratedFDeriv_right (by
      change @LE.le (WithTop ℕ∞) WithTop.instLE ((1 : WithTop ℕ∞) + 3) (4 : WithTop ℕ∞)
      rw [WithTop.le_def]
      refine Or.inr ?_
      refine ⟨((1 : ℕ∞) + 3), (4 : ℕ∞), (by norm_num), (by norm_num), rfl⟩)

  have h_update_eq : Function.update coords l (coords l) = coords := Function.update_eq_self l coords
  have h_update_diff : DifferentiableAt ℝ (fun t => Function.update coords l t) (coords l) :=
    (hasFDerivAt_update coords (coords l)).differentiableAt
  have h_update_fderiv : fderiv ℝ (fun t => Function.update coords l t) (coords l) 1 = Pi.single l 1 := by
    rw [fderiv_update coords (coords l)]
    ext m; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hm <;> simp only [ContinuousLinearMap.id_apply, zero_apply]

  -- The composition: iteratedFDeriv 3 g ∘ (update coords l)
  let Φ := iteratedFDeriv ℝ 3 g
  let m : Fin 3 → (Fin n → ℝ) := ![Pi.single k (1 : ℝ), Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)]

  have h_comp_diff : DifferentiableAt ℝ (fun t => Φ (Function.update coords l t)) (coords l) :=
    (h_iter3_diff.differentiable one_ne_zero _).comp (coords l) h_update_diff

  -- Chain rule: fderiv (Φ ∘ u) = fderiv Φ ∘ fderiv u
  have h_chain : fderiv ℝ (fun t => Φ (Function.update coords l t)) (coords l) =
      fderiv ℝ Φ coords ∘L fderiv ℝ (fun t => Function.update coords l t) (coords l) := by
    have h_eq : (fun t => Φ (Function.update coords l t)) = Φ ∘ (fun t => Function.update coords l t) := rfl
    rw [h_eq, fderiv_comp _ (h_iter3_diff.differentiable one_ne_zero _) h_update_diff, h_update_eq]

  -- `fderiv_iteratedFDeriv`: `fderiv (iteratedFDeriv 3 g) = curryLeftEquiv ∘ iteratedFDeriv 4 g`
  have h_fderiv_iter3 : fderiv ℝ Φ =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 4 => Fin n → ℝ) ℝ ∘ iteratedFDeriv ℝ 4 g := by
    exact fderiv_iteratedFDeriv

  -- The evaluation at m is linear: for a ContinuousMultilinearMap T, T m is linear in T
  -- So fderiv (t ↦ Φ(u(t)) m) = (fderiv Φ(u) at t₀) applied to m as multilinear evaluation

  -- iteratedFDeriv 4 g coords ![eₗ, eₖ, eⱼ, eᵢ]
  --   = fderiv (iteratedFDeriv 3 g) coords eₗ (tail ![eₗ, eₖ, eⱼ, eᵢ])
  rw [iteratedFDeriv_succ_apply_left]
  have h_tail : Fin.tail ![Pi.single l (1:ℝ), Pi.single k (1:ℝ), Pi.single j (1:ℝ), Pi.single i (1:ℝ)] = m := by
    ext idx; fin_cases idx <;> rfl
  have h_head : (![Pi.single l (1:ℝ), Pi.single k (1:ℝ), Pi.single j (1:ℝ), Pi.single i (1:ℝ)] : Fin 4 → Fin n → ℝ) 0 = Pi.single l 1 := rfl
  rw [h_tail, h_head]

  -- For a differentiable `F : ℝ → ContinuousMultilinearMap` and a constant `m`,
  -- fderiv (t ↦ F(t) m) = (fderiv F · m)
  -- because evaluation at m is a continuous linear map.

  -- Construct the evaluation CLM: T ↦ T m
  -- This is linear and bounded by ‖T‖ * ∏ᵢ ‖mᵢ‖
  let eval_m_linear : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) ℝ →ₗ[ℝ] ℝ := {
    toFun := fun T => T m
    map_add' := fun T₁ T₂ => by simp only [add_apply]
    map_smul' := fun c T => by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
  }

  let eval_m : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin n → ℝ) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous eval_m_linear (∏ idx : Fin 3, ‖m idx‖) (fun T => by
      calc ‖T m‖ ≤ ‖T‖ * ∏ idx : Fin 3, ‖m idx‖ := T.le_opNorm m
        _ = (∏ idx : Fin 3, ‖m idx‖) * ‖T‖ := mul_comm _ _)

  have h_eval_eq : ∀ T, eval_m T = T m := fun T => rfl

  have h_comp_eq : (fun t => (Φ (Function.update coords l t)) m) = eval_m ∘ (fun t => Φ (Function.update coords l t)) := by
    ext t; rfl

  -- Chain rule with linear eval_m
  have h_diff_apply : fderiv ℝ (fun t => (Φ (Function.update coords l t)) m) (coords l) 1 =
      (fderiv ℝ (fun t => Φ (Function.update coords l t)) (coords l) 1) m := by
    rw [h_comp_eq]
    rw [fderiv_comp _ eval_m.differentiableAt h_comp_diff]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [eval_m.fderiv]
    rfl

  rw [h_diff_apply, h_chain]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h_update_fderiv]
  rfl

end Gaussian
