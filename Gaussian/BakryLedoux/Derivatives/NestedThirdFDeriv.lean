import Gaussian.BakryLedoux.Curvature

/-!
# Nested third derivatives as a triple `fderiv`

The nested gradient/update form of a third partial derivative, at an updated point, equals the
triple Fréchet derivative evaluated on unit vectors (`nested_thirdDeriv_eq_fderiv3`).  It is the
first step of `eFourthDeriv_eq_iteratedFDeriv`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- For a `C³` function `g` and the point `y = update coords l t`, the nested gradient/update form
of the third partial derivative `∂ₖ∂ⱼ∂ᵢ g` at `y` (the form used in `eThirdDeriv`) equals
`fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y eₖ eⱼ eᵢ`, where `eₘ = Pi.single m 1`.

Used, through `nested_thirdDeriv_eq_iteratedFDeriv3`, in the proof of
`eFourthDeriv_eq_iteratedFDeriv`. -/
lemma nested_thirdDeriv_eq_fderiv3 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 3 g)
    (coords : Fin n → ℝ) (i j k l : Fin n) (t : ℝ) :
    let y := Function.update coords l t
    fderiv ℝ (fun s =>
      fderiv ℝ (fun r => gradient' g (Function.update (Function.update y k s) j r) i)
        ((Function.update y k s) j) 1) (y k) 1 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y (Pi.single k 1) (Pi.single j 1) (Pi.single i 1) := by
  intro y
  have h2le3 : (2 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) := by
    -- `le_top`/`decide` are brittle here because `WithTop ℕ∞` has no `OrderTop` instance.
    -- Use the characterization lemma for `WithTop.instLE`.
    change @LE.le (WithTop ℕ∞) WithTop.instLE (2 : WithTop ℕ∞) (3 : WithTop ℕ∞)
    rw [WithTop.le_def]
    refine Or.inr ?_
    refine ⟨(2 : ℕ∞), (3 : ℕ∞), (by decide), rfl, rfl⟩
  have hg2 : ContDiff ℝ 2 g := hg.of_le h2le3
  have hg_diff : Differentiable ℝ g := hg2.differentiable two_ne_zero
  have h_fderiv_diff : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right le_rfl
  -- Use nested_gradient_eq_fderiv2 for the inner two levels
  have h_inner : ∀ s, fderiv ℝ (fun r => gradient' g (Function.update (Function.update y k s) j r) i)
      ((Function.update y k s) j) 1 =
      fderiv ℝ (fderiv ℝ g) (Function.update y k s) (Pi.single j 1) (Pi.single i 1) := fun s =>
    nested_gradient_eq_fderiv2 g hg2 (Function.update y k s) i j
  have h_fun_eq : (fun s => fderiv ℝ (fun r => gradient' g (Function.update (Function.update y k s) j r) i)
      ((Function.update y k s) j) 1) =
      (fun s => fderiv ℝ (fderiv ℝ g) (Function.update y k s) (Pi.single j 1) (Pi.single i 1)) := by
    ext s; exact h_inner s
  rw [h_fun_eq]
  -- Chain rule for the outer derivative in the `k`-th coordinate
  have h_fderiv2_diff : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := h_fderiv_diff.fderiv_right le_rfl
  have h_update_eq : Function.update y k (y k) = y := Function.update_eq_self k y
  have h_update_diff : DifferentiableAt ℝ (fun s => Function.update y k s) (y k) :=
    (hasFDerivAt_update y (y k)).differentiableAt
  have h_fderiv2_g_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) y :=
    h_fderiv2_diff.differentiable one_ne_zero y
  have h_comp_diff : DifferentiableAt ℝ (fun s => fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (y k) := by
    have h_eq : (fun s => fderiv ℝ (fderiv ℝ g) (Function.update y k s)) =
        fderiv ℝ (fderiv ℝ g) ∘ (fun s => Function.update y k s) := rfl
    rw [h_eq]
    exact (h_fderiv2_diff.differentiable one_ne_zero _).comp (y k) h_update_diff
  -- Chain rule
  have h_chain : fderiv ℝ (fun s => fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (y k) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y ∘L fderiv ℝ (fun s => Function.update y k s) (y k) := by
    have h_eq : (fun s => fderiv ℝ (fderiv ℝ g) (Function.update y k s)) =
        fderiv ℝ (fderiv ℝ g) ∘ (fun s => Function.update y k s) := rfl
    rw [h_eq, fderiv_comp _ (h_fderiv2_diff.differentiable one_ne_zero _) h_update_diff, h_update_eq]
  have h_update_fderiv : fderiv ℝ (fun s => Function.update y k s) (y k) 1 = Pi.single k 1 := by
    rw [fderiv_update y (y k)]
    ext m; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hm <;> simp only [ContinuousLinearMap.id_apply, zero_apply]
  -- Apply fderiv_clm_apply twice
  have h_clm_diff1 : DifferentiableAt ℝ (fun s => (fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (Pi.single j 1)) (y k) :=
    h_comp_diff.clm_apply (differentiableAt_const _)
  have h_clm_diff2 : DifferentiableAt ℝ (fun s => ((fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (Pi.single j 1)) (Pi.single i 1)) (y k) :=
    h_clm_diff1.clm_apply (differentiableAt_const _)
  have h_fderiv_clm1 : fderiv ℝ (fun s => (fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (Pi.single j 1)) (y k) =
      (fderiv ℝ (fderiv ℝ g) (Function.update y k (y k))).comp (fderiv ℝ (fun _ => Pi.single j 1) (y k)) +
        (fderiv ℝ (fun s => fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (y k)).flip (Pi.single j 1) := by
    exact fderiv_clm_apply h_comp_diff (differentiableAt_const _)
  have h_const_fderiv1 : fderiv ℝ (fun _ : ℝ => (Pi.single j 1 : Fin n → ℝ)) (y k) = 0 := by
    have : (fun _ : ℝ => (Pi.single j 1 : Fin n → ℝ)) = Function.const ℝ (Pi.single j 1) := rfl
    rw [this, fderiv_const]; rfl
  simp only [h_const_fderiv1, ContinuousLinearMap.comp_zero, zero_add, h_update_eq] at h_fderiv_clm1
  have h_fderiv_clm2 : fderiv ℝ (fun s => ((fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (Pi.single j 1)) (Pi.single i 1)) (y k) =
      ((fderiv ℝ (fderiv ℝ g) y) (Pi.single j 1)).comp (fderiv ℝ (fun _ => Pi.single i 1) (y k)) +
        (fderiv ℝ (fun s => (fderiv ℝ (fderiv ℝ g) (Function.update y k s)) (Pi.single j 1)) (y k)).flip (Pi.single i 1) := by
    have h_clm := fderiv_clm_apply h_clm_diff1 (differentiableAt_const (x := y k) (Pi.single i 1))
    conv at h_clm => rhs; lhs; lhs; rw [h_update_eq]
    exact h_clm
  have h_const_fderiv2 : fderiv ℝ (fun _ : ℝ => (Pi.single i 1 : Fin n → ℝ)) (y k) = 0 := by
    have : (fun _ : ℝ => (Pi.single i 1 : Fin n → ℝ)) = Function.const ℝ (Pi.single i 1) := rfl
    rw [this, fderiv_const]; rfl
  simp only [h_const_fderiv2, ContinuousLinearMap.comp_zero, zero_add] at h_fderiv_clm2
  rw [h_fderiv_clm2, h_fderiv_clm1]
  simp only [ContinuousLinearMap.flip_apply, h_chain, ContinuousLinearMap.coe_comp, Function.comp_apply, h_update_fderiv]

end Gaussian
