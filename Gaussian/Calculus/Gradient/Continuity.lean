import Gaussian.Calculus.Gradient.Bridge
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.NoiseStability.CompactSupport
open Finset

/-!
# Continuity and compact support of coordinate-gradient components

For a C¹ function `f` on `Fin n → ℝ`, each component `x ↦ gradient' f x i` is continuous, and it
has compact support when `f` does. Iterating, a C³ function with compact support has uniformly
bounded first, second and third coordinate partial derivatives
(`contDiff3_hasCompactSupport_deriv_bounds`).
-/

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-- If f is C¹, then each gradient' component is continuous. -/
lemma continuous_gradient_component_of_contDiff_one (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (i : Fin n) :
    Continuous (fun x => gradient' f x i) := by
  have h_eq : (fun x => gradient' f x i) = fun x => fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
    ext x
    exact gradient'_apply_eq_fderiv_pi_single (n := n) f x (hf.differentiable one_ne_zero).differentiableAt i
  rw [h_eq]
  have h_fderiv_cont : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 0) (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  exact h_fderiv_cont.clm_apply continuous_const

/-- If f is C¹ with compact support, then each gradient' component has compact support. -/
lemma hasCompactSupport_gradient_component (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hf_comp : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (fun x => gradient' f x i) := by
  have h_comp_fderiv :
      HasCompactSupport (fun x => fderiv ℝ f x (Pi.single i (1 : ℝ))) := by
    simpa using (hf_comp.fderiv_apply (𝕜 := ℝ) (v := Pi.single i (1 : ℝ)))
  have h_eq : (fun x => gradient' f x i) = fun x => fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
    ext x
    exact gradient'_apply_eq_fderiv_pi_single (n := n) f x (hf.differentiable one_ne_zero).differentiableAt i
  simpa [h_eq] using h_comp_fderiv

/-- A C³ function with compact support has globally bounded first, second, and third derivative
components. -/
lemma contDiff3_hasCompactSupport_deriv_bounds (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 3 f) (hf_comp : HasCompactSupport f) :
    ∃ M1 M2 M3 : ℝ,
      (∀ i y, ‖gradient' f y i‖ ≤ M1) ∧
      (∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ M2) ∧
      (∀ i j k y, ‖gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k‖ ≤ M3) := by
  classical
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hf1 : ContDiff ℝ 1 f := hf.of_le h13
  have hf2 : ContDiff ℝ 2 f := hf.of_le h23

  -- Uniform bound for the gradient' components
  have hM1_i : ∀ i : Fin n, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y, ‖gradient' f y i‖ ≤ Mi := by
    intro i
    have hgi_cont : Continuous (fun y => gradient' f y i) :=
      continuous_gradient_component_of_contDiff_one (n := n) f hf1 i
    have hgi_comp : HasCompactSupport (fun y => gradient' f y i) :=
      hasCompactSupport_gradient_component (n := n) f hf1 hf_comp i
    rcases exists_forall_norm_le_of_continuous_hasCompactSupport (fun y => gradient' f y i) hgi_cont hgi_comp with
      ⟨Mi, hMi0, hMi⟩
    exact ⟨Mi, hMi0, hMi⟩
  choose M1i hM1i0 hM1i using hM1_i
  let M1 : ℝ := ∑ i, M1i i
  have hM1 : ∀ i y, ‖gradient' f y i‖ ≤ M1 := by
    intro i y
    have h1 : ‖gradient' f y i‖ ≤ M1i i := hM1i i y
    have h2 : M1i i ≤ ∑ j, M1i j := by
      simpa using
        (Finset.single_le_sum (s := (Finset.univ : Finset (Fin n))) (f := fun j => M1i j)
          (by intro j hj; exact hM1i0 j) (by simp))
    exact h1.trans h2

  -- Uniform bound for the Hessian components
  have hM2_ij : ∀ i j : Fin n, ∃ Mij : ℝ, 0 ≤ Mij ∧ ∀ y,
      ‖gradient' (fun x => gradient' f x i) y j‖ ≤ Mij := by
    intro i j
    have hgi_c2 : ContDiff ℝ 2 (fun x => gradient' f x i) := contDiff_gradient_component i hf
    have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
    have hgi1 : ContDiff ℝ 1 (fun x => gradient' f x i) :=
      hgi_c2.of_le h12
    have hgi_cont : Continuous (fun x => gradient' f x i) := (hgi1.continuous)
    have hgi_comp : HasCompactSupport (fun x => gradient' f x i) :=
      hasCompactSupport_gradient_component (n := n) f hf1 hf_comp i
    have hhij_cont : Continuous (fun y => gradient' (fun x => gradient' f x i) y j) :=
      continuous_gradient_component_of_contDiff_one (n := n) (fun x => gradient' f x i) hgi1 j
    have hhij_comp : HasCompactSupport (fun y => gradient' (fun x => gradient' f x i) y j) :=
      hasCompactSupport_gradient_component (n := n) (fun x => gradient' f x i) hgi1 hgi_comp j
    rcases exists_forall_norm_le_of_continuous_hasCompactSupport
        (fun y => gradient' (fun x => gradient' f x i) y j) hhij_cont hhij_comp with
      ⟨Mij, hMij0, hMij⟩
    exact ⟨Mij, hMij0, hMij⟩
  choose M2ij hM2ij0 hM2ij using hM2_ij
  let M2 : ℝ := ∑ i, ∑ j, M2ij i j
  have hM2 : ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ M2 := by
    intro i j y
    have h1 : ‖gradient' (fun x => gradient' f x i) y j‖ ≤ M2ij i j := hM2ij i j y
    have h2 : M2ij i j ≤ ∑ j', M2ij i j' := by
      simpa using
        (Finset.single_le_sum (s := (Finset.univ : Finset (Fin n))) (f := fun j' => M2ij i j')
          (by intro j' hj'; exact hM2ij0 i j') (by simp))
    have h3 : (∑ j', M2ij i j') ≤ ∑ i', ∑ j', M2ij i' j' := by
      have h3' :
          (∑ j', M2ij i j') ≤ ∑ i' ∈ (Finset.univ : Finset (Fin n)), ∑ j', M2ij i' j' := by
        refine Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i' => ∑ j', M2ij i' j') ?_ (by simp)
        intro i' hi'
        refine Finset.sum_nonneg ?_
        intro j' hj'
        exact hM2ij0 i' j'
      simpa using h3'
    exact h1.trans (h2.trans h3)

  -- Uniform bound for the third derivative components
  have hM3_ijk : ∀ i j k : Fin n, ∃ Mijk : ℝ, 0 ≤ Mijk ∧ ∀ y,
      ‖gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k‖ ≤ Mijk := by
    intro i j k
    have hgi_c2 : ContDiff ℝ 2 (fun x => gradient' f x i) := contDiff_gradient_component i hf
    have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
    have hgi1 : ContDiff ℝ 1 (fun x => gradient' f x i) := hgi_c2.of_le h12
    have hij_c1 : ContDiff ℝ 1 (fun x => gradient' (fun x => gradient' f x i) x j) :=
      contDiff_one_gradient_component j hgi_c2
    have hij_cont : Continuous (fun x => gradient' (fun x => gradient' f x i) x j) := hij_c1.continuous
    have hgi_comp : HasCompactSupport (fun x => gradient' f x i) :=
      hasCompactSupport_gradient_component (n := n) f hf1 hf_comp i
    have hij_comp : HasCompactSupport (fun x => gradient' (fun x => gradient' f x i) x j) :=
      hasCompactSupport_gradient_component (n := n) (fun x => gradient' f x i) hgi1 hgi_comp j
    have hijk_cont : Continuous (fun y => gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k) :=
      continuous_gradient_component_of_contDiff_one (n := n) (fun x => gradient' (fun x => gradient' f x i) x j) hij_c1 k
    have hijk_comp : HasCompactSupport (fun y => gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k) :=
      hasCompactSupport_gradient_component (n := n) (fun x => gradient' (fun x => gradient' f x i) x j) hij_c1 hij_comp k
    rcases exists_forall_norm_le_of_continuous_hasCompactSupport
        (fun y => gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k) hijk_cont hijk_comp with
      ⟨Mijk, hMijk0, hMijk⟩
    exact ⟨Mijk, hMijk0, hMijk⟩
  choose M3ijk hM3ijk0 hM3ijk using hM3_ijk
  let M3 : ℝ := ∑ i, ∑ j, ∑ k, M3ijk i j k
  have hM3 :
      ∀ i j k y, ‖gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k‖ ≤ M3 := by
    intro i j k y
    have h1 :
        ‖gradient' (fun x => gradient' (fun x => gradient' f x i) x j) y k‖ ≤ M3ijk i j k :=
      hM3ijk i j k y
    have h2 : M3ijk i j k ≤ ∑ k', M3ijk i j k' := by
      simpa using
        (Finset.single_le_sum (s := (Finset.univ : Finset (Fin n))) (f := fun k' => M3ijk i j k')
          (by intro k' hk'; exact hM3ijk0 i j k') (by simp))
    have h3 : (∑ k', M3ijk i j k') ≤ ∑ j', ∑ k', M3ijk i j' k' := by
      have h3' :
          (∑ k', M3ijk i j k') ≤ ∑ j' ∈ (Finset.univ : Finset (Fin n)), ∑ k', M3ijk i j' k' := by
        refine Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun j' => ∑ k', M3ijk i j' k') ?_ (by simp)
        intro j' hj'
        refine Finset.sum_nonneg ?_
        intro k' hk'
        exact hM3ijk0 i j' k'
      simpa using h3'
    have h4 : (∑ j', ∑ k', M3ijk i j' k') ≤ ∑ i', ∑ j', ∑ k', M3ijk i' j' k' := by
      have h4' :
          (∑ j', ∑ k', M3ijk i j' k') ≤
            ∑ i' ∈ (Finset.univ : Finset (Fin n)), ∑ j', ∑ k', M3ijk i' j' k' := by
        refine Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i' => ∑ j', ∑ k', M3ijk i' j' k') ?_ (by simp)
        intro i' hi'
        refine Finset.sum_nonneg ?_
        intro j' hj'
        refine Finset.sum_nonneg ?_
        intro k' hk'
        exact hM3ijk0 i' j' k'
      simpa using h4'
    exact h1.trans (h2.trans (h3.trans h4))

  refine ⟨M1, M2, M3, ?_, ?_, ?_⟩
  · exact hM1
  · exact hM2
  · exact hM3

end Gaussian
