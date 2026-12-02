import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Gaussian.Perimeter.BV
import Gaussian.Perimeter.VariationBounds
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Continuity

/-!
# Gaussian Gauss–Green (smooth compactly supported vector fields)

For a `C¹` compactly supported vector field `Φ : ℝⁿ → ℝⁿ`,

`∫ div Φ dγ = ∫ ⟪x, Φ x⟫ dγ`.

This is the divergence theorem with Gaussian weight, a direct corollary of the coordinate
Gaussian integration-by-parts identity in `Gaussian.IBP.Basic`. It is the analytic identity
behind the Gauss–Green and coarea arguments for BV functions and sets of finite perimeter.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma exists_polyGrowth_of_hasCompactSupport_continuous
    (g : Rn(n) → ℝ) (hg_cs : HasCompactSupport g) (hg_cont : Continuous g) :
    ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
  classical
  -- global bound `‖g z‖ ≤ C0`
  obtain ⟨C0, hC0⟩ := hg_cs.exists_bound_of_continuous hg_cont
  refine ⟨max C0 0, ?_⟩
  intro z
  have h0 : 0 ≤ max C0 0 := le_max_right _ _
  have hC0' : ‖g z‖ ≤ max C0 0 := (hC0 z).trans (le_max_left _ _)
  have hone : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by
    have : 0 ≤ ‖z‖ ^ 2 := by positivity
    linarith
  calc
    ‖g z‖ ≤ max C0 0 := hC0'
    _ = (max C0 0) * 1 := by ring
    _ ≤ (max C0 0) * (1 + ‖z‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hone h0

lemma exists_polyGrowth_of_hasCompactSupport_continuous_fderiv
    (g : Rn(n) → ℝ) (hg_cs : HasCompactSupport g) (hg_c1 : ContDiff ℝ 1 g) :
    ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
  classical
  have hfd_cs : HasCompactSupport (fderiv ℝ g) := hg_cs.fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ g) :=
    hg_c1.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
  obtain ⟨C0, hC0⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
  refine ⟨max C0 0, ?_⟩
  intro z
  have h0 : 0 ≤ max C0 0 := le_max_right _ _
  have hC0' : ‖fderiv ℝ g z‖ ≤ max C0 0 := (hC0 z).trans (le_max_left _ _)
  have hone : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by
    have : 0 ≤ ‖z‖ ^ 2 := by positivity
    linarith
  calc
    ‖fderiv ℝ g z‖ ≤ max C0 0 := hC0'
    _ = (max C0 0) * 1 := by ring
    _ ≤ (max C0 0) * (1 + ‖z‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hone h0

/-- A compactly supported continuous real-valued function is integrable against `gaussianPi`. -/
lemma integrable_of_hasCompactSupport_continuous
    (g : Rn(n) → ℝ) (hg_cs : HasCompactSupport g) (hg_cont : Continuous g) :
    MeasureTheory.Integrable g (gaussianPi n) := by
  have : MeasureTheory.IsFiniteMeasure (gaussianPi n) := by infer_instance
  obtain ⟨C0, hC0⟩ := hg_cs.exists_bound_of_continuous hg_cont
  have hmeas : Measurable g := hg_cont.measurable
  refine MeasureTheory.Integrable.of_bound (f := g) (C := C0) hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  simpa using hC0 x

/--
Gaussian Gauss–Green identity for `C¹` compactly supported vector fields:
`∫ div Φ dγ = ∫ ⟪x, Φ x⟫ dγ`.

This is the coordinate Gaussian integration by parts `E[xᵢ Φᵢ(X)] = E[∂ᵢ Φᵢ(X)]` summed over `i`.
-/
theorem integral_divergence_eq_integral_inner
    (Φ : Rn(n) → Rn(n))
    (hΦ_c1 : ContDiff ℝ 1 Φ)
    (hΦ_cs : HasCompactSupport Φ) :
    (∫ x, divergence' (n := n) Φ x ∂gaussianPi n) =
      ∫ x, (∑ i : Fin n, x i * Φ x i) ∂gaussianPi n := by
  classical
  -- coordinate-wise IBP, then sum over i
  have hcoord :
      ∀ i : Fin n,
        (∫ z, z i * (Φ z i) ∂gaussianPi n) =
          ∫ z, (fderiv ℝ (fun y : Rn(n) => Φ y i) z (Pi.single i 1)) ∂gaussianPi n := by
    intro i
    -- apply `gaussianIBP` to the scalar function `g_i = fun z => Φ z i`
    let g : Rn(n) → ℝ := fun z => Φ z i
    have hg_c1 : ContDiff ℝ 1 g := (contDiff_pi.1 hΦ_c1) i
    have hg_diff : Differentiable ℝ g := by
      simpa using hg_c1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)
    have hg_cs : HasCompactSupport g := hΦ_cs.comp_left (g := fun v : Rn(n) => v i) rfl
    have hg_cont : Continuous g := (continuous_apply i).comp hΦ_c1.continuous
    have hg_growth : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖ ^ 2) :=
      exists_polyGrowth_of_hasCompactSupport_continuous (n := n) g hg_cs hg_cont
    have hg_grad_growth : ∃ C : ℝ, ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
      exact exists_polyGrowth_of_hasCompactSupport_continuous_fderiv (n := n) g hg_cs hg_c1
    have hIBP :=
      (gaussianIBP (n := n) (g := g) (i := i) hg_diff hg_growth hg_grad_growth)
    have hgrad :
        (fun z => gradient' g z i) = fun z => fderiv ℝ g z (Pi.single i 1) := by
      funext z
      exact Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n) g z (hg_diff.differentiableAt) i
    simpa [g, hgrad] using hIBP

  -- Integrate the sum of coordinate identities.
  have hsum :
      (∫ x, (∑ i : Fin n, (fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1))) ∂gaussianPi n) =
        ∫ x, (∑ i : Fin n, x i * Φ x i) ∂gaussianPi n := by
    classical
    have hleft :
        (∫ x, (∑ i : Fin n, (fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1))) ∂gaussianPi n) =
          ∑ i : Fin n, ∫ x, (fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1)) ∂gaussianPi n := by
      simpa using
        (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => (fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1)))
          (hf := by
            intro i _hi
            have hgi_c1 : ContDiff ℝ 1 (fun y : Rn(n) => Φ y i) := (contDiff_pi.1 hΦ_c1) i
            have hgi_cs : HasCompactSupport (fun y : Rn(n) => Φ y i) :=
              hΦ_cs.comp_left (g := fun v : Rn(n) => v i) rfl
            have hfd_cont : Continuous (fderiv ℝ (fun y : Rn(n) => Φ y i)) :=
              hgi_c1.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
            have hterm_cs :
                HasCompactSupport (fun x : Rn(n) => fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1)) :=
              hgi_cs.fderiv_apply (𝕜 := ℝ) (E := Rn(n)) (F := ℝ) (Pi.single i 1)
            have hterm_cont :
                Continuous (fun x : Rn(n) => fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1)) := by
              have hpair :
                  Continuous fun p : Rn(n) × Rn(n) =>
                    (fderiv ℝ (fun y : Rn(n) => Φ y i) p.1 : Rn(n) →L[ℝ] ℝ) p.2 :=
                hgi_c1.continuous_fderiv_apply (by simp : (1 : WithTop ℕ∞) ≠ 0)
              simpa [Function.comp_def, Pi.single] using
                hpair.comp (Continuous.prodMk continuous_id continuous_const)
            exact integrable_of_hasCompactSupport_continuous (n := n)
              (g := fun x : Rn(n) => fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1))
              hterm_cs hterm_cont))
    have hright :
        (∫ x, (∑ i : Fin n, x i * Φ x i) ∂gaussianPi n) =
          ∑ i : Fin n, ∫ x, x i * Φ x i ∂gaussianPi n := by
      simpa using
        (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => x i * Φ x i)
          (hf := by
            intro i _hi
            have hgi : Differentiable ℝ (fun y : Rn(n) => Φ y i) := by
              have hgi_c1 : ContDiff ℝ 1 (fun y : Rn(n) => Φ y i) := (contDiff_pi.1 hΦ_c1) i
              simpa using hgi_c1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)
            have hgi_cs : HasCompactSupport (fun y : Rn(n) => Φ y i) :=
              hΦ_cs.comp_left (g := fun v : Rn(n) => v i) rfl
            have hgi_cont : Continuous (fun y : Rn(n) => Φ y i) := (continuous_apply i).comp hΦ_c1.continuous
            have hg_growth : ∃ C : ℝ, ∀ z, ‖(fun y : Rn(n) => Φ y i) z‖ ≤ C * (1 + ‖z‖ ^ 2) :=
              exists_polyGrowth_of_hasCompactSupport_continuous (n := n) (fun y : Rn(n) => Φ y i) hgi_cs hgi_cont
            exact integrable_coord_mul_g_gaussianPi (n := n) (g := fun y : Rn(n) => Φ y i) (i := i) hgi hg_growth))
    rw [hleft, hright]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    simpa using (hcoord i).symm

  -- identify the sum of directional derivatives with `divergence' Φ`
  have hdiv_eq :
      (fun x => ∑ i : Fin n, (fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1))) =
        fun x => divergence' (n := n) Φ x := by
    funext x
    have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun y : Rn(n) => Φ y i) x := by
      intro i
      have hgi_c1 : ContDiff ℝ 1 (fun y : Rn(n) => Φ y i) := (contDiff_pi.1 hΦ_c1) i
      have hgi_diff : Differentiable ℝ (fun y : Rn(n) => Φ y i) :=
        hgi_c1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)
      exact hgi_diff.differentiableAt
    have hfderiv_pi :
        fderiv ℝ Φ x = ContinuousLinearMap.pi fun i => fderiv ℝ (fun y : Rn(n) => Φ y i) x :=
      (by
        simpa using (fderiv_pi (𝕜 := ℝ) (φ := fun i => fun y : Rn(n) => Φ y i) hdiff))
    simp [divergence', hfderiv_pi, ContinuousLinearMap.pi_apply]

  have :
      (∫ x, divergence' (n := n) Φ x ∂gaussianPi n) =
        ∫ x, (∑ i : Fin n, x i * Φ x i) ∂gaussianPi n := by
    have hleft :
        (∫ x, (∑ i : Fin n, (fderiv ℝ (fun y : Rn(n) => Φ y i) x (Pi.single i 1))) ∂gaussianPi n) =
          ∫ x, divergence' (n := n) Φ x ∂gaussianPi n := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      simpa using (congrArg (fun f => f x) hdiv_eq)
    exact (hleft.symm.trans hsum)
  exact this

/--
The Gaussian divergence of a `C¹` compactly supported field has zero integral:

`∫ (div Φ - ⟪x, Φ x⟫) dγ = 0`.

This is the Gaussian divergence theorem in the adjoint form matching the definitions of BV
variation and perimeter through `gaussianDivergence`.
-/
theorem integral_gaussianDivergence_eq_zero
    (Φ : Rn(n) → Rn(n))
    (hΦ_c1 : ContDiff ℝ 1 Φ)
    (hΦ_cs : HasCompactSupport Φ) :
    (∫ x, gaussianDivergence (n := n) Φ x ∂gaussianPi n) = 0 := by
  classical
  -- Integrability of the two terms follows from compact support + continuity.
  have hdiv_cont : Continuous (fun x : Rn(n) => divergence' (n := n) Φ x) := by
    have hfd : Continuous (fun x : Rn(n) => fderiv ℝ Φ x) :=
      hΦ_c1.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
    have hterm :
        ∀ i : Fin n,
          Continuous fun x : Rn(n) => (fderiv ℝ Φ x (Pi.single i 1)) i := by
      intro i
      have hev :
          Continuous fun L : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) => L (Pi.single i 1) := by
        refine continuous_pi ?_
        intro j
        exact (continuous_apply j).comp
          ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).continuous)
      exact (continuous_apply i).comp (hev.comp hfd)
    simpa [divergence'] using
      (continuous_finsetSum _ (fun i _ => hterm i))
  have hdiv_cs : HasCompactSupport (fun x : Rn(n) => divergence' (n := n) Φ x) := by
    classical
    have hfd_cs : HasCompactSupport (fun x : Rn(n) => fderiv ℝ Φ x) :=
      hΦ_cs.fderiv (𝕜 := ℝ) (E := Rn(n)) (F := Rn(n))
    have hterm_cs :
        ∀ i : Fin n,
          HasCompactSupport (fun x : Rn(n) => (fderiv ℝ Φ x (Pi.single i 1)) i) := by
      intro i
      exact hfd_cs.comp_left (g := fun L : (Rn(n) →L[ℝ] Rn(n)) => (L (Pi.single i 1)) i) rfl
    have hsum_cs :
        HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, (fderiv ℝ Φ x (Pi.single i 1)) i) := by
      classical
      refine Gaussian.BV.HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => (fderiv ℝ Φ x (Pi.single i 1)) i) ?_
      intro i hi
      simpa using hterm_cs i
    simpa [divergence'] using hsum_cs
  have hdiv_int :
      MeasureTheory.Integrable (fun x : Rn(n) => divergence' (n := n) Φ x) (gaussianPi n) :=
    integrable_of_hasCompactSupport_continuous (n := n) _ hdiv_cs hdiv_cont

  have hinner_cont : Continuous (fun x : Rn(n) => ∑ i : Fin n, x i * Φ x i) := by
    classical
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact (continuous_apply i).mul ((continuous_apply i).comp hΦ_c1.continuous)
  have hinner_cs : HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, x i * Φ x i) := by
    classical
    refine Gaussian.BV.HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i x => x i * Φ x i) ?_
    intro i _hi
    have hΦi_cs : HasCompactSupport (fun x : Rn(n) => Φ x i) :=
      Gaussian.BV.HasCompactSupport.pi_apply (F := Φ) hΦ_cs i
    exact HasCompactSupport.mul_left (f := fun x : Rn(n) => x i) hΦi_cs
  have hinner_int :
      MeasureTheory.Integrable (fun x : Rn(n) => ∑ i : Fin n, x i * Φ x i) (gaussianPi n) :=
    integrable_of_hasCompactSupport_continuous (n := n) _ hinner_cs hinner_cont

  have hGG := integral_divergence_eq_integral_inner (n := n) (Φ := Φ) hΦ_c1 hΦ_cs
  have hsub :
      (∫ x, gaussianDivergence (n := n) Φ x ∂gaussianPi n) =
        (∫ x, divergence' (n := n) Φ x ∂gaussianPi n) -
          ∫ x, (∑ i : Fin n, x i * Φ x i) ∂gaussianPi n := by
    simpa [gaussianDivergence, sub_eq_add_neg] using
      (MeasureTheory.integral_sub (μ := gaussianPi n)
        (f := fun x => divergence' (n := n) Φ x)
        (g := fun x => ∑ i : Fin n, x i * Φ x i)
        hdiv_int hinner_int)
  -- `hGG : ∫ div Φ = ∫ ⟪x, Φ⟫`, so the difference is zero.
  simp only [hsub, hGG, sub_self]

end BV

end

end Gaussian
