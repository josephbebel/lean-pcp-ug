import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Support
import Gaussian.Perimeter.BV
import Gaussian.Perimeter.GaussGreenSmooth
import Gaussian.Perimeter.VariationBounds
import Gaussian.Calculus.Gradient.Continuity

/-!
# Gaussian BV variation of smooth compactly supported functions

For `C¹` compactly supported `g : ℝⁿ → ℝ`, the Gaussian BV variation satisfies
`gaussianVariation n g ≤ √n ∫ |∇g| dγ`, where `|∇g|` is the Euclidean norm `slopeNorm` of the
gradient (`gaussianVariation_le_of_contDiff_hasCompactSupport`). The proof applies the Gaussian
Gauss–Green identity to the field `g • φ`, which gives `∫ g div_γ φ dγ = -∫ ⟪∇g, φ⟫ dγ` for every
test field `φ`, and then Cauchy–Schwarz with `|φ(x)|₂ ≤ √n`. This is the estimate applied to
smooth approximations of indicators in the Gaussian coarea formula.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV
open Gaussian.RobustBorell

/-! ## Relating `gradient'` to `fderiv` (coordinate direction) -/

lemma gradient'_eq_fderiv_pi_single (g : Rn(n) → ℝ) (x : Rn(n))
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    gradient' g x i = fderiv ℝ g x (Pi.single i 1) := by
  simpa using (Gaussian.gradient'_apply_eq_fderiv_pi_single (n := n) g x hg i)

/-! ## Divergence of a scalar multiple -/

lemma divergence'_smul
    (g : Rn(n) → ℝ) (Φ : Rn(n) → Rn(n)) (x : Rn(n))
    (hg : DifferentiableAt ℝ g x) (hΦ : DifferentiableAt ℝ Φ x) :
    divergence' (n := n) (fun y => g y • Φ y) x =
      g x * divergence' (n := n) Φ x +
        ∑ i : Fin n, (fderiv ℝ g x (Pi.single i 1)) * (Φ x i) := by
  classical
  have hfderiv :
      fderiv ℝ (fun y => g y • Φ y) x =
        g x • fderiv ℝ Φ x + (fderiv ℝ g x).smulRight (Φ x) := by
    simpa using (fderiv_fun_smul (𝕜 := ℝ) (c := g) (f := Φ) hg hΦ)
  -- Evaluate at each basis vector and take coordinate `i`.
  have hterm :
      ∀ i : Fin n,
        ((fderiv ℝ (fun y => g y • Φ y) x) (Pi.single i 1)) i =
          g x * ((fderiv ℝ Φ x (Pi.single i 1)) i) + (fderiv ℝ g x (Pi.single i 1)) * (Φ x i) := by
    intro i
    have := congrArg (fun (L : (Rn(n) →L[ℝ] Rn(n))) => (L (Pi.single i 1)) i) hfderiv
    simpa [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply] using this
  have hmul :
      (∑ i : Fin n, g x * ((fderiv ℝ Φ x (Pi.single i 1)) i)) =
        g x * ∑ i : Fin n, ((fderiv ℝ Φ x (Pi.single i 1)) i) := by
    simp only [Finset.mul_sum]
  simp only [divergence', hterm, mul_comm, Finset.sum_add_distrib, hmul]

/-! ## The main smooth BV bound -/

/-- For `C¹` compactly supported `g`, the Gaussian BV variation is at most
`√n ∫ |∇g(x)|₂ dγ(x)`. -/
theorem gaussianVariation_le_of_contDiff_hasCompactSupport
    (g : Rn(n) → ℝ) (hg_c1 : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g) :
    gaussianVariation n g ≤
      ENNReal.ofReal
        (Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n) := by
  classical
  -- Bound each term in the `iSup` defining `gaussianVariation`.
  unfold gaussianVariation
  refine iSup_le ?_
  intro φ
  have hg : Differentiable ℝ g :=
    hg_c1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have hΦ : ContDiff ℝ 1 (fun x : Rn(n) => g x • φ.field x) := hg_c1.smul φ.contDiff'
  have hφ_cs : HasCompactSupport (φ.field) := φ.hasCompactSupport'
  have hΦ_cs : HasCompactSupport (fun x : Rn(n) => g x • φ.field x) :=
    (HasCompactSupport.smul_left (f := g) (f' := φ.field) hφ_cs)

  -- Apply Gauss–Green to the compactly supported field `g • φ`.
  have hGG :=
    Gaussian.BV.integral_divergence_eq_integral_inner (n := n) (Φ := fun x => g x • φ.field x)
      hΦ hΦ_cs

  -- Rewrite the divergence using `divergence'_smul`.
  have hdiv_ae :
      (fun x : Rn(n) => divergence' (n := n) (fun y => g y • φ.field y) x) =ᵐ[gaussianPi n]
        fun x =>
          g x * divergence' (n := n) φ.field x +
            ∑ i : Fin n, (gradient' g x i) * (φ.field x i) := by
    filter_upwards with x
    have hgx : DifferentiableAt ℝ g x := hg.differentiableAt
    have hφx : DifferentiableAt ℝ φ.field x :=
      (φ.contDiff'.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have h :=
      divergence'_smul (n := n) (g := g) (Φ := φ.field) x hgx hφx
    have hgrad : ∀ i : Fin n, fderiv ℝ g x (Pi.single i 1) = gradient' g x i := by
      intro i
      simp only [gradient'_eq_fderiv_pi_single (n := n) g x hgx i]
    simpa [hgrad, add_comm, add_left_comm, add_assoc, mul_assoc] using h

  have hdiv_int :
      ∫ x, divergence' (n := n) (fun y => g y • φ.field y) x ∂gaussianPi n =
        ∫ x, (g x * divergence' (n := n) φ.field x +
          ∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n := by
    exact MeasureTheory.integral_congr_ae hdiv_ae

  /- ### Compact support / integrability facts used repeatedly -/

  have hdiv_cs : HasCompactSupport (fun x : Rn(n) => divergence' (n := n) φ.field x) := by
    classical
    -- each coordinate derivative has compact support, and `divergence'` is a finite sum
    have hterm :
        ∀ i : Fin n,
          HasCompactSupport (fun x : Rn(n) => (fderiv ℝ φ.field x (Pi.single i 1)) i) := by
      intro i
      have hvec :
          HasCompactSupport (fun x : Rn(n) => fderiv ℝ φ.field x (Pi.single i 1)) :=
        hφ_cs.fderiv_apply (𝕜 := ℝ) (E := Rn(n)) (F := Rn(n)) (Pi.single i 1)
      simpa using (HasCompactSupport.pi_apply
        (F := fun x : Rn(n) => fderiv ℝ φ.field x (Pi.single i 1)) hvec i)
    have := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i x => (fderiv ℝ φ.field x (Pi.single i 1)) i) (by
        intro i hi
        simpa using hterm i)
    simpa [divergence'] using this

  have hdiv_cont : Continuous (fun x : Rn(n) => divergence' (n := n) φ.field x) := by
    classical
    refine continuous_finsetSum _ (fun i _ => ?_)
    have hfd_cont : Continuous (fun x : Rn(n) => fderiv ℝ φ.field x (Pi.single i 1)) :=
      (φ.contDiff'.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    exact (continuous_apply i).comp hfd_cont

  have hI1 : MeasureTheory.Integrable (fun x : Rn(n) => g x * divergence' (n := n) φ.field x) (gaussianPi n) := by
    have hcont : Continuous (fun x : Rn(n) => g x * divergence' (n := n) φ.field x) :=
      hg_c1.continuous.mul hdiv_cont
    have hcs : HasCompactSupport (fun x : Rn(n) => g x * divergence' (n := n) φ.field x) :=
      hg_cs.mul_right
    exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont

  have hI2 : MeasureTheory.Integrable (fun x : Rn(n) => ∑ i : Fin n, gradient' g x i * φ.field x i) (gaussianPi n) := by
    -- Compact support from `φ`, continuity from `ContDiff`.
    have hterm_cs : ∀ i : Fin n, HasCompactSupport (fun x : Rn(n) => gradient' g x i * φ.field x i) := by
      intro i
      have hφi_cs : HasCompactSupport (fun x : Rn(n) => φ.field x i) :=
        HasCompactSupport.pi_apply (F := φ.field) hφ_cs i
      exact HasCompactSupport.mul_left (f := fun x : Rn(n) => gradient' g x i) hφi_cs
    have hcs : HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, gradient' g x i * φ.field x i) := by
      have := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => gradient' g x i * φ.field x i) (by
          intro i hi
          simpa using hterm_cs i)
      simpa using this
    have hcont : Continuous (fun x : Rn(n) => ∑ i : Fin n, gradient' g x i * φ.field x i) := by
      classical
      refine continuous_finsetSum _ (fun i _ => ?_)
      have hfd_cont : Continuous (fun x : Rn(n) => fderiv ℝ g x (Pi.single i 1)) :=
        (hg_c1.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
      have hgi_cont : Continuous (fun x : Rn(n) => gradient' g x i) := by
        refine hfd_cont.congr ?_
        intro x
        have hgx : DifferentiableAt ℝ g x := hg.differentiableAt
        simp only [gradient'_eq_fderiv_pi_single (n := n) g x hgx i]
      exact (hgi_cont.mul ((continuous_apply i).comp φ.contDiff'.continuous))
    exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont

  have hmain :
      (∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n) =
        (∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n) -
          ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n := by
    have hGG' : (∫ x, divergence' (n := n) (fun y => g y • φ.field y) x ∂gaussianPi n) =
        ∫ x, (∑ i : Fin n, x i * (g x • φ.field x) i) ∂gaussianPi n := hGG
    have hinner :
        (fun x : Rn(n) => ∑ i : Fin n, x i * (g x • φ.field x) i) =
          fun x => ∑ i : Fin n, x i * (g x * φ.field x i) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    have hadd :
        (∫ x, (g x * divergence' (n := n) φ.field x +
          ∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n) =
          (∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n) +
            ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n :=
      MeasureTheory.integral_add (μ := gaussianPi n) hI1 hI2
    -- `∫ div(g•φ) = ∫ (g div φ + Σ ∂ᵢg φᵢ)` by `hdiv_int`, and `∫ div(g•φ) = ∫ Σ xᵢ g φᵢ` by
    -- Gauss–Green; solve for `∫ g div φ`.
    have : (∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n) +
          ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n =
        ∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n := by
      calc
        (∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n) +
              ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n
            = ∫ x, (g x * divergence' (n := n) φ.field x +
                ∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n := by
                simp only [hadd]
        _ = ∫ x, divergence' (n := n) (fun y => g y • φ.field y) x ∂gaussianPi n := by
              simp only [hdiv_int]
        _ = ∫ x, (∑ i : Fin n, x i * (g x • φ.field x) i) ∂gaussianPi n := hGG'
        _ = ∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n := by
              simp only [Pi.smul_apply, smul_eq_mul]
    linarith

  -- Bound `|∫ g div φ|` using Cauchy–Schwarz and `‖φ‖ ≤ 1`.
  have habs :
      |∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n| ≤
        Real.sqrt (n : ℝ) *
          (∫ x, (slopeNorm (n := n) x) * |g x| ∂gaussianPi n +
            ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n) := by
    have habs_sub :
        |(∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n) -
            ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n| ≤
          |∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n| +
            |∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n| := by
      simpa [sub_eq_add_neg, add_assoc] using
        (abs_add_le
          (∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n)
          (-(∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n)))
    have h1 :
        |∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n| ≤
          Real.sqrt (n : ℝ) * ∫ x, (slopeNorm (n := n) x) * |g x| ∂gaussianPi n := by
      have hint := MeasureTheory.abs_integral_le_integral_abs (μ := gaussianPi n)
        (f := fun x => (∑ i : Fin n, x i * (g x * φ.field x i)))
      refine hint.trans ?_
      -- pointwise bound via C-S in slopeNorm form and `slopeNorm(φ x) ≤ √n` (since `‖φ x‖ ≤ 1`).
      have hpoint :
          (fun x : Rn(n) => |∑ i : Fin n, x i * (g x * φ.field x i)|) ≤ᵐ[gaussianPi n]
            fun x => Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) := by
        filter_upwards with x
        have hn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hφ_slope :
            slopeNorm (n := n) (φ.field x) ≤ Real.sqrt (n : ℝ) := by
          calc
            slopeNorm (n := n) (φ.field x)
                ≤ Real.sqrt (n : ℝ) * ‖φ.field x‖ := slopeNorm_le_sqrt_mul_norm (n := n) (φ.field x)
            _ ≤ Real.sqrt (n : ℝ) * (1 : ℝ) := by
                  exact mul_le_mul_of_nonneg_left (φ.norm_le_one x) hn0
            _ = Real.sqrt (n : ℝ) := by simp
        have hcs := abs_sum_mul_le_slopeNorm_mul_slopeNorm (n := n) x (φ.field x)
        have hfac :
            (∑ i : Fin n, x i * (g x * φ.field x i)) =
              g x * ∑ i : Fin n, x i * φ.field x i := by
          simp only [mul_left_comm, Finset.mul_sum]
        have hfac_abs :
            |∑ i : Fin n, x i * (g x * φ.field x i)| =
              |g x| * |∑ i : Fin n, x i * φ.field x i| := by
          simp only [hfac, abs_mul]
        have hx0 : 0 ≤ slopeNorm (n := n) x := slopeNorm_nonneg (n := n) x
        have hg0 : 0 ≤ |g x| := abs_nonneg _
        calc
          |∑ i : Fin n, x i * (g x * φ.field x i)|
              = |g x| * |∑ i : Fin n, x i * φ.field x i| := hfac_abs
          _ ≤ |g x| * (slopeNorm (n := n) x * slopeNorm (n := n) (φ.field x)) := by
                exact mul_le_mul_of_nonneg_left hcs hg0
          _ ≤ |g x| * (slopeNorm (n := n) x * Real.sqrt (n : ℝ)) := by
                have hinner :
                    slopeNorm (n := n) x * slopeNorm (n := n) (φ.field x) ≤
                      slopeNorm (n := n) x * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hφ_slope hx0
                exact mul_le_mul_of_nonneg_left hinner hg0
          _ = Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) := by ring_nf
      have hf :
          MeasureTheory.Integrable (fun x : Rn(n) => ∑ i : Fin n, x i * (g x * φ.field x i))
            (gaussianPi n) := by
        have hterm_cs : ∀ i : Fin n,
            HasCompactSupport (fun x : Rn(n) => x i * (g x * φ.field x i)) := by
          intro i
          have hgi_cs : HasCompactSupport (fun x : Rn(n) => g x * φ.field x i) := by
            have hφi_cont : Continuous (fun x : Rn(n) => φ.field x i) :=
              (continuous_apply i).comp φ.contDiff'.continuous
            have hφi_cs : HasCompactSupport (fun x : Rn(n) => φ.field x i) :=
              HasCompactSupport.pi_apply (F := φ.field) hφ_cs i
            exact HasCompactSupport.mul_left (f := g) hφi_cs
          exact HasCompactSupport.mul_left (f := fun x : Rn(n) => x i) hgi_cs
        have hcs :
            HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, x i * (g x * φ.field x i)) := by
          have := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun i x => x i * (g x * φ.field x i)) (by
              intro i hi
              simpa using hterm_cs i)
          simpa using this
        have hcont :
            Continuous (fun x : Rn(n) => ∑ i : Fin n, x i * (g x * φ.field x i)) := by
          classical
          refine continuous_finsetSum _ (fun i _ => ?_)
          exact (continuous_apply i).mul (hg_c1.continuous.mul ((continuous_apply i).comp φ.contDiff'.continuous))
        exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont
      have hg :
          MeasureTheory.Integrable (fun x : Rn(n) => Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|))
            (gaussianPi n) := by
        have hcs :
            HasCompactSupport (fun x : Rn(n) => Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|)) := by
          have hcs' : HasCompactSupport (fun x : Rn(n) => slopeNorm (n := n) x * |g x|) := by
            have habs_cs : HasCompactSupport (fun x : Rn(n) => |g x|) := by
              rw [hasCompactSupport_iff_eventuallyEq] at hg_cs ⊢
              refine hg_cs.mono ?_
              intro x hx
              simp only [hx, Pi.zero_apply, abs_zero]
            exact HasCompactSupport.mul_left (f := fun x : Rn(n) => slopeNorm (n := n) x) habs_cs
          have hmul_fun :
              ((fun _ : Rn(n) => Real.sqrt (n : ℝ)) *
                  fun x : Rn(n) => slopeNorm (n := n) x * |g x|) =
                fun x : Rn(n) => Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) := by
            funext x
            simp [Pi.mul_apply]
          simpa [hmul_fun] using
            (HasCompactSupport.mul_left (f := fun _ : Rn(n) => Real.sqrt (n : ℝ)) hcs')
        have hcont :
            Continuous (fun x : Rn(n) => Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|)) := by
          have : Continuous fun x : Rn(n) => slopeNorm (n := n) x * |g x| :=
            (continuous_slopeNorm (n := n)).mul (hg_c1.continuous.abs)
          have hmul_fun :
              ((fun _ : Rn(n) => Real.sqrt (n : ℝ)) *
                  fun x : Rn(n) => slopeNorm (n := n) x * |g x|) =
                fun x : Rn(n) => Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) := by
            funext x
            simp [Pi.mul_apply]
          rw [← hmul_fun]
          exact continuous_const.mul this
        exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont
      have hmono :
          (∫ x, |∑ i : Fin n, x i * (g x * φ.field x i)| ∂gaussianPi n) ≤
            ∫ x, Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) ∂gaussianPi n := by
        refine MeasureTheory.integral_mono_ae hf.abs hg ?_
        exact hpoint
      have hconst :
          (∫ x, Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) ∂gaussianPi n) =
            Real.sqrt (n : ℝ) * ∫ x, (slopeNorm (n := n) x * |g x|) ∂gaussianPi n := by
        simpa [mul_assoc] using
          (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := Real.sqrt (n : ℝ))
            (f := fun x : Rn(n) => (slopeNorm (n := n) x * |g x|)))
      calc
        (∫ x, |∑ i : Fin n, x i * (g x * φ.field x i)| ∂gaussianPi n)
            ≤ ∫ x, Real.sqrt (n : ℝ) * (slopeNorm (n := n) x * |g x|) ∂gaussianPi n := hmono
        _ = Real.sqrt (n : ℝ) * ∫ x, (slopeNorm (n := n) x * |g x|) ∂gaussianPi n := hconst
    have h2 :
        |∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n| ≤
          Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n := by
      have hint := MeasureTheory.abs_integral_le_integral_abs (μ := gaussianPi n)
        (f := fun x => (∑ i : Fin n, gradient' g x i * φ.field x i))
      refine hint.trans ?_
      have hpoint :
          (fun x : Rn(n) => |∑ i : Fin n, gradient' g x i * φ.field x i|) ≤ᵐ[gaussianPi n]
            fun x => Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i) := by
        filter_upwards with x
        have hn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hφ_slope : slopeNorm (n := n) (φ.field x) ≤ Real.sqrt (n : ℝ) := by
          calc
            slopeNorm (n := n) (φ.field x)
                ≤ Real.sqrt (n : ℝ) * ‖φ.field x‖ := slopeNorm_le_sqrt_mul_norm (n := n) (φ.field x)
            _ ≤ Real.sqrt (n : ℝ) * (1 : ℝ) := by
                  exact mul_le_mul_of_nonneg_left (φ.norm_le_one x) hn0
            _ = Real.sqrt (n : ℝ) := by simp
        have hcs :=
          abs_sum_mul_le_slopeNorm_mul_slopeNorm (n := n) (fun i => gradient' g x i) (φ.field x)
        have hgrad0 : 0 ≤ slopeNorm (n := n) (fun i : Fin n => gradient' g x i) :=
          slopeNorm_nonneg (n := n) (fun i : Fin n => gradient' g x i)
        calc
          |∑ i : Fin n, (fun i => gradient' g x i) i * φ.field x i|
              ≤ slopeNorm (n := n) (fun i => gradient' g x i) * slopeNorm (n := n) (φ.field x) := hcs
          _ ≤ slopeNorm (n := n) (fun i => gradient' g x i) * Real.sqrt (n : ℝ) := by
                exact mul_le_mul_of_nonneg_left hφ_slope hgrad0
          _ = Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i) := by ring_nf
      have hf :
          MeasureTheory.Integrable (fun x : Rn(n) => ∑ i : Fin n, gradient' g x i * φ.field x i)
            (gaussianPi n) := hI2
      have hg :
          MeasureTheory.Integrable (fun x : Rn(n) => Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i))
            (gaussianPi n) := by
        -- compact support of `√n |∇g|`, from that of `g`
        have hcs :
            HasCompactSupport (fun x : Rn(n) => Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i)) := by
          have hfd_cs : HasCompactSupport (fderiv ℝ g) := hg_cs.fderiv ℝ
          have hgi_cs : ∀ i : Fin n, HasCompactSupport (fun x : Rn(n) => gradient' g x i) := by
            intro i
            have hfd_apply_cs :
                HasCompactSupport (fun x : Rn(n) => fderiv ℝ g x (Pi.single i 1)) :=
              hg_cs.fderiv_apply (𝕜 := ℝ) (E := Rn(n)) (F := ℝ) (Pi.single i 1)
            have hdiff : Differentiable ℝ g := hg
            have hEq :
                (fun x : Rn(n) => gradient' g x i) = fun x => fderiv ℝ g x (Pi.single i 1) := by
              funext x
              simp only [gradient'_eq_fderiv_pi_single (n := n) g x (hdiff.differentiableAt) i]
            simpa [hEq] using hfd_apply_cs
          have hsq_cs : ∀ i : Fin n, HasCompactSupport (fun x : Rn(n) => (gradient' g x i) ^ 2) := by
            intro i
            have := (hgi_cs i)
            rw [hasCompactSupport_iff_eventuallyEq] at this ⊢
            refine this.mono ?_
            intro x hx
            simp only [hx, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have hsum_cs :
              HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, (gradient' g x i) ^ 2) := by
            have := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i x => (gradient' g x i) ^ 2) (by
                intro i hi
                simpa using hsq_cs i)
            simpa using this
          have hslope_cs : HasCompactSupport (fun x : Rn(n) => slopeNorm (n := n) (fun i => gradient' g x i)) := by
            rw [hasCompactSupport_iff_eventuallyEq] at hsum_cs ⊢
            refine hsum_cs.mono ?_
            intro x hx
            simp only [slopeNorm, hx, Pi.zero_apply, sqrt_zero]
          have hmul_fun :
              ((fun _ : Rn(n) => Real.sqrt (n : ℝ)) *
                  fun x : Rn(n) => slopeNorm (n := n) (fun i => gradient' g x i)) =
                fun x : Rn(n) => Real.sqrt (n : ℝ) *
                  slopeNorm (n := n) (fun i => gradient' g x i) := by
            funext x
            simp [Pi.mul_apply]
          simpa [hmul_fun] using
            (HasCompactSupport.mul_left (f := fun _ : Rn(n) => Real.sqrt (n : ℝ)) hslope_cs)
        have hcont :
            Continuous (fun x : Rn(n) => Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i)) := by
          have hgrad_cont : Continuous (fun x : Rn(n) => (fun i : Fin n => gradient' g x i)) := by
            refine continuous_pi ?_
            intro i
            exact continuous_gradient_component_of_contDiff_one (n := n) g hg_c1 i
          have hslope_cont :
              Continuous (fun x : Rn(n) => slopeNorm (n := n) (fun i : Fin n => gradient' g x i)) :=
            continuous_slopeNorm_comp (n := n)
              (f := fun x : Rn(n) => fun i : Fin n => gradient' g x i) hgrad_cont
          have hmul_fun :
              ((fun _ : Rn(n) => Real.sqrt (n : ℝ)) *
                  fun x : Rn(n) => slopeNorm (n := n) (fun i : Fin n => gradient' g x i)) =
                fun x : Rn(n) => Real.sqrt (n : ℝ) *
                  slopeNorm (n := n) (fun i : Fin n => gradient' g x i) := by
            funext x
            simp [Pi.mul_apply]
          rw [← hmul_fun]
          exact continuous_const.mul hslope_cont
        exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont
      have hmono :
          (∫ x, |∑ i : Fin n, gradient' g x i * φ.field x i| ∂gaussianPi n) ≤
            ∫ x, Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n := by
        refine MeasureTheory.integral_mono_ae hf.abs hg ?_
        exact hpoint
      have hconst :
          (∫ x, Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n) =
            Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n := by
        simpa [mul_assoc] using
          (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := Real.sqrt (n : ℝ))
            (f := fun x : Rn(n) => slopeNorm (n := n) (fun i => gradient' g x i)))
      calc
        (∫ x, |∑ i : Fin n, gradient' g x i * φ.field x i| ∂gaussianPi n)
            ≤ ∫ x, Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n := hmono
        _ = Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n := hconst

    have : |∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n| ≤
        |∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n| +
          |∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n| := by
      simpa [hmain] using habs_sub
    nlinarith [this, h1, h2]

  -- Identify the Gaussian-divergence pairing using the Gauss–Green identity (`hmain`).
  have hI3 :
      MeasureTheory.Integrable
          (fun x : Rn(n) => g x * (∑ i : Fin n, x i * φ.field x i)) (gaussianPi n) := by
    have hinner_cont : Continuous (fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) := by
      classical
      refine continuous_finsetSum _ (fun i _ => ?_)
      exact (continuous_apply i).mul ((continuous_apply i).comp φ.contDiff'.continuous)
    have hcont : Continuous (fun x : Rn(n) => g x * (∑ i : Fin n, x i * φ.field x i)) :=
      hg_c1.continuous.mul hinner_cont
    have hinner_cs : HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) := by
      classical
      refine Gaussian.BV.HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => x i * φ.field x i) ?_
      intro i _hi
      have hφi_cs : HasCompactSupport (fun x : Rn(n) => φ.field x i) :=
        Gaussian.BV.HasCompactSupport.pi_apply (F := φ.field) hφ_cs i
      exact HasCompactSupport.mul_left (f := fun x : Rn(n) => x i) hφi_cs
    have hcs : HasCompactSupport (fun x : Rn(n) => g x * (∑ i : Fin n, x i * φ.field x i)) :=
      hg_cs.mul_right
    exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont

  have hinner_int :
      (∫ x, g x * (∑ i : Fin n, x i * φ.field x i) ∂gaussianPi n) =
        ∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    classical
    calc
      g x * (∑ i : Fin n, x i * φ.field x i)
          = ∑ i : Fin n, g x * (x i * φ.field x i) := by
              simp only [Finset.mul_sum]
      _ = ∑ i : Fin n, x i * (g x * φ.field x i) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            ring_nf

  have hkey :
      (∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) =
        -∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n := by
    have hsub :
        (∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n) =
          (∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n) -
            ∫ x, g x * (∑ i : Fin n, x i * φ.field x i) ∂gaussianPi n := by
      simpa [gaussianDivergence, mul_sub] using
        (MeasureTheory.integral_sub (μ := gaussianPi n)
          (f := fun x => g x * divergence' (n := n) φ.field x)
          (g := fun x => g x * (∑ i : Fin n, x i * φ.field x i)) hI1 hI3)
    -- Use `hmain` (for `∫ g*div φ`) and cancel the inner-product term.
    calc
      (∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n)
          = (∫ x, g x * divergence' (n := n) φ.field x ∂gaussianPi n) -
              ∫ x, g x * (∑ i : Fin n, x i * φ.field x i) ∂gaussianPi n := hsub
      _ = ((∫ x, (∑ i : Fin n, x i * (g x * φ.field x i)) ∂gaussianPi n) -
              ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n) -
              ∫ x, g x * (∑ i : Fin n, x i * φ.field x i) ∂gaussianPi n := by
            simp only [hmain]
      _ = ((∫ x, g x * (∑ i : Fin n, x i * φ.field x i) ∂gaussianPi n) -
              ∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n) -
              ∫ x, g x * (∑ i : Fin n, x i * φ.field x i) ∂gaussianPi n := by
            simp only [hinner_int, sub_sub_cancel_left]
      _ = -∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n := by
            ring

  -- Bound the gradient pairing using Cauchy–Schwarz and `‖φ‖ ≤ 1`.
  have hgrad_bound :
      |∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n| ≤
        Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i : Fin n => gradient' g x i) ∂gaussianPi n := by
    have habs :=
      MeasureTheory.abs_integral_le_integral_abs (μ := gaussianPi n)
        (f := fun x : Rn(n) => ∑ i : Fin n, gradient' g x i * φ.field x i)
    refine habs.trans ?_
    -- Pointwise: `|⟪∇g, φ⟫| ≤ ‖∇g‖₂ * ‖φ‖₂ ≤ ‖∇g‖₂ * √n` (since `‖φ‖∞ ≤ 1`).
    have hpoint :
        (fun x : Rn(n) => |∑ i : Fin n, gradient' g x i * φ.field x i|) ≤ᵐ[gaussianPi n]
          fun x =>
            Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i : Fin n => gradient' g x i) := by
      filter_upwards with x
      have hφ_slope :
          slopeNorm (n := n) (φ.field x) ≤ Real.sqrt (n : ℝ) := by
        calc
          slopeNorm (n := n) (φ.field x)
              ≤ Real.sqrt (n : ℝ) * ‖φ.field x‖ := slopeNorm_le_sqrt_mul_norm (n := n) (φ.field x)
          _ ≤ Real.sqrt (n : ℝ) * 1 := by
                gcongr
                exact φ.norm_le_one x
          _ = Real.sqrt (n : ℝ) := by simp
      have hcs :=
        abs_sum_mul_le_slopeNorm_mul_slopeNorm (n := n)
          (fun i : Fin n => gradient' g x i) (φ.field x)
      have hgrad0 :
          0 ≤ slopeNorm (n := n) (fun i : Fin n => gradient' g x i) :=
        slopeNorm_nonneg (n := n) (fun i : Fin n => gradient' g x i)
      calc
        |∑ i : Fin n, (fun i => gradient' g x i) i * φ.field x i|
            ≤ slopeNorm (n := n) (fun i => gradient' g x i) * slopeNorm (n := n) (φ.field x) := hcs
        _ ≤ slopeNorm (n := n) (fun i => gradient' g x i) * Real.sqrt (n : ℝ) := by
              exact mul_le_mul_of_nonneg_left hφ_slope hgrad0
        _ = Real.sqrt (n : ℝ) * slopeNorm (n := n) (fun i => gradient' g x i) := by ring_nf

    have hRhsInt :
        MeasureTheory.Integrable
            (fun x : Rn(n) => Real.sqrt (n : ℝ) *
              slopeNorm (n := n) (fun i : Fin n => gradient' g x i)) (gaussianPi n) := by
      -- Integrable by compact support: `g` has compact support, so `∇g` does too.
      have hgrad_cont : Continuous (fun x : Rn(n) => (fun i : Fin n => gradient' g x i)) := by
        refine continuous_pi ?_
        intro i
        exact continuous_gradient_component_of_contDiff_one (n := n) g hg_c1 i
      have hslope_cont :
          Continuous (fun x : Rn(n) => slopeNorm (n := n) (fun i : Fin n => gradient' g x i)) :=
        continuous_slopeNorm_comp (n := n)
          (f := fun x : Rn(n) => fun i : Fin n => gradient' g x i) hgrad_cont
      have hcont :
          Continuous (fun x : Rn(n) => Real.sqrt (n : ℝ) *
              slopeNorm (n := n) (fun i : Fin n => gradient' g x i)) :=
        continuous_const.mul hslope_cont
      have hcs :
          HasCompactSupport (fun x : Rn(n) => Real.sqrt (n : ℝ) *
              slopeNorm (n := n) (fun i : Fin n => gradient' g x i)) := by
        have hgi_cs : ∀ i : Fin n, HasCompactSupport (fun x : Rn(n) => gradient' g x i) := by
          intro i
          have hfd_apply_cs :
              HasCompactSupport (fun x : Rn(n) => fderiv ℝ g x (Pi.single i 1)) :=
            hg_cs.fderiv_apply (𝕜 := ℝ) (E := Rn(n)) (F := ℝ) (Pi.single i 1)
          have hEq :
              (fun x : Rn(n) => gradient' g x i) = fun x => fderiv ℝ g x (Pi.single i 1) := by
            funext x
            simp only [gradient'_eq_fderiv_pi_single (n := n) g x (hg.differentiableAt) i]
          simpa [hEq] using hfd_apply_cs
        have hsq_cs :
            ∀ i : Fin n, HasCompactSupport (fun x : Rn(n) => (gradient' g x i) ^ 2) := by
          intro i
          have hgi_cs_i : HasCompactSupport (fun x : Rn(n) => gradient' g x i) := hgi_cs i
          rw [hasCompactSupport_iff_eventuallyEq] at hgi_cs_i ⊢
          refine hgi_cs_i.mono ?_
          intro x hx
          simp only [hx, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hsum_cs :
            HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, (gradient' g x i) ^ 2) := by
          classical
          have := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun i x => (gradient' g x i) ^ 2) (by
              intro i hi
              simpa using hsq_cs i)
          simpa using this
        have hslope_cs :
            HasCompactSupport (fun x : Rn(n) => slopeNorm (n := n) (fun i => gradient' g x i)) := by
          rw [hasCompactSupport_iff_eventuallyEq] at hsum_cs ⊢
          refine hsum_cs.mono ?_
          intro x hx
          simp only [slopeNorm, hx, Pi.zero_apply, sqrt_zero]
        have hmul_fun :
            ((fun _ : Rn(n) => Real.sqrt (n : ℝ)) *
                fun x : Rn(n) => slopeNorm (n := n) (fun i => gradient' g x i)) =
              fun x : Rn(n) => Real.sqrt (n : ℝ) *
                slopeNorm (n := n) (fun i => gradient' g x i) := by
          funext x
          simp [Pi.mul_apply]
        simpa [hmul_fun] using
          (HasCompactSupport.mul_left (f := fun _ : Rn(n) => Real.sqrt (n : ℝ)) hslope_cs)
      exact integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont

    have hmono :
        (∫ x, |∑ i : Fin n, gradient' g x i * φ.field x i| ∂gaussianPi n) ≤
          ∫ x, Real.sqrt (n : ℝ) *
              slopeNorm (n := n) (fun i : Fin n => gradient' g x i) ∂gaussianPi n := by
      refine MeasureTheory.integral_mono_ae hI2.abs hRhsInt ?_
      exact hpoint
    have hconst :
        (∫ x, Real.sqrt (n : ℝ) *
              slopeNorm (n := n) (fun i : Fin n => gradient' g x i) ∂gaussianPi n) =
          Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i : Fin n => gradient' g x i) ∂gaussianPi n := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := Real.sqrt (n : ℝ))
          (f := fun x : Rn(n) => slopeNorm (n := n) (fun i : Fin n => gradient' g x i)))
    exact hmono.trans_eq hconst

  have habsGD :
      |∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n| ≤
        Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n := by
    calc
      |∫ x, g x * gaussianDivergence (n := n) φ.field x ∂gaussianPi n|
          = |-(∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n)| := by
              simp only [hkey, abs_neg]
      _ = |∫ x, (∑ i : Fin n, gradient' g x i * φ.field x i) ∂gaussianPi n| := by simp
      _ ≤ Real.sqrt (n : ℝ) * ∫ x, slopeNorm (n := n) (fun i => gradient' g x i) ∂gaussianPi n :=
            hgrad_bound

  exact ENNReal.ofReal_le_ofReal habsGD

end BV

end

end Gaussian
