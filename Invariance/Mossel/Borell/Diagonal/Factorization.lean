import Invariance.Mossel.Borell.Diagonal.MarkovImage

/-!
# Diagonal bivariate Gaussian factorization

This file proves the conditional-expectation identity behind the diagonal case of Corollary 5.2
of Mossel, *Gaussian bounds for noise correlation of functions*. A product of coordinatewise
bivariate Gaussians with correlations `θ i` is the pushforward of two independent standard
Gaussian vectors by the coordinatewise coupling, and its product stability is therefore

`E[f(X) (U_θ g)(X)]`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- Product of coordinatewise bivariate Gaussians with varying diagonal correlations. -/
def diagonalBivariateGaussianPi (n : ℕ) (θ : Fin n → ℝ) :
    Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun i : Fin n => Gaussian.bivariateGaussian (θ i))

/-- Product stability for a diagonal Gaussian pair with coordinate correlations `θ i`. -/
def diagonalGaussianProductStability (n : ℕ) (θ : Fin n → ℝ)
    (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ xy : Fin n → ℝ × ℝ,
    f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂(diagonalBivariateGaussianPi n θ)

/-- Coordinatewise pair coupling producing the diagonal bivariate Gaussian law. -/
def diagonalGaussianPairCoupling (θ : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ × ℝ) :=
  fun xz i => (xz.1 i, θ i * xz.1 i + Real.sqrt (1 - θ i ^ 2) * xz.2 i)

/-- The coordinatewise pair coupling is measurable. -/
lemma measurable_diagonalGaussianPairCoupling (θ : Fin n → ℝ) :
    Measurable (diagonalGaussianPairCoupling (n := n) θ) := by
  refine Measurable.of_eval fun i => ?_
  exact Measurable.prodMk
    ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))

/--
The product of two independent standard Gaussian vectors, pushed forward by
the coordinatewise pair coupling, is the diagonal bivariate Gaussian product.
-/
lemma gaussianPi_prod_map_diagonalGaussianPairCoupling (θ : Fin n → ℝ) :
    ((μg).prod μg).map (diagonalGaussianPairCoupling (n := n) θ) =
      diagonalBivariateGaussianPi n θ := by
  classical
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let μpair : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => γ.prod γ)
  have hE :
      MeasurePreserving E μpair ((μg).prod μg) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ : Fin n => γ) (fun _ : Fin n => γ)
  let C : (i : Fin n) → ℝ × ℝ → ℝ × ℝ := fun i => Gaussian.gaussianCoupling (θ i)
  let Cpi : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun p i => C i (p i)
  have hC_eq : ∀ i : Fin n,
      C i = fun p : ℝ × ℝ => (p.1, θ i * p.1 + Real.sqrt (1 - θ i ^ 2) * p.2) := by
    intro i
    funext p
    rcases p with ⟨z₁, z₂⟩
    simp [C, Gaussian.gaussianCoupling]
  have hC_meas : ∀ i : Fin n, AEMeasurable (C i) (γ.prod γ) := by
    intro i
    have hmeas : Measurable (C i) := (Gaussian.gaussianCoupling (θ i)).continuous.measurable
    exact hmeas.aemeasurable
  have hCpi_meas : Measurable Cpi := by
    refine Measurable.of_eval fun i => ?_
    have hmeas : Measurable (C i) := (Gaussian.gaussianCoupling (θ i)).continuous.measurable
    exact hmeas.comp (measurable_pi_apply i)
  have hfactor :
      diagonalGaussianPairCoupling (n := n) θ = Cpi ∘ E.symm := by
    ext xz i <;> rcases xz with ⟨x, z⟩ <;>
      simp [E, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        diagonalGaussianPairCoupling, Cpi, C, Gaussian.gaussianCoupling]
  calc
    ((μg).prod μg).map (diagonalGaussianPairCoupling (n := n) θ)
        = ((μg).prod μg).map (Cpi ∘ E.symm) := by simp [hfactor]
    _ = ((((μg).prod μg).map E.symm).map Cpi) := by
          rw [Measure.map_map hCpi_meas E.symm.measurable]
    _ = μpair.map Cpi := by
          have hEsymm : MeasurePreserving E.symm ((μg).prod μg) μpair := by
            simpa using (hE.symm E)
          simp [hEsymm.map_eq]
    _ = Measure.pi (fun i : Fin n => (γ.prod γ).map (C i)) := by
          rw [Measure.pi_map_pi hC_meas]
    _ = diagonalBivariateGaussianPi n θ := by
          simp [diagonalBivariateGaussianPi, C, Gaussian.bivariateGaussian, γ]

/--
Diagonal product stability equals the Gaussian mean of `f` times the diagonal
noise image of `g`.
-/
theorem diagonalGaussianProductStability_eq_mean_mul_diagonalNoise
    (θ : Fin n → ℝ) (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    diagonalGaussianProductStability n θ f g =
      gaussianMean n (fun x => f x * diagonalGaussianNoiseOp n θ g x) := by
  classical
  let T := diagonalGaussianPairCoupling (n := n) θ
  let H : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => f (fun i => (xy i).1) * g (fun i => (xy i).2)
  let K : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun xz => f xz.1 * g (diagonalGaussianCouplingVec (n := n) θ xz)
  have hT_meas : Measurable T := measurable_diagonalGaussianPairCoupling (n := n) θ
  have hK_meas : Measurable K := by
    have hfst : Measurable fun xz : (Fin n → ℝ) × (Fin n → ℝ) => xz.1 := measurable_fst
    have hdiag : Measurable fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
        diagonalGaussianCouplingVec (n := n) θ xz :=
      measurable_diagonalGaussianCouplingVec (n := n) θ
    exact (hf_meas.comp hfst).mul (hg_meas.comp hdiag)
  have hK_int : Integrable K ((μg).prod μg) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun xz => ?_
    have hf := hf_range xz.1
    have hg := hg_range (diagonalGaussianCouplingVec (n := n) θ xz)
    have hprod_le_one : f xz.1 * g (diagonalGaussianCouplingVec (n := n) θ xz) ≤ (1 : ℝ) :=
      by simpa using mul_le_mul hf.2 hg.2 hg.1 (by norm_num : (0 : ℝ) ≤ 1)
    have hnonneg : 0 ≤ f xz.1 * g (diagonalGaussianCouplingVec (n := n) θ xz) :=
      mul_nonneg hf.1 hg.1
    have habs :
        |f xz.1 * g (diagonalGaussianCouplingVec (n := n) θ xz)| ≤ (1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hf.1, abs_of_nonneg hg.1]
      exact hprod_le_one
    simpa [K, Real.norm_eq_abs] using habs
  have hmap :
      diagonalGaussianProductStability n θ f g =
        ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), K xz ∂((μg).prod μg) := by
    have hpush := gaussianPi_prod_map_diagonalGaussianPairCoupling (n := n) θ
    have hH_map :
        (∫ xy : Fin n → ℝ × ℝ, H xy ∂((μg).prod μg).map T)
          = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), H (T xz) ∂((μg).prod μg) := by
      exact integral_map hT_meas.aemeasurable (by
        have hH_meas : Measurable H := by
          have hfst : Measurable fun xy : Fin n → ℝ × ℝ => (fun i => (xy i).1) :=
            Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
          have hsnd : Measurable fun xy : Fin n → ℝ × ℝ => (fun i => (xy i).2) :=
            Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
          exact (hf_meas.comp hfst).mul (hg_meas.comp hsnd)
        exact hH_meas.aestronglyMeasurable)
    calc
      diagonalGaussianProductStability n θ f g
          = ∫ xy : Fin n → ℝ × ℝ, H xy ∂(diagonalBivariateGaussianPi n θ) := by
              rfl
      _ = ∫ xy : Fin n → ℝ × ℝ, H xy ∂(((μg).prod μg).map T) := by
              rw [hpush]
      _ = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), H (T xz) ∂((μg).prod μg) := hH_map
      _ = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), K xz ∂((μg).prod μg) := by
              rfl
  have hfubini :
      (∫ xz : (Fin n → ℝ) × (Fin n → ℝ), K xz ∂((μg).prod μg))
        = ∫ x : Fin n → ℝ,
            ∫ z : Fin n → ℝ,
              f x * g (diagonalGaussianCouplingVec (n := n) θ (x, z)) ∂μg ∂μg := by
    simpa [K, integral_prod, Function.uncurry] using
      (integral_prod (μ := μg) (ν := μg) (f := fun xz => K xz) hK_int)
  have hinner :
      (∫ x : Fin n → ℝ,
          ∫ z : Fin n → ℝ,
            f x * g (diagonalGaussianCouplingVec (n := n) θ (x, z)) ∂μg ∂μg)
        = gaussianMean n (fun x => f x * diagonalGaussianNoiseOp n θ g x) := by
    congr 1
    ext x
    change (∫ z : Fin n → ℝ,
        f x * g (diagonalGaussianCouplingVec (n := n) θ (x, z)) ∂μg) =
      f x * (∫ z : Fin n → ℝ,
        g (fun i => θ i * x i + Real.sqrt (1 - θ i ^ 2) * z i) ∂μg)
    rw [integral_const_mul]
    rfl
  exact hmap.trans (hfubini.trans hinner)

end

end Invariance.Mossel
