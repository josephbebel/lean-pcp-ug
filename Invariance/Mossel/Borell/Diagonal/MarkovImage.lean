import Invariance.Mossel.Borell.Extended
import Gaussian.Linear.Combination
import Gaussian.NoiseOp.MeasurePreserving

/-!
# Diagonal Gaussian Markov images for Mossel's extended Borell corollary

In the proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*,
after the singular value decomposition (SVD) of the cross-covariance the remaining auxiliary
operator is a diagonal Gaussian Markov operator `U_J`. This file defines that operator directly:
coordinate `i` uses its own correlation parameter `θ i`, and the operator preserves
measurability, `[0,1]`-valuedness, and Gaussian mean.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- Coordinatewise Gaussian coupling `(x,z) ↦ (θᵢ xᵢ + sqrt(1-θᵢ²) zᵢ)_i`. -/
def diagonalGaussianCouplingVec (θ : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
  fun xz i => θ i * xz.1 i + Real.sqrt (1 - θ i ^ 2) * xz.2 i

/--
Diagonal Gaussian noise operator
`(U_θ f)(x) = E_z[f((θᵢ xᵢ + √(1-θᵢ²) zᵢ)ᵢ)]` with `z` standard Gaussian. This is the paper's
post-diagonalization Markov operator `U_J`, before it is composed with the common scalar `U_ρ`.
-/
def diagonalGaussianNoiseOp (n : ℕ) (θ : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  let γn := gaussianPi n
  ∫ z : Fin n → ℝ, f (fun i => θ i * x i + Real.sqrt (1 - θ i ^ 2) * z i) ∂γn

/-- The diagonal Gaussian coupling map is measurable. -/
lemma measurable_diagonalGaussianCouplingVec (θ : Fin n → ℝ) :
    Measurable (diagonalGaussianCouplingVec (n := n) θ) :=
  Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i |>.comp measurable_fst)).add
      (measurable_const.mul (measurable_pi_apply i |>.comp measurable_snd))

/-- The diagonal Gaussian noise operator is strongly measurable in the base point. -/
lemma stronglyMeasurable_diagonalGaussianNoiseOp
    (n : ℕ) (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) : StronglyMeasurable (diagonalGaussianNoiseOp n θ f) := by
  unfold diagonalGaussianNoiseOp
  let γn := gaussianPi n
  let T : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun xz i => θ i * xz.1 i + Real.sqrt (1 - θ i ^ 2) * xz.2 i
  have hT_cont : Continuous T := by
    apply continuous_pi
    intro i
    exact ((continuous_const.mul (continuous_apply i |>.comp continuous_fst)).add
      (continuous_const.mul (continuous_apply i |>.comp continuous_snd)))
  exact (hf.stronglyMeasurable.comp_measurable hT_cont.measurable).integral_prod_right'
    (ν := γn)

/-- The diagonal Gaussian noise operator preserves `[0,1]`-valued functions. -/
lemma diagonalGaussianNoiseOp_mem_Icc01
    (n : ℕ) (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Fin n → ℝ) :
    0 ≤ diagonalGaussianNoiseOp n θ f x ∧ diagonalGaussianNoiseOp n θ f x ≤ 1 := by
  unfold diagonalGaussianNoiseOp
  constructor
  · apply integral_nonneg
    intro z
    exact (hf _).1
  · have h1 :
        ∫ z : Fin n → ℝ,
            f (fun i => θ i * x i + Real.sqrt (1 - θ i ^ 2) * z i) ∂(gaussianPi n)
          ≤ ∫ _z : Fin n → ℝ, (1 : ℝ) ∂(gaussianPi n) := by
      refine integral_mono_of_nonneg ?_ (integrable_const 1) ?_
      · exact Filter.Eventually.of_forall fun z => (hf _).1
      · exact Filter.Eventually.of_forall fun z => (hf _).2
    have h2 : (∫ _z : Fin n → ℝ, (1 : ℝ) ∂(gaussianPi n)) = 1 := by
      rw [integral_const]
      simp
    exact h1.trans_eq h2

/--
The coordinatewise diagonal coupling preserves the standard Gaussian product
measure whenever every coordinate coefficient has square at most one.
-/
lemma gaussianPi_prod_map_diagonalGaussianCouplingVec
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ^ 2 ≤ 1) :
    ((μg).prod μg).map (diagonalGaussianCouplingVec (n := n) θ) = μg := by
  classical
  let γ := ProbabilityTheory.gaussianReal 0 1
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let μpair : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => γ.prod γ)
  have hE :
      MeasurePreserving E μpair ((μg).prod μg) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ : Fin n => γ) (fun _ : Fin n => γ)
  let L : (i : Fin n) → ℝ × ℝ → ℝ :=
    fun i xz => θ i * xz.1 + Real.sqrt (1 - θ i ^ 2) * xz.2
  have hL : ∀ i : Fin n, (γ.prod γ).map (L i) = γ := by
    intro i
    simpa [L] using Gaussian.gaussianReal_linear_combination (θ i) (hθ i)
  let Lpi : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xz i => L i (xz i)
  have hLpi_meas : Measurable Lpi :=
    Measurable.of_eval fun i =>
      ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd) |>.comp (measurable_pi_apply i))
  have hfactor :
      diagonalGaussianCouplingVec (n := n) θ = Lpi ∘ E.symm := by
    ext xz i
    rcases xz with ⟨x, z⟩
    rfl
  calc
    ((μg).prod μg).map (diagonalGaussianCouplingVec (n := n) θ)
        = ((μg).prod μg).map (Lpi ∘ E.symm) := by simp [hfactor]
    _ = ((((μg).prod μg).map E.symm).map Lpi) := by
          rw [Measure.map_map hLpi_meas E.symm.measurable]
    _ = μpair.map Lpi := by
          have hEsymm : MeasurePreserving E.symm ((μg).prod μg) μpair := by
            simpa using (hE.symm E)
          simp [hEsymm.map_eq]
    _ = Measure.pi (fun i : Fin n => (γ.prod γ).map (L i)) := by
          change (Measure.pi fun _ : Fin n => γ.prod γ).map
              (fun xz i => θ i * (xz i).1 + Real.sqrt (1 - θ i ^ 2) * (xz i).2) =
            Measure.pi (fun i : Fin n => (γ.prod γ).map
              (fun xz => θ i * xz.1 + Real.sqrt (1 - θ i ^ 2) * xz.2))
          exact Measure.pi_map_pi
            (μ := fun _ : Fin n => γ.prod γ)
            (f := fun i xz => θ i * xz.1 + Real.sqrt (1 - θ i ^ 2) * xz.2)
            (fun i : Fin n =>
              (((measurable_const.mul measurable_fst).add
                (measurable_const.mul measurable_snd))).aemeasurable)
    _ = Measure.pi (fun _ : Fin n => γ) := by
          congr 1
          funext i
          exact hL i
    _ = μg := rfl

/-- The diagonal Gaussian coupling is measure-preserving. -/
lemma measurePreserving_diagonalGaussianCouplingVec
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ^ 2 ≤ 1) :
    MeasurePreserving (diagonalGaussianCouplingVec (n := n) θ) ((μg).prod μg) μg := by
  refine ⟨measurable_diagonalGaussianCouplingVec (n := n) θ, ?_⟩
  simpa using gaussianPi_prod_map_diagonalGaussianCouplingVec (n := n) θ hθ

/-- The diagonal Gaussian noise operator preserves Gaussian mean. -/
theorem diagonalGaussianNoiseOp_preserves_mean
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    gaussianMean n (diagonalGaussianNoiseOp n θ f) = gaussianMean n f := by
  classical
  obtain ⟨M, hM⟩ := hf_bdd
  let T := diagonalGaussianCouplingVec (n := n) θ
  have hT_meas : Measurable T := measurable_diagonalGaussianCouplingVec (n := n) θ
  have hprod_int : Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => f (T xz))
      ((μg).prod μg) := by
    refine Integrable.of_bound (hf_meas.comp hT_meas).aestronglyMeasurable M ?_
    exact Filter.Eventually.of_forall fun xz => by
      simpa [Real.norm_eq_abs] using hM (T xz)
  have hfubini :
      (∫ x : Fin n → ℝ,
          ∫ z : Fin n → ℝ,
            f (fun i => θ i * x i + Real.sqrt (1 - θ i ^ 2) * z i) ∂μg ∂μg)
        = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), f (T xz) ∂((μg).prod μg) := by
    symm
    have hT :
        (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => f (T xz)) =
          fun xz => f (fun i => θ i * xz.1 i + Real.sqrt (1 - θ i ^ 2) * xz.2 i) := by
      funext xz
      rfl
    have hT_curried :
        (fun x : Fin n → ℝ => ∫ y : Fin n → ℝ, f (T (x, y)) ∂μg) =
          fun x : Fin n → ℝ =>
            ∫ z : Fin n → ℝ, f (fun i => θ i * x i + Real.sqrt (1 - θ i ^ 2) * z i) ∂μg := by
      funext x
      congr 1
    simpa [hT, hT_curried] using
      (integral_prod (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => f (T xz)) hprod_int)
  have hpush :
      (∫ xz : (Fin n → ℝ) × (Fin n → ℝ), f (T xz) ∂((μg).prod μg))
        = ∫ y : Fin n → ℝ, f y ∂μg := by
    have hf_sm :
        AEStronglyMeasurable f (((μg).prod μg).map T) :=
      hf_meas.aestronglyMeasurable
    have hmap := gaussianPi_prod_map_diagonalGaussianCouplingVec (n := n) θ hθ
    calc
      (∫ xz : (Fin n → ℝ) × (Fin n → ℝ), f (T xz) ∂((μg).prod μg))
          = ∫ y : Fin n → ℝ, f y ∂(((μg).prod μg).map T) := by
              symm
              exact integral_map hT_meas.aemeasurable hf_sm
      _ = ∫ y : Fin n → ℝ, f y ∂μg := by simp [T, hmap]
  calc
    gaussianMean n (diagonalGaussianNoiseOp n θ f)
        = ∫ x : Fin n → ℝ,
            ∫ z : Fin n → ℝ,
              f (fun i => θ i * x i + Real.sqrt (1 - θ i ^ 2) * z i) ∂μg ∂μg := by
              rfl
    _ = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), f (T xz) ∂((μg).prod μg) := hfubini
    _ = gaussianMean n f := by
          simpa [gaussianMean] using hpush

/-- The diagonal Gaussian noise image, as an operator on observables. -/
def diagonalGaussianNoiseImage (n : ℕ) (θ : Fin n → ℝ) :
    ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ :=
  fun g => diagonalGaussianNoiseOp n θ g

/--
For coefficients with `θᵢ² ≤ 1`, the diagonal Gaussian operator is a `GaussianMarkovImage`: the
Markov image required in the proof of Mossel's Corollary 5.2 after diagonalization.
-/
theorem diagonalGaussianNoiseImage_markov
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ^ 2 ≤ 1) :
    GaussianMarkovImage n (diagonalGaussianNoiseImage n θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    exact (stronglyMeasurable_diagonalGaussianNoiseOp n θ g hg).measurable
  · intro g hg x
    exact diagonalGaussianNoiseOp_mem_Icc01 n θ g hg x
  · intro g hg_meas hg_range
    have hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
      refine ⟨1, ?_⟩
      intro x
      rw [abs_of_nonneg (hg_range x).1]
      exact (hg_range x).2
    exact diagonalGaussianNoiseOp_preserves_mean (n := n) θ hθ g hg_meas hg_bdd

end

end Invariance.Mossel
