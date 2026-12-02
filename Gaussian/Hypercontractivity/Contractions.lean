import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Bivariate.Coupling.SwapInvariant

/-!
# Swap invariance and Cauchy–Schwarz for correlated Gaussian expectations

For `ρ² ≤ 1`, this file proves:

* swap-invariance of the bivariate Gaussian `bivariateGaussian ρ` and of its `Fin n`-product
  `Hermite.μbiv ρ`;
* that the second coordinate `Y` of `Hermite.μbiv ρ` is standard Gaussian, a version of
  `Hermite.measurePreserving_Y` (which assumes `0 < ρ < 1`);
* the identity `𝔼[f(X) g(Y)] = ⟪f ∘ X, g ∘ Y⟫` in `L²(μbiv ρ)` and the Cauchy–Schwarz bound
  `|𝔼[f(X) g(Y)]| ≤ ‖f‖₂ ‖g‖₂` for `gaussianExpectation`.

The `L¹` contraction of the noise operator is in `Gaussian.NoiseOp.L1Contraction`.
-/

namespace Gaussian

open scoped BigOperators ENNReal InnerProductSpace
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)
local notation3 "μbiv" => (Hermite.μbiv (n := n))

/-! ## Swap invariance -/

/-- Swaps the two components in every coordinate of `xy : Fin n → ℝ × ℝ`, exchanging `X` and `Y`. -/
def swapVec (xy : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i => Prod.swap (xy i)

lemma measurable_swapVec (n : ℕ) : Measurable (swapVec (n := n)) :=
  Measurable.of_eval (fun i => measurable_swap.comp (measurable_pi_apply i))

/-- For `ρ² ≤ 1`, `bivariateGaussian ρ` is invariant under swapping the two coordinates. -/
lemma bivariateGaussian_map_swap (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    (bivariateGaussian ρ).map Prod.swap = bivariateGaussian ρ := by
  classical
  unfold bivariateGaussian
  have hcoupling : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
  have hmap :
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
          (Prod.swap ∘ gaussianCoupling ρ) =
        ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
          (gaussianCoupling ρ) := by
    simpa using (gaussianCoupling_swap_invariant ρ hρ)
  simpa [MeasureTheory.Measure.map_map measurable_swap hcoupling, Function.comp] using hmap

/-- For `ρ² ≤ 1`, the `Fin n` product bivariate Gaussian measure is invariant under swapping `X`
and `Y`. -/
lemma μbiv_map_swapVec (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    (μbiv ρ).map (swapVec (n := n)) = μbiv ρ := by
  classical
  -- Coordinatewise `pi_map_pi` + 1D swap invariance.
  unfold Hermite.μbiv swapVec
  rw [MeasureTheory.Measure.pi_map_pi (fun _ : Fin n => measurable_swap.aemeasurable)]
  congr 1
  funext _i
  simpa using (bivariateGaussian_map_swap (ρ := ρ) hρ)

/-! ## Measure-preserving projections -/

/-- For `ρ² ≤ 1`, the second coordinate `Y` maps `μbiv ρ` to the standard Gaussian `γⁿ`.

It follows from the `X`-marginal (`Hermite.measurePreserving_X`) and swap invariance, since
`Y = X ∘ swapVec`. -/
lemma measurePreserving_Y_of_sq_le_one (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    MeasurePreserving (Hermite.Y (n := n)) (μbiv ρ) μg := by
  refine ⟨Hermite.measurable_Y (n := n), ?_⟩
  have hswap : (μbiv ρ).map (swapVec (n := n)) = μbiv ρ := μbiv_map_swapVec (n := n) (ρ := ρ) hρ
  have hYX : Hermite.Y (n := n) = (Hermite.X (n := n)) ∘ swapVec (n := n) := by
    funext xy
    funext i
    rfl
  calc
    Measure.map (Hermite.Y (n := n)) (μbiv ρ)
        = Measure.map ((Hermite.X (n := n)) ∘ swapVec (n := n)) (μbiv ρ) := by
            simp [hYX]
    _ = Measure.map (Hermite.X (n := n)) ((μbiv ρ).map (swapVec (n := n))) := by
          have hX : Measurable (Hermite.X (n := n)) := Hermite.measurable_X (n := n)
          have hS : Measurable (swapVec (n := n)) := measurable_swapVec n
          simpa [Function.comp] using (MeasureTheory.Measure.map_map hX hS).symm
    _ = Measure.map (Hermite.X (n := n)) (μbiv ρ) := by simp [hswap]
    _ = μg := by
          simpa using (Hermite.measurePreserving_X (n := n) ρ).map_eq

/-! ## Cauchy–Schwarz for `gaussianExpectation` -/

/-- For `ρ² ≤ 1` and `f, g ∈ L²(γⁿ)`, `gaussianExpectation ρ (f(x) g(y))` equals the `L²(μbiv ρ)`
inner product of `f ∘ X` and `g ∘ Y`. -/
lemma gaussianExpectation_eq_inner_comp_of_sq_le_one
    (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) (hg : MemLp g 2 μg) :
    gaussianExpectation (n := n) ρ (fun x y => f x * g y) =
      (let fX : (Fin n → ℝ × ℝ) →₂[μbiv ρ] ℝ :=
          MeasureTheory.Lp.compMeasurePreserving (Hermite.X (n := n))
            (Hermite.measurePreserving_X (n := n) ρ) (hf.toLp f)
        let gY : (Fin n → ℝ × ℝ) →₂[μbiv ρ] ℝ :=
          MeasureTheory.Lp.compMeasurePreserving (Hermite.Y (n := n))
            (measurePreserving_Y_of_sq_le_one (n := n) ρ hρ) (hg.toLp g)
        ⟪fX, gY⟫_ℝ) := by
  classical
  simp
  unfold gaussianExpectation Hermite.μbiv Hermite.X Hermite.Y
  set μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  set fLp : (Fin n → ℝ) →₂[μg] ℝ := hf.toLp f
  set gLp : (Fin n → ℝ) →₂[μg] ℝ := hg.toLp g

  have hXmp : MeasurePreserving (Hermite.X (n := n)) μ μg := by
    change MeasurePreserving (Hermite.X (n := n)) (Hermite.μbiv (n := n) ρ) μg
    exact Hermite.measurePreserving_X (n := n) ρ
  have hYmp : MeasurePreserving (Hermite.Y (n := n)) μ μg := by
    change MeasurePreserving (Hermite.Y (n := n)) (Hermite.μbiv (n := n) ρ) μg
    exact measurePreserving_Y_of_sq_le_one (n := n) ρ hρ

  -- `f ∘ X` and `g ∘ Y` are a.e. the composed `L²` classes.
  have h_fX :
      (MeasureTheory.Lp.compMeasurePreserving (Hermite.X (n := n)) hXmp fLp) =ᵐ[μ]
        fun xy => f (Hermite.X (n := n) xy) := by
    have h1 :
        (MeasureTheory.Lp.compMeasurePreserving (Hermite.X (n := n)) hXmp fLp) =ᵐ[μ]
          (fun xy => fLp (Hermite.X (n := n) xy)) :=
      MeasureTheory.Lp.coeFn_compMeasurePreserving fLp hXmp
    have h2 : (fun x => fLp x) =ᵐ[μg] f :=
      MeasureTheory.MemLp.coeFn_toLp hf
    have h2' : (fun xy => fLp (Hermite.X (n := n) xy)) =ᵐ[μ] fun xy => f (Hermite.X (n := n) xy) := by
      have : ∀ᵐ xy ∂μ, (fun x => fLp x = f x) (Hermite.X (n := n) xy) := by
        have h2μ : ∀ᵐ x ∂Measure.map (Hermite.X (n := n)) μ, fLp x = f x := by
          rw [hXmp.map_eq]
          change (fun x => fLp x) =ᵐ[μg] f
          exact h2
        exact MeasureTheory.ae_of_ae_map hXmp.aemeasurable h2μ
      filter_upwards [this] with xy hxy
      exact hxy
    exact h1.trans h2'

  have h_gY :
      (MeasureTheory.Lp.compMeasurePreserving (Hermite.Y (n := n)) hYmp gLp) =ᵐ[μ]
        fun xy => g (Hermite.Y (n := n) xy) := by
    have h1 :
        (MeasureTheory.Lp.compMeasurePreserving (Hermite.Y (n := n)) hYmp gLp) =ᵐ[μ]
          (fun xy => gLp (Hermite.Y (n := n) xy)) :=
      MeasureTheory.Lp.coeFn_compMeasurePreserving gLp hYmp
    have h2 : (fun x => gLp x) =ᵐ[μg] g :=
      MeasureTheory.MemLp.coeFn_toLp hg
    have h2' : (fun xy => gLp (Hermite.Y (n := n) xy)) =ᵐ[μ] fun xy => g (Hermite.Y (n := n) xy) := by
      have : ∀ᵐ xy ∂μ, (fun x => gLp x = g x) (Hermite.Y (n := n) xy) := by
        have h2μ : ∀ᵐ x ∂Measure.map (Hermite.Y (n := n)) μ, gLp x = g x := by
          rw [hYmp.map_eq]
          change (fun x => gLp x) =ᵐ[μg] g
          exact h2
        exact MeasureTheory.ae_of_ae_map hYmp.aemeasurable h2μ
      filter_upwards [this] with xy hxy
      exact hxy
    exact h1.trans h2'

  set fX : (Fin n → ℝ × ℝ) →₂[μ] ℝ :=
    MeasureTheory.Lp.compMeasurePreserving (Hermite.X (n := n)) hXmp fLp
  set gY : (Fin n → ℝ × ℝ) →₂[μ] ℝ :=
    MeasureTheory.Lp.compMeasurePreserving (Hermite.Y (n := n)) hYmp gLp
  change (∫ xy : Fin n → ℝ × ℝ, f (Hermite.X (n := n) xy) * g (Hermite.Y (n := n) xy) ∂μ) =
    ⟪fX, gY⟫_ℝ

  have hmul :
      (fun xy : Fin n → ℝ × ℝ => fX xy * gY xy) =ᵐ[μ]
        fun xy => f (Hermite.X (n := n) xy) * g (Hermite.Y (n := n) xy) := by
    filter_upwards [h_fX, h_gY] with xy hx hy
    have hx' : fX xy = f (Hermite.X (n := n) xy) := by
      simp [fX] at hx
      exact hx
    have hy' : gY xy = g (Hermite.Y (n := n) xy) := by
      simp [gY] at hy
      exact hy
    simp [hx', hy']

  have hinner :
      ⟪fX, gY⟫_ℝ = ∫ xy : Fin n → ℝ × ℝ, fX xy * gY xy ∂μ := by
    simp [MeasureTheory.L2.inner_def, mul_comm]
  have hintegral :
      (∫ xy : Fin n → ℝ × ℝ, f (Hermite.X (n := n) xy) * g (Hermite.Y (n := n) xy) ∂μ) =
        ∫ xy : Fin n → ℝ × ℝ, fX xy * gY xy ∂μ := by
    simpa using (MeasureTheory.integral_congr_ae hmul.symm)
  exact hintegral.trans hinner.symm

/-- Cauchy–Schwarz for `gaussianExpectation`: for `ρ² ≤ 1` and `f, g ∈ L²(γⁿ)`,
`|𝔼_ρ[f(X) g(Y)]| ≤ ‖f‖₂ ‖g‖₂`. -/
lemma abs_gaussianExpectation_mul_le_mul_norm
    (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1)
    (f g : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) (hg : MemLp g 2 μg) :
    |gaussianExpectation (n := n) ρ (fun x y => f x * g y)| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  classical
  let fX : (Fin n → ℝ × ℝ) →₂[μbiv ρ] ℝ :=
    MeasureTheory.Lp.compMeasurePreserving (Hermite.X (n := n))
      (Hermite.measurePreserving_X (n := n) ρ) (hf.toLp f)
  let gY : (Fin n → ℝ × ℝ) →₂[μbiv ρ] ℝ :=
    MeasureTheory.Lp.compMeasurePreserving (Hermite.Y (n := n))
      (measurePreserving_Y_of_sq_le_one (n := n) ρ hρ) (hg.toLp g)
  have hinner : gaussianExpectation (n := n) ρ (fun x y => f x * g y) = ⟪fX, gY⟫_ℝ := by
    simpa [fX, gY] using gaussianExpectation_eq_inner_comp_of_sq_le_one (n := n) (ρ := ρ) hρ f g hf hg
  -- Cauchy–Schwarz in `L²(μbiv ρ)`.
  have hcs : |⟪fX, gY⟫_ℝ| ≤ ‖fX‖ * ‖gY‖ := abs_real_inner_le_norm fX gY
  -- Composition with a measure-preserving map is an isometry of `L²`.
  have hnormX : ‖fX‖ = ‖hf.toLp f‖ := by
    simp [fX]
  have hnormY : ‖gY‖ = ‖hg.toLp g‖ := by
    simp [gY]
  calc
    |gaussianExpectation (n := n) ρ (fun x y => f x * g y)|
        = |⟪fX, gY⟫_ℝ| := by simp [hinner]
    _ ≤ ‖fX‖ * ‖gY‖ := hcs
    _ = ‖hf.toLp f‖ * ‖hg.toLp g‖ := by simp [hnormX, hnormY]

end

end

end Gaussian
