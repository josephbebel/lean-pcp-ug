import UniqueGames.KhotMoshkovitz.RealCode
import Gaussian.NoiseStability.Basic
import Gaussian.Linear.Form
import Mathlib.MeasureTheory.Function.Floor

/-!
# The one-dimensional reduction for the real code

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §4.

The real code `f_σ(x) = interval (∑ᵢ σ(i) xᵢ)` only depends on `x` through the linear form
`⟨σ, x⟩`.  Under the `ρ`-correlated Gaussian coupling, `(⟨σ,x⟩, ⟨σ,y⟩)` is therefore a
two-dimensional Gaussian pair, and the whole noise stability collapses to a *one-dimensional*
double integral against `N(0, ∑ᵢ σ(i)²)`.

This is the reduction behind Lemma 4.1: no `n`-dimensional geometry and no
Gaussian surface area is needed.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz
open Gaussian

noncomputable section

/-! ## Measurability of the interval function -/

theorem measurableSet_even_floor : MeasurableSet {z : ℝ | Even ⌊z⌋} := by
  have : {z : ℝ | Even ⌊z⌋} = (fun z : ℝ => ⌊z⌋) ⁻¹' {m : ℤ | Even m} := rfl
  rw [this]
  exact Int.measurable_floor MeasurableSet.of_discrete

theorem measurable_interval : Measurable interval := by
  unfold interval
  refine Measurable.ite ?_ measurable_const measurable_const
  simpa using measurableSet_even_floor

theorem interval_abs_le_one (z : ℝ) : |interval z| ≤ 1 := by
  unfold interval
  by_cases h : Even ⌊z⌋ <;> simp [h]

/-! ## The coupled linear form -/

/-- The standard Gaussian measure on `Fin n → ℝ`. -/
abbrev stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi; infer_instance

/-- The variance of the linear form `x ↦ ∑ᵢ a i * x i` under the standard Gaussian. -/
def linearFormVar {n : ℕ} (a : Fin n → ℝ) : NNReal :=
  ⟨∑ i, (a i) ^ 2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩

theorem measurable_linearForm {n : ℕ} (a : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) := by
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact measurable_const.mul (measurable_pi_apply i)

/-- Push-forward of the standard Gaussian on `Fin n → ℝ` by a linear form. -/
theorem map_linearForm {n : ℕ} (a : Fin n → ℝ) :
    (stdGaussianPi n).map (fun x : Fin n → ℝ => ∑ i, a i * x i)
      = gaussianReal 0 (linearFormVar a) :=
  gaussianReal_map_linearForm n a

/-- Integration against the law of a linear form. -/
theorem integral_linearForm {n : ℕ} (a : Fin n → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g (∑ i, a i * x i) ∂(stdGaussianPi n) = ∫ s, g s ∂(gaussianReal 0 (linearFormVar a)) := by
  rw [← map_linearForm a, integral_map (measurable_linearForm a).aemeasurable
    hg.aestronglyMeasurable]

/-! ## The reduction -/

/-- The `ρ`-correlated Gaussian measure on `Fin n → ℝ × ℝ` used by `gaussianNoiseStability`. -/
abbrev coupledPi (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

/-- The coupled measure is the push-forward of a `2n`-dimensional standard Gaussian by the
coordinatewise coupling map. -/
theorem coupledPi_eq_map (n : ℕ) (ρ : ℝ) :
    coupledPi n ρ =
      ((stdGaussianPi n).prod (stdGaussianPi n)).map
        (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => fun i => (uv.1 i, ρ * uv.1 i +
          Real.sqrt (1 - ρ ^ 2) * uv.2 i)) := by
  classical
  -- Step 1: `coupledPi = map (coordinatewise coupling) (pi (γ ×ˢ γ))`
  have h1 : coupledPi n ρ
      = (Measure.pi (fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))).map
          (fun z : Fin n → ℝ × ℝ => fun i => gaussianCoupling ρ (z i)) := by
    rw [Measure.pi_map_pi (f := fun _ : Fin n => (gaussianCoupling ρ : ℝ × ℝ → ℝ × ℝ))
      (fun _ => (gaussianCoupling ρ).continuous.measurable.aemeasurable)]
    rfl
  -- Step 2: `pi (γ ×ˢ γ) = map e.symm ((pi γ) ×ˢ (pi γ))`
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ : Fin n => (gaussianReal 0 1)) (fun _ : Fin n => (gaussianReal 0 1))
  have h2 : Measure.pi (fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
      = ((stdGaussianPi n).prod (stdGaussianPi n)).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm := by
    rw [← hmp.map_eq,
      Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurable
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable]
    simp
  rw [h1, h2, Measure.map_map]
  · rfl
  · exact Measurable.of_eval (fun i =>
      ((gaussianCoupling ρ).continuous.measurable).comp (measurable_pi_apply i))
  · exact (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurable

/-- The one-dimensional reduction.  For a function of the linear form `⟨a, x⟩`, the Gaussian
noise stability is a one-dimensional double integral against `N(0, ∑ᵢ a(i)²)`. -/
theorem gaussianNoiseStability_comp_linearForm (n : ℕ) (ρ : ℝ) (a : Fin n → ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (hgb : ∀ z, |g z| ≤ 1) :
    gaussianNoiseStability n ρ (fun x => g (∑ i, a i * x i))
      = ∫ s, (∫ t, g s * g (ρ * s + Real.sqrt (1 - ρ ^ 2) * t)
            ∂(gaussianReal 0 (linearFormVar a))) ∂(gaussianReal 0 (linearFormVar a)) := by
  classical
  set c := Real.sqrt (1 - ρ ^ 2) with hc
  let F : ℝ × ℝ → ℝ := fun st => g st.1 * g (ρ * st.1 + c * st.2)
  have hF : Measurable F :=
    (hg.comp measurable_fst).mul
      (hg.comp ((measurable_fst.const_mul ρ).add (measurable_snd.const_mul c)))
  let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
  have hL : Measurable L := measurable_linearForm a
  let μ := gaussianReal 0 (linearFormVar a)
  let γ := stdGaussianPi n
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hF.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun st => ?_
    change |g st.1 * g (ρ * st.1 + c * st.2)| ≤ 1
    rw [abs_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (hgb _) (hgb _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul 1
  have hmap : (γ.prod γ).map (Prod.map L L) = μ.prod μ := by
    have hlaw : γ.map L = μ := map_linearForm a
    rw [← Measure.map_prod_map γ γ hL hL, hlaw]
  have h_integral_map : (∫ uv, F (Prod.map L L uv) ∂(γ.prod γ)) =
      ∫ st, F st ∂(μ.prod μ) := by
    rw [← hmap, integral_map (hL.prodMap hL).aemeasurable hF.aestronglyMeasurable]
  let Φ : ((Fin n → ℝ) × (Fin n → ℝ)) → Fin n → ℝ × ℝ :=
    fun uv i => (uv.1 i, ρ * uv.1 i + c * uv.2 i)
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval (fun i => ?_)
    have h1 := (measurable_pi_apply i : Measurable (fun x : Fin n → ℝ => x i)).comp
      (measurable_fst : Measurable (Prod.fst : ((Fin n → ℝ) × (Fin n → ℝ)) → Fin n → ℝ))
    have h2 := (measurable_pi_apply i : Measurable (fun x : Fin n → ℝ => x i)).comp
      (measurable_snd : Measurable (Prod.snd : ((Fin n → ℝ) × (Fin n → ℝ)) → Fin n → ℝ))
    exact h1.prodMk ((h1.const_mul ρ).add (h2.const_mul c))
  let H : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    g (∑ i, a i * (xy i).1) * g (∑ i, a i * (xy i).2)
  have hH : Measurable H := by
    refine (hg.comp (Finset.measurable_sum _ (fun i _ => ?_))).mul
      (hg.comp (Finset.measurable_sum _ (fun i _ => ?_)))
    · exact measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))
    · exact measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))
  have hpush : coupledPi n ρ = (γ.prod γ).map Φ := coupledPi_eq_map n ρ
  change (∫ xy, H xy ∂(coupledPi n ρ)) = _
  rw [hpush, integral_map hΦ.aemeasurable hH.aestronglyMeasurable]
  calc
    _ = ∫ uv, F (Prod.map L L uv) ∂(γ.prod γ) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun uv => ?_
      have hsum : (∑ i, a i * (ρ * uv.1 i + c * uv.2 i)) =
          ρ * L uv.1 + c * L uv.2 := by
        dsimp only [L]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      exact congrArg (fun z => g (L uv.1) * g z) hsum
    _ = ∫ st, F st ∂(μ.prod μ) := h_integral_map
    _ = _ := integral_prod F hF_int

/-- For a `±1` assignment the linear form `∑ᵢ σ(i) xᵢ` has variance exactly `n`. -/
theorem linearFormVar_of_pm {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    linearFormVar σ = (n : NNReal) := by
  apply NNReal.eq
  have : ∀ i : Fin n, (σ i) ^ 2 = 1 := by
    intro i; rcases hσ i with h | h <;> rw [h] <;> norm_num
  simp only [linearFormVar, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, NNReal.coe_natCast]
  rfl

/-- The one-dimensional reduction for the real code.  The Gaussian noise stability of a
real-code encoding of a `±1` assignment is a one-dimensional double integral against
`N(0, n)`. -/
theorem gaussianNoiseStability_realCode (n : ℕ) (ρ : ℝ) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    gaussianNoiseStability n ρ (realCode σ)
      = ∫ s, (∫ t, interval s * interval (ρ * s + Real.sqrt (1 - ρ ^ 2) * t)
            ∂(gaussianReal 0 (n : NNReal))) ∂(gaussianReal 0 (n : NNReal)) := by
  have h := gaussianNoiseStability_comp_linearForm n ρ σ interval measurable_interval
    interval_abs_le_one
  rw [linearFormVar_of_pm σ hσ] at h
  exact h

end

end UniqueGames.KhotMoshkovitz
