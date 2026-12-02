import Gaussian.OU.Basic
import Gaussian.Linear.Combination
open Finset

/-!
# Mean preservation for the coordinate Ornstein–Uhlenbeck semigroup

The Ornstein–Uhlenbeck semigroup `ornsteinUhlenbeck'` on `Fin n → ℝ` preserves the Gaussian
mean of integrable functions.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-- The Ornstein–Uhlenbeck semigroup preserves the mean: for `t ≥ 0` and `f` integrable for
the standard Gaussian, `E[P_t f] = E[f]`. -/
lemma ornsteinUhlenbeck'_preserves_mean {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (t : ℝ) (ht : 0 ≤ t) :
    gaussianMean n (ornsteinUhlenbeck' n t f) = gaussianMean n f := by
  unfold gaussianMean ornsteinUhlenbeck' gaussianNoiseOp
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let ρ := Real.exp (-t)
  let σ := Real.sqrt (1 - ρ^2)
  have h_sigma_sq_nonneg : 0 ≤ 1 - ρ^2 := by
    have h1 : ρ^2 = Real.exp (-2 * t) := by
      simp only [ρ]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h1]
    have h2 : -2 * t ≤ 0 := by linarith
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr h2)
  have h_var_one : ρ^2 + σ^2 = 1 := by
    simp only [σ]
    rw [Real.sq_sqrt h_sigma_sq_nonneg]
    ring
  have h_coord_pushforward : ∀ i : Fin n,
      let v : Fin 2 → ℝ := ![ρ, σ]
      (∑ j : Fin 2, (v j)^2) = 1 := fun _ => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h_var_one
  let T : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun (x, z) i => ρ * x i + σ * z i
  have hT_meas : Measurable T := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  classical
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  let μ : Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)
  let E : MeasurableEquiv (Fin n → ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ)) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hE : MeasurePreserving E μ (γn.prod γn) := by
    simpa [μ, γn] using
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow
        (μ := fun _ : Fin n => γ) (ν := fun _ : Fin n => γ))

  let L : ℝ × ℝ → ℝ := fun xz => ρ * xz.1 + σ * xz.2
  have hL_meas : AEMeasurable L (γ.prod γ) := by
    exact ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd)).aemeasurable
  have hρ_sq : ρ^2 ≤ 1 := by
    have hσ_sq : 0 ≤ σ^2 := sq_nonneg σ
    linarith [h_var_one, hσ_sq]
  have hL_map : (γ.prod γ).map L = γ := by
    simpa [L] using (gaussianReal_linear_combination ρ hρ_sq)
  have : SigmaFinite ((γ.prod γ).map L) := by
    simpa [hL_map] using (inferInstance : SigmaFinite γ)

  let T : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun u i => L (u i)
  have hT_map : μ.map T = γn := by
    have h_pi :=
      (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => γ.prod γ)
        (f := fun _ : Fin n => L) (fun _ => hL_meas))
    simpa [μ, T, hL_map, γn] using h_pi

  let Tpair : ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ) :=
    fun xz i => ρ * xz.1 i + σ * xz.2 i
  have hTpair_meas : Measurable Tpair := by
    refine Measurable.of_eval ?_
    intro i
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hTpair_eq : ∀ u, Tpair (E u) = T u := by
    intro u
    ext i
    rfl

  have hTpair_map : (γn.prod γn).map Tpair = γn := by
    have h_mapE : μ.map E = γn.prod γn := hE.map_eq
    calc (γn.prod γn).map Tpair
        = (μ.map E).map Tpair := by simp [h_mapE]
      _ = μ.map (Tpair ∘ E) := by
          simp [MeasureTheory.Measure.map_map, hTpair_meas, E.measurable]
      _ = μ.map T := by
          have hcomp : (Tpair ∘ E) = T := by
            funext u
            simp [Function.comp, hTpair_eq u]
          simp [hcomp]
      _ = γn := hT_map

  have hf_int' : MeasureTheory.Integrable f ((γn.prod γn).map Tpair) := by
    simpa [hTpair_map] using hf_int
  have h_integrable : MeasureTheory.Integrable (fun p => f (Tpair p)) (γn.prod γn) :=
    (MeasureTheory.integrable_map_measure hf_int'.aestronglyMeasurable hTpair_meas.aemeasurable).1
      hf_int'

  have h_fubini :
      ∫ x, ∫ z, f (fun i => ρ * x i + σ * z i) ∂γn ∂γn =
        ∫ p, f (Tpair p) ∂(γn.prod γn) := by
    simpa [Tpair] using (MeasureTheory.integral_prod (μ := γn) (ν := γn)
      (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => f (Tpair p)) h_integrable).symm

  have h_change :
      ∫ p, f (Tpair p) ∂(γn.prod γn) = ∫ w, f w ∂γn := by
    have hTpair_ae : AEMeasurable Tpair (γn.prod γn) := hTpair_meas.aemeasurable
    have hf_meas' : MeasureTheory.AEStronglyMeasurable f ((γn.prod γn).map Tpair) :=
      hf_int'.aestronglyMeasurable
    simpa [hTpair_map] using (MeasureTheory.integral_map hTpair_ae hf_meas').symm

  simpa [γn, γ, _root_.gaussianMean] using h_fubini.trans h_change

end Gaussian
