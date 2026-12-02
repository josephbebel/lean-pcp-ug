import Gaussian.RobustBorell.NearOpt.Defs
import Gaussian.RobustBorell.Section6.SuperlevelPerimeterFacts
import Gaussian.RobustBorell.Epigraph.LevelSetMeasurability
import Gaussian.RobustBorell.PerLevel.IntegratedFromSymmDiff
import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.Perimeter.Coarea.Basic
import Gaussian.Perimeter.Coarea.Strict
import Gaussian.RobustBorell.DerivativeChain.MomentBoundPaper

/-!
# The sharp Section 6 symmetric-difference bound

This file defines the error scale `section6Eta` and the proposition
`Section6SharpSymmDiffConclusion`: for every halfspace `B = {x | ⟪a, x⟫ ≥ b}`,
`∫_{(0,1]} γ({f > u} △ B) du ≤ section6Eta²` (for `[0,1]`-valued `f` the left side is
`‖f - 1_B‖₁`). It is a statement from Section 6 ("Optimal dependence on `ρ`") of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*.

The bound for one halfspace follows from a per-level inequality
`γ({f > u} △ B) ≤ E(u) / (1 - ρ)` for almost every `u` together with
`∫_{(0,1]} E ≤ (1 - ρ) * section6Eta²` (`section6_hsymm_sharp_of_perlevel_energy_bound`).
With `E(u) = Per_γ({f > u})` and the coarea formula, the second condition follows from
`E‖∇f‖ ≤ (1 - ρ) * section6Eta²` (`section6_hsymm_sharp_from_strictCoarea_profile`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- The error scale
`η = (2π)^{-1/2} · √(1/(4(1-ρ))) · √(((2 k_t)²)^(1-r) · (δ / K(t))^r)` of Section 6, where
`k_t = (e^{2t} - 1)^{-1/2}` and `K(t) = section6_K_paperMoment ρ f t r`. -/
def section6Eta
    (ρ δ r t : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    (Real.sqrt (1 / (4 * (1 - ρ))) *
      Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
        ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r)))

lemma section6Eta_nonneg
    (ρ δ r t : ℝ) (f : (Fin n → ℝ) → ℝ) :
    0 ≤ section6Eta (n := n) ρ δ r t f := by
  unfold section6Eta
  have h1 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h : 0 < Real.sqrt (2 * Real.pi) := by
      have hpi : 0 < (2 * Real.pi : ℝ) := by nlinarith [Real.pi_pos]
      exact Real.sqrt_pos.2 hpi
    exact (inv_pos.2 h).le
  refine mul_nonneg h1 ?_
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For every halfspace `B = {x | ⟪a, x⟫ ≥ b}`, `∫_{(0,1]} γ({f > u} △ B) du ≤ section6Eta²`. For
`[0,1]`-valued `f` the left side is `‖f - 1_B‖₁`. Since the bound is required for every
halfspace, including `B = ∅` and `B = ℝⁿ`, it can hold only when `section6Eta² ≥ 1/2`. -/
abbrev Section6SharpSymmDiffConclusion
    (f : (Fin n → ℝ) → ℝ) (ρ δ r t : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∀ b : ℝ,
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2

/-- If `‖f - 1_B‖₁ ≤ η²` for the halfspace `B = {x | ⟪a, x⟫ ≥ b}` and `f` takes values in
`[0,1]`, then `∫_{(0,1]} γ({f > u} △ B) du ≤ η²` (layer-cake formula). -/
lemma section6_hsymm_sharp_of_l1_halfspace_bound
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a : Fin n → ℝ) (b : ℝ)
    (η : ℝ)
    (hL1 :
      gaussianL1Distance' n f
        (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤ η ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      η ^ 2 := by
  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hsymmEq :
      gaussianL1Distance' n f (gaussianIndicator B) =
        ∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) :=
    gaussianL1Distance'_eq_integral_superlevel_symmDiff_indicator (n := n)
      (f := f) (B := B) hf_meas hf01 hB_meas
  have hL1' : gaussianL1Distance' n f (gaussianIndicator B) ≤ η ^ 2 := by
    simpa [B] using hL1
  simpa [hsymmEq, B] using hL1'

lemma integrableOn_perlevel_gaussianMeasure'_symmDiff_superlevel_halfspace
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (a : Fin n → ℝ) (b : ℝ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
      (Set.Ioc (0 : ℝ) 1) := by
  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hmeas :
      Measurable fun u : ℝ =>
        gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) := by
    exact measurable_perlevel_gaussianMeasure'_symmDiff_superlevelSet
      (n := n) (f := f) hf_meas B hB_meas
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have h_int : MeasureTheory.Integrable
      (fun u : ℝ => gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) μ := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro u
      have h0 : 0 ≤ gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) := by
        simp [gaussianMeasure']
      have h1 : gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ≤ 1 :=
        gaussianMeasure'_le_one (n := n) _
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  simpa [MeasureTheory.IntegrableOn, μ, B] using h_int

/--
For `0 < ρ < 1`, a halfspace `B = {x | ⟪a, x⟫ ≥ b}` and an integrable `E` on `(0,1]`: if
`γ({f > u} △ B) ≤ E(u) / (1 - ρ)` for almost every `u ∈ (0,1]` and
`∫_{(0,1]} E ≤ (1 - ρ) * section6Eta²`, then `∫_{(0,1]} γ({f > u} △ B) du ≤ section6Eta²`.
-/
lemma section6_hsymm_sharp_of_perlevel_energy_bound
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (a : Fin n → ℝ) (b : ℝ)
    (energy : ℝ → ℝ)
    (henergy_intg : MeasureTheory.IntegrableOn energy (Set.Ioc (0 : ℝ) 1))
    (hpoincare_ae :
      (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => (1 / (1 - ρ)) * energy u))
    (henergy :
      (∫ u in Set.Ioc (0 : ℝ) 1, energy u) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have henergy_intg' : MeasureTheory.Integrable energy μ := by
    simpa [MeasureTheory.IntegrableOn, μ] using henergy_intg
  have hscaled_intg :
      MeasureTheory.IntegrableOn (fun u : ℝ => (1 / (1 - ρ)) * energy u) (Set.Ioc (0 : ℝ) 1) := by
    exact henergy_intg.const_mul (1 / (1 - ρ))
  have hscaled_intg' : MeasureTheory.Integrable (fun u : ℝ => (1 / (1 - ρ)) * energy u) μ := by
    simpa [MeasureTheory.IntegrableOn, μ] using hscaled_intg
  have hpoincare_ae' :
      (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[μ]
        (fun u : ℝ => (1 / (1 - ρ)) * energy u) := by
    simpa [μ] using hpoincare_ae
  have hsymm_nonneg :
      0 ≤ᵐ[μ]
        (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    simp [gaussianMeasure']
  have hmono :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      ∫ u in Set.Ioc (0 : ℝ) 1, (1 / (1 - ρ)) * energy u := by
    have hmono' :
        ∫ u, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ∂μ ≤
          ∫ u, (1 / (1 - ρ)) * energy u ∂μ := by
      exact MeasureTheory.integral_mono_of_nonneg hsymm_nonneg hscaled_intg' hpoincare_ae'
    simpa [μ] using hmono'
  have hconst :
      (∫ u in Set.Ioc (0 : ℝ) 1, (1 / (1 - ρ)) * energy u) =
        (1 / (1 - ρ)) * ∫ u in Set.Ioc (0 : ℝ) 1, energy u := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := μ) (r := (1 / (1 - ρ))) (f := energy))
  have hρ1 : (1 - ρ) ≠ 0 := by linarith [hρ.2]
  have hconst_nonneg : 0 ≤ (1 / (1 - ρ)) := by
    have : 0 < 1 - ρ := by linarith [hρ.2]
    simpa [one_div] using (inv_pos.2 this).le
  calc
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      ∫ u in Set.Ioc (0 : ℝ) 1, (1 / (1 - ρ)) * energy u := hmono
    _ = (1 / (1 - ρ)) * ∫ u in Set.Ioc (0 : ℝ) 1, energy u := hconst
    _ ≤ (1 / (1 - ρ)) * ((1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) := by
      exact mul_le_mul_of_nonneg_left henergy hconst_nonneg
    _ = (section6Eta (n := n) ρ δ r t f) ^ 2 := by
      field_simp [hρ1]

lemma section6_hsymm_sharp_of_gmt_coarea_perimeter
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (a : Fin n → ℝ) (b : ℝ)
    (perimeterTerm : ℝ → ℝ)
    (hper_intg :
      MeasureTheory.IntegrableOn
        perimeterTerm
        (Set.Ioc (0 : ℝ) 1))
    (hperlevel_poincare_ae :
      (fun u : ℝ =>
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
        (fun u : ℝ => (1 / (1 - ρ)) * perimeterTerm u))
    (hcoarea_budget :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        perimeterTerm u) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
      (section6Eta (n := n) ρ δ r t f) ^ 2 := by
  exact section6_hsymm_sharp_of_perlevel_energy_bound (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ) (a := a) (b := b)
    (energy := perimeterTerm)
    (henergy_intg := hper_intg)
    (hpoincare_ae := hperlevel_poincare_ae) (henergy := hcoarea_budget)

/-- `Section6SharpSymmDiffConclusion f ρ δ r t` for every `t ∈ (0,1)`, from a perimeter term `P`
integrable on `(0,1]` with `γ({f > u} △ B) ≤ P(u) / (1 - ρ)` for almost every `u ∈ (0,1]` and
every halfspace `B`, and `∫_{(0,1]} P ≤ (1 - ρ) * section6Eta²` for every `t`. -/
theorem section6_hsymm_sharp_from_gmt_coarea
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (perimeterTerm : ℝ → ℝ)
    (hper_intg :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        MeasureTheory.IntegrableOn
          perimeterTerm
          (Set.Ioc (0 : ℝ) 1))
    (hperlevel_poincare_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ => (1 / (1 - ρ)) * perimeterTerm u))
    (hcoarea_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in Set.Ioc (0 : ℝ) 1,
          perimeterTerm u) ≤
          (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  intro t ht a b
  exact section6_hsymm_sharp_of_gmt_coarea_perimeter (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (a := a) (b := b) (perimeterTerm := perimeterTerm)
    (hper_intg := hper_intg t ht)
    (hperlevel_poincare_ae := hperlevel_poincare_ae t ht a b)
    (hcoarea_budget := hcoarea_budget t ht)

/--
`Section6SharpSymmDiffConclusion f ρ δ r t` for a `C¹` function `f` with values in `[0,1]` and
integrable `‖∇f‖`, from the per-level inequality `γ({f > u} △ B) ≤ Per_γ({f > u}) / (1 - ρ)` for
almost every `u ∈ (0,1]` and every halfspace `B`, and `E‖∇f‖ ≤ (1 - ρ) * section6Eta²`. The
coarea formula bounds `∫_{(0,1]} Per_γ({f > u}) du` by `E‖∇f‖`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (hperlevel_poincare_ae :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - ρ)) *
              (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal))
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  intro a b
  have hper_intg :
      MeasureTheory.IntegrableOn
        (fun u : ℝ => (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal)
        (Set.Ioc (0 : ℝ) 1) := by
    have hlin_strict :
        (∫⁻ u in Set.Ioc (0 : ℝ) 1,
          gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) ≠ ⊤ :=
      strictCoareaIoc_hlin_strict_of_contDiff
        (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
    have hmeas_strict :
        Measurable (fun u : ℝ =>
          gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) :=
      strictCoareaIoc_hmeas_strict_of_contDiff
        (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
    simpa [MeasureTheory.IntegrableOn] using
      (integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
        (n := n) (u := f) hmeas_strict hlin_strict)
  have hcoarea_budget :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2 := by
    have hstrict :
        (∫ u in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) ≤
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n) :=
      strictCoareaIoc_integral
        (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
    exact le_trans hstrict hgrad_budget
  exact section6_hsymm_sharp_of_gmt_coarea_perimeter (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (a := a) (b := b)
    (perimeterTerm := fun u : ℝ =>
      (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal)
    (hper_intg := hper_intg)
    (hperlevel_poincare_ae := hperlevel_poincare_ae a b)
    (hcoarea_budget := hcoarea_budget)

end

end Gaussian.RobustBorell
