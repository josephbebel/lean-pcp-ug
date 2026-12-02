import Gaussian.RobustBorell.Section6.SymmDiffSharpCore

/-!
# Pointwise forms of the Section 6 symmetric-difference argument

Variants of `section6_hsymm_sharp_from_strictCoarea_profile` (Section 6 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*) whose per-level inequality is assumed for every
level `u ∈ (0,1]` rather than almost every one. For `[0,1]`-valued `f` such a pointwise
inequality fails at `u = 1`: there `{f > 1} = ∅` has perimeter `0`, while
`γ(∅ △ ℝⁿ) = 1`. So both theorems here are vacuous for the functions they apply to.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- An inequality holding at every `u ∈ (0,1]` holds almost everywhere on `(0,1]`. -/
lemma section6_ae_of_pointwise_Ioc
    (lhs rhs : ℝ → ℝ)
    (hpoint : ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 → lhs u ≤ rhs u) :
    lhs ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] rhs := by
  refine (MeasureTheory.ae_restrict_iff' (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc).2 ?_
  refine Filter.Eventually.of_forall ?_
  intro u hu
  exact hpoint u hu

/--
An inequality holding at every `u ∈ (0,1)` holds almost everywhere on `(0,1]`.
-/
lemma section6_ae_of_pointwise_Ioo
    (lhs rhs : ℝ → ℝ)
    (hpoint : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → lhs u ≤ rhs u) :
    lhs ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] rhs := by
  refine (MeasureTheory.ae_restrict_iff' (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc).2 ?_
  have hne : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ (1 : ℝ) := by
    simpa using (MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ))
  filter_upwards [hne] with u hu_ne hu_mem
  have huoo : u ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact hu_mem.1
    · exact lt_of_le_of_ne hu_mem.2 hu_ne
  exact hpoint u huoo

/--
`section6_hsymm_sharp_from_strictCoarea_profile` with the per-level inequality
`γ({f > u} △ B) ≤ Per_γ({f > u}) / (1 - ρ)` assumed for every `u ∈ (0,1]` and every halfspace `B`.
For `[0,1]`-valued `f` this hypothesis is false at `u = 1`, `B = ℝⁿ`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_poincare_pointwise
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
    (hperlevel_poincare_pointwise :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  have hperlevel_poincare_ae :
      ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - ρ)) *
              (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal) := by
    intro a b
    exact section6_ae_of_pointwise_Ioc
      (lhs := fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
      (rhs := fun u : ℝ =>
        (1 / (1 - ρ)) *
          (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal)
      (hpoint := fun u hu => hperlevel_poincare_pointwise a b u hu)
  exact section6_hsymm_sharp_from_strictCoarea_profile (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
    (hf_grad_int := hf_grad_int)
    (hperlevel_poincare_ae := hperlevel_poincare_ae)
    (hgrad_budget := hgrad_budget)

/--
`section6_hsymm_sharp_from_strictCoarea_profile_of_poincare_pointwise` with the per-level
inequality split in two: `γ({f > u} △ B) ≤ E(u) / (1 - ρ)` and `E(u) ≤ Per_γ({f > u})` for every
`u ∈ (0,1]`. For `[0,1]`-valued `f` the two together fail at `u = 1`, `B = ℝⁿ`.
-/
theorem section6_hsymm_sharp_from_strictCoarea_profile_of_poincare_energy_pointwise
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
    (energy : ℝ → ℝ)
    (hperlevel_energy_pointwise :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) * energy u)
    (henergy_le_perimeter_pointwise :
      ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        energy u ≤ (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    Section6SharpSymmDiffConclusion (n := n) f ρ δ r t := by
  have hperlevel_poincare_pointwise :
      ∀ a : Fin n → ℝ, ∀ b : ℝ, ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) *
            (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal := by
    intro a b u hu
    calc
      gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤
          (1 / (1 - ρ)) * energy u := hperlevel_energy_pointwise a b u hu
      _ ≤ (1 / (1 - ρ)) *
          (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal := by
            have hfactor_nonneg : 0 ≤ (1 / (1 - ρ)) := by
              have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
              exact (one_div_nonneg.2 h1mρ.le)
            exact mul_le_mul_of_nonneg_left (henergy_le_perimeter_pointwise u hu) hfactor_nonneg
  exact section6_hsymm_sharp_from_strictCoarea_profile_of_poincare_pointwise (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
    (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01) (hf_grad_int := hf_grad_int)
    (hperlevel_poincare_pointwise := hperlevel_poincare_pointwise)
    (hgrad_budget := hgrad_budget)

end

end Gaussian.RobustBorell
