import Gaussian.RobustBorell.NearOpt.PerLevel

/-!
# Section 6 integrated per-level `L²` bounds from perimeter hypotheses

For a fixed halfspace `B = {⟨a,x⟩ ≥ b}`, each theorem of this file bounds the integrated distance
`∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du` by the explicit Section 6 error
`(2π)^{-1/2} √(1/(4(1-ρ))) √(((2 k_t)²)^{1-r} (δ/K(t))^r)` of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*. The hypotheses are a Poincaré-type inequality
`γ({f > u} △ B) ≤ (1/(1-ρ)) |∫_{∂{f>u}} ⟨ν, F⟩|` for strict levels `u ∈ (0,1)` (in one of three
forms) and the gradient bound `∫ |∇f| ≤ (1-ρ) η(t)²` with `η = section6Eta`. Each proof bounds
`∫₀¹ γ({f > u} △ B) du ≤ η(t)²` by the coarea formula and then applies
`section6_integrated_perlevel_l2_from_section6Eta_symmDiff`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- The integrated per-level `L²` bound for the halfspace `{⟨a,x⟩ ≥ b}`, from the set-level
Poincaré-type inequality `SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo`
(one test field for all strict levels) and the gradient bound `∫ |∇f| ≤ (1-ρ) η(t)²`. -/
theorem section6_integrated_perlevel_l2_from_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAt
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (ht : 0 ≤ t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (a : Fin n → ℝ)
    (b : ℝ)
    (hset_at :
      SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
        (n := n) f ρ a b)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
            ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r))) := by
  have hsymm :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
        (section6Eta (n := n) ρ δ r t f) ^ 2 := by
    exact section6_hsymm_sharp_from_strictCoarea_profile_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo
      (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
      (hf_grad_int := hf_grad_int) (a := a) (b := b)
      (hset_ioo := hset_at) (hgrad_budget := hgrad_budget)
  exact section6_integrated_perlevel_l2_from_section6Eta_symmDiff (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (ht := ht)
    (hf_meas := hf_meas) (a := a) (b := b) (hsymm := hsymm)

/--
The integrated per-level `L²` bound for the halfspace `{⟨a,x⟩ ≥ b}`, from three hypotheses for each
strict level `u ∈ (0,1)` and `ε > 0`: some set `Aε` approximates `{f > u}` within `ε/3` in Gaussian
measure; every set `Aε` satisfies the Poincaré-type inequality against the test field `F` up to
`ε/3`; and the boundary functional of every `Aε` is at most that of `{f > u}` plus `(1-ρ) ε/3`.
The last two hypotheses quantify over all sets `Aε`, not only over the approximants.
-/
theorem section6_integrated_perlevel_l2_from_three_gmt_ingredients
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (ht : 0 ≤ t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (a : Fin n → ℝ)
    (b : ℝ)
    (F : GaussianTestField n)
    (hApprox :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0,
        ∃ Aε : Set (Fin n → ℝ),
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u) Aε) ≤ ε / 3)
    (hPoincareApprox :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ Aε : Set (Fin n → ℝ),
        gaussianMeasure' n
          (symmDiff Aε (section6TargetHalfspace (n := n) a b)) ≤
            (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := Aε)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + ε / 3)
    (hBoundaryTransfer :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ Aε : Set (Fin n → ℝ),
        |gaussianBoundaryFunctional (n := n) (A := Aε)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
          |gaussianBoundaryFunctional (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| + (1 - ρ) * (ε / 3))
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
            ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r))) := by
  have hsymm :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
        (section6Eta (n := n) ρ δ r t f) ^ 2 := by
    exact section6_hsymm_sharp_from_strictCoarea_profile_of_three_gmt_ingredients
      (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
      (hf_grad_int := hf_grad_int) (a := a) (b := b) (F := F)
      (hApprox := hApprox) (hPoincareApprox := hPoincareApprox)
      (hBoundaryTransfer := hBoundaryTransfer)
      (hgrad_budget := hgrad_budget)
  exact section6_integrated_perlevel_l2_from_section6Eta_symmDiff (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (ht := ht)
    (hf_meas := hf_meas) (a := a) (b := b) (hsymm := hsymm)

/--
The integrated per-level `L²` bound for the halfspace `{⟨a,x⟩ ≥ b}`, from the Poincaré-type
inequality `γ({f > u} △ B) ≤ (1/(1-ρ)) |∫_{∂{f>u}} ⟨ν, F⟩|` with one test field `F` for every
strict level `u ∈ (0,1)`, and the gradient bound `∫ |∇f| ≤ (1-ρ) η(t)²`.
-/
theorem section6_integrated_perlevel_l2_from_core_gmt_poincare
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (ht : 0 ≤ t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n))
    (a : Fin n → ℝ)
    (b : ℝ)
    (F : GaussianTestField n)
    (hcore :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
        gaussianMeasure' n
          (symmDiff (Gaussian.superlevelSet (n := n) f u)
            (section6TargetHalfspace (n := n) a b)) ≤
          (1 / (1 - ρ)) *
            |gaussianBoundaryFunctional (n := n)
                (A := Gaussian.superlevelSet (n := n) f u)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
    (hgrad_budget :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n)) ≤
        (1 - ρ) * (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
            ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r))) := by
  have hsymm :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
        (section6Eta (n := n) ρ δ r t f) ^ 2 := by
    exact section6_hsymm_sharp_from_strictCoarea_profile_of_core_gmt_poincare
      (n := n) (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (hρ := hρ)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth) (hf01 := hf01)
      (hf_grad_int := hf_grad_int) (a := a) (b := b) (F := F)
      (hcore := hcore) (hgrad_budget := hgrad_budget)
  exact section6_integrated_perlevel_l2_from_section6Eta_symmDiff (n := n)
    (f := f) (ρ := ρ) (δ := δ) (r := r) (t := t) (ht := ht)
    (hf_meas := hf_meas) (a := a) (b := b) (hsymm := hsymm)

end Gaussian.RobustBorell
