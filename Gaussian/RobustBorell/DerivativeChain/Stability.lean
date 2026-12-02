import Gaussian.RobustBorell.DerivativeChain.Bounds
import Gaussian.RobustBorell.Section6.SymmDiffSharpCore
import Gaussian.RobustBorell.Section6.SymmDiffSharpAdapters
import Gaussian.RobustBorell.Route2.Entry.Basic

namespace Gaussian

open RobustBorell
open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

lemma robust_gaussian_stability_1_func_regular_genuine_of_gmt_coarea
    (S : Section6Context n)
    (perimeterTerm : ℝ → ℝ)
    (hper_intg :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, MeasureTheory.IntegrableOn perimeterTerm (Set.Ioc (0 : ℝ) 1))
      (hperlevel_poincare_ae :
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
          (fun u : ℝ =>
              gaussianMeasure' n
                (symmDiff (Gaussian.superlevelSet (n := n) S.F.f u)
                  ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
            (fun u : ℝ => (1 / (1 - S.ρ)) * perimeterTerm u))
    (hcoarea_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in Set.Ioc (0 : ℝ) 1, perimeterTerm u) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  exact robust_gaussian_stability_1_func_regular_genuine_of_etaSqBound (n := n)
    (S := S)
    (hbound := by
      intro t ht a b
      exact section6_hsymm_sharp_from_gmt_coarea (n := n)
        (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) (hρ := S.hρ)
        (perimeterTerm := perimeterTerm)
        (hper_intg := hper_intg)
        (hperlevel_poincare_ae := hperlevel_poincare_ae)
        (hcoarea_budget := hcoarea_budget)
        t ht a b)

lemma robust_gaussian_stability_1_func_regular_genuine_of_strictCoarea_profile
    (S : Section6Context n)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (hperlevel_poincare_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) S.F.f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - S.ρ)) *
              (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) S.F.f u)).toReal))
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  exact robust_gaussian_stability_1_func_regular_genuine_of_etaSqBound (n := n)
    (S := S)
    (hbound := by
      intro t ht a b
      exact section6_hsymm_sharp_from_strictCoarea_profile (n := n)
        (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) (t := t) (hρ := S.hρ)
        (hf_meas := S.F.measurable)
        (hf_smooth := S.F.smooth_one)
        (hf01 := S.F.range01)
        (hf_grad_int := hf_grad_int)
        (hperlevel_poincare_ae := hperlevel_poincare_ae t ht)
        (hgrad_budget := hgrad_budget t ht)
        a b)

lemma robust_gaussian_stability_1_func_regular_genuine_of_perLevelPoincareGMTBoundaryFunctional
    (S : Section6Context n)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (G : GaussianTestField n)
    (hperlevel :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctional (n := n) S.F.f S.ρ G)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  exact robust_gaussian_stability_1_func_regular_genuine_of_etaSqBound (n := n)
    (S := S)
    (hbound := by
      intro t ht a b
      exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctional
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) (t := t) (hρ := S.hρ)
        (hf_meas := S.F.measurable)
        (hf_smooth := S.F.smooth_one)
        (hf01 := S.F.range01)
        (hf_grad_int := hf_grad_int)
        (F := G)
        (hperlevel := hperlevel t ht)
        (hgrad_budget := hgrad_budget t ht)
        a b)

lemma robust_gaussian_stability_1_func_regular_genuine_of_perLevelPoincareGMTBoundaryFunctionalAE
    (S : Section6Context n)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (G : GaussianTestField n)
    (hperlevel_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctionalAE (n := n) S.F.f S.ρ G)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  exact robust_gaussian_stability_1_func_regular_genuine_of_etaSqBound (n := n)
    (S := S)
    (hbound := by
      intro t ht a b
      exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAE
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) (t := t) (hρ := S.hρ)
        (hf_meas := S.F.measurable)
        (hf_smooth := S.F.smooth_one)
        (hf01 := S.F.range01)
        (hf_grad_int := hf_grad_int)
        (F := G)
        (hperlevel_ae := hperlevel_ae t ht)
        (hgrad_budget := hgrad_budget t ht)
        a b)

lemma robust_gaussian_stability_1_func_regular_genuine_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
    (S : Section6Context n)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (hperlevel_ae_exists :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctionalAEExistsField (n := n) S.F.f S.ρ)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * max ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 2 : ℝ)) ((S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  exact robust_gaussian_stability_1_func_regular_genuine_of_etaSqBound (n := n)
    (S := S)
    (hbound := by
      intro t ht a b
      exact section6_hsymm_sharp_from_strictCoarea_profile_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) (t := t) (hρ := S.hρ)
        (hf_meas := S.F.measurable)
        (hf_smooth := S.F.smooth_one)
        (hf01 := S.F.range01)
        (hf_grad_int := hf_grad_int)
        (hperlevel_ae_exists := hperlevel_ae_exists t ht)
        (hgrad_budget := hgrad_budget t ht)
        a b)

lemma robust_gaussian_stability_1_func_regular_genuine_quarter_of_perLevelPoincareGMTBoundaryFunctional
    (S : Section6Context n)
    (hs : S.δ / (1 - S.ρ).sqrt ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (G : GaussianTestField n)
    (hperlevel :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        PerLevelPoincareGMTBoundaryFunctional (n := n) S.F.f S.ρ G)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * (S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, a, b, hmain⟩ :=
    robust_gaussian_stability_1_func_regular_genuine_of_perLevelPoincareGMTBoundaryFunctional (n := n)
      (S := S)
      (hf_grad_int := hf_grad_int)
      (G := G) (hperlevel := hperlevel)
      (hgrad_budget := hgrad_budget)
  refine ⟨C, hC, a, b, ?_⟩
  exact gaussianL1Distance'_quarter_of_max_bound (n := n)
    (f := S.F.f) (g := gaussianHalfspaceIndicator' n a b)
    (C := C) (ρ := S.ρ) (δ := S.δ) S.hρ S.hδ hs hmain

lemma robust_gaussian_stability_1_func_regular_genuine_quarter_of_strictCoarea_profile
    (S : Section6Context n)
    (hs : S.δ / (1 - S.ρ).sqrt ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (hperlevel_poincare_ae :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (fun u : ℝ =>
            gaussianMeasure' n
              (symmDiff (Gaussian.superlevelSet (n := n) S.F.f u)
                ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun u : ℝ =>
            (1 / (1 - S.ρ)) *
              (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) S.F.f u)).toReal))
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * (S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, a, b, hmain⟩ :=
    robust_gaussian_stability_1_func_regular_genuine_of_strictCoarea_profile (n := n)
      (S := S)
      (hf_grad_int := hf_grad_int)
      (hperlevel_poincare_ae := hperlevel_poincare_ae)
      (hgrad_budget := hgrad_budget)
  refine ⟨C, hC, a, b, ?_⟩
  exact gaussianL1Distance'_quarter_of_max_bound (n := n)
    (f := S.F.f) (g := gaussianHalfspaceIndicator' n a b)
    (C := C) (ρ := S.ρ) (δ := S.δ) S.hρ S.hδ hs hmain

/-!
## `1/4`-power corollary

The previous lemma keeps the `max` structure inherited from the integrated time-reversal estimate.
If one additionally assumes `δ / √(1-ρ) ≤ 1`, the `max` collapses to a pure `1/4` power.
-/

lemma robust_gaussian_stability_1_func_regular_genuine_quarter
    (S : Section6Context n)
    (hs : S.δ / (1 - S.ρ).sqrt ≤ 1)
    (hsymm_sharp : Section6SharpProfile (n := n) S.F.f S.ρ S.δ S.r) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * (S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, a, b, hmain⟩ :=
    robust_gaussian_stability_1_func_regular_genuine (n := n)
      (S := S)
      (hsymm_sharp := hsymm_sharp)
  refine ⟨C, hC, a, b, ?_⟩
  exact gaussianL1Distance'_quarter_of_max_bound (n := n)
    (f := S.F.f) (g := gaussianHalfspaceIndicator' n a b)
    (C := C) (ρ := S.ρ) (δ := S.δ) S.hρ S.hδ hs hmain

lemma robust_gaussian_stability_1_func_regular_genuine_quarter_of_gmt_coarea
    (S : Section6Context n)
    (hs : S.δ / (1 - S.ρ).sqrt ≤ 1)
    (perimeterTerm : ℝ → ℝ)
    (hper_intg :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, MeasureTheory.IntegrableOn perimeterTerm (Set.Ioc (0 : ℝ) 1))
      (hperlevel_poincare_ae :
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
          (fun u : ℝ =>
              gaussianMeasure' n
                (symmDiff (Gaussian.superlevelSet (n := n) S.F.f u)
                  ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
            (fun u : ℝ => (1 / (1 - S.ρ)) * perimeterTerm u))
    (hcoarea_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in Set.Ioc (0 : ℝ) 1, perimeterTerm u) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n S.F.f (gaussianHalfspaceIndicator' n a b) ≤
          C * (S.δ / (1 - S.ρ).sqrt) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, a, b, hmain⟩ :=
    robust_gaussian_stability_1_func_regular_genuine_of_gmt_coarea (n := n)
      (S := S)
      (perimeterTerm := perimeterTerm)
      (hper_intg := hper_intg)
      (hperlevel_poincare_ae := hperlevel_poincare_ae) (hcoarea_budget := hcoarea_budget)
  refine ⟨C, hC, a, b, ?_⟩
  exact gaussianL1Distance'_quarter_of_max_bound (n := n)
    (f := S.F.f) (g := gaussianHalfspaceIndicator' n a b)
    (C := C) (ρ := S.ρ) (δ := S.δ) S.hρ S.hδ hs hmain

/-!
## Paper-sharp wrapper (functions): Route 2 entry

The literal 1-function robustness statement in `borell.tex` compares `f` to a smoothed halfspace
model `Φ(⟨a,x⟩ + b)`, formalized here as `cdfAffine`.

This theorem delegates to the Route 2 entry theorem. The inactive Route 1 hard-halfspace draft
and its additional analytic hypotheses are archived at the pointer below.
-/

lemma robust_gaussian_stability_1_func_regular_paperSharp
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          max (1 : ℝ) (1 / ε) *
            (δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, a, b, hL1⟩ :=
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_of_eta (n := n)
      (ε0 := ε) hε (f := f) (hf_meas := hf_meas) (hf_interior := hf_uniform_interior)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := δ) hδ)
  refine ⟨C, hC, a, b, ?_⟩
  -- Unfold the instantiated `η` on the right-hand side.
  simpa [add_assoc, add_left_comm, add_comm, mul_assoc] using hL1

/-!
### Route 1 hard-halfspace boundary

The archived statement records the Section 6 “paper-moment” route: it would derive the
paper-sharp symmetric-difference hypothesis internally and conclude closeness to a *hard*
halfspace indicator.  The active end-to-end theorems use the Route 2 smoothed-halfspace statement
above; the archived route is not a proof obligation of those theorems. Its final analytic wiring
remains unproved.
-/

-- Archived inactive Route 1 draft:
-- docs/comment-cleanup/proposed-archives/ChainAdapters-route1.txt


end Gaussian
