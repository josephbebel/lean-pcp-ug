import Gaussian.RobustBorell.NearOpt.SmoothedHalfspace
import Gaussian.RobustBorell.NearOpt.PerLevel
import Gaussian.RobustBorell.NearOpt.Genuine
import Gaussian.RobustBorell.NearOpt.GMT
import Gaussian.RobustBorell.NearOpt.Endpoints
import Gaussian.RobustBorell.Section6.SharpHypothesisBuilders

/-!
# Section 6 time-reversal input from coarea-type hypotheses

Two variants of the Section 6 time-reversal input theorem
`regular_near_opt_to_time_reversal_input_genuine_sharp` (Mossel–Neeman, *Robust optimality of
Gaussian noise stability*), in which the integrated symmetric-difference bound
`Section6SharpSymmDiffHypothesis` is derived from an almost-every-level Poincaré-type bound
`γ({f > u} △ B) ≤ P(u) / (1-ρ)` by a perimeter term `P(u)`, together with a bound on `∫₀¹ P(u) du`.

Both theorems take `S : Section6Context n`, which has no instances, so they hold vacuously.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- Under `S : Section6Context n`, an integrable perimeter term `P` on `(0,1]` with
`γ({f > u} △ B) ≤ P(u)/(1-ρ)` for almost every `u ∈ (0,1]` and every halfspace `B`, and
`∫₀¹ P ≤ (1-ρ) η(t)²` (`η = section6Eta`), the time-reversal input
`RegularNearOptTimeReversalInputConclusion` holds. -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_gmt_coarea
    (S : Section6Context n)
    (perimeterTerm : ℝ → ℝ)
    (hper_intg :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        MeasureTheory.IntegrableOn perimeterTerm (Set.Ioc (0 : ℝ) 1))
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
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_gmt_coarea
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        perimeterTerm hper_intg hperlevel_poincare_ae hcoarea_budget)

/-- The case of `regular_near_opt_to_time_reversal_input_genuine_of_gmt_coarea` in which the
perimeter term is the Gaussian perimeter of `{f > u}`; the coarea formula bounds its integral by
`∫ |∇f|`, which is assumed at most `(1-ρ) η(t)²`. -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_strictCoarea_profile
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
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_strictCoarea_profile
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        S.F.measurable S.F.smooth S.F.range01 hf_grad_int hperlevel_poincare_ae hgrad_budget)

end Gaussian.RobustBorell
