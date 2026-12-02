import Gaussian.RobustBorell.NearOpt.SmoothedHalfspace
import Gaussian.RobustBorell.NearOpt.PerLevel
import Gaussian.RobustBorell.NearOpt.Genuine
import Gaussian.RobustBorell.NearOpt.GMT
import Gaussian.RobustBorell.NearOpt.Endpoints
import Gaussian.RobustBorell.NearOpt.Coarea
import Gaussian.RobustBorell.Section6.SharpHypothesisBuilders
import Gaussian.RobustBorell.PerLevel.PoincareGMT
import Gaussian.RobustBorell.PerLevel.SetLevelFromGMT

/-!
# Section 6 time-reversal input from Poincaré-type perimeter hypotheses

The standing assumptions of the one-function argument of Section 6 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*, are the fields of `Section6Context`. Under them, and under
one of several Poincaré-type hypotheses bounding `γ({f > u} △ B)` by a Gaussian perimeter functional
of the level set `{f > u}` (per level, for almost every level, with a test field chosen per halfspace,
or set-level), together with a bound on `∫ |∇f|`, the theorems of this file conclude
`RegularNearOptTimeReversalInputConclusion`: a time `t > 0` and a halfspace `B` such that the
integrated `L²` distance `∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du` is small. The file also states the
smoothed-halfspace approximation `section6_smoothed_halfspace_l2`.

`Section6Context` has no instances (its field `hβL` fails as `t → 0`; see its docstring), so every
theorem of this file holds vacuously. The Poincaré-type hypotheses are themselves false or
inconsistent for `[0,1]`-valued `f` (see the docstrings of `PerLevelPoincareGMTBoundaryFunctional`
and `SetLevelPoincareGMTBoundaryFunctional`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- Under `S : Section6Context n`, integrability of `|∇f|`, the per-level Poincaré-type
inequality `PerLevelPoincareGMTBoundaryFunctional` with a test field `G`, and the gradient bound
`∫ |∇f| ≤ (1-ρ) η(t)²` with `η = section6Eta`, the time-reversal input
`RegularNearOptTimeReversalInputConclusion` holds for `f`, `ρ`, `δ`. -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctional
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
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctional
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        S.F.measurable S.F.smooth S.F.range01 hf_grad_int G hperlevel hgrad_budget)

/-- The variant of
`regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctional` in which
the per-level inequality is assumed only for almost every level
(`PerLevelPoincareGMTBoundaryFunctionalAE`). -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctionalAE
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
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAE
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        S.F.measurable S.F.smooth S.F.range01 hf_grad_int G hperlevel_ae hgrad_budget)

/-- The variant of
`regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctional` in which
the per-level inequality holds for almost every level with a test field depending on the halfspace
(`PerLevelPoincareGMTBoundaryFunctionalAEExistsField`). -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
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
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_perLevelPoincareGMTBoundaryFunctionalAEExistsField
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        S.F.measurable S.F.smooth S.F.range01 hf_grad_int hperlevel_ae_exists hgrad_budget)

/-- The variant of
`regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctional` with the
set-level inequality `SetLevelPoincareGMTBoundaryFunctional` (for all measurable sets) in place of
the per-level one. -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_setLevelPoincareGMTBoundaryFunctional
    (S : Section6Context n)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (G : GaussianTestField n)
    (hset :
      SetLevelPoincareGMTBoundaryFunctional (n := n) S.ρ G)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_setLevelPoincareGMTBoundaryFunctional
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        S.F.measurable S.F.smooth S.F.range01 hf_grad_int G hset hgrad_budget)

/-- The variant of
`regular_near_opt_to_time_reversal_input_genuine_of_perLevelPoincareGMTBoundaryFunctional` with the
set-level inequality on the superlevel sets of `f`, one test field per halfspace
(`SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels`). -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels
    (S : Section6Context n)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' S.F.f x i))
        (gaussianPi n))
    (hset_super :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels (n := n) S.F.f S.ρ)
    (hgrad_budget :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' S.F.f x i) ∂(gaussianPi n)) ≤
          (1 - S.ρ) * (section6Eta (n := n) S.ρ S.δ S.r t S.F.f) ^ 2) :
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp :=
      section6SharpSymmDiffHypothesis_of_setLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevels
        (n := n) (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) S.hρ
        S.F.measurable S.F.smooth S.F.range01 hf_grad_int hset_super hgrad_budget)

/-! ## Smoothed halfspace approximation -/

/-- Smoothed halfspace approximation in Section 6, derived from
`section6_smoothed_halfspace_l2_from_scaledD0`: under `S : Section6Context n` there are
`t ∈ (0,1)`, a halfspace `{⟨a,x⟩ ≥ b}` and `η ≥ 0` with
`‖P_t f - P_{t'} 1_{⟨a,x⟩ ≥ b}‖₂ ≤ η`, where `t'` is the time attached to the slope norm of the
expected gradient of `v_t f`.

The clause `∃ K > 0, η ≤ K (δ/√(1-ρ))^{1/2}` places no constraint on `η`: the proof takes
`K = 1 + η / (δ/√(1-ρ))^{1/2}`, which depends on `η` and hence on `f`. -/
lemma section6_smoothed_halfspace_l2
    (S : Section6Context n) :
    ∃ (t : ℝ) (t' : ℝ) (a : Fin n → ℝ) (b : ℝ) (η : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ η ∧
      (∃ K : ℝ, 0 < K ∧ η ≤ K * (S.δ / (1 - S.ρ).sqrt) ^ (1/2 : ℝ)) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t S.F.f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η ∧
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t S.F.f))) := by
  obtain ⟨t, ht, t', a, b, ⟨ht'_eq, hclose⟩⟩ :=
    section6_smoothed_halfspace_l2_from_scaledD0 (n := n)
      (S := S)
  -- `η` is the explicit bound of `section6_smoothed_halfspace_l2_from_scaledD0`.
  let η : ℝ :=
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (1 / (4 * (1 - S.ρ))) *
        Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - S.r)) *
          ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t S.r) ^ S.r)))
  have hη0 : 0 ≤ η := by
    have : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h : 0 < Real.sqrt (2 * Real.pi) := by
        have : 0 < (2 * Real.pi : ℝ) := by nlinarith [Real.pi_pos]
        exact Real.sqrt_pos.2 this
      exact (inv_pos.2 h).le
    refine mul_nonneg this ?_
    refine mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hη_def :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t S.F.f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η := by
    simpa [η] using hclose
  have hηδ :
      ∃ K : ℝ, 0 < K ∧ η ≤ K * (S.δ / (1 - S.ρ).sqrt) ^ (1/2 : ℝ) := by
    -- Choose `K := 1 + η / s` where `s = ((δ / √(1-ρ))^(1/2))`.
    have h1mρ : 0 < 1 - S.ρ := by linarith [S.hρ.2]
    have hsqrt : 0 < (1 - S.ρ).sqrt := Real.sqrt_pos.2 h1mρ
    have hδ' : 0 < S.δ / (1 - S.ρ).sqrt := div_pos S.hδ hsqrt
    have hs : 0 < (S.δ / (1 - S.ρ).sqrt) ^ (1/2 : ℝ) := by
      exact Real.rpow_pos_of_pos hδ' (1/2 : ℝ)
    let s : ℝ := (S.δ / (1 - S.ρ).sqrt) ^ (1/2 : ℝ)
    have hs0 : 0 < s := by simpa [s] using hs
    refine ⟨1 + η / s, by positivity, ?_⟩
    have hs_ne : s ≠ 0 := hs0.ne'
    calc
      η ≤ η + s := by linarith [hs0.le]
      _ = (1 + η / s) * s := by
            field_simp [hs_ne]
            ring
  refine ⟨t, t', a, b, η, ht, hη0, hηδ, hη_def, ht'_eq⟩

end Gaussian.RobustBorell
