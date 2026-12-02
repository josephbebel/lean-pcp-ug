import Mathlib
import Gaussian.RobustBorell.NearOpt.Defs
import Gaussian.RobustBorell.TimeReversal.Integrated
import Gaussian.RobustBorell.Epigraph.LevelSetMeasurability
import Gaussian.RobustBorell.PerLevel.IntegratedFromSymmDiff
import Gaussian.RobustBorell.TimeReversal.Synchronize
import Gaussian.RobustBorell.SmoothedHalfspace.ScaledD0UnitInterval
import Gaussian.RobustBorell.SmoothedHalfspace.ScaledD0PaperWindow
import Gaussian.RobustBorell.Section6.SharpHypothesisDefs
import Gaussian.RobustBorell.Section6.SymmDiffSharpCore
import Gaussian.RobustBorell.PerLevel.SetLevelFromGMT
import Gaussian.Isoperimetry.ContinuityAtZero

/-!
# Integrated per-level L² bounds from symmetric difference

This module bounds the integral over levels `u ∈ (0,1]` of the `L²` distance between the
smoothed level sets `P_t 1_{f>u}` and a smoothed halfspace `P_t 1_B`, given an estimate of the
integrated symmetric difference `∫₀¹ γ({f>u} △ B) du` (Section 6 of Mossel–Neeman). The
variants accept an `L¹` bound or a bound expressed using `section6Eta`. The halfspace `B` and
the symmetric-difference estimate are hypotheses of these lemmas; this file does not derive
them from near-optimality. It also defines `RegularNearOptTimeReversalInputConclusion`, the
conclusion that the time-reversal step takes as input.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-! ## The time parameter and the time-reversal input -/

/-- Choose a “time” parameter `t > 0` with `exp(-t) = ρ`. -/
lemma exists_time_of_rho (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-t) = ρ :=
  exists_pos_time_exp_neg_eq ρ hρ

lemma contDiff_one_of_contDiff_three
    {f : (Fin n → ℝ) → ℝ} (hf_smooth : ContDiff ℝ 3 f) :
    ContDiff ℝ 1 f := by
  exact hf_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞))

/-- The input of the time-reversal step for `f`, `ρ` and `δ`: there are a time `t > 0`, a
halfspace `B = {x | ⟨a,x⟩ ≥ b}` and an error `0 ≤ η ≤ K (δ / √(1-ρ))^{1/2}` (for some `K > 0`)
such that the per-level distances `u ↦ ‖P_t 1_{f>u} - P_t 1_B‖` in `L¹` and `L²` are
a.e.-strongly measurable on `(0,1]` and the integrated `L²` distance
`∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du` is at most `η`. -/
abbrev RegularNearOptTimeReversalInputConclusion
    (f : (Fin n → ℝ) → ℝ) (ρ δ : ℝ) : Prop :=
  ∃ (t : ℝ) (a : Fin n → ℝ) (b : ℝ) (η : ℝ),
    0 < t ∧ 0 ≤ η ∧
    (∃ K : ℝ, 0 < K ∧ η ≤ K * (δ / (1 - ρ).sqrt) ^ (1 / 2 : ℝ)) ∧
    MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ =>
        l1Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
    MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
    (∫ u in Set.Ioc (0 : ℝ) 1,
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η

/--
Section 6: an integrated per-level `L²` bound, given a bound on the symmetric-difference
integral.

If `∫₀¹ γ({f>u} △ B) du ≤ η2²` for the halfspace `B = {x | ⟨a,x⟩ ≥ b}` and `t ≥ 0`, then
`∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du ≤ η2`.

The main work in the paper is the symmetric-difference bound; this lemma is the
measure-theoretic `L²`-from-`L¹` step.
-/
lemma section6_integrated_perlevel_l2_from_symmDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (η2 : ℝ) (hη20 : 0 ≤ η2)
    (hsymm :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u) ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
        η2 ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))) ≤ η2 := by
  classical
  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hg_meas :
      Measurable fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) := by
    simpa [B] using (measurable_perlevel_l2Dist (n := n) (f := f) hf_meas a b t)
  have hsymm_meas :
      Measurable fun u : ℝ => gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) := by
    exact measurable_perlevel_gaussianMeasure'_symmDiff_superlevelSet (n := n) (f := f) hf_meas B hB_meas
  have hbridge :=
    integral_perlevel_l2Dist_le_sqrt_integral_symmDiff (n := n) (f := f) hf_meas a b t ht
      hg_meas (by simpa [B] using hsymm_meas)
  have hsqrt :
      Real.sqrt
          (∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤
        η2 := by
    have := Real.sqrt_le_sqrt hsymm
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hη20, B] using this
  have hbridge' :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))) ≤
        Real.sqrt
          (∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) := by
    simpa [B] using hbridge
  have : (∫ u in Set.Ioc (0 : ℝ) 1,
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))) ≤ η2 :=
    le_trans hbridge' hsqrt
  simpa [B] using this

/--
Section 6 helper: integrated per-level `L²` bound from an `L¹` distance to an indicator.

This combines the layer-cake identity
`‖f - 1_B‖₁ = ∫₀¹ γ({f>u} △ B) du` together with
`∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du ≤ √(∫₀¹ γ({f>u} △ B) du)`.

It avoids any direct mention of the symmetric-difference integral in the inputs.
-/
lemma section6_integrated_perlevel_l2_from_l1Dist
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (η1 : ℝ) (hη10 : 0 ≤ η1)
    (hL1 :
      gaussianL1Distance' n f (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ≤ η1) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))) ≤
      Real.sqrt η1 := by
  classical
  let B : Set (Fin n → ℝ) := {x | b ≤ ∑ i : Fin n, a i * x i}
  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hsymmEq :
      gaussianL1Distance' n f (gaussianIndicator B) =
        ∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) :=
    gaussianL1Distance'_eq_integral_superlevel_symmDiff_indicator (n := n)
      (f := f) (B := B) hf_meas hf01 hB_meas
  have hsymm_le :
      (∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤ η1 := by
    have hL1' : gaussianL1Distance' n f (gaussianIndicator B) ≤ η1 := by
      -- `B = {x | ∑ i, a i * x i ≥ b}` up to rewriting `≥` as `≤`.
      simpa [B, ge_iff_le] using hL1
    simpa [hsymmEq] using hL1'
  have hsymm_sq_le :
      (∫ u in Set.Ioc (0 : ℝ) 1, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤
        (Real.sqrt η1) ^ 2 := by
    simpa [Real.sq_sqrt hη10] using hsymm_le
  have hper :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))) ≤
        Real.sqrt η1 :=
    section6_integrated_perlevel_l2_from_symmDiff (n := n)
      (f := f) (hf_meas := hf_meas) (a := a) (b := b) (t := t) (ht := ht)
      (η2 := Real.sqrt η1) (hη20 := Real.sqrt_nonneg _) (hsymm := hsymm_sq_le)
  simpa [B] using hper

/-- The integrated per-level `L²` bound of `section6_integrated_perlevel_l2_from_symmDiff` with
`η2 = section6Eta ρ δ r t f`. -/
lemma section6_integrated_perlevel_l2_from_section6Eta_symmDiff
    (f : (Fin n → ℝ) → ℝ)
    (ρ δ r t : ℝ)
    (ht : 0 ≤ t)
    (hf_meas : Measurable f)
    (a : Fin n → ℝ)
    (b : ℝ)
    (hsymm :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n
            (symmDiff (Gaussian.superlevelSet (n := n) f u)
              ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) ≤
        (section6Eta (n := n) ρ δ r t f) ^ 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
      section6Eta (n := n) ρ δ r t f := by
  exact section6_integrated_perlevel_l2_from_symmDiff (n := n)
    (f := f) (hf_meas := hf_meas) (a := a) (b := b) (t := t) (ht := ht)
    (η2 := section6Eta (n := n) ρ δ r t f)
    (hη20 := section6Eta_nonneg (n := n) ρ δ r t f)
    (hsymm := hsymm)

end Gaussian.RobustBorell
