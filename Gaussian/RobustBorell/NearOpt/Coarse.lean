import Gaussian.RobustBorell.NearOpt.SmoothedHalfspace
import Gaussian.RobustBorell.NearOpt.PerLevel
import Gaussian.RobustBorell.NearOpt.Genuine
import Gaussian.RobustBorell.NearOpt.GMT
import Gaussian.RobustBorell.NearOpt.Endpoints
import Gaussian.RobustBorell.NearOpt.Adapters

/-!
# Section 6 statements with the trivial error bound `η = 1`

The lemmas in the namespace `Gaussian.RobustBorell.Coarse` have the shape of the Section 6
statements of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, but with error
`η = 1`, which holds for any measurable `[0,1]`-valued `f` because all the distances involved are
at most `1`. They assume no near-optimality of `f`, and the halfspace they produce is
`{x | ∑ i, 0 * x i ≥ 0} = ℝⁿ`. The theorems with the paper's error terms do not use them.
-/

namespace Gaussian.RobustBorell

namespace Coarse

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-! ## Smoothed-halfspace approximation with `η = 1` -/

/--
For measurable `[0,1]`-valued `f`, there are `t ∈ (0,1)`, a halfspace and `η2 = 1` with
`‖P_t f - P_t 1_B‖₂ ≤ η2`. The witnesses are `t = 1/2` and `B = ℝⁿ` (`a = 0`, `b = 0`). The clause
`∃ K > 0, η2 ≤ K (δ/√(1-ρ))^{1/2}` holds for a suitable `K` depending on `δ` and `ρ`.
-/
lemma section6_smoothed_halfspace_l2
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℝ) (a : Fin n → ℝ) (b : ℝ) (η2 : ℝ),
      0 < t ∧ t < 1 ∧ 0 ≤ η2 ∧ η2 ≤ 1 ∧
      η2 = 1 ∧
      (∃ K : ℝ, 0 < K ∧ η2 ≤ K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η2 := by
  classical
  refine ⟨(1 / 2 : ℝ), (fun _i => 0), 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    rfl, ?_, ?_⟩
  · have hpos : 0 < (δ / (1 - ρ).sqrt) ^ (2⁻¹ : ℝ) := by
      have hδ' : 0 < δ / (1 - ρ).sqrt := by
        have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
        have hsqrt : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 (by linarith [h1mρ])
        exact div_pos hδ hsqrt
      exact Real.rpow_pos_of_pos hδ' (2⁻¹ : ℝ)
    refine ⟨((δ / (1 - ρ).sqrt) ^ (2⁻¹ : ℝ))⁻¹, by simpa using inv_pos.2 hpos, ?_⟩
    have hs : (δ / (1 - ρ).sqrt) ^ (2⁻¹ : ℝ) ≠ 0 := ne_of_gt hpos
    have hmul :
        ((δ / (1 - ρ).sqrt) ^ (2⁻¹ : ℝ))⁻¹ * (δ / (1 - ρ).sqrt) ^ (2⁻¹ : ℝ) = 1 := by
      simpa using (inv_mul_cancel₀ (a := (δ / (1 - ρ).sqrt) ^ (2⁻¹ : ℝ)) hs)
    simp [hmul]
  · have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hf_range
    have hPt01 :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n (1 / 2 : ℝ) f x ∧
            ornsteinUhlenbeck' n (1 / 2 : ℝ) f x ≤ 1 := by
      intro x
      simpa using
        ornsteinUhlenbeck'_range_01 (n := n) (t := (1 / 2 : ℝ)) (f := f) (hf := hf01) x
    let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, (0 : ℝ) * x i ≥ (0 : ℝ)}
    have hB01 :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n (1 / 2 : ℝ) (gaussianIndicator (n := n) B) x ∧
            ornsteinUhlenbeck' n (1 / 2 : ℝ) (gaussianIndicator (n := n) B) x ≤ 1 := by
      intro x
      simpa using
        ornsteinUhlenbeck'_range_01 (n := n) (t := (1 / 2 : ℝ)) (f := gaussianIndicator (n := n) B)
          (hf := fun y => setIndicator'_bounded B y) x
    have hPt_meas : Measurable (ornsteinUhlenbeck' n (1 / 2 : ℝ) f) :=
      measurable_ornsteinUhlenbeck'_core (1 / 2 : ℝ) f hf_meas
    have hInd_meas : Measurable (gaussianIndicator (n := n) B) := by
      have hB_meas : MeasurableSet B := by
        -- Measurability of `B` from its defining linear inequality.
        have hB' : B = {x : Fin n → ℝ | (0 : ℝ) ≤ ∑ i : Fin n, (0 : ℝ) * x i} := by
          ext x
          simp [B, ge_iff_le]
        rw [hB']
        apply measurableSet_le measurable_const
        exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite (by simpa using hB_meas) measurable_const measurable_const
    have hPtB_meas :
        Measurable (ornsteinUhlenbeck' n (1 / 2 : ℝ) (gaussianIndicator (n := n) B)) :=
      measurable_ornsteinUhlenbeck'_core (1 / 2 : ℝ) (gaussianIndicator (n := n) B) hInd_meas
    have hle :=
      gaussianL2Distance'_le_one_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n (1 / 2 : ℝ) f)
        (h := ornsteinUhlenbeck' n (1 / 2 : ℝ) (gaussianIndicator (n := n) B))
        (hg01 := hPt01) (hh01 := hB01) hPt_meas hPtB_meas
    simpa [B] using hle

/-! ## Integrated per-level `L²` bound with `η = 1` -/

/--
With `η2 = 1`, the integral over levels `u ∈ (0,1]` of `‖P_t 1_{f>u} - P_t 1_B‖₂` is at most
`η2`, since each integrand is at most `1`. The hypothesis `hclose` is not used.
-/
lemma section6_integrated_perlevel_l2
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) (η2 : ℝ) (hη20 : 0 ≤ η2)
    (hclose :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η2)
    (hη2 : η2 = 1) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η2 := by
  subst hη2
  have hle_one :
      ∀ u : ℝ,
        l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ 1 := by
    intro u
    have hA01 :
        ∀ x, 0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ∧
          ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ≤ 1 := by
      intro x
      simpa using
        ornsteinUhlenbeck'_range_01 (n := n) (t := t)
          (f := gaussianIndicator (Gaussian.superlevelSet (n := n) f u))
          (hf := fun y => setIndicator'_bounded (Gaussian.superlevelSet (n := n) f u) y) x
    have hB01 :
        ∀ x, 0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}) x ∧
          ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}) x ≤ 1 := by
      intro x
      simpa using
        ornsteinUhlenbeck'_range_01 (n := n) (t := t)
          (f := gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})
          (hf := fun y => setIndicator'_bounded {x | ∑ i : Fin n, a i * x i ≥ b} y) x
    have hA_meas : Measurable (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) := by
      have hAu_meas : MeasurableSet (Gaussian.superlevelSet (n := n) f u) :=
        measurableSet_superlevelSet (n := n) hf_meas u
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite (by simpa using hAu_meas) measurable_const measurable_const
    have hB_meas : Measurable (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}) := by
      have hBset : MeasurableSet {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} := by
        apply measurableSet_le measurable_const
        exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite (by simpa using hBset) measurable_const measurable_const
    have hPtA_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u))) :=
      measurable_ornsteinUhlenbeck'_core t
        (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) hA_meas
    have hPtB_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) :=
      measurable_ornsteinUhlenbeck'_core t
        (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}) hB_meas
    simpa [l2Dist] using
      gaussianL2Distance'_le_one_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (h := ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
        (hg01 := hA01) (hh01 := hB01) hPtA_meas hPtB_meas
  have h_meas_u :
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    aestronglyMeasurable_perlevel_l2Dist (n := n) (f := f) hf_meas a b t
  have h_int :
      MeasureTheory.Integrable
        (fun u : ℝ =>
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MeasureTheory.Integrable.of_bound h_meas_u 1 ?_
    filter_upwards with u
    have : 0 ≤ l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
      exact Real.sqrt_nonneg _
    have hle : l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ 1 :=
      hle_one u
    simpa [Real.norm_eq_abs, abs_of_nonneg this] using hle
  have h_le :
      (∫ u in Set.Ioc (0 : ℝ) 1,
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
        ∫ _u in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
    refine MeasureTheory.integral_mono h_int (by simp) ?_
    intro u
    exact hle_one u
  simpa using (h_le.trans_eq (by simp))

/-! ## Time-reversal input with `η = 1` -/

/-- Combines `section6_smoothed_halfspace_l2` and `section6_integrated_perlevel_l2`: for
measurable `[0,1]`-valued `f` there are `t > 0`, a halfspace `B` and `0 ≤ η2 ≤ 1` bounding both
`‖P_t f - P_t 1_B‖₂` and the integrated per-level `L²` distance. No near-optimality is assumed. -/
lemma near_opt_to_smoothed_halfspace_l2
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ):
    ∃ (t : ℝ) (a : Fin n → ℝ) (b : ℝ) (η2 : ℝ),
      0 < t ∧ 0 ≤ η2 ∧ η2 ≤ 1 ∧
      (∃ K : ℝ, 0 < K ∧ η2 ≤ K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η2 ∧
      (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η2 := by
  obtain ⟨t, a, b, η2, ht, _ht1, hη20, hη21, hη2eq, hη2_def, hclose⟩ :=
    section6_smoothed_halfspace_l2 (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
  have hδ2_int :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η2 :=
    section6_integrated_perlevel_l2 (n := n)
      (f := f) (hf_meas := hf_meas) (a := a) (b := b) (t := t)
      (η2 := η2) (hη20 := hη20) (hclose := hclose) (hη2 := hη2eq)
  exact ⟨t, a, b, η2, ht, hη20, hη21, hη2_def, hclose, hδ2_int⟩

/-- The statement of `RegularNearOptTimeReversalInputConclusion` with the additional bound `η ≤ 1`,
for every measurable `[0,1]`-valued `f`, obtained from `near_opt_to_smoothed_halfspace_l2` with
`η = 1`. No near-optimality is assumed. -/
lemma regular_near_opt_to_time_reversal_input
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℝ) (a : Fin n → ℝ) (b : ℝ) (η : ℝ),
      0 < t ∧ 0 ≤ η ∧ η ≤ 1 ∧
      (∃ K : ℝ, 0 < K ∧ η ≤ K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) ∧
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
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η := by
  obtain ⟨t, a, b, η2, ht, hη20, hη21, hη2_def, _hclose, hδ2_int⟩ :=
    near_opt_to_smoothed_halfspace_l2 (n := n) (f := f) hf_meas hf_range ρ hρ δ hδ
  obtain ⟨hδ1_meas, hδ2_meas⟩ :=
    aestronglyMeasurable_perlevel_l1_l2 (n := n) (f := f) hf_meas (a := a) (b := b) (t := t)
  refine ⟨t, a, b, η2, ht, hη20, hη21, hη2_def, hδ1_meas, hδ2_meas, hδ2_int⟩

end Coarse

end Gaussian.RobustBorell
