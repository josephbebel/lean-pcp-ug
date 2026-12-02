import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Basics
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Plackett
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperHalfspace
import Gaussian.RobustBorell.TimeReversal.Integrated
import Gaussian.RobustBorell.TimeReversal.SetFinish
import Gaussian.Borell.Crossing
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import ForMathlib.MeasureTheory.IntegralConstCompat

/-!
# Excluding a degenerate slope in the set form of the robust theorem

Two estimates used in the final step of the set version of the robust Borell inequality
(Mossel–Neeman, *Robust optimality of Gaussian noise stability*), for a set `A` of Gaussian
measure `1/2`:

* if `P_t 1_A` is within `ε` of the constant `1/2` in `L²`, where `θ = e^{-t}`, then the
  θ-noise stability of `A` is at most `1/4 + ε/2`
  (`gaussianNoiseStabilitySet_le_quarter_add_half_mul_l2Dist_to_const_half`);
* for `θ ∈ [sin(ε/2), sin ε]` with `0 < ε < π/2`, Borell's optimum satisfies
  `borellJ(1/2, 1/2; θ) ≥ 1/4 + ε/(4π)`
  (`borellJ_half_half_ge_quarter_add_eps_div_four_pi_of_mem_thetaWindow`), via the identity
  `borellJ(1/2, 1/2; ρ) = 1/2 - arccos ρ / (2π)`.

For `θ` in that window, a set whose θ-noise stability is close to `borellJ(1/2, 1/2; θ)` therefore
cannot have `P_t 1_A` close to the constant `1/2` in `L²`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace BorellTexUniform

/-- For `e^{-t} = ρ`, `E[1_A · P_t 1_A]` is the ρ-noise stability of `A`. -/
lemma gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (ρ t : ℝ)
    (hρt : Real.exp (-t) = ρ) :
    gaussianMean n (fun x =>
        gaussianIndicator (n := n) A x *
          ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) =
      gaussianNoiseStabilitySet (n := n) A ρ := by
  have hmean :=
    NormNoiseSensPaper.gaussianMean_mul_gaussianNoiseOp_indicator_eq_gaussianExpectation (n := n)
      (ρ := ρ) (B := A) (B' := A) hA hA
  have hstab :
      gaussianNoiseStabilitySet (n := n) A ρ =
        gaussianExpectation (n := n) ρ (fun x y =>
          gaussianIndicator (n := n) A x * gaussianIndicator (n := n) A y) := by
    unfold gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability gaussianExpectation
      gaussianIndicator setIndicator'
    simp [mul_comm]
  have hmean' :
      gaussianMean n (fun x =>
          gaussianIndicator (n := n) A x *
            gaussianNoiseOp n ρ (gaussianIndicator (n := n) A) x) =
        gaussianNoiseStabilitySet (n := n) A ρ :=
    hmean.trans hstab.symm
  simpa [ornsteinUhlenbeck', hρt] using hmean'

/-- If `γ(A) = 1/2`, `0 < θ < 1`, and `P_t 1_A` with `t = -log θ` is within `εTR` of the constant
`1/2` in `L²(γ)`, then the θ-noise stability of `A` is at most `1/4 + εTR/2`. -/
lemma gaussianNoiseStabilitySet_le_quarter_add_half_mul_l2Dist_to_const_half
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (θ : ℝ) (hθ : 0 < θ ∧ θ < 1)
    {εTR : ℝ}
    (hclose :
      l2Dist (ornsteinUhlenbeck' n (-Real.log θ) (gaussianIndicator (n := n) A))
        (fun _ => (1 / 2 : ℝ)) ≤ εTR) :
    gaussianNoiseStabilitySet (n := n) A θ ≤ (1 / 4 : ℝ) + εTR / 2 := by
  classical
  have hρt : Real.exp (-(-Real.log θ)) = θ := by
    simpa using (Real.exp_log hθ.1)
  set PtA : (Fin n → ℝ) → ℝ :=
    ornsteinUhlenbeck' n (-Real.log θ) (gaussianIndicator (n := n) A)
  have hstab :
      gaussianNoiseStabilitySet (n := n) A θ =
        gaussianMean n (fun x => gaussianIndicator (n := n) A x * PtA x) := by
    symm
    simpa [PtA] using
      (gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
        (A := A) hA (ρ := θ) (t := -Real.log θ) hρt)
  have hmean_ind :
      gaussianMean n (gaussianIndicator (n := n) A) = (1 / 2 : ℝ) := by
    have h := gaussianMean_gaussianIndicator (n := n) A hA
    simpa [h] using hμ
  have hPt_mean :
      gaussianMean n PtA = (1 / 2 : ℝ) := by
    have hf_int := integrable_gaussianIndicator (n := n) A hA
    have hpres :=
      ornsteinUhlenbeck'_preserves_mean (n := n) (f := gaussianIndicator (n := n) A)
        hf_int (-Real.log θ) (by
          have hlog_nonpos : Real.log θ ≤ 0 := Real.log_nonpos hθ.1.le hθ.2.le
          have : 0 ≤ -Real.log θ := by linarith
          exact this)
    simpa [PtA, hmean_ind] using hpres
  -- The centered term is at most `εTR/2`, since `|1_A - 1/2| = 1/2` and `L¹ ≤ L²` on a
  -- probability space.
  have hcenter_le :
      gaussianMean n (fun x =>
          (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) *
            (PtA x - (1 / 2 : ℝ))) ≤
        εTR / 2 := by
    have hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1 := by
      simpa [PtA] using
        range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) (-Real.log θ)
    have hconst01 : ∀ _x : Fin n → ℝ, 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := by
      intro _x
      constructor <;> norm_num
    have hPt_meas : Measurable PtA := by
      simpa [PtA] using
        (measurable_ornsteinUhlenbeck' (n := n) (t := -Real.log θ)
          (f := gaussianIndicator (n := n) A) (Gaussian.measurable_gaussianIndicator (n := n) A hA))
    have hconst_meas : Measurable (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) := measurable_const
    have hL1_le_L2 :
        gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) ≤
          gaussianL2Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) :=
      gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
        (g := PtA)
        (h := fun _ : Fin n → ℝ => (1 / 2 : ℝ))
        hPtA01 hconst01 hPt_meas hconst_meas
    have hL2 :
        gaussianL2Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) ≤ εTR := by
      simpa [PtA, l2Dist] using hclose
    have hL1 : gaussianL1Distance' n
        PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) ≤ εTR := le_trans hL1_le_L2 hL2
    -- `|1_A - 1/2| = 1/2` pointwise.
    have habs :
        ∀ x, |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| = (1 / 2 : ℝ) := by
      intro x
      by_cases hx : x ∈ A
      · simpa [gaussianIndicator, setIndicator', hx] using
          (show |(1 : ℝ) - (1 / 2 : ℝ)| = (1 / 2 : ℝ) by norm_num)
      · simp [gaussianIndicator, setIndicator', hx]
    -- Conclude by `|E[hk]| ≤ (1/2) * E[|k|]`.
    unfold gaussianMean
    have :
        ∫ x : Fin n → ℝ,
            (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) *
              (PtA x - (1 / 2 : ℝ))
          ∂gaussianPi n ≤ εTR / 2 := by
      have habs_le :
          |∫ x : Fin n → ℝ,
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) *
                (PtA x - (1 / 2 : ℝ)) ∂gaussianPi n| ≤
            (1 / 2 : ℝ) * gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) := by
        have :=
          MeasureTheory.abs_integral_le_integral_abs (f := fun x : Fin n → ℝ =>
            (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) *
              (PtA x - (1 / 2 : ℝ)))
            (μ := gaussianPi n)
        -- Replace `|1_A - 1/2|` by `1/2` pointwise.
        have hbound :
            (∫ x : Fin n → ℝ,
                |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| * |PtA x - (1 / 2 : ℝ)|
              ∂gaussianPi n) =
              (1 / 2 : ℝ) *
                gaussianL1Distance' n
                  PtA
                  (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) := by
          have hpoint :
              (fun x : Fin n → ℝ =>
                  |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| * |PtA x - (1 / 2 : ℝ)|) =
                fun x : Fin n → ℝ => (1 / 2 : ℝ) * |PtA x - (1 / 2 : ℝ)| := by
            funext x
            rw [habs x]
          -- Pull out the constant and recognize `gaussianL1Distance'`.
          have hpull :
              (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * |PtA x - (1 / 2 : ℝ)| ∂gaussianPi n) =
                (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, |PtA x - (1 / 2 : ℝ)| ∂gaussianPi n) := by
            simpa using
              (ForMathlib.Compat.integral_const_mul' (μ := gaussianPi n) (r := (1 / 2 : ℝ))
                (f := fun x : Fin n → ℝ => |PtA x - (1 / 2 : ℝ)|))
          calc
            (∫ x : Fin n → ℝ, |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| * |PtA x - (1 / 2 : ℝ)|
                ∂gaussianPi n)
                =
                ∫ x : Fin n → ℝ, (1 / 2 : ℝ) * |PtA x - (1 / 2 : ℝ)| ∂gaussianPi n := by
                  have hrewrite :
                      (∀ᵐ x : Fin n → ℝ ∂gaussianPi n,
                        |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| * |PtA x - (1 / 2 : ℝ)| =
                          (1 / 2 : ℝ) * |PtA x - (1 / 2 : ℝ)|) := by
                    refine Filter.Eventually.of_forall ?_
                    intro x
                    simpa using congrArg (fun f => f x) hpoint
                  simpa using (MeasureTheory.integral_congr_ae hrewrite)
            _ = (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, |PtA x - (1 / 2 : ℝ)| ∂gaussianPi n) := hpull
            _ = (1 / 2 : ℝ) * gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) := by
                  unfold gaussianL1Distance'
                  simp
        refine le_trans this ?_
        calc
          (∫ x : Fin n → ℝ,
                |(gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) *
                    (PtA x - (1 / 2 : ℝ))| ∂gaussianPi n)
              =
              ∫ x : Fin n → ℝ,
                |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| * |PtA x - (1 / 2 : ℝ)| ∂gaussianPi n := by
                  simp [abs_mul]
          _ = (1 / 2 : ℝ) * gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) := hbound
          _ ≤ (1 / 2 : ℝ) * gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) := le_rfl
      have : (1 / 2 : ℝ) * gaussianL1Distance' n
            PtA (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) ≤ εTR / 2 := by
        nlinarith [hL1]
      have hle := le_trans (le_abs_self _) (le_trans habs_le this)
      simpa using hle
    simpa [gaussianMean] using this
  -- Decompose `Stab` as `1/4 + centered_term`.
  have hdecomp :
      gaussianNoiseStabilitySet (n := n) A θ =
        (1 / 4 : ℝ) +
          gaussianMean n (fun x =>
            (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ))) := by
    classical
    -- Expand pointwise and use `E[1_A] = E[PtA] = 1/2` to cancel the linear terms.
    set μ : MeasureTheory.Measure (Fin n → ℝ) := gaussianPi n
    have h_ind_int : MeasureTheory.Integrable (gaussianIndicator (n := n) A) μ := by
      simpa [μ] using integrable_gaussianIndicator (n := n) A hA
    have hPt_meas : Measurable PtA := by
      simpa [PtA] using
        (measurable_ornsteinUhlenbeck' (n := n) (t := -Real.log θ)
          (f := gaussianIndicator (n := n) A) (Gaussian.measurable_gaussianIndicator (n := n) A hA))
    have hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1 := by
      simpa [PtA] using
        range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) (-Real.log θ)
    have hPt_int : MeasureTheory.Integrable PtA μ := by
      refine MeasureTheory.Integrable.of_bound hPt_meas.aestronglyMeasurable 1 ?_
      filter_upwards with x
      have hx := hPtA01 x
      have habs : |PtA x| ≤ 1 := by
        refine abs_le.2 ?_
        exact ⟨by linarith [hx.1], hx.2⟩
      simpa [Real.norm_eq_abs] using habs
    have hIa : (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂μ) = (1 / 2 : ℝ) := by
      simpa [gaussianMean, μ] using hmean_ind
    have hIb : (∫ x : Fin n → ℝ, PtA x ∂μ) = (1 / 2 : ℝ) := by
      simpa [gaussianMean, μ] using hPt_mean
    have hIconst : (∫ _x : Fin n → ℝ, (1 / 2 : ℝ) ∂μ) = (1 / 2 : ℝ) := by
      simp [μ]
    have hIind_sub : (∫ x : Fin n → ℝ, (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) ∂μ) = 0 := by
      have hsub := MeasureTheory.integral_sub (μ := μ) h_ind_int
        (MeasureTheory.integrable_const (c := (1 / 2 : ℝ)))
      -- `∫ (a - 1/2) = ∫ a - ∫ 1/2 = 1/2 - 1/2 = 0`.
      simpa [hIa, hIconst] using hsub
    have hIPt_sub : (∫ x : Fin n → ℝ, (PtA x - (1 / 2 : ℝ)) ∂μ) = 0 := by
      have hsub := MeasureTheory.integral_sub (μ := μ) hPt_int
        (MeasureTheory.integrable_const (c := (1 / 2 : ℝ)))
      simpa [hIb, hIconst] using hsub
    -- Pointwise identity: `a*b = centered + 1/2*a + 1/2*b - 1/4`.
    have hpoint :
        (fun x : Fin n → ℝ => gaussianIndicator (n := n) A x * PtA x) =
          fun x : Fin n → ℝ =>
            (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
              (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
              (1 / 2 : ℝ) * PtA x - (1 / 4 : ℝ) := by
      funext x
      ring
    have hmean_prod :
        gaussianMean n (fun x => gaussianIndicator (n := n) A x * PtA x) =
          (1 / 4 : ℝ) +
            gaussianMean n (fun x =>
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ))) := by
      classical
      have hcenter_int :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ))) μ := by
        have h_ind_meas :
            Measurable (gaussianIndicator (n := n) A) :=
          Gaussian.measurable_gaussianIndicator (n := n) A hA
        have hPt_meas : Measurable PtA := by
          simpa [PtA] using
            (measurable_ornsteinUhlenbeck' (n := n) (t := -Real.log θ)
              (f := gaussianIndicator (n := n) A) (Gaussian.measurable_gaussianIndicator (n := n) A hA))
        refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
        ·
          have : Measurable fun x : Fin n → ℝ =>
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) := by
            exact (h_ind_meas.sub measurable_const).mul (hPt_meas.sub measurable_const)
          exact this.aestronglyMeasurable
        ·
          filter_upwards with x
          have hax : |gaussianIndicator (n := n) A x - (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) := by
            by_cases hx : x ∈ A
            · simpa [gaussianIndicator, setIndicator', hx] using
                (show |(1 : ℝ) - (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) by norm_num)
            · simp [gaussianIndicator, setIndicator', hx]
          have hbx : |PtA x - (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) := by
            have hx := hPtA01 x
            refine abs_le.2 ?_
            constructor <;> linarith [hx.1, hx.2]
          have : |(gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ))| ≤ 1 := by
            have : |(gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ))| ≤
                (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
              simpa [abs_mul] using mul_le_mul hax hbx (abs_nonneg _) (by linarith)
            nlinarith
          simpa [Real.norm_eq_abs] using this
      -- Integrability for linear terms.
      have h_ind_half_int :
          MeasureTheory.Integrable (fun x : Fin n → ℝ => (1 / 2 : ℝ) * gaussianIndicator (n := n) A x) μ := by
        simpa [mul_assoc] using h_ind_int.const_mul (1 / 2 : ℝ)
      have hPt_half_int :
          MeasureTheory.Integrable (fun x : Fin n → ℝ => (1 / 2 : ℝ) * PtA x) μ := by
        simpa [mul_assoc] using hPt_int.const_mul (1 / 2 : ℝ)
      have hsum1_int :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * gaussianIndicator (n := n) A x) μ :=
        hcenter_int.add h_ind_half_int
      have hsum2_int :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                (1 / 2 : ℝ) * PtA x) μ :=
        hsum1_int.add hPt_half_int
      have hRHS_int :
          MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                (1 / 2 : ℝ) * PtA x - (1 / 4 : ℝ)) μ :=
        hsum2_int.sub (MeasureTheory.integrable_const (c := (1 / 4 : ℝ)))

      unfold gaussianMean
      -- Rewrite the product integral using the pointwise identity.
      have hInt_prod :
          (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * PtA x ∂μ) =
            ∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                  (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                  (1 / 2 : ℝ) * PtA x - (1 / 4 : ℝ) ∂μ := by
        simp [μ, hpoint]

      -- Split the RHS integral and simplify using the known means.
      have hInt_sub :
          (∫ x : Fin n → ℝ,
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                (1 / 2 : ℝ) * PtA x - (1 / 4 : ℝ) ∂μ)
            =
            (∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                  (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                  (1 / 2 : ℝ) * PtA x ∂μ)
              - (∫ _x : Fin n → ℝ, (1 / 4 : ℝ) ∂μ) := by
        simpa [sub_eq_add_neg, add_assoc] using
          (MeasureTheory.integral_sub (μ := μ) hsum2_int (MeasureTheory.integrable_const (c := (1 / 4 : ℝ))))

      have hInt_add1 :
          (∫ x : Fin n → ℝ,
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                (1 / 2 : ℝ) * PtA x ∂μ)
            =
            (∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                  (1 / 2 : ℝ) * gaussianIndicator (n := n) A x ∂μ)
              +
              (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * PtA x ∂μ) := by
        simpa [add_assoc] using (MeasureTheory.integral_add (μ := μ) hsum1_int hPt_half_int)

      have hInt_add2 :
          (∫ x : Fin n → ℝ,
              (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * gaussianIndicator (n := n) A x ∂μ)
            =
            (∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) ∂μ)
              +
              (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * gaussianIndicator (n := n) A x ∂μ) := by
        simpa [add_assoc] using (MeasureTheory.integral_add (μ := μ) hcenter_int h_ind_half_int)

      have hInt_half_ind :
          (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * gaussianIndicator (n := n) A x ∂μ) =
            (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂μ) := by
        simpa [μ] using
          (ForMathlib.Compat.integral_const_mul' (μ := μ) (r := (1 / 2 : ℝ))
            (f := fun x : Fin n → ℝ => gaussianIndicator (n := n) A x))

      have hInt_half_Pt :
          (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * PtA x ∂μ) =
            (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, PtA x ∂μ) := by
        simpa [μ] using
          (ForMathlib.Compat.integral_const_mul' (μ := μ) (r := (1 / 2 : ℝ)) (f := PtA))

      have hInt_quarter : (∫ _x : Fin n → ℝ, (1 / 4 : ℝ) ∂μ) = (1 / 4 : ℝ) := by
        simp [μ]

      calc
        (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * PtA x ∂μ)
            =
            (∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                  (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                  (1 / 2 : ℝ) * PtA x - (1 / 4 : ℝ) ∂μ) := hInt_prod
        _ =
            (∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) +
                  (1 / 2 : ℝ) * gaussianIndicator (n := n) A x +
                  (1 / 2 : ℝ) * PtA x ∂μ)
              - (∫ _x : Fin n → ℝ, (1 / 4 : ℝ) ∂μ) := hInt_sub
        _ =
            ((∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) ∂μ)
              + (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * gaussianIndicator (n := n) A x ∂μ)
              + (∫ x : Fin n → ℝ, (1 / 2 : ℝ) * PtA x ∂μ))
              - (∫ _x : Fin n → ℝ, (1 / 4 : ℝ) ∂μ) := by
                rw [hInt_add1, hInt_add2]
        _ =
            ((∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) ∂μ)
              + (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂μ)
              + (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, PtA x ∂μ))
              - (1 / 4 : ℝ) := by
                rw [hInt_half_ind, hInt_half_Pt, hInt_quarter]
        _ =
            (1 / 4 : ℝ) +
              (∫ x : Fin n → ℝ,
                (gaussianIndicator (n := n) A x - (1 / 2 : ℝ)) * (PtA x - (1 / 2 : ℝ)) ∂μ) := by
                nlinarith [hIa, hIb]
    simpa [hstab] using hmean_prod
  rw [hdecomp]
  gcongr

/-- For `-1 < ρ < 1`, `borellJ(1/2, 1/2; ρ) = 1/2 - arccos ρ / (2π)` (Sheppard's formula), computed
from the half-space `{x₀ ≥ 0}` in dimension one. -/
lemma borellJ_half_half_eq_half_sub_arccos_div_two_pi (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) :
    borellJ (1 / 2) (1 / 2) ρ = (1 / 2 : ℝ) - Real.arccos ρ / (2 * Real.pi) := by
  -- Use a fixed halfspace of Gaussian measure `1/2` in dimension `1`.
  let H : Set (Fin 1 → ℝ) := {x | x 0 ≥ 0}
  have hH : IsHalfspace H := by
    refine ⟨(fun i : Fin 1 => (1 : ℝ)), (0 : ℝ), ?_⟩
    ext x
    simp [H]
  have hμH : gaussianMeasure (n := 1) H = (1 / 2 : ℝ) := by
    -- `γ({x | x ≥ 0}) = 1/2`.
    have hσ_pos : 0 < ∑ i : Fin 1, ((fun _ : Fin 1 => (1 : ℝ)) i) ^ 2 := by
      simp
    have hmeas :=
      GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := 1)
        (a := (fun _ : Fin 1 => (1 : ℝ))) (b := (0 : ℝ)) hσ_pos
    have hhalf : (1 : ℝ) - (2⁻¹ : ℝ) = (2⁻¹ : ℝ) := by norm_num
    simpa [gaussianMeasure, gaussianMeasure', GaussianHalfspace.linearForm, GaussianHalfspace.sigma,
      stdNormalCDF_zero, hhalf] using hmeas
  have hcross1 :
      crossingProb (n := 1) ρ H = Real.arccos ρ / (2 * Real.pi) := by
    simpa [crossingProb] using
      halfspace_crossing_formula (n := 1)
        (H := H) hH (by simpa [gaussianMeasure] using hμH) ρ hρ
  have hcross2 :
      crossingProb (n := 1) ρ H = (1 / 2 : ℝ) - borellJ (1 / 2) (1 / 2) ρ := by
    simpa [crossingProb] using
      halfspace_crossing_eq_borellJ (n := 1) H hH (by simpa [gaussianMeasure] using hμH) ρ
  linarith [hcross1, hcross2]

/-- For `0 < ε < π/2` and `θ ∈ [sin(ε/2), sin ε]`, `borellJ(1/2, 1/2; θ) ≥ 1/4 + ε/(4π)`. -/
lemma borellJ_half_half_ge_quarter_add_eps_div_four_pi_of_mem_thetaWindow
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    (1 / 4 : ℝ) + ε / (4 * Real.pi) ≤ borellJ (1 / 2) (1 / 2) θ := by
  have hθ_pos : 0 < θ := by
    have hsin_pos : 0 < Real.sin (ε / 2) := by
      have hε2 : 0 < ε / 2 := by linarith
      have hε2_lt_pi : ε / 2 < Real.pi := by
        have hε2_lt : ε / 2 < Real.pi / 4 := by nlinarith [hε_lt_piDiv2]
        have hpi4_lt : (Real.pi / 4 : ℝ) < Real.pi := by nlinarith [Real.pi_pos]
        exact lt_trans hε2_lt hpi4_lt
      exact Real.sin_pos_of_pos_of_lt_pi hε2 hε2_lt_pi
    exact lt_of_lt_of_le hsin_pos hθ.1
  have hθ_lt_one : θ < 1 := by
    have hsin_lt_one : Real.sin ε < 1 := by
      have hsin_lt : Real.sin ε < Real.sin (Real.pi / 2) := by
        have hε_lb : -(Real.pi / 2) ≤ ε := by
          have : 0 ≤ ε := le_of_lt hε
          linarith [this, Real.pi_pos]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hε_lb (le_rfl) hε_lt_piDiv2
      simpa [Real.sin_pi_div_two] using hsin_lt
    exact lt_of_le_of_lt hθ.2 hsin_lt_one
  have hθ_strict : -1 < θ ∧ θ < 1 := by
    refine ⟨?_, hθ_lt_one⟩
    linarith [hθ_pos]
  have hJ :
      borellJ (1 / 2) (1 / 2) θ = (1 / 2 : ℝ) - Real.arccos θ / (2 * Real.pi) :=
    borellJ_half_half_eq_half_sub_arccos_div_two_pi (ρ := θ) hθ_strict
  -- Use antitonicity of `arccos` on `[-1,1]` and the identity `sin(ε/2) = cos(π/2 - ε/2)`.
  have harccos_le :
      Real.arccos θ ≤ Real.pi / 2 - ε / 2 := by
    have harccos : Real.arccos θ ≤ Real.arccos (Real.sin (ε / 2)) := by
      simpa using (Real.arccos_le_arccos hθ.1)
    have hcos_id :
        Real.sin (ε / 2) = Real.cos (Real.pi / 2 - ε / 2) := by
      simpa using (Real.cos_pi_div_two_sub (ε / 2)).symm
    have harg0 : 0 ≤ Real.pi / 2 - ε / 2 := by
      have : ε / 2 ≤ Real.pi / 4 := by nlinarith [hε_lt_piDiv2.le]
      nlinarith [Real.pi_pos]
    have harg1 : Real.pi / 2 - ε / 2 ≤ Real.pi := by nlinarith [Real.pi_pos]
    have harccos_sin :
        Real.arccos (Real.sin (ε / 2)) = Real.pi / 2 - ε / 2 := by
      simpa [hcos_id] using (Real.arccos_cos harg0 harg1)
    simpa [harccos_sin] using harccos
  have hmain :
      (1 / 4 : ℝ) + ε / (4 * Real.pi) ≤ (1 / 2 : ℝ) - Real.arccos θ / (2 * Real.pi) := by
    have hdiv : (Real.arccos θ) / (2 * Real.pi) ≤ (Real.pi / 2 - ε / 2) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right harccos_le (by positivity : 0 ≤ (2 * Real.pi : ℝ))
    have hcalc :
        (1 / 2 : ℝ) - (Real.pi / 2 - ε / 2) / (2 * Real.pi) =
          (1 / 4 : ℝ) + ε / (4 * Real.pi) := by
        have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi]
        ring
    have hcalc' :
        (1 / 4 : ℝ) + ε / (4 * Real.pi) =
          (1 / 2 : ℝ) - (Real.pi / 2 - ε / 2) / (2 * Real.pi) := hcalc.symm
    calc
      (1 / 4 : ℝ) + ε / (4 * Real.pi)
          = (1 / 2 : ℝ) - (Real.pi / 2 - ε / 2) / (2 * Real.pi) := hcalc'
      _ ≤ (1 / 2 : ℝ) - Real.arccos θ / (2 * Real.pi) := by
            linarith [hdiv]
  rw [hJ]
  exact hmain

end BorellTexUniform

end

end Gaussian.RobustBorell
