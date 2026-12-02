import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.Uniformizable
import Gaussian.RobustBorell.TimeReversal.Crossflow.Reversal
import Gaussian.Measure.Range01.Distance

/-!
# Time synchronization followed by time reversal

`time_reversal_synchronize`: from `L²` bounds `‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ε₁` and
`‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ ε₂` for a halfspace `B`, a lossy triangle inequality bounds
`‖P_t 1_A - P_t 1_B‖₂` by `2(ε₁ + ε₂)`, and `time_reversal_l1` turns this into a bound on
`γ(A △ B)`.
-/

open Finset

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 2000000

/--
Synchronization from two `L²` bounds, followed by time reversal.

For measurable `A`, a halfspace `B`, `t > 0` and `ε₁, ε₂ ≥ 0`, assume
`‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ε₁` and `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ ε₂`. Then there is `C > 0` with
`γ(A △ B) ≤ C max(ε₁ + ε₂, (e^{2t} - 1)^{1/4} √(ε₁ + ε₂))`.

A lossy triangle inequality bounds `‖P_t 1_A - P_t 1_B‖₂` by `2(ε₁ + ε₂)`; the `L¹` distance is
at most the `L²` distance, and `time_reversal_l1` converts the `L¹` bound into the bound on
`γ(A △ B)`. The time-shift bound for the halfspace (`h_noise`) is a hypothesis here.
-/
theorem time_reversal_synchronize
    (A B : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (hB : IsHalfspace B)
    (t s : ℝ) (ht : 0 < t)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h_close :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ ε₁)
    (h_noise :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator B))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ ε₂) :
    ∃ C : ℝ, 0 < C ∧
      gaussianMeasure' n (symmDiff A B) ≤
        C * max (ε₁ + ε₂)
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) := by
    -- Synchronization followed by time reversal:
    -- 1) use an `L²` triangle inequality to bound `‖P_t 1_A - P_t 1_B‖₂`,
    -- 2) convert `L²` to `L¹` on a probability space,
    -- 3) apply `time_reversal_l1` (the time-reversal proposition).
    have hB_meas : MeasurableSet B := by
      rcases hB with ⟨a, b, rfl⟩
      apply measurableSet_le measurable_const
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

    let PtA : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator A)
    let PtB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator B)
    let PtsB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)
    set γn : MeasureTheory.Measure (Fin n → ℝ) :=
        MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn

    have hPtA_int : MeasureTheory.Integrable PtA γn :=
      by
        simpa [PtA, ← hγn] using ornsteinUhlenbeck'_gaussianIndicator_integrable A hA_meas t
    have hPtB_int : MeasureTheory.Integrable PtB γn :=
      by
        simpa [PtB, ← hγn] using ornsteinUhlenbeck'_gaussianIndicator_integrable B hB_meas t
    have hPtsB_int : MeasureTheory.Integrable PtsB γn :=
      by
        simpa [PtsB, ← hγn] using ornsteinUhlenbeck'_gaussianIndicator_integrable B hB_meas (t + s)

    have hPtA_range : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1 := by
      intro x
      simpa [PtA] using
        ornsteinUhlenbeck'_range_01 (f := gaussianIndicator A) (hf := fun y => setIndicator'_bounded A y) t x
    have hPtB_range : ∀ x, 0 ≤ PtB x ∧ PtB x ≤ 1 := by
      intro x
      simpa [PtB] using
        ornsteinUhlenbeck'_range_01 (f := gaussianIndicator B) (hf := fun y => setIndicator'_bounded B y) t x
    have hPtsB_range : ∀ x, 0 ≤ PtsB x ∧ PtsB x ≤ 1 := by
      intro x
      simpa [PtsB] using
        ornsteinUhlenbeck'_range_01 (f := gaussianIndicator B) (hf := fun y => setIndicator'_bounded B y) (t + s) x

    -- A lossy `L²` triangle inequality:
    -- `‖f-h‖₂ ≤ 2 (‖f-g‖₂ + ‖h-g‖₂)`.
    have h_l2_tri :
        l2Dist PtA PtB ≤ 2 * (l2Dist PtA PtsB + l2Dist PtB PtsB) := by
      dsimp [l2Dist, gaussianL2Distance']
      simp [← hγn]
      have hmono :
          (fun x => (PtA x - PtB x) ^ 2) ≤ᵐ[γn]
            fun x => 2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2 := by
        refine Filter.Eventually.of_forall ?_
        intro x
        have hdecomp : PtA x - PtB x = (PtA x - PtsB x) - (PtB x - PtsB x) := by ring
        have hdecomp' :
            PtA x - PtB x = (PtA x - PtsB x) + (-(PtB x - PtsB x)) := by ring
        calc
          (PtA x - PtB x) ^ 2 = ((PtA x - PtsB x) + (-(PtB x - PtsB x))) ^ 2 := by
            simp
          _ ≤ 2 * ((PtA x - PtsB x) ^ 2 + (-(PtB x - PtsB x)) ^ 2) := by
            simpa using (add_sq_le (a := (PtA x - PtsB x)) (b := (-(PtB x - PtsB x))))
          _ = 2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2 := by
            ring_nf

      have : MeasureTheory.IsFiniteMeasure γn := by infer_instance
      have hRHS_int :
          MeasureTheory.Integrable
              (fun x => 2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2) γn := by
        refine MeasureTheory.Integrable.of_bound ?_ (4 : ℝ) ?_
        ·
          have hsub1 : MeasureTheory.AEStronglyMeasurable (fun x => PtA x - PtsB x) γn :=
            hPtA_int.1.sub hPtsB_int.1
          have hsub2 : MeasureTheory.AEStronglyMeasurable (fun x => PtB x - PtsB x) γn :=
            hPtB_int.1.sub hPtsB_int.1
          have hsq1 : MeasureTheory.AEStronglyMeasurable (fun x => (PtA x - PtsB x) ^ 2) γn := by
            simp only [pow_two]
            change MeasureTheory.AEStronglyMeasurable
              ((fun x => PtA x - PtsB x) * fun x => PtA x - PtsB x) γn
            exact hsub1.mul hsub1
          have hsq2 : MeasureTheory.AEStronglyMeasurable (fun x => (PtB x - PtsB x) ^ 2) γn := by
            simp only [pow_two]
            change MeasureTheory.AEStronglyMeasurable
              ((fun x => PtB x - PtsB x) * fun x => PtB x - PtsB x) γn
            exact hsub2.mul hsub2
          exact (hsq1.const_mul (2 : ℝ)).add (hsq2.const_mul (2 : ℝ))
        ·
          refine Filter.Eventually.of_forall ?_
          intro x
          have habs1 : |PtA x - PtsB x| ≤ 1 :=
            abs_sub_le_one_of_zero_le_le_one
              (hPtA_range x).1 (hPtA_range x).2 (hPtsB_range x).1 (hPtsB_range x).2
          have habs2 : |PtB x - PtsB x| ≤ 1 :=
            abs_sub_le_one_of_zero_le_le_one
              (hPtB_range x).1 (hPtB_range x).2 (hPtsB_range x).1 (hPtsB_range x).2
          have hsq1 : (PtA x - PtsB x) ^ 2 ≤ (1 : ℝ) := by
            have : (PtA x - PtsB x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
              (sq_le_sq).2 (by simpa using habs1)
            simpa using this
          have hsq2 : (PtB x - PtsB x) ^ 2 ≤ (1 : ℝ) := by
            have : (PtB x - PtsB x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
              (sq_le_sq).2 (by simpa using habs2)
            simpa using this
          have hle : 2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2 ≤ (4 : ℝ) := by
            nlinarith [hsq1, hsq2]
          have hnonneg :
              0 ≤ 2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2 := by
            nlinarith [sq_nonneg (PtA x - PtsB x), sq_nonneg (PtB x - PtsB x)]
          simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle

      have h_int :
          (∫ x, (PtA x - PtB x) ^ 2 ∂γn) ≤
            2 * (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) + 2 * (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) := by
        have h_int' :
            (∫ x, (PtA x - PtB x) ^ 2 ∂γn) ≤
              ∫ x, (2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2) ∂γn := by
          refine MeasureTheory.integral_mono_of_nonneg (μ := γn) ?_ hRHS_int hmono
          refine Filter.Eventually.of_forall ?_
          intro x
          exact sq_nonneg _
        have hsq1_int : MeasureTheory.Integrable (fun x => (PtA x - PtsB x) ^ 2) γn := by
          refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
          ·
            have hsub1 : MeasureTheory.AEStronglyMeasurable (fun x => PtA x - PtsB x) γn :=
              hPtA_int.1.sub hPtsB_int.1
            simp only [pow_two]
            change MeasureTheory.AEStronglyMeasurable
              ((fun x => PtA x - PtsB x) * fun x => PtA x - PtsB x) γn
            exact hsub1.mul hsub1
          ·
            refine Filter.Eventually.of_forall ?_
            intro x
            have habs1 : |PtA x - PtsB x| ≤ 1 :=
              abs_sub_le_one_of_zero_le_le_one
                (hPtA_range x).1 (hPtA_range x).2 (hPtsB_range x).1 (hPtsB_range x).2
            have hsq : (PtA x - PtsB x) ^ 2 ≤ (1 : ℝ) := by
              have : (PtA x - PtsB x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
                (sq_le_sq).2 (by simpa using habs1)
              simpa using this
            have hnonneg : 0 ≤ (PtA x - PtsB x) ^ 2 := sq_nonneg _
            simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
        have hsq2_int : MeasureTheory.Integrable (fun x => (PtB x - PtsB x) ^ 2) γn := by
          refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
          ·
            have hsub2 : MeasureTheory.AEStronglyMeasurable (fun x => PtB x - PtsB x) γn :=
              hPtB_int.1.sub hPtsB_int.1
            simp only [pow_two]
            change MeasureTheory.AEStronglyMeasurable
              ((fun x => PtB x - PtsB x) * fun x => PtB x - PtsB x) γn
            exact hsub2.mul hsub2
          ·
            refine Filter.Eventually.of_forall ?_
            intro x
            have habs2 : |PtB x - PtsB x| ≤ 1 :=
              abs_sub_le_one_of_zero_le_le_one
                (hPtB_range x).1 (hPtB_range x).2 (hPtsB_range x).1 (hPtsB_range x).2
            have hsq : (PtB x - PtsB x) ^ 2 ≤ (1 : ℝ) := by
              have : (PtB x - PtsB x) ^ 2 ≤ (1 : ℝ) ^ 2 :=
                (sq_le_sq).2 (by simpa using habs2)
              simpa using this
            have hnonneg : 0 ≤ (PtB x - PtsB x) ^ 2 := sq_nonneg _
            simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
        have h_eq :
            (∫ x, (2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2) ∂γn) =
              2 * (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) + 2 * (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) := by
          have hsq1_int' : MeasureTheory.Integrable (fun x => 2 * (PtA x - PtsB x) ^ 2) γn :=
            hsq1_int.const_mul 2
          have hsq2_int' : MeasureTheory.Integrable (fun x => 2 * (PtB x - PtsB x) ^ 2) γn :=
            hsq2_int.const_mul 2
          calc
            (∫ x, (2 * (PtA x - PtsB x) ^ 2 + 2 * (PtB x - PtsB x) ^ 2) ∂γn) =
                (∫ x, (2 * (PtA x - PtsB x) ^ 2) ∂γn) + (∫ x, (2 * (PtB x - PtsB x) ^ 2) ∂γn) := by
                  simpa using (MeasureTheory.integral_add hsq1_int' hsq2_int')
            _ = 2 * (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) + 2 * (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) := by
                  simp only [
                    MeasureTheory.integral_const_mul (μ := γn) (2 : ℝ) (fun x => (PtA x - PtsB x) ^ 2),
                    MeasureTheory.integral_const_mul (μ := γn) (2 : ℝ) (fun x => (PtB x - PtsB x) ^ 2)
                  ]
        exact le_trans h_int' (by simp [h_eq])

      have hsqrt :
          Real.sqrt (∫ x, (PtA x - PtB x) ^ 2 ∂γn) ≤
            2 *
              (Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) +
                Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn)) := by
        have hy : 0 ≤ 2 *
            (Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) +
              Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn)) := by
          nlinarith
            [ Real.sqrt_nonneg (∫ x, (PtA x - PtsB x) ^ 2 ∂γn)
            , Real.sqrt_nonneg (∫ x, (PtB x - PtsB x) ^ 2 ∂γn)
            ]
        refine (Real.sqrt_le_iff).2 ?_
        refine ⟨hy, ?_⟩
        have h1 : 0 ≤ ∫ x, (PtA x - PtsB x) ^ 2 ∂γn :=
          MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
        have h2 : 0 ≤ ∫ x, (PtB x - PtsB x) ^ 2 ∂γn :=
          MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
        have hcomp :
            2 * (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) + 2 * (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) ≤
              (2 *
                (Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) +
                  Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn))) ^ 2 := by
          have hab :
              0 ≤ Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) *
                  Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          -- Expand the square and use nonnegativity of the cross term.
          have hsq :
              (2 *
                  (Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) +
                    Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn))) ^ 2 =
                4 * (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) +
                  4 * (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) +
                    8 *
                      (Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) *
                        Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn)) := by
            set a : ℝ := Real.sqrt (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) with ha
            set b : ℝ := Real.sqrt (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) with hb
            have ha_sq : (∫ x, (PtA x - PtsB x) ^ 2 ∂γn) = a ^ 2 := by
              simpa [ha] using (Real.sq_sqrt h1).symm
            have hb_sq : (∫ x, (PtB x - PtsB x) ^ 2 ∂γn) = b ^ 2 := by
              simpa [hb] using (Real.sq_sqrt h2).symm
            simp [ha_sq, hb_sq]
            ring
          rw [hsq]
          nlinarith [h1, h2, hab]
        exact le_trans h_int hcomp

      simpa [PtA, PtB, PtsB, γn, mul_assoc, mul_add] using hsqrt

    have h_l2 : l2Dist PtA PtB ≤ 2 * (ε₁ + ε₂) := by
      have hsum : l2Dist PtA PtsB + l2Dist PtB PtsB ≤ ε₁ + ε₂ :=
        add_le_add h_close h_noise
      exact le_trans h_l2_tri (by nlinarith [hsum])

    -- Convert L² to L¹ on a probability space: `‖u‖₁ ≤ ‖u‖₂`.
    have h_l1_le_l2 :
        l1Dist PtA PtB ≤ l2Dist PtA PtB := by
      have hIndA_meas : Measurable (gaussianIndicator (n := n) A) := by
        unfold gaussianIndicator setIndicator'
        exact Measurable.ite hA_meas measurable_const measurable_const
      have hIndB_meas : Measurable (gaussianIndicator (n := n) B) := by
        unfold gaussianIndicator setIndicator'
        exact Measurable.ite hB_meas measurable_const measurable_const
      have hPtA_meas : Measurable PtA := by
        change Measurable (gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator (n := n) A))
        exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
          (gaussianIndicator (n := n) A) hIndA_meas).measurable
      have hPtB_meas : Measurable PtB := by
        change Measurable (gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator (n := n) B))
        exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
          (gaussianIndicator (n := n) B) hIndB_meas).measurable
      have h' :=
        gaussianL1Distance'_le_gaussianL2Distance'_of_range01
          (n := n) PtA PtB hPtA_range hPtB_range hPtA_meas hPtB_meas
      simpa [l1Dist, l2Dist] using h'

    -- Apply `time_reversal_l1` with `δ := l1Dist(P_t 1_A, P_t 1_B)`.
    obtain ⟨C0, hC0_pos, hTR⟩ := time_reversal_l1 (n := n) A B hA_meas hB t ht
    refine ⟨2 * C0, by nlinarith [hC0_pos], ?_⟩
    have hδ_le : l1Dist PtA PtB ≤ 2 * (ε₁ + ε₂) :=
      le_trans h_l1_le_l2 h_l2
    -- bound the `max` term in `time_reversal_l1` using `hδ_le`
    have hmax_le :
        max (l1Dist PtA PtB)
            ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (l1Dist PtA PtB)) ≤
          2 * max (ε₁ + ε₂)
            ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) := by
      have hsum_nonneg : 0 ≤ ε₁ + ε₂ := add_nonneg hε₁ hε₂
      have hδ_nonneg : 0 ≤ l1Dist PtA PtB := by
        simp [l1Dist, gaussianL1Distance']
        exact MeasureTheory.integral_nonneg (fun x => abs_nonneg _)
      refine max_le ?_ ?_
      · -- first component
        have hle :
            ε₁ + ε₂ ≤
              max (ε₁ + ε₂)
                ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) :=
          le_max_left _ _
        have : l1Dist PtA PtB ≤ 2 * max (ε₁ + ε₂)
            ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) := by
          nlinarith [hδ_le, hle]
        simpa [mul_assoc] using this
      · -- second component
        have hsqrt :
            Real.sqrt (l1Dist PtA PtB) ≤ Real.sqrt (2 * (ε₁ + ε₂)) :=
          Real.sqrt_le_sqrt hδ_le
        have hsqrt2_le_two : Real.sqrt 2 ≤ (2 : ℝ) := sqrt_two_le_two
        have :
            (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (l1Dist PtA PtB) ≤
              2 * max (ε₁ + ε₂)
                ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) := by
          have hterm_le :
              (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (l1Dist PtA PtB) ≤
                (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * (2 * Real.sqrt (ε₁ + ε₂)) := by
            have hsqrt_le : Real.sqrt (l1Dist PtA PtB) ≤ 2 * Real.sqrt (ε₁ + ε₂) := by
              have h' : Real.sqrt (l1Dist PtA PtB) ≤ Real.sqrt 2 * Real.sqrt (ε₁ + ε₂) := by
                have : Real.sqrt (l1Dist PtA PtB) ≤ Real.sqrt (2 * (ε₁ + ε₂)) := hsqrt
                simpa [Real.sqrt_mul, show (0:ℝ) ≤ 2 by norm_num, hsum_nonneg] using this
              have hy : 0 ≤ Real.sqrt (ε₁ + ε₂) := Real.sqrt_nonneg _
              exact le_trans h' (mul_le_mul_of_nonneg_right hsqrt2_le_two hy)
            have hbase : 0 ≤ Real.exp (2 * t) - 1 := by
              have : 1 < Real.exp (2 * t) := by
                have : 0 < 2 * t := by nlinarith [ht]
                simpa using Real.one_lt_exp_iff.mpr this
              linarith
            have hcoef : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) :=
              Real.rpow_nonneg hbase _
            exact mul_le_mul_of_nonneg_left hsqrt_le hcoef
          have hmax_ge :
              (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂) ≤
                max (ε₁ + ε₂)
                  ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) :=
            le_max_right _ _
          have : (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * (2 * Real.sqrt (ε₁ + ε₂)) ≤
              2 * max (ε₁ + ε₂)
                ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) := by
            nlinarith [hmax_ge]
          exact le_trans hterm_le this
        simpa [mul_assoc, mul_left_comm, mul_comm] using this

    -- Combine `time_reversal_l1` with the bound on its `max` term.
    have := hTR
    have hTR' :
        gaussianMeasure' n (symmDiff A B) ≤
          C0 * max (l1Dist PtA PtB)
            ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (l1Dist PtA PtB)) := by
      simpa [PtA, PtB] using hTR
    calc
      gaussianMeasure' n (symmDiff A B)
          ≤ C0 * max (l1Dist PtA PtB)
              ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (l1Dist PtA PtB)) := hTR'
      _ ≤ C0 * (2 * max (ε₁ + ε₂)
              ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂))) := by
            have hC0_nonneg : 0 ≤ C0 := le_of_lt hC0_pos
            exact mul_le_mul_of_nonneg_left hmax_le hC0_nonneg
      _ = (2 * C0) * max (ε₁ + ε₂)
              ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt (ε₁ + ε₂)) := by ring
end Gaussian.RobustBorell
