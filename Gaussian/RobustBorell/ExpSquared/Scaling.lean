import Gaussian.RobustBorell.ExpSquared.Intended
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace Gaussian.RobustBorell

open Classical
open Real _root_.MeasureTheory
open scoped BigOperators
open scoped ENNReal

noncomputable section

/-!
# Lyapunov's inequality on a probability space

For a probability measure `μ`, an `ℝ≥0∞`-valued function `f` and `0 ≤ a ≤ 1`,
`∫⁻ f^a ∂μ ≤ (∫⁻ f ∂μ)^a`. The proof is Hölder's inequality applied to `f^a · 1` with
exponents `1/a` and `1/(1-a)`.

This is the β-scaling step for exponential moments: with `f = exp(β0 * Q)` and `a = β/β0` it
gives `E exp(β Q) ≤ (E exp(β0 Q))^(β/β0)` for `0 ≤ β ≤ β0`, turning a bound at one fixed `β0`
into a bound for every smaller `β`.
-/

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Lyapunov's inequality on a probability space, in `ℝ≥0∞`: for `0 ≤ a ≤ 1` and `f^a`
a.e.-measurable, `∫⁻ f^a ∂μ ≤ (∫⁻ f ∂μ)^a`. -/

lemma lintegral_rpow_le_rpow_lintegral_of_prob {f : α → ℝ≥0∞} {a : ℝ}
    (hf_rpow : AEMeasurable (fun x => (f x) ^ a) μ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (MeasureTheory.lintegral μ (fun x => (f x) ^ a)) ≤
      (MeasureTheory.lintegral μ f) ^ a := by
  classical
  -- edge cases `a = 0` and `a = 1`
  by_cases h0 : a = 0
  · subst h0
    simp
  by_cases h1 : a = 1
  · subst h1
    simp
  have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h0)
  have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 h1

  -- Hölder exponents
  set p : ℝ := 1 / a
  set q : ℝ := 1 / (1 - a)
  have hp1 : 1 < p := by
    have : (1 : ℝ) < 1 / a := by
      simpa using (one_div_lt_one_div_of_lt ha0' ha_lt1)
    simpa [p] using this
  have hpq : p.HolderConjugate q := by
    refine (Real.holderConjugate_iff).2 ?_
    refine ⟨hp1, ?_⟩
    have ha_ne : a ≠ 0 := ha0'.ne'
    have h1a_ne : (1 - a) ≠ 0 := (sub_pos.2 ha_lt1).ne'
    simp [p, q]

  -- Apply Hölder to `(f^a) * 1`.
  have h_holder :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ) hpq (f := fun x => f x ^ a)
      (g := fun _ => (1 : ℝ≥0∞))
      hf_rpow (aemeasurable_const : AEMeasurable (fun _ : α => (1 : ℝ≥0∞)) μ)

  -- `(f^a)^p = f^(a*p) = f`, and the `L^q` norm of `1` is `1` under a probability measure.
  have hap : a * p = (1 : ℝ) := by
    simp [p, ha0'.ne']
  have hqpos : 0 < q := by
    have : 0 < 1 - a := sub_pos.2 ha_lt1
    exact one_div_pos.2 this
  have hμuniv : μ Set.univ = 1 := IsProbabilityMeasure.measure_univ

  -- `∫⁻ (f^a * 1) = ∫⁻ f^a`
  have hLHS :
      MeasureTheory.lintegral μ (fun x => (f x ^ a) * (1 : ℝ≥0∞)) =
        MeasureTheory.lintegral μ (fun x => f x ^ a) := by
    simp
  -- `∫⁻ (f^a)^p = ∫⁻ f`
  have hFp :
      MeasureTheory.lintegral μ (fun x => (f x ^ a) ^ p) =
        MeasureTheory.lintegral μ f := by
    have : (fun x => (f x ^ a) ^ p) = fun x => f x ^ (a * p) := by
      funext x
      simp [ENNReal.rpow_mul]
    simp [this, hap]
  -- `∫⁻ 1^q = 1`
  have hG :
      (MeasureTheory.lintegral μ (fun _x : α => (1 : ℝ≥0∞) ^ q)) ^ (1 / q) = 1 := by
    have : MeasureTheory.lintegral μ (fun _x : α => (1 : ℝ≥0∞)) = 1 := by
      simp [MeasureTheory.lintegral_const, hμuniv]
    simp [this]

  -- Hölder gives `∫⁻ f^a ≤ (∫⁻ f)^(1/p) * 1 = (∫⁻ f)^a`.
  have hmain :
      MeasureTheory.lintegral μ (fun x => f x ^ a) ≤
        (MeasureTheory.lintegral μ f) ^ (1 / p) := by
    simpa [hLHS, hFp, hG] using h_holder
  -- finish: `1/p = a`
  have : 1 / p = a := by simp [p]
  simpa [this] using hmain

end

end

end Gaussian.RobustBorell
