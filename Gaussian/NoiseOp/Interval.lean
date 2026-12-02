import Gaussian.NoiseOp.Basic

/-!
# The noise operator preserves bounded ranges

If `f` is measurable and `a ≤ f ≤ b`, then `a ≤ U_ρ f ≤ b`. The `[0, 1]` case
`gaussianNoiseOp_mem_Icc01` needs no measurability hypothesis.
-/

namespace Gaussian
/-- The noise operator preserves `[0,1]`-valued functions: if `0 ≤ f ≤ 1` then
`0 ≤ U_ρ f(x) ≤ 1`. No measurability is needed, since a non-integrable integrand has Bochner
integral `0`. -/
lemma gaussianNoiseOp_mem_Icc01 (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Fin n → ℝ) :
    0 ≤ gaussianNoiseOp n ρ f x ∧ gaussianNoiseOp n ρ f x ≤ 1 := by
  unfold gaussianNoiseOp
  constructor
  · apply MeasureTheory.integral_nonneg
    intro z
    exact (hf _).1
  · have h1 : ∫ (z : Fin n → ℝ), f (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i)
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      ≤ ∫ (z : Fin n → ℝ), (1 : ℝ)
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
      apply MeasureTheory.integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun z => (hf _).1)
      · exact MeasureTheory.integrable_const 1
      · exact Filter.Eventually.of_forall (fun z => (hf _).2)
    have h2 : ∫ (z : Fin n → ℝ), (1 : ℝ)
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) = 1 := by
      rw [MeasureTheory.integral_const]
      simp only [MeasureTheory.probReal_univ, one_smul]
    linarith

/-- If `f` is measurable and `a ≤ f ≤ b`, then `a ≤ U_ρ f(x) ≤ b`. For example, a uniform interior
bound `ε ≤ f ≤ 1 - ε` passes to `U_ρ f`. -/
lemma gaussianNoiseOp_mem_Icc (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (a b : ℝ) (hf : ∀ x, a ≤ f x ∧ f x ≤ b) (hf_meas : Measurable f) (x : Fin n → ℝ) :
    a ≤ gaussianNoiseOp n ρ f x ∧ gaussianNoiseOp n ρ f x ≤ b := by
  classical
  unfold gaussianNoiseOp
  set γn : MeasureTheory.Measure (Fin n → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  set g : (Fin n → ℝ) → ℝ :=
      fun z => f (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i)
  have hg_meas : Measurable g := by
    apply hf_meas.comp
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hg_int : MeasureTheory.Integrable g γn := by
    apply MeasureTheory.Integrable.of_bound (C := max |a| |b|)
    · exact hg_meas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun z => ?_)
      have ha : a ≤ g z := (hf (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)).1
      have hb : g z ≤ b := (hf (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)).2
      simpa [Real.norm_eq_abs] using (abs_le_max_abs_abs ha hb)

  have hlower : a ≤ ∫ z, g z ∂γn := by
    have hmono :
        (∫ z, (a : ℝ) ∂γn) ≤ ∫ z, g z ∂γn := by
      refine MeasureTheory.integral_mono (MeasureTheory.integrable_const a) hg_int ?_
      intro z
      simpa [g] using (hf (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)).1
    have hprob : (γn Set.univ) = 1 := by
      simp [γn]
    -- `∫ a = a` since `γn` is a probability measure.
    simpa [MeasureTheory.integral_const, hprob, γn] using hmono
  have hupper : (∫ z, g z ∂γn) ≤ b := by
    have hmono :
        (∫ z, g z ∂γn) ≤ ∫ z, (b : ℝ) ∂γn := by
      refine MeasureTheory.integral_mono hg_int (MeasureTheory.integrable_const b) ?_
      intro z
      simpa [g] using (hf (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)).2
    have hprob : (γn Set.univ) = 1 := by
      simp [γn]
    simpa [MeasureTheory.integral_const, hprob, γn] using hmono

  exact ⟨hlower, hupper⟩
end Gaussian
