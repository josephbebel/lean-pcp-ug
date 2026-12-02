import Gaussian.RobustBorell.Halfspace.HeadCoeff.Neg

/-!
# Epigraph argument: the head coefficient without a uniform margin

`head_coeff_neg_of_epigraph_symmDiff_small` proves `w 0 < 0` under a uniform range condition
`ε0 ≤ f ≤ 1-ε0` and `γ(E(f) △ H(w,c)) < ε0`. The paper uses no uniform margin; this file proves
the version for strictly `(0,1)`-valued `f`:

* if `w 0 ≥ 0`, then for each tail point `x` the section of the symmetric difference in the head
  coordinate has Gaussian measure at least `min (f x) (1 - f x)`;
* integrating over `x` gives `∫ min(f, 1-f) ≤ γ(E(f) △ H(w,c))`
  (`integral_min_le_gaussianMeasure'_epigraph_symmDiff_halfspace_of_head_nonneg`);
* hence `γ(E(f) △ H(w,c)) < ∫ min(f, 1-f)` forces `w 0 < 0`
  (`head_coeff_neg_of_epigraph_symmDiff_lt_integral_min`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γ1" =>
  (ProbabilityTheory.gaussianReal 0 1)

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

local notation3 "γn1" =>
  (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1))

/--
For strictly `(0,1)`-valued measurable `f` and a half-space `H(w,c)` with `w 0 ≥ 0`,
`∫ min(f, 1 - f) dγ ≤ γ(E(f) △ H(w,c))`. The proof bounds each head-coordinate section of the
symmetric difference from below and integrates over the tail by Fubini.
-/
theorem integral_min_le_gaussianMeasure'_epigraph_symmDiff_halfspace_of_head_nonneg
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : 0 ≤ w 0) :
    ∫ x : Fin n → ℝ, min01 (f x) ∂γn ≤
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) := by
  classical
  have hsec_bound : ∀ x : Fin n → ℝ,
      min01 (f x) ≤ (γ1 (sectionSet (n := n) f w c x)).toReal :=
    sectionSet_lower_bound_min (n := n) (f := f) hf_strict (w := w) (c := c) hw0

  let A :=
    symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)
  have hA_meas : MeasurableSet A := by
    have hE : MeasurableSet (epigraphSet (n := n) f) :=
      measurableSet_epigraphSet (n := n) (f := f) hf_meas
    have hH : MeasurableSet (halfspaceSet (n := n + 1) w c) := by
      classical
      have hterm : ∀ i : Fin (n + 1), Measurable fun y : Fin (n + 1) → ℝ => w i * y i :=
        fun i => (measurable_const.mul (measurable_pi_apply i))
      have hsum : Measurable fun y : Fin (n + 1) → ℝ => ∑ i : Fin (n + 1), w i * y i := by
        classical
        refine Finset.induction_on (s := (Finset.univ : Finset (Fin (n + 1)))) ?_ ?_
        · simp
        · intro i s his hmeas
          simp only [Finset.sum_insert his]
          exact (hterm i).add hmeas
      simp only [halfspaceSet, ge_iff_le]
      exact measurableSet_le measurable_const hsum
    simp only [A, symmDiff]
    exact (hE.diff hH).union (hH.diff hE)

  have hmp :
      MeasureTheory.MeasurePreserving (e (n := n)) (MeasureTheory.Measure.prod γ1 γn) γn1 := by
    simpa [e, MeasureTheory.Measure.prod] using
      (MeasureTheory.measurePreserving_piFinSuccAbove (μ := fun _ : Fin (n + 1) => γ1)
        (i := (0 : Fin (n + 1)))).symm

  have hA_eq : γn1 A = (MeasureTheory.Measure.prod γ1 γn) (e (n := n) ⁻¹' A) := by
    exact (hmp.measure_preimage hA_meas.nullMeasurableSet).symm

  have hpre_meas : MeasurableSet (e (n := n) ⁻¹' A) :=
    (e (n := n)).measurable hA_meas

  have hfub := MeasureTheory.Measure.prod_apply_symm (μ := γ1) (ν := γn)
    (s := e (n := n) ⁻¹' A) hpre_meas

  have hmin_ae_nonneg : 0 ≤ᵐ[γn] fun x : Fin n → ℝ => min01 (f x) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx := hf_range x
    exact min01_nonneg hx.1 hx.2

  have hmin_integrable : MeasureTheory.Integrable (fun x : Fin n → ℝ => min01 (f x)) γn := by
    have hmeas : Measurable fun x : Fin n → ℝ => min01 (f x) := by
      unfold min01
      exact hf_meas.min (measurable_const.sub hf_meas)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hle1 : ∀ x : Fin n → ℝ, ‖min01 (f x)‖₊ ≤ (1 : NNReal) := by
      intro x
      have hx := hf_range x
      have hnonneg : 0 ≤ min01 (f x) := min01_nonneg hx.1 hx.2
      have hle : min01 (f x) ≤ 1 := by
        unfold min01
        have : 1 - f x ≤ 1 := by linarith [hx.1]
        exact le_trans (min_le_right _ _) this
      have : ‖min01 (f x)‖ ≤ (1 : ℝ) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hle
      rw [← NNReal.coe_le_coe]
      simpa [coe_nnnorm] using this
    have hnorm_lt :
        (∫⁻ x : Fin n → ℝ, ‖min01 (f x)‖₊ ∂γn) < ⊤ := by
      have hle' : (∫⁻ x : Fin n → ℝ, (‖min01 (f x)‖₊ : ENNReal) ∂γn) ≤
          ∫⁻ _x : Fin n → ℝ, (1 : ENNReal) ∂γn := by
        refine MeasureTheory.lintegral_mono ?_
        intro x
        have : (‖min01 (f x)‖₊ : ENNReal) ≤ (1 : ENNReal) := by
          exact_mod_cast (hle1 x)
        simpa using this
      have hone : (∫⁻ _x : Fin n → ℝ, (1 : ENNReal) ∂γn) = 1 := by
        simp [MeasureTheory.lintegral_const, MeasureTheory.measure_univ,
          IsProbabilityMeasure.measure_univ]
      have : (∫⁻ x : Fin n → ℝ, ‖min01 (f x)‖₊ ∂γn) ≤ 1 := by
        simpa [hone] using hle'
      exact lt_of_le_of_lt this (by simp)
    exact hnorm_lt

  have hmin_eq_lintegral :
      ENNReal.ofReal (∫ x : Fin n → ℝ, min01 (f x) ∂γn) =
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (min01 (f x)) ∂γn := by
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hmin_integrable hmin_ae_nonneg

  have hmin_int_nonneg : 0 ≤ ∫ x : Fin n → ℝ, min01 (f x) ∂γn := by
    have : 0 ≤ᵐ[γn] fun x : Fin n → ℝ => min01 (f x) := hmin_ae_nonneg
    exact MeasureTheory.integral_nonneg_of_ae this

  have hlower :
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (min01 (f y)) ∂γn ≤
        ∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn := by
    apply MeasureTheory.lintegral_mono
    intro y
    have heq :
        (fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A) = sectionSet (n := n) f w c y := by
      ext z
      have : e (n := n) (z, y) ∈ A ↔ e (n := n) (z, y) ∈ symmDiff (epigraphSet (n := n) f)
          (halfspaceSet (n := n + 1) w c) := by
        constructor <;> intro hz <;> simpa [A] using hz
      simp only [Set.mem_preimage, this, sectionSet, Set.mem_ofPred_eq]
    have hne_top' : γ1 (sectionSet (n := n) f w c y) ≠ ⊤ := by
      simp
    simpa [heq, ENNReal.ofReal_toReal hne_top'] using (ENNReal.ofReal_le_ofReal (hsec_bound y))

  have hne_top_int :
      (∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn) ≠ ⊤ := by
    have hprod_ne_top : (MeasureTheory.Measure.prod γ1 γn) (e (n := n) ⁻¹' A) ≠ ⊤ :=
      MeasureTheory.measure_ne_top _ _
    rw [hfub] at hprod_ne_top
    exact hprod_ne_top

  have hA_ge : ∫ x : Fin n → ℝ, min01 (f x) ∂γn ≤ (γn1 A).toReal := by
    have : (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (min01 (f x)) ∂γn).toReal ≤
        (∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn).toReal :=
      ENNReal.toReal_mono hne_top_int hlower
    have hmin_toReal :
        (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (min01 (f x)) ∂γn).toReal =
          ∫ x : Fin n → ℝ, min01 (f x) ∂γn := by
      have := congrArg ENNReal.toReal hmin_eq_lintegral
      simpa [ENNReal.toReal_ofReal hmin_int_nonneg] using this.symm
    rw [← hmin_toReal]
    have hrhs :
        (∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn).toReal =
          (γn1 A).toReal := by
      have : (∫⁻ y : Fin n → ℝ, γ1 ((fun x => (x, y)) ⁻¹' (e (n := n) ⁻¹' A)) ∂γn) =
          (MeasureTheory.Measure.prod γ1 γn) (e (n := n) ⁻¹' A) := by
        exact hfub.symm
      simp only [this, hA_eq]
    exact le_trans this (by simp only [hrhs, le_refl])

  simp [gaussianMeasure', A] at hA_ge ⊢
  exact hA_ge

/--
Margin-free head-sign criterion: for strictly `(0,1)`-valued measurable `f`, if
`γ(E(f) △ H(w,c)) ≤ ε < ∫ min(f, 1-f) dγ`, then `w 0 < 0`.
-/
theorem head_coeff_neg_of_epigraph_symmDiff_lt_integral_min
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ)
    (hε : ε < ∫ x : Fin n → ℝ, min01 (f x) ∂γn)
    (hclose :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    w 0 < 0 := by
  by_contra hw0neg
  have hw0 : 0 ≤ w 0 := le_of_not_gt hw0neg
  have hA_ge :=
    integral_min_le_gaussianMeasure'_epigraph_symmDiff_halfspace_of_head_nonneg
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
      (w := w) (c := c) hw0
  have hle' : ∫ x : Fin n → ℝ, min01 (f x) ∂γn ≤ ε := le_trans hA_ge hclose
  exact (not_lt_of_ge hle') hε

end OneFunc

end

end Gaussian.RobustBorell
