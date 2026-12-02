import Gaussian.RobustBorell.TimeReversal.Crossflow.Facts

/-!
# Integrability and mass-transport bounds for the crossflow argument

Integrability of products and minima of `[0,1]`-valued functions, the bound of `E[min]` by the
crossflow terms (`gaussianMean_min_le_crossflow_terms_of_nonneg_le_one`), and the transport bound
for the part of a smoothed function lying outside the shifted halfspace
`B' = {⟨a, x⟩ ≥ e^{-t} b}` (`crossflow_right_transport_bound`).
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

open Classical

variable {n : ℕ}

/-- `1_s · f` is Gaussian-integrable for measurable `s` and measurable `[0,1]`-valued `f`. -/
lemma integrable_mul_gaussianIndicator_of_nonneg_le_one
    (s : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (hs_meas : MeasurableSet s)
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_le_one : ∀ x, f x ≤ 1) :
    MeasureTheory.Integrable (fun x => gaussianIndicator s x * f x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  apply MeasureTheory.Integrable.of_bound (C := 1)
    (((measurable_const.indicator hs_meas).mul hf_meas).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro x
    rw [norm_eq_abs]
    have h1 : 0 ≤ gaussianIndicator s x := by
      simp [gaussianIndicator, setIndicator']
      split_ifs <;> linarith
    have h2 : gaussianIndicator s x ≤ 1 := by
      simp [gaussianIndicator, setIndicator']
      split_ifs <;> linarith
    have h3 : 0 ≤ f x := hf_nonneg x
    have h4 : f x ≤ 1 := hf_le_one x
    have h_prod_nonneg : 0 ≤ gaussianIndicator s x * f x := mul_nonneg h1 h3
    have h_prod_le_one : gaussianIndicator s x * f x ≤ 1 := by
      calc
        gaussianIndicator s x * f x ≤ 1 * 1 := mul_le_mul h2 h4 h3 (by norm_num)
        _ = 1 := by norm_num
    rw [abs_le]
    constructor
    · exact le_trans (show (-1 : ℝ) ≤ 0 by norm_num) h_prod_nonneg
    · exact h_prod_le_one
/-- `min f g` is Gaussian-integrable for measurable `f, g ≥ 0` with `f ≤ 1`. -/
lemma integrable_min_of_nonneg_le_one
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_le_one : ∀ x, f x ≤ 1) :
    MeasureTheory.Integrable (fun x => min (f x) (g x))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  apply MeasureTheory.Integrable.of_bound (C := 1) (hf_meas.min hg_meas).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_eq_abs, abs_le]
  constructor
  · have h1 : 0 ≤ min (f x) (g x) := le_min (hf_nonneg x) (hg_nonneg x)
    exact le_trans (show (-1 : ℝ) ≤ 0 by norm_num) h1
  · exact le_trans (min_le_left _ _) (hf_le_one x)

/-- If `min (P_f, P_g) ≤ 1_{B'} P_f + 1_{B'ᶜ} P_g` pointwise, for measurable `[0,1]`-valued
`P_f, P_g` and measurable `B'`, then the same holds for the Gaussian means. -/
lemma gaussianMean_min_le_crossflow_terms_of_nonneg_le_one
    (B' : Set (Fin n → ℝ))
    (Pf Pg : (Fin n → ℝ) → ℝ)
    (hB'_meas : MeasurableSet B')
    (hPf_meas : Measurable Pf) (hPg_meas : Measurable Pg)
    (hPf_nonneg : ∀ x, 0 ≤ Pf x) (hPg_nonneg : ∀ x, 0 ≤ Pg x)
    (hPf_le_one : ∀ x, Pf x ≤ 1) (hPg_le_one : ∀ x, Pg x ≤ 1)
    (h_min_crossflow : ∀ x, min (Pf x) (Pg x) ≤
      gaussianIndicator B' x * Pf x + gaussianIndicator B'ᶜ x * Pg x) :
    gaussianMean n (fun x => min (Pf x) (Pg x)) ≤
      gaussianMean n (fun x => gaussianIndicator B' x * Pf x) +
      gaussianMean n (fun x => gaussianIndicator B'ᶜ x * Pg x) := by
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hPf_B'_int :
      MeasureTheory.Integrable (fun x => gaussianIndicator B' x * Pf x) γn := by
    simpa [γn] using
      integrable_mul_gaussianIndicator_of_nonneg_le_one (n := n) B' Pf
        hB'_meas hPf_meas hPf_nonneg hPf_le_one
  have hPg_B'c_int :
      MeasureTheory.Integrable (fun x => gaussianIndicator B'ᶜ x * Pg x) γn := by
    simpa [γn] using
      integrable_mul_gaussianIndicator_of_nonneg_le_one (n := n) B'ᶜ Pg
        hB'_meas.compl hPg_meas hPg_nonneg hPg_le_one
  have hmin_int :
      MeasureTheory.Integrable (fun x => min (Pf x) (Pg x)) γn := by
    simpa [γn] using
      integrable_min_of_nonneg_le_one (n := n) Pf Pg hPf_meas hPg_meas
        hPf_nonneg hPg_nonneg hPf_le_one
  change (∫ x, min (Pf x) (Pg x) ∂γn) ≤
      (∫ x, gaussianIndicator B' x * Pf x ∂γn) +
        ∫ x, gaussianIndicator B'ᶜ x * Pg x ∂γn
  have h_add :
      ∫ x, (gaussianIndicator B' x * Pf x + gaussianIndicator B'ᶜ x * Pg x) ∂γn =
        ∫ x, gaussianIndicator B' x * Pf x ∂γn +
          ∫ x, gaussianIndicator B'ᶜ x * Pg x ∂γn :=
    MeasureTheory.integral_add hPf_B'_int hPg_B'c_int
  rw [← h_add]
  apply MeasureTheory.integral_mono hmin_int (hPf_B'_int.add hPg_B'c_int)
  intro x
  exact h_min_crossflow x

/-- Mass-transport bound for the part of `P_t g` outside `B' = {⟨a, x⟩ ≥ e^{-t} b}`. Let `g'` agree
with `g` off the hyperplane `⟨a, x⟩ = b`, have the same mean `E_g`, and satisfy
`E[P_t g' · (1 - 1_{B'})] ≤ max (E[g']/2 - c₂ E[g']²/D) (3E[g']/8)` with
`D = √(e^{2t} - 1)`. Then `E[1_{B'ᶜ} · P_t g] ≤ max (E_g/2 - c₂ E_g²/D) (3E_g/8)`. -/
lemma crossflow_right_transport_bound
    (g g' : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) (b t E_g D c₂ : ℝ)
    (ha : a ≠ 0)
    (ht : 0 < t)
    (hg'_eq_g_off_boundary : ∀ x, ∑ i, a i * x i ≠ b → g' x = g x)
    (hg_mean_eq : gaussianMean n g = gaussianMean n g')
    (hg_mean_eq_Eg : gaussianMean n g = E_g)
    (h_mass_g'_ab :
        gaussianMean n
            (fun x => ornsteinUhlenbeck' n t g' x * (1 - shiftedHalfspaceIndicator a b t x)) ≤
          max (1 / 2 * gaussianMean n g' - c₂ * gaussianMean n g' ^ 2 / √(rexp (2 * t) - 1))
            (3 / 8 * gaussianMean n g'))
    (hD : D = Real.sqrt (Real.exp (2 * t) - 1)) :
    gaussianMean n
        (fun x =>
          gaussianIndicator ({x : Fin n → ℝ | ∑ i, a i * x i ≥ Real.exp (-t) * b} )ᶜ x *
            ornsteinUhlenbeck' n t g x) ≤
      max ((1 / 2) * E_g - c₂ * E_g ^ 2 / D) ((3 / 8) * E_g) := by
  have h_prod_ae_eq :
      gaussianMean n
          (fun x =>
            gaussianIndicator ({x : Fin n → ℝ | ∑ i, a i * x i ≥ Real.exp (-t) * b} )ᶜ x *
              ornsteinUhlenbeck' n t g x) =
        gaussianMean n
          (fun x => (1 - shiftedHalfspaceIndicator a b t x) * ornsteinUhlenbeck' n t g' x) := by
    unfold gaussianMean
    apply MeasureTheory.integral_congr_ae
    have hg_eq_g'_ae :
        ∀ᵐ x ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)),
          g x = g' x := by
      have h_null := gaussianMeasure_hyperplane_eq_zero a b ha
      have h_subset : {x | g x ≠ g' x} ⊆ {x | ∑ i, a i * x i = b} := by
        intro x hx
        by_contra hne
        have : g x = g' x := by
          simpa using (hg'_eq_g_off_boundary x hne).symm
        exact hx this
      have h_diff_null :
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              {x | g x ≠ g' x} = 0 :=
        MeasureTheory.measure_mono_null h_subset h_null
      exact (MeasureTheory.ae_iff).2 (by simpa using h_diff_null)
    have hPg_eq_Pg' : ∀ x, ornsteinUhlenbeck' n t g x = ornsteinUhlenbeck' n t g' x :=
      ornsteinUhlenbeck'_ae_eq_of_ae_eq g g' t ht hg_eq_g'_ae
    have h_ind_ae := gaussianIndicator_compl_eq_one_sub_shifted_ae a b t ha
    apply Filter.Eventually.mono h_ind_ae
    intro x h_ind_eq
    simp [h_ind_eq, hPg_eq_Pg' x]
  rw [h_prod_ae_eq]
  have h_comm :
      (fun x => (1 - shiftedHalfspaceIndicator a b t x) * ornsteinUhlenbeck' n t g' x) =
        (fun x => ornsteinUhlenbeck' n t g' x * (1 - shiftedHalfspaceIndicator a b t x)) := by
    ext x
    ring
  rw [h_comm]
  calc
    gaussianMean n
        (fun x => ornsteinUhlenbeck' n t g' x * (1 - shiftedHalfspaceIndicator a b t x))
      ≤ max (1 / 2 * gaussianMean n g' - c₂ * gaussianMean n g' ^ 2 / √(rexp (2 * t) - 1))
          (3 / 8 * gaussianMean n g') := h_mass_g'_ab
    _ = max ((1 / 2) * E_g - c₂ * E_g ^ 2 / D) ((3 / 8) * E_g) := by
          rw [← hg_mean_eq, hg_mean_eq_Eg, hD]

end Gaussian.RobustBorell
