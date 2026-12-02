import Gaussian.RobustBorell.Epigraph.L1Bridge
import Gaussian.RobustBorell.Epigraph.FlipHead
import Gaussian.RobustBorell.Halfspace.ToHypograph
import Gaussian.RobustBorell.Halfspace.ShiftZero
import Gaussian.RobustBorell.Halfspace.VerticalPerturb
import Gaussian.RobustBorell.Halfspace.HeadCoeff.PosHypograph
import Gaussian.Halfspace.StrictNonstrict

/-!
# Hypograph form of the epigraph argument: from a halfspace to a zero-shift model

Mossel–Neeman use the set `A = {(x, z) | z ≥ Φ⁻¹(f(x))}`, which is `hypographSet f` here.

This file proves the geometric steps that turn a halfspace `H = {y | ⟨w,y⟩ ≥ c}` of Gaussian
measure `1/2` close to `A` into a model `Φ(⟨a, x⟩)`:

* the Gaussian measure of the symmetric difference of two hypographs is the Gaussian `L¹`
  distance of the functions;
* a non-vertical halfspace with positive head coefficient `w 0 > 0` gives a zero-shift
  `cdfAffine` model at the same distance;
* a vertical halfspace (`w 0 = 0`) can be tilted by an arbitrarily small amount, reducing it to
  the case `w 0 > 0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- `‖(1 - f) - (1 - g)‖_{L¹(γ)} = ‖f - g‖_{L¹(γ)}`. -/
lemma gaussianL1Distance'_one_sub_one_sub
    (f g : (Fin n → ℝ) → ℝ) :
    gaussianL1Distance' n (fun x => 1 - f x) (fun x => 1 - g x) =
      gaussianL1Distance' n f g := by
  simp [gaussianL1Distance']
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  exact abs_sub_comm (g x) (f x)

/-- For measurable `f, g : ℝⁿ → (0,1)`, the Gaussian measure of the symmetric difference of the
hypographs `{z ≥ Φ⁻¹(f(x))}` and `{z ≥ Φ⁻¹(g(x))}` equals `‖f - g‖_{L¹(γ)}`. -/
theorem gaussianMeasure_hypograph_symmDiff_eq_gaussianL1Distance'
    (f g : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (hg_strict : ∀ x, 0 < g x ∧ g x < 1) :
    gaussianMeasure' (n + 1) (symmDiff (hypographSet (n := n) f) (hypographSet (n := n) g)) =
      gaussianL1Distance' n f g := by
  let F : Set (Fin (n + 1) → ℝ) := epigraphSet (n := n) (fun x => 1 - f x)
  let G : Set (Fin (n + 1) → ℝ) := epigraphSet (n := n) (fun x => 1 - g x)
  have hF_meas : MeasurableSet F := by
    unfold F
    exact measurableSet_epigraphSet (n := n) (f := fun x => 1 - f x) (measurable_const.sub hf)
  have hG_meas : MeasurableSet G := by
    unfold G
    exact measurableSet_epigraphSet (n := n) (f := fun x => 1 - g x) (measurable_const.sub hg)
  have hpre_f :
      (flipHead (n := n)) ⁻¹' F = hypographSet (n := n) f := by
    unfold F
    simpa using flipHead_preimage_epigraphSet_one_sub_eq_hypographSet (n := n) (f := f) hf_strict
  have hpre_g :
      (flipHead (n := n)) ⁻¹' G = hypographSet (n := n) g := by
    unfold G
    simpa using flipHead_preimage_epigraphSet_one_sub_eq_hypographSet (n := n) (f := g) hg_strict
  have hpre_symm :
      (flipHead (n := n)) ⁻¹' (symmDiff F G) =
        symmDiff (hypographSet (n := n) f) (hypographSet (n := n) g) := by
    ext y
    simp [hpre_f, hpre_g]
  have hflip :
      gaussianMeasure' (n + 1) ((flipHead (n := n)) ⁻¹' (symmDiff F G)) =
        gaussianMeasure' (n + 1) (symmDiff F G) := by
    exact gaussianMeasure'_preimage_flipHead (n := n) (S := symmDiff F G) ((hF_meas.symmDiff hG_meas))
  have hEpigraph :
      gaussianMeasure' (n + 1) (symmDiff F G) =
        gaussianL1Distance' n (fun x => 1 - f x) (fun x => 1 - g x) := by
    unfold F G
    exact gaussianMeasure_epigraph_symmDiff_eq_gaussianL1Distance'
      (n := n) (f := fun x => 1 - f x) (g := fun x => 1 - g x)
      (measurable_const.sub hf) (measurable_const.sub hg)
      (by
        intro x
        have hx := hf_strict x
        constructor <;> linarith)
      (by
        intro x
        have hx := hg_strict x
        constructor <;> linarith)
  calc
    gaussianMeasure' (n + 1) (symmDiff (hypographSet (n := n) f) (hypographSet (n := n) g))
        = gaussianMeasure' (n + 1) ((flipHead (n := n)) ⁻¹' (symmDiff F G)) := by
            simp [hpre_symm]
    _ = gaussianMeasure' (n + 1) (symmDiff F G) := hflip
    _ = gaussianL1Distance' n (fun x => 1 - f x) (fun x => 1 - g x) := hEpigraph
    _ = gaussianL1Distance' n f g := gaussianL1Distance'_one_sub_one_sub (n := n) f g

/-- If `w 0 > 0`, `γ(H) = 1/2` for `H = {y | ⟨w,y⟩ ≥ c}`, and `γ(hypographSet f △ H) ≤ ε`, then
`‖f - Φ(⟨a, ·⟩)‖_{L¹(γ)} ≤ ε` for `a = hypographA_ofHalfspace w`, i.e. `aᵢ = -wᵢ₊₁ / w 0`. -/
theorem gaussianL1Distance'_cdfAffine_of_hypograph_halfspace_symmDiff_shiftZero_of_head_pos
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : 0 < w 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε : ℝ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (hypographA_ofHalfspace (n := n) w)
          0) ≤ ε := by
  have hw_ne : w ≠ 0 := by
    intro hw
    have : w 0 = 0 := by simp [hw]
    linarith
  have hσ_pos : 0 < ∑ i : Fin (n + 1), (w i) ^ 2 := by
    simpa [pow_two] using sum_sq_pos_of_ne_zero (n := n + 1) w hw_ne
  have hlin :
      ({y : Fin (n + 1) → ℝ | GaussianHalfspace.linearForm (n := n + 1) w y ≥ c}
        : Set (Fin (n + 1) → ℝ)) =
        halfspaceSet (n := n + 1) w c := by
    ext y
    simp [GaussianHalfspace.linearForm, halfspaceSet]
  have hc0 : c = 0 := by
    exact GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half
      (n := n + 1) (a := w) (b := c) hσ_pos (by simpa [hlin] using hμ)
  have hH :
      halfspaceSet (n := n + 1) w c =
        hypographHalfspace (n := n)
          (hypographA_ofHalfspace (n := n) w)
          (hypographB_ofHalfspace (n := n) w c) := by
    simpa using halfspaceSet_eq_hypographHalfspace_of_head_pos (n := n) (w := w) (c := c) hw0
  have hb0 :
      hypographB_ofHalfspace (n := n) w c = 0 := by
    simp [hypographB_ofHalfspace, headCoeffPos, hc0]
  have hG :
      hypographSet (n := n)
          (cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0) =
        halfspaceSet (n := n + 1) w c := by
    calc
      hypographSet (n := n)
          (cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0)
          =
        hypographHalfspace (n := n)
          (hypographA_ofHalfspace (n := n) w) 0 := by
            simpa using hypographSet_cdfAffine_eq_hypographHalfspace
              (n := n) (a := hypographA_ofHalfspace (n := n) w) (b := (0 : ℝ))
      _ =
        hypographHalfspace (n := n)
          (hypographA_ofHalfspace (n := n) w)
          (hypographB_ofHalfspace (n := n) w c) := by
            simp [hb0]
      _ = halfspaceSet (n := n + 1) w c := hH.symm
  have hModel :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f)
            (hypographSet (n := n)
              (cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0))) ≤ ε := by
    simpa [hG] using h_symm
  have hstrict_model :
      ∀ x,
        0 < cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0 x ∧
          cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0 x < 1 := by
    intro x
    exact ⟨stdNormalCDF_pos _, stdNormalCDF_lt_one _⟩
  have hEq :=
    gaussianMeasure_hypograph_symmDiff_eq_gaussianL1Distance' (n := n)
      (f := f)
      (g := cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0)
      hf_meas
      (by
        have hterm : ∀ i : Fin n, Measurable fun x : Fin n → ℝ =>
            hypographA_ofHalfspace (n := n) w i * x i :=
          fun i => measurable_const.mul (measurable_pi_apply i)
        have hsum : Measurable fun x : Fin n → ℝ =>
            ∑ i : Fin n, hypographA_ofHalfspace (n := n) w i * x i := by
          classical
          refine Finset.measurable_sum _ (fun i _ => hterm i)
        exact stdNormalCDF_continuous.measurable.comp (hsum.sub measurable_const))
      hf_strict
      hstrict_model
  simpa [hEq] using hModel

/-- Vertical case: if `w 0 = 0`, `γ(H) = 1/2` and `γ(hypographSet f △ H) ≤ ε`, then for every
`τ > 0` some zero-shift model satisfies `‖f - Φ(⟨a, ·⟩)‖_{L¹(γ)} ≤ ε + τ`. -/
theorem exists_cdfAffine_shiftZero_of_hypograph_halfspace_symmDiff_slack_of_head_zero
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 = 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε τ : ℝ)
    (hτ : 0 < τ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε + τ := by
  have hw_ne : w ≠ 0 := by
    intro hw
    subst hw
    by_cases hc : c ≤ 0
    · have huniv : halfspaceSet (n := n + 1) (0 : Fin (n + 1) → ℝ) c = Set.univ := by
        ext y
        simp [halfspaceSet, hc]
      have hfalse : False := by
        have hμuniv : gaussianMeasure' (n + 1) Set.univ = (1 / 2 : ℝ) := by
          simpa [huniv] using hμ
        have h_univ : gaussianMeasure' (n + 1) Set.univ = (1 : ℝ) := by
          simp [gaussianMeasure']
        nlinarith
      exact hfalse.elim
    · have hempty : halfspaceSet (n := n + 1) (0 : Fin (n + 1) → ℝ) c = ∅ := by
        ext y
        simp [halfspaceSet, hc]
      have hfalse : False := by
        have hμempty : gaussianMeasure' (n + 1) (∅ : Set (Fin (n + 1) → ℝ)) = (1 / 2 : ℝ) := by
          simpa [hempty] using hμ
        have h_empty : gaussianMeasure' (n + 1) (∅ : Set (Fin (n + 1) → ℝ)) = (0 : ℝ) := by
          simp [gaussianMeasure']
        nlinarith
      exact hfalse.elim
  have hσ_pos : 0 < ∑ i : Fin (n + 1), (w i) ^ 2 := by
    simpa [pow_two] using sum_sq_pos_of_ne_zero (n := n + 1) w hw_ne
  have hlin :
      ({y : Fin (n + 1) → ℝ | GaussianHalfspace.linearForm (n := n + 1) w y ≥ c}
        : Set (Fin (n + 1) → ℝ)) =
        halfspaceSet (n := n + 1) w c := by
    ext y
    simp [GaussianHalfspace.linearForm, halfspaceSet]
  have hc0 : c = 0 := by
    exact GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half
      (n := n + 1) (a := w) (b := c) hσ_pos (by simpa [hlin] using hμ)
  have hτ2 : 0 < τ / 2 := by linarith
  have htend :=
    tendsto_gaussianMeasure'_symmDiff_halfspaceSet_update_head
      (n := n) (w := w) (c := 0) (s := 1) hw0 hw_ne
  have h_event :
      ∀ᶠ k : ℕ in Filter.atTop,
        gaussianMeasure' (n + 1)
          (symmDiff
            (halfspaceSet (n := n + 1) w 0)
            (halfspaceSet (n := n + 1)
              (Function.update w 0 (1 * (((k : ℝ) + 1)⁻¹))) 0)) < τ / 2 := by
    simpa using htend.eventually (Iio_mem_nhds hτ2)
  rcases Filter.eventually_atTop.1 h_event with ⟨K, hK⟩
  let w' : Fin (n + 1) → ℝ := Function.update w 0 (((K : ℝ) + 1)⁻¹)
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  have hw'0 : 0 < w' 0 := by
    simpa [w'] using inv_pos.mpr hKpos
  have hw'_ne : w' ≠ 0 := by
    intro hw'
    have : w' 0 = 0 := by simp [hw']
    linarith
  have hσ'_pos : 0 < ∑ i : Fin (n + 1), (w' i) ^ 2 := by
    simpa [pow_two] using sum_sq_pos_of_ne_zero (n := n + 1) w' hw'_ne
  have hμ' : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w' 0) = (1 / 2 : ℝ) := by
    have hlin' :
        ({y : Fin (n + 1) → ℝ | GaussianHalfspace.linearForm (n := n + 1) w' y ≥ (0 : ℝ)}
          : Set (Fin (n + 1) → ℝ)) =
          halfspaceSet (n := n + 1) w' 0 := by
      ext y
      simp [GaussianHalfspace.linearForm, halfspaceSet]
    have hσ'_ne : GaussianHalfspace.sigma (n := n + 1) w' ≠ 0 :=
      GaussianHalfspace.sigma_ne_zero (n := n + 1) (a := w') hσ'_pos
    have hmeas :=
      GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := n + 1) (a := w') (b := (0 : ℝ)) hσ'_pos
    calc
      gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w' 0)
          = 1 - stdNormalCDF (0 / GaussianHalfspace.sigma (n := n + 1) w') := by
              simpa [hlin'] using hmeas
      _ = 1 - stdNormalCDF 0 := by simp
      _ = (1 / 2 : ℝ) := by rw [stdNormalCDF_zero]; ring
  have hpert :
      gaussianMeasure' (n + 1)
        (symmDiff
          (halfspaceSet (n := n + 1) w 0)
          (halfspaceSet (n := n + 1) w' 0)) < τ / 2 := by
    simpa [w'] using hK K le_rfl
  have hsymm0 :
      gaussianMeasure' (n + 1)
        (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w 0)) ≤ ε := by
    simpa [hc0] using h_symm
  have htri :=
    gaussianMeasure'_symmDiff_le_add (n := n + 1)
      (A := hypographSet (n := n) f)
      (B := halfspaceSet (n := n + 1) w 0)
      (C := halfspaceSet (n := n + 1) w' 0)
  have hsymm' :
      gaussianMeasure' (n + 1)
        (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w' 0)) ≤ ε + τ / 2 := by
    exact le_trans htri (by linarith [hsymm0, le_of_lt hpert])
  refine ⟨hypographA_ofHalfspace (n := n) w', ?_⟩
  have hL1 :=
    gaussianL1Distance'_cdfAffine_of_hypograph_halfspace_symmDiff_shiftZero_of_head_pos
      (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
      (w := w') (c := 0) (hw0 := hw'0) (hμ := hμ') (ε := ε + τ / 2) hsymm'
  linarith

/-- If `w 0 ≥ 0`, `γ(H) = 1/2` and `γ(hypographSet f △ H) ≤ ε`, then for every `τ > 0` some
zero-shift model satisfies `‖f - Φ(⟨a, ·⟩)‖_{L¹(γ)} ≤ ε + τ`. -/
theorem exists_cdfAffine_shiftZero_of_hypograph_halfspace_symmDiff_slack_of_head_nonneg
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : 0 ≤ w 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε τ : ℝ)
    (hτ : 0 < τ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε + τ := by
  by_cases hw0_eq : w 0 = 0
  · exact exists_cdfAffine_shiftZero_of_hypograph_halfspace_symmDiff_slack_of_head_zero
      (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
      (w := w) (c := c) hw0_eq (hμ := hμ) (ε := ε) (τ := τ) hτ h_symm
  · have hw0_ne' : 0 ≠ w 0 := by
      intro h0
      exact hw0_eq h0.symm
    have hw0_pos : 0 < w 0 := lt_of_le_of_ne hw0 hw0_ne'
    refine ⟨hypographA_ofHalfspace (n := n) w, ?_⟩
    have hL1 :=
      gaussianL1Distance'_cdfAffine_of_hypograph_halfspace_symmDiff_shiftZero_of_head_pos
        (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
        (w := w) (c := c) (hw0 := hw0_pos) (hμ := hμ) (ε := ε) h_symm
    exact le_trans hL1 (by linarith)

/-- If `f` takes values in `[ε0, 1 - ε0]`, `γ(H) = 1/2` and `γ(hypographSet f △ H) ≤ ε < ε0`,
then `‖f - Φ(⟨a, ·⟩)‖_{L¹(γ)} ≤ ε` for `a = hypographA_ofHalfspace w` (the proof first shows
`w 0 > 0`). -/
theorem gaussianL1Distance'_cdfAffine_of_hypograph_halfspace_symmDiff_small
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε : ℝ) (hε : ε < ε0)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (hypographSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
      (cdfAffine (n := n) (hypographA_ofHalfspace (n := n) w) 0) ≤ ε := by
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_interior x
    constructor <;> linarith [hε0_pos, hx.1, hx.2]
  have hw0_pos :
      0 < w 0 :=
    head_coeff_pos_of_hypograph_symmDiff_small
      (n := n) (ε0 := ε0) hε0_pos
      (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (w := w) (c := c) (ε := ε) hε h_symm
  exact gaussianL1Distance'_cdfAffine_of_hypograph_halfspace_symmDiff_shiftZero_of_head_pos
    (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (w := w) (c := c) (hw0 := hw0_pos) (hμ := hμ) (ε := ε) h_symm

end OneFunc

end

end Gaussian.RobustBorell
