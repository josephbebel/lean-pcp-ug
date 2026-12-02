import Gaussian.RobustBorell.Lipschitz.ExpSqEuc
import Gaussian.RobustBorell.DerivativeBound.WeightMomentBound
import Gaussian.RobustBorell.Lipschitz.ConcentrationEuc
import Gaussian.RobustBorell.Lipschitz.CorrelatedTailEuc
import Gaussian.RobustBorell.Lipschitz.TailMoment

/-!
# Euclidean Lipschitz exp-moment bounds for the correlated difference term

Mossel–Neeman (*Robust optimality of Gaussian noise stability*) work with the Euclidean (`L²`)
metric on Gaussian space. In this library, coordinate space `Fin n → ℝ` carries the `ℓ∞` metric
by default, so the sharp constant `k_t(t)` cannot be used directly for `LipschitzWith` on that
type.

This file provides Euclidean versions of the two analytic inputs of the paper's exp-squared
moment lemma for one function:

1. an exp-square moment bound on `∫ exp(λ v^2 / 2) dγ` from a Euclidean Lipschitz bound and a
   median `M` (`lipschitz_exp_sq_moment_bound_of_lipschitz_euc`), and
2. an exp-moment bound on `E_ρ exp(β (v(X)-v(Y))^2/(1-ρ))` from a Euclidean Lipschitz hypothesis
   on `v ∘ ofLp` (`lipschitz_exp_moment_bound_euc`).

They are used in `Gaussian.RobustBorell.ExpSquared.Paper`, so that the Section 6 argument needs
no separate Lipschitz hypothesis on the coordinate model.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

namespace DerivativeLowerBound

/-- The standard Gaussian measure on the coordinate model `Fin n → ℝ`. -/
private abbrev γn (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-!
## Exp-square moment on `γn` from Euclidean Lipschitz
-/

/--
Euclidean version of `Gaussian.RobustBorell.lipschitz_exp_sq_moment_bound` on the coordinate
Gaussian measure `γn`: if `v ∘ ofLp` is `L`-Lipschitz, `M` is a median of `v`, and
`0 ≤ λ` with `λ L² < 1`, then
`∫ exp(λ v²/2) dγ ≤ (2 / √(1 - λ L²)) · exp(λ M² / (2(1 - λ L²)))`.

This is the bound used for the product term in the paper's exp-squared moment lemma, when the
only Lipschitz input available is on `GaussianSpaceEuc n`.
-/
theorem lipschitz_exp_sq_moment_bound_of_lipschitz_euc
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    (∫ x, Real.exp (lambda * (v x) ^ 2 / 2) ∂(γn n)) ≤
      (2 / Real.sqrt (1 - lambda * L ^ 2)) *
        Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
  classical
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  let μe : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
  have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable

  have hmed_le_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≤ M} := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≤ M} := by
      simpa [Set.preimage, Set.mem_Iic, vE] using (hvE_meas measurableSet_Iic)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | vE x ≤ M} = {y : Fin n → ℝ | v y ≤ M} := by
      ext y
      simp [vE, e, euclideanToCoord]
    simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_le

  have hmed_ge_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≥ M} := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≥ M} := by
      simpa [Set.preimage, Set.mem_Ici, vE] using (hvE_meas measurableSet_Ici)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | vE x ≥ M} = {y : Fin n → ℝ | v y ≥ M} := by
      ext y
      simp [vE, e, euclideanToCoord]
    simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_ge

  have hbound_e :
      (∫ x, Real.exp (lambda * (vE x) ^ 2 / 2) ∂μe) ≤
        (2 / Real.sqrt (1 - lambda * L ^ 2)) *
          Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) :=
    (LipschitzExpSqEuc.lipschitz_exp_sq_moment_bound_gaussianMeasureEuc (n := n)
      (v := vE) (L := L) hL hvE_meas hv_lip_euc (M := M) hmed_le_e hmed_ge_e
      lambda hlambda0 hlambda)

  have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
  -- Transfer the bound back to the coordinate model.
  have hbound_e' :
      (∫ x, Real.exp (lambda * (vE x) ^ 2 / 2) ∂((γn n).map e)) ≤
        (2 / Real.sqrt (1 - lambda * L ^ 2)) *
          Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
    simpa [hμe] using hbound_e
  -- Rewrite the mapped integral as a coordinate integral.
  have hmap :
      (∫ x, Real.exp (lambda * (vE x) ^ 2 / 2) ∂((γn n).map e)) =
        ∫ y, Real.exp (lambda * (v y) ^ 2 / 2) ∂(γn n) := by
    have :=
      (MeasureTheory.integral_map_equiv e (f := fun x : GaussianSpaceEuc n =>
        Real.exp (lambda * (vE x) ^ 2 / 2)) (μ := (γn n)))
    simpa [vE, e, euclideanToCoord] using this
  have := le_trans (by simpa [hmap] using hbound_e') (le_rfl)
  simpa [hmap] using hbound_e'

/-- Under the hypotheses of `lipschitz_exp_sq_moment_bound_of_lipschitz_euc`, the function
`exp(λ v²/2)` is integrable for the coordinate Gaussian measure. -/
theorem lipschitz_exp_sq_integrable_of_lipschitz_euc
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    Integrable (fun x : Fin n → ℝ => Real.exp (lambda * (v x) ^ 2 / 2)) (γn n) := by
  classical
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  let μe : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
  have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable

  have hmed_le_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≤ M} := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≤ M} := by
      simpa [Set.preimage, Set.mem_Iic, vE] using (hvE_meas measurableSet_Iic)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | vE x ≤ M} = {y : Fin n → ℝ | v y ≤ M} := by
      ext y
      simp [vE, e, euclideanToCoord]
    simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_le

  have hmed_ge_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≥ M} := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≥ M} := by
      simpa [Set.preimage, Set.mem_Ici, vE] using (hvE_meas measurableSet_Ici)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | vE x ≥ M} = {y : Fin n → ℝ | v y ≥ M} := by
      ext y
      simp [vE, e, euclideanToCoord]
    simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_ge

  have h_int_e :
      Integrable (fun x : GaussianSpaceEuc n => Real.exp (lambda * (vE x) ^ 2 / 2)) μe :=
    (LipschitzExpSqEuc.lipschitz_exp_sq_integrable_gaussianMeasureEuc (n := n)
      (v := vE) (L := L) hL hvE_meas hv_lip_euc (M := M) hmed_le_e hmed_ge_e
      lambda hlambda0 hlambda)

  have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
  have h_int_e' :
      Integrable (fun x : GaussianSpaceEuc n => Real.exp (lambda * (vE x) ^ 2 / 2))
        ((γn n).map e) := by
    simpa [hμe] using h_int_e
  -- Rewrite the mapped integrability as coordinate integrability.
  have h :=
      (MeasureTheory.integrable_map_equiv (μ := γn n) e
        (g := fun x : GaussianSpaceEuc n => Real.exp (lambda * (vE x) ^ 2 / 2))).1 h_int_e'
  change Integrable
    (fun x : Fin n → ℝ =>
      Real.exp (lambda * (v (WithLp.ofLp (WithLp.toLp (p := 2) x))) ^ 2 / 2)) (γn n) at h
  simpa [WithLp.ofLp_toLp] using h

/-!
## Tail and exp-moment bounds for the correlated difference term

The correlated difference estimate below uses `lipschitz_tail_bound_euc` to prove
`lipschitz_exp_moment_bound_euc`.
-/

/-!
### Ingredients of the Euclidean correlated difference bound

The parts of the proof of `lipschitz_exp_moment_bound_euc` that are independent of the tail
estimate:

* swap invariance of the correlated Gaussian measure on `Fin n → ℝ × ℝ`,
* symmetry of the law of `W := v(X) - v(Y)` under this measure, and
* measurability of `v` (coordinate model) from Euclidean Lipschitz of `v ∘ ofLp`.
-/

theorem measurable_of_lipschitz_euc
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp)) :
    Measurable v := by
  classical
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  have hvE_meas : Measurable (fun x : GaussianSpaceEuc n => v x.ofLp) :=
    hv_lip_euc.continuous.measurable
  have : Measurable (fun y : Fin n → ℝ => v ((e y).ofLp)) := hvE_meas.comp e.measurable
  simpa [e, euclideanToCoord] using this

theorem pi_bivariateGaussian_map_coordSwap_eq (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1) :
    (Measure.pi fun _ : Fin n => bivariateGaussian ρ).map coordSwap =
      Measure.pi fun _ : Fin n => bivariateGaussian ρ := by
  exact bivariateGaussian_pi_map_coordSwap ρ hρ_sq

theorem measure_setOf_sub_le_neg_eq_of_map_coordSwap
    (ρ : ℝ) (hρ_sq : ρ ^ 2 ≤ 1)
    (v : (Fin n → ℝ) → ℝ) (hv_meas : Measurable v) {a : ℝ} :
    let μn : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n => bivariateGaussian ρ
    let x_coords : (Fin n → ℝ × ℝ) → Fin n → ℝ := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → Fin n → ℝ := fun xy i => (xy i).2
    let W : (Fin n → ℝ × ℝ) → ℝ := fun xy => v (x_coords xy) - v (y_coords xy)
    μn {xy | W xy ≤ -a} = μn {xy | W xy ≥ a} := by
  classical
  intro μn x_coords y_coords W
  have hμn_map_swap : μn.map coordSwap = μn :=
    (pi_bivariateGaussian_map_coordSwap_eq (n := n) (ρ := ρ) hρ_sq)
  have hW_meas : Measurable W := by
    fun_prop
  have hW_swap : ∀ xy, W (coordSwap xy) = -W xy := by
    intro xy
    simp [W, x_coords, y_coords, coordSwap, sub_eq_add_neg, add_comm]
  have hA_meas : MeasurableSet {xy | W xy ≥ a} :=
    measurableSet_le measurable_const hW_meas
  have hpre : coordSwap ⁻¹' {xy | W xy ≥ a} = {xy | W xy ≤ -a} := by
    ext xy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hW_swap xy, ge_iff_le, le_neg]
  have hmap_apply :
      (μn.map coordSwap) {xy | W xy ≥ a} = μn (coordSwap ⁻¹' {xy | W xy ≥ a}) :=
    MeasureTheory.Measure.map_apply measurable_coordSwap hA_meas
  calc
    μn {xy | W xy ≤ -a}
        = μn (coordSwap ⁻¹' {xy | W xy ≥ a}) := by simp [hpre]
    _ = (μn.map coordSwap) {xy | W xy ≥ a} := by simp [hmap_apply]
    _ = μn {xy | W xy ≥ a} := by simp [hμn_map_swap]

/-!
### Euclidean correlated exp-moment bound

This is the Euclidean (`L²`) analogue of `Gaussian.RobustBorell.lipschitz_exp_moment_bound` needed
in Section 6 with the paper's metric.

The proof is the same tail-to-moment argument as
`Gaussian.RobustBorell.lipschitz_exp_moment_bound`, with the tail bound replaced by
`DerivativeLowerBound.lipschitz_tail_bound_euc`.
-/

set_option maxHeartbeats 400000 in
/-- If `v ∘ ofLp` is `L`-Lipschitz on `GaussianSpaceEuc n`, `0 < ρ < 1`, `0 ≤ β` and
`4 β L² < 1`, then for `ρ`-correlated standard Gaussian vectors `X, Y`,
`E exp(β (v X - v Y)² / (1 - ρ)) ≤ 1 / √(1 - 4 β L²)`. -/
theorem lipschitz_exp_moment_bound_euc
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : 4 * β * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * (v x - v y) ^ 2 / (1 - ρ))) ≤
      1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
  classical
  -- Underlying correlated Gaussian measure on `(Fin n → ℝ × ℝ)`.
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))
  have hρ' : 0 < 1 - ρ := by linarith [hρ.2]

  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  -- Difference random variable and its square-normalized version.
  let W : (Fin n → ℝ × ℝ) → ℝ := fun xy => v (x_coords xy) - v (y_coords xy)
  let U : (Fin n → ℝ × ℝ) → ℝ := fun xy => (W xy) ^ 2 / (1 - ρ)
  have hU_nonneg : ∀ xy, 0 ≤ U xy := by
    intro xy
    have : 0 ≤ (W xy) ^ 2 := sq_nonneg _
    exact div_nonneg this (by linarith [hρ.2])

  have hv_meas : Measurable v := measurable_of_lipschitz_euc (n := n) v L hL hv_lip_euc
  have hW_meas : Measurable W := by
    fun_prop
  have hU_meas : Measurable U := by
    fun_prop

  have hρ_sq : ρ ^ 2 ≤ 1 := by
    have : |ρ| < 1 := by
      have : 0 ≤ ρ := hρ.1.le
      simpa [abs_of_nonneg this] using hρ.2
    exact le_of_lt ((sq_lt_one_iff_abs_lt_one ρ).2 this)

  have h_measure_W_le_neg_eq {a : ℝ} :
      μn {xy | W xy ≤ -a} = μn {xy | W xy ≥ a} := by
    simpa [μn, x_coords, y_coords, W] using
      (measure_setOf_sub_le_neg_eq_of_map_coordSwap (n := n) (ρ := ρ) hρ_sq v hv_meas (a := a))

  -- A pointwise tail comparison: `U` is stochastically dominated by `V(z)=2L^2 z^2` under N(0,1).
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μStd := by infer_instance
  have : NullSingletonClass μStd :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  let V : ℝ → ℝ := fun z => 2 * L ^ 2 * z ^ 2
  have hV_nonneg : ∀ z, 0 ≤ V z := by
    intro z
    have : 0 ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg L]
    exact mul_nonneg this (sq_nonneg z)

  have h_tail_le : ∀ t : ℝ, 0 < t → μn {xy | t ≤ U xy} ≤ μStd {z | t ≤ V z} := by
    intro t ht
    have hL2 : 0 < 2 * L ^ 2 := by nlinarith [hL]
    let s : ℝ := Real.sqrt (t / (2 * L ^ 2))
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_pos : 0 < s := by
      have : 0 < t / (2 * L ^ 2) := div_pos ht hL2
      simpa [s] using Real.sqrt_pos.2 this
    let a : ℝ := L * s * Real.sqrt (2 * (1 - ρ))
    have ha_pos : 0 < a := by
      have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
        have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
        exact Real.sqrt_pos.2 this
      have : 0 < L * s := mul_pos hL hs_pos
      exact mul_pos this hsqrt_pos
    have hU_set :
        {xy | t ≤ U xy} ⊆ {xy | W xy ≥ a} ∪ {xy | W xy ≤ -a} := by
      intro xy hxy
      have hWsq : t ≤ (W xy) ^ 2 / (1 - ρ) := hxy
      have hden : 0 < 1 - ρ := hρ'
      have hWsq' : t * (1 - ρ) ≤ (W xy) ^ 2 := by
        have := (le_div_iff₀ hden).1 hWsq
        linarith
      -- rewrite the threshold: `t*(1-ρ) = a^2`
      have ha_sq : a ^ 2 = t * (1 - ρ) := by
        have hs_sq : s ^ 2 = t / (2 * L ^ 2) := by
          simp only [s, pow_two]
          have h_nonneg : 0 ≤ t / (2 * L ^ 2) := div_nonneg ht.le hL2.le
          convert Real.mul_self_sqrt h_nonneg using 2 <;> ring_nf
        have hsqrt_sq : (Real.sqrt (2 * (1 - ρ))) ^ 2 = 2 * (1 - ρ) := by
          have : 0 ≤ 2 * (1 - ρ) := by nlinarith [hρ.2.le]
          simpa [pow_two] using Real.sq_sqrt this
        calc
          a ^ 2 = (L * s * Real.sqrt (2 * (1 - ρ))) ^ 2 := rfl
          _ = L ^ 2 * s ^ 2 * (Real.sqrt (2 * (1 - ρ))) ^ 2 := by ring
          _ = L ^ 2 * (t / (2 * L ^ 2)) * (2 * (1 - ρ)) := by rw [hs_sq, hsqrt_sq]
          _ = t * (1 - ρ) := by field_simp [hL.ne']
      have habs : a ≤ |W xy| := by
        have hsq_le : a ^ 2 ≤ (W xy) ^ 2 := by simpa [ha_sq] using hWsq'
        have hnonneg : 0 ≤ a := ha_pos.le
        have ha_eq : a = |a| := (abs_of_nonneg hnonneg).symm
        rw [ha_eq]
        apply nonneg_le_nonneg_of_sq_le_sq (abs_nonneg _)
        simp only [← pow_two, sq_abs]
        exact hsq_le
      have : W xy ≥ a ∨ W xy ≤ -a := by
        by_cases hW : 0 ≤ W xy
        · left
          have : a ≤ W xy := by
            simpa [abs_of_nonneg hW] using habs
          exact this
        · right
          have hWneg : W xy ≤ 0 := le_of_not_ge hW
          have : a ≤ -W xy := by
            simpa [abs_of_nonpos hWneg] using habs
          linarith
      exact this.elim (fun h => Or.inl h) (fun h => Or.inr h)
    have h_union_bound :
        μn {xy | t ≤ U xy} ≤ μn {xy | W xy ≥ a} + μn {xy | W xy ≤ -a} := by
      refine (le_trans (MeasureTheory.measure_mono hU_set) ?_)
      exact MeasureTheory.measure_union_le _ _
    have hpos_toReal :
        (μn {xy | W xy ≥ a}).toReal ≤ 1 - stdNormalCDF s := by
      have :=
        DerivativeLowerBound.lipschitz_tail_bound_euc (n := n) (v := v) (L := L) hL hv_lip_euc
          (ρ := ρ) hρ s hs_pos
      simpa [gaussianProbability2, μn, x_coords, y_coords, W, a] using this
    have hpos_enn :
        μn {xy | W xy ≥ a} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
      have hne : μn {xy | W xy ≥ a} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
      have hb : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
      exact (ENNReal.le_ofReal_iff_toReal_le hne hb).2 hpos_toReal
    have hneg_enn : μn {xy | W xy ≤ -a} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
      rw [h_measure_W_le_neg_eq]
      exact hpos_enn
    have hμn_tail :
        μn {xy | t ≤ U xy} ≤ 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by
      calc
        μn {xy | t ≤ U xy}
            ≤ μn {xy | W xy ≥ a} + μn {xy | W xy ≤ -a} := h_union_bound
        _ ≤ ENNReal.ofReal (1 - stdNormalCDF s) + ENNReal.ofReal (1 - stdNormalCDF s) := by
              exact add_le_add hpos_enn hneg_enn
        _ = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by ring
    -- Compute the standard normal tail exactly.
    have hμStd_tail :
        μStd {z | t ≤ V z} = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by
      have hset : {z | t ≤ V z} = (Set.Ici s) ∪ (Set.Iic (-s)) := by
        ext z
        have hL2' : 0 < L ^ 2 := by nlinarith [hL]
        constructor
        · intro hz
          have hz' : t ≤ 2 * L ^ 2 * z ^ 2 := hz
          have : s ≤ |z| := by
            have hz2 : t / (2 * L ^ 2) ≤ z ^ 2 := by
              have hpos : 0 < (2 * L ^ 2 : ℝ) := by nlinarith [hL]
              rw [div_le_iff₀ hpos]
              linarith [hz']
            have hz2' : t / (2 * L ^ 2) ≤ |z| ^ 2 := by simpa [abs_pow] using hz2
            have : Real.sqrt (t / (2 * L ^ 2)) ≤ Real.sqrt (|z| ^ 2) :=
              Real.sqrt_le_sqrt hz2'
            simpa [s, Real.sqrt_sq_eq_abs] using this
          by_cases hz0 : 0 ≤ z
          · left
            have : s ≤ z := by simpa [abs_of_nonneg hz0] using this
            simpa [Set.mem_Ici] using this
          · right
            have hz0' : z ≤ 0 := le_of_not_ge hz0
            have hz_abs : |z| = -z := abs_of_nonpos hz0'
            have hsz : s ≤ -z := by rw [← hz_abs]; exact this
            have : z ≤ -s := by linarith
            simpa [Set.mem_Iic] using this
        · intro hz
          rcases hz with hz | hz
          · have hz' : s ≤ z := hz
            have hz_nonneg : 0 ≤ z := le_trans hs_nonneg hz'
            have hs_sq : s ^ 2 = t / (2 * L ^ 2) := by
              show (√(t / (2 * L ^ 2))) ^ 2 = t / (2 * L ^ 2)
              rw [sq, Real.mul_self_sqrt (div_nonneg ht.le hL2.le)]
            have hsq : s ^ 2 ≤ z ^ 2 := sq_le_sq.2 (by
              rw [abs_of_nonneg hs_nonneg, abs_of_nonneg hz_nonneg]; exact hz')
            have hdiv : t / (2 * L ^ 2) ≤ z ^ 2 := by linarith
            have hV : t ≤ 2 * L ^ 2 * z ^ 2 := by
              calc t = (t / (2 * L ^ 2)) * (2 * L ^ 2) := by field_simp
                   _ ≤ z ^ 2 * (2 * L ^ 2) := by nlinarith
                   _ = 2 * L ^ 2 * z ^ 2 := by ring
            simpa [V] using hV
          · have hz' : z ≤ -s := hz
            have hz0 : z ≤ 0 := le_trans hz' (by linarith [hs_nonneg])
            have habs_le : s ≤ |z| := by
              have hnz : -z ≥ s := by linarith
              rw [abs_of_nonpos hz0]; exact hnz
            have hs_sq : s ^ 2 = t / (2 * L ^ 2) := by
              show (√(t / (2 * L ^ 2))) ^ 2 = t / (2 * L ^ 2)
              rw [sq, Real.mul_self_sqrt (div_nonneg ht.le hL2.le)]
            have hsq : s ^ 2 ≤ z ^ 2 := sq_le_sq.2 (by
              rw [abs_of_nonneg hs_nonneg]; exact habs_le)
            have hdiv : t / (2 * L ^ 2) ≤ z ^ 2 := by linarith
            have hV : t ≤ 2 * L ^ 2 * z ^ 2 := by
              calc t = (t / (2 * L ^ 2)) * (2 * L ^ 2) := by field_simp
                   _ ≤ z ^ 2 * (2 * L ^ 2) := by nlinarith
                   _ = 2 * L ^ 2 * z ^ 2 := by ring
            simpa [V] using hV
      have hs_meas : MeasurableSet (Set.Ici s ∪ Set.Iic (-s)) :=
        (measurableSet_Ici.union measurableSet_Iic)
      have hdisj : Disjoint (Set.Ici s) (Set.Iic (-s)) := by
        refine Set.disjoint_left.2 ?_
        intro z hzI hzL
        have : s ≤ -s := le_trans hzI hzL
        linarith [hs_pos]
      have hμIci :
          μStd (Set.Ici s) = ENNReal.ofReal (1 - stdNormalCDF s) := by
        have hprob : μStd (Set.Ici s) = 1 - μStd (Set.Iic s) := by
          have hIci_eq_Ioi : μStd (Set.Ici s) = μStd (Set.Ioi s) :=
            (MeasureTheory.measure_congr Ioi_ae_eq_Ici.symm)
          have hIoi : μStd (Set.Ioi s) = 1 - μStd (Set.Iic s) := by
            simpa [Set.compl_Iic] using
              (MeasureTheory.measure_compl (μ := μStd) (measurableSet_Iic (a := s)))
          simpa [hIci_eq_Ioi] using hIoi
        have hIic : μStd (Set.Iic s) = ENNReal.ofReal (stdNormalCDF s) := by
          simp [stdNormalCDF, ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real, μStd]
        have h0 : 0 ≤ stdNormalCDF s := stdNormalCDF_nonneg s
        have h1 : stdNormalCDF s ≤ 1 := stdNormalCDF_le_one s
        have h_one_sub :
            1 - ENNReal.ofReal (stdNormalCDF s) = ENNReal.ofReal (1 - stdNormalCDF s) := by
          simpa [ENNReal.ofReal_one] using
            (ENNReal.ofReal_sub (p := (1 : ℝ)) (q := stdNormalCDF s) h0).symm
        calc
          μStd (Set.Ici s) = 1 - ENNReal.ofReal (stdNormalCDF s) := by simpa [hIic] using hprob
          _ = ENNReal.ofReal (1 - stdNormalCDF s) := h_one_sub
      have hμStd_univ : μStd Set.univ = 1 := by simp
      have hμIic_neg :
          μStd (Set.Iic (-s)) = ENNReal.ofReal (stdNormalCDF (-s)) := by
        simp [stdNormalCDF, ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real, μStd]
      have hsymm : μStd (Set.Ici s) = μStd (Set.Iic (-s)) := by
        have h_neg_map : μStd.map Neg.neg = μStd := by
          simp [μStd, ProbabilityTheory.gaussianReal_map_neg]
        have h_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-s) = Set.Ici s := by
          ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
        have hmap_apply : μStd.map Neg.neg (Set.Iic (-s)) = μStd ((Neg.neg) ⁻¹' Set.Iic (-s)) :=
          MeasureTheory.Measure.map_apply measurable_neg measurableSet_Iic
        rw [← h_pre, ← hmap_apply, h_neg_map]
      have hIic_neg' : μStd (Set.Iic (-s)) = ENNReal.ofReal (1 - stdNormalCDF s) := by
        calc
          μStd (Set.Iic (-s)) = ENNReal.ofReal (stdNormalCDF (-s)) := hμIic_neg
          _ = ENNReal.ofReal (1 - stdNormalCDF s) := by rw [stdNormalCDF_neg]
      have hunion : μStd ((Set.Ici s) ∪ (Set.Iic (-s))) = μStd (Set.Ici s) + μStd (Set.Iic (-s)) :=
        MeasureTheory.measure_union hdisj measurableSet_Iic
      calc
        μStd {z | t ≤ V z} = μStd ((Set.Ici s) ∪ (Set.Iic (-s))) := by rw [hset]
        _ = μStd (Set.Ici s) + μStd (Set.Iic (-s)) := hunion
        _ = ENNReal.ofReal (1 - stdNormalCDF s) + ENNReal.ofReal (1 - stdNormalCDF s) := by
              simp [hμIci, hIic_neg']
        _ = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by ring

    -- Conclude the tail inequality by comparing `toReal`.
    have hne1 : μn {xy | t ≤ U xy} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have hne2 : μStd {z | t ≤ V z} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have htoreal :
        (μn {xy | t ≤ U xy}).toReal ≤ (μStd {z | t ≤ V z}).toReal := by
      have hb : 0 ≤ 2 * (1 - stdNormalCDF s) := by
        have : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
        nlinarith
      have hμn_toReal :
          (μn {xy | t ≤ U xy}).toReal ≤ 2 * (1 - stdNormalCDF s) := by
        have h0' : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
        have h2mul : 2 * ENNReal.ofReal (1 - stdNormalCDF s) =
            ENNReal.ofReal (2 * (1 - stdNormalCDF s)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        have := ENNReal.toReal_le_of_le_ofReal hb (h2mul ▸ hμn_tail)
        simpa using this
      have hμStd_toReal :
          (μStd {z | t ≤ V z}).toReal = 2 * (1 - stdNormalCDF s) := by
        have h0' : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
        have h2mul : 2 * ENNReal.ofReal (1 - stdNormalCDF s) =
            ENNReal.ofReal (2 * (1 - stdNormalCDF s)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        have hb' : 0 ≤ 2 * (1 - stdNormalCDF s) := by
          have : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
          nlinarith
        rw [hμStd_tail, h2mul, ENNReal.toReal_ofReal hb']
      simpa [hμStd_toReal] using hμn_toReal
    exact (ENNReal.toReal_le_toReal hne1 hne2).1 htoreal

  -- Layer cake formula with `G(u) = exp(β u) - 1`, so `G'(t)=β exp(β t)`.
  let g : ℝ → ℝ := fun t => β * Real.exp (β * t)
  have g_intble : ∀ t > 0, IntervalIntegrable g volume 0 t := by
    intro t ht
    have hcont : Continuous g := by fun_prop
    exact (hcont.continuousOn).intervalIntegrable
  have g_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), 0 ≤ g t := by
    refine ae_of_all _ (fun t => ?_)
    have : 0 ≤ Real.exp (β * t) := by positivity
    nlinarith [hβ0]

  have hG_eval : ∀ u : ℝ, 0 ≤ u → (∫ t in (0 : ℝ)..u, g t) = Real.exp (β * u) - 1 := by
    intro u hu
    by_cases hβz : β = 0
    · subst hβz
      simp [g]
    have hderiv : deriv (fun t : ℝ => Real.exp (β * t)) = fun t => g t := by
      funext t
      have h := Real.hasDerivAt_exp (β * t)
      have hmul : HasDerivAt (fun t => β * t) β t := hasDerivAt_const_mul β
      have hcomp : HasDerivAt (fun t => Real.exp (β * t)) (Real.exp (β * t) * β) t := h.comp t hmul
      rw [hcomp.deriv]
      simp [g]
      ring
    have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) u, DifferentiableAt ℝ (fun t : ℝ => Real.exp (β * t)) x := by
      intro x _
      exact Real.differentiableAt_exp.comp x (differentiableAt_id.const_mul β)
    have hcont : ContinuousOn (fun t => g t) (Set.uIcc (0 : ℝ) u) := by
      have : Continuous g := by fun_prop
      exact this.continuousOn
    have hFTC :=
      intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ)) (b := u)
        (f := fun t : ℝ => Real.exp (β * t)) (f' := fun t => g t) hderiv hdiff hcont
    simp [g, Real.exp_zero]

  have h_layercake_μn :
      ∫⁻ xy, ENNReal.ofReal (Real.exp (β * U xy) - 1) ∂μn =
        ∫⁻ t in Set.Ioi (0 : ℝ), μn {xy | t ≤ U xy} * ENNReal.ofReal (g t) := by
    have hU_nn : 0 ≤ᵐ[μn] U := Filter.Eventually.of_forall hU_nonneg
    have hU_ae : AEMeasurable U μn := hU_meas.aemeasurable
    have h0 :
        (fun xy => ENNReal.ofReal (∫ t in (0 : ℝ)..U xy, g t))
          =ᵐ[μn] fun xy => ENNReal.ofReal (Real.exp (β * U xy) - 1) := by
      filter_upwards [] with xy
      simp [hG_eval (U xy) (hU_nonneg xy)]
    have h :=
      MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul (μ := μn) (f := U)
        hU_nn hU_ae g_intble g_nn
    rw [← h]
    exact MeasureTheory.lintegral_congr_ae h0.symm

  have h_layercake_μStd :
      ∫⁻ z, ENNReal.ofReal (Real.exp (β * V z) - 1) ∂μStd =
        ∫⁻ t in Set.Ioi (0 : ℝ), μStd {z | t ≤ V z} * ENNReal.ofReal (g t) := by
    have hV_nn : 0 ≤ᵐ[μStd] V := Filter.Eventually.of_forall hV_nonneg
    have hV_meas : AEMeasurable V μStd := (by
      have : Measurable V := by fun_prop
      exact this.aemeasurable)
    have h0 :
        (fun z => ENNReal.ofReal (∫ t in (0 : ℝ)..V z, g t))
          =ᵐ[μStd] fun z => ENNReal.ofReal (Real.exp (β * V z) - 1) := by
      filter_upwards [] with z
      simp [hG_eval (V z) (hV_nonneg z)]
    have h :=
      MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul (μ := μStd) (f := V)
        hV_nn hV_meas g_intble g_nn
    rw [← h]
    exact MeasureTheory.lintegral_congr_ae h0.symm

  have h_lintegral_le :
      ∫⁻ xy, ENNReal.ofReal (Real.exp (β * U xy) - 1) ∂μn ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (β * V z) - 1) ∂μStd := by
    rw [h_layercake_μn, h_layercake_μStd]
    refine MeasureTheory.lintegral_mono ?_
    intro t
    by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
    · have htpos : 0 < t := ht0
      have hmeas : μn {xy | t ≤ U xy} ≤ μStd {z | t ≤ V z} := h_tail_le t htpos
      exact mul_le_mul' hmeas le_rfl
    · simp only [Set.mem_Ioi, not_lt] at ht0
      have hUniv1 : {xy | t ≤ U xy} = Set.univ := by
        ext xy; simp [le_trans ht0 (hU_nonneg xy)]
      have hUniv2 : {z | t ≤ V z} = Set.univ := by
        ext z; simp [le_trans ht0 (hV_nonneg z)]
      simp [hUniv1, hUniv2]

  -- The standard normal moment, computed explicitly.
  have hβ_lt : 2 * β * L ^ 2 < (1 / 2 : ℝ) := by nlinarith [hβ]
  have h_std_moment :
      (∫ z, Real.exp (β * V z) ∂μStd) = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
    have hv : (1 : NNReal) ≠ 0 := one_ne_zero
    have hμStd : μStd = volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) := by
      simp [μStd, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
    have hpdf_lt_top : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.gaussianPDF 0 1 x < ⊤ := by
      exact ae_of_all _ (fun _ => ProbabilityTheory.gaussianPDF_lt_top)
    have h1 :
        ∫ z, Real.exp (β * V z) ∂μStd =
          ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) ∂(volume : Measure ℝ) := by
      have := integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 1) hpdf_lt_top
        (fun z : ℝ => Real.exp (β * V z))
      simpa [hμStd, smul_eq_mul] using this
    set b : ℝ := (1 / 2 : ℝ) - 2 * β * L ^ 2 with hb_def
    have hb_pos : 0 < b := by linarith [hβ_lt]
    have h2 :
        ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) ∂(volume : Measure ℝ)
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ z : ℝ, Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ) := by
      have heq : ∀ z : ℝ,
          (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b * z ^ 2)) := by
        intro z
        simp only [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal,
          one_div, mul_one, sub_zero, NNReal.coe_one, V, b]
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
      have hconst :
          (∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ)) =
            (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ) := by
        simpa using
          (MeasureTheory.integral_const_mul (μ := (volume : Measure ℝ)) ((Real.sqrt (2 * Real.pi))⁻¹)
            (fun z : ℝ => Real.exp (-(b * z ^ 2))))
      calc
        ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) ∂(volume : Measure ℝ)
            = ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ) := by
              refine MeasureTheory.integral_congr_ae ?_
              exact ae_of_all _ (fun z => by simpa using (heq z))
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ) := hconst
    have hgauss :
        (∫ z : ℝ, Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ)) = Real.sqrt (Real.pi / b) :=
      integral_gaussian b
    have hgauss' :
        (∫ z : ℝ, Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ)) = Real.sqrt (Real.pi / b) := by
      simpa [neg_mul, mul_assoc] using hgauss
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by
      have : 0 < Real.sqrt (2 * Real.pi) := by
        have : 0 < 2 * Real.pi := by nlinarith [Real.pi_pos]
        exact Real.sqrt_pos.2 this
      exact ne_of_gt this
    have hfinal :
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b) =
          1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
      have hdenpos : 0 < (1 - 4 * β * L ^ 2) := by nlinarith [hβ]
      have h2b : 2 * b = 1 - 4 * β * L ^ 2 := by simp [b]; ring
      have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hsqrt_b_ne : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
      have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
      have hsqrt_den_ne : Real.sqrt (1 - 4 * β * L ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hdenpos
      rw [Real.sqrt_div Real.pi_nonneg b, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
      field_simp [hsqrt_pi_ne, hsqrt_b_ne, hsqrt_2_ne, hsqrt_den_ne]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) b, h2b]
    calc
      ∫ z, Real.exp (β * V z) ∂μStd
          = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-(b * z ^ 2)) ∂(volume : Measure ℝ) := by
              simpa [h1] using (h1.trans h2)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b) := by
            rw [hgauss']
      _ = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := hfinal

  -- Compare `∫ exp(β U)` to the standard normal moment via the `(exp - 1)` layer-cake bound.
  have h_expect_le :
      (∫ xy, Real.exp (β * U xy) ∂μn) ≤ 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
    have hU_ge : ∀ xy, 0 ≤ Real.exp (β * U xy) - 1 := by
      intro xy
      have h1 : 0 ≤ β * U xy := mul_nonneg hβ0 (hU_nonneg xy)
      have h2 : 1 ≤ Real.exp (β * U xy) := Real.one_le_exp h1
      linarith
    have hV_ge : ∀ z, 0 ≤ Real.exp (β * V z) - 1 := by
      intro z
      have h1 : 0 ≤ β * V z := mul_nonneg hβ0 (hV_nonneg z)
      have h2 : 1 ≤ Real.exp (β * V z) := Real.one_le_exp h1
      linarith

    have hIntV : Integrable (fun z => Real.exp (β * V z) - 1) μStd := by
      have hInt : Integrable (fun z => Real.exp (β * V z)) μStd := by
        have heq : ∀ z, Real.exp ((2 * β * L ^ 2) * z ^ 2) = Real.exp (β * V z) := by
          intro z; simp [V]; ring_nf
        have hInt' := integrable_exp_quadratic_gaussian (2 * β * L ^ 2) hβ_lt
        exact hInt'.congr (Filter.Eventually.of_forall heq)
      exact hInt.sub (integrable_const 1)
    have hIntU : Integrable (fun xy => Real.exp (β * U xy) - 1) μn := by
      have hV_fin : (∫⁻ z, ENNReal.ofReal (Real.exp (β * V z) - 1) ∂μStd) < ⊤ := by
        have hnn : 0 ≤ᵐ[μStd] fun z => Real.exp (β * V z) - 1 := ae_of_all μStd hV_ge
        rw [← MeasureTheory.hasFiniteIntegral_iff_ofReal hnn]
        exact hIntV.hasFiniteIntegral
      have hlt := lt_of_le_of_lt h_lintegral_le hV_fin
      have hmeas : Measurable (fun xy => Real.exp (β * U xy) - 1) :=
        (measurable_exp.comp (hU_meas.const_mul β)).sub measurable_const
      exact integrable_of_lintegral_ofReal_lt_top hmeas (ae_of_all μn hU_ge) hlt

    have hU_real := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntU (ae_of_all μn hU_ge)
    have hV_real := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntV (ae_of_all μStd hV_ge)

    have hU_le_V :
        ∫ xy, (Real.exp (β * U xy) - 1) ∂μn ≤ ∫ z, (Real.exp (β * V z) - 1) ∂μStd := by
      have hle_ennreal :
          ENNReal.ofReal (∫ xy, (Real.exp (β * U xy) - 1) ∂μn) ≤
            ENNReal.ofReal (∫ z, (Real.exp (β * V z) - 1) ∂μStd) := by
        simpa [hU_real, hV_real] using h_lintegral_le
      have hV_int_nn : 0 ≤ ∫ z, (Real.exp (β * V z) - 1) ∂μStd :=
        integral_nonneg (fun z => hV_ge z)
      exact (ENNReal.ofReal_le_ofReal_iff hV_int_nn).1 hle_ennreal

    have hU_exp :
        ∫ xy, Real.exp (β * U xy) ∂μn =
          1 + ∫ xy, (Real.exp (β * U xy) - 1) ∂μn := by
      have heq : ∀ xy, Real.exp (β * U xy) = (Real.exp (β * U xy) - 1) + 1 := fun _ => by ring
      conv_lhs =>
        rw [show (fun xy => Real.exp (β * U xy)) = (fun xy => (Real.exp (β * U xy) - 1) + 1)
          from funext heq]
      rw [integral_add hIntU (integrable_const 1), integral_const]
      simp [add_comm]
    have hV_exp :
        ∫ z, Real.exp (β * V z) ∂μStd =
          1 + ∫ z, (Real.exp (β * V z) - 1) ∂μStd := by
      have heq : ∀ z, Real.exp (β * V z) = (Real.exp (β * V z) - 1) + 1 := fun _ => by ring
      conv_lhs =>
        rw [show (fun z => Real.exp (β * V z)) = (fun z => (Real.exp (β * V z) - 1) + 1)
          from funext heq]
      rw [integral_add hIntV (integrable_const 1), integral_const]
      simp [add_comm]
    calc
      (∫ xy, Real.exp (β * U xy) ∂μn)
          = 1 + ∫ xy, (Real.exp (β * U xy) - 1) ∂μn := hU_exp
      _ ≤ 1 + ∫ z, (Real.exp (β * V z) - 1) ∂μStd := by gcongr
      _ = ∫ z, Real.exp (β * V z) ∂μStd := by symm; exact hV_exp
      _ = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := h_std_moment

  have h_eq_form : ∀ xy, β * U xy = β * (W xy) ^ 2 / (1 - ρ) := fun xy => by
    simp [U]; ring
  have h_expect_le' :
      (∫ xy, Real.exp (β * (W xy) ^ 2 / (1 - ρ)) ∂μn) ≤ 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
    convert h_expect_le using 2
    ext xy
    congr 1
    exact (h_eq_form xy).symm
  simpa [gaussianExpectation, x_coords, y_coords, μn, W] using h_expect_le'


end DerivativeLowerBound

end

end Gaussian.RobustBorell
