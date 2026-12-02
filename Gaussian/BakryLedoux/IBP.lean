import Gaussian.BakryLedoux.NormBounds
import Gaussian.BakryLedoux.Arithmetic
import Gaussian.BakryLedoux.Growth.Tools
import Gaussian.Borell.BivariateIBP.Generator

/-!
# Gaussian integration by parts on `GaussianSpaceEuc n`

The Stein identity `gaussian_integration_by_parts` and the self-adjointness identity
`∫ f · Lg dγ = -∫ Γ(f, g) dγ` for the Ornstein–Uhlenbeck generator
(`integral_mul_ouGeneratorEuc`), transferred from the coordinate model `Fin n → ℝ` to the
Euclidean model `GaussianSpaceEuc n`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- Transfer integrability across the measurable equivalence
`MeasurableEquiv.toLp 2 (Fin n → ℝ)`. -/
lemma integrable_comp_toLp_iff {n : ℕ} (φ : GaussianSpaceEuc n → ℝ) :
    Integrable (fun y : Fin n → ℝ => φ (WithLp.toLp 2 y))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ↔
    Integrable φ (gaussianMeasureEuc n) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  constructor
  · intro h
    have hmap : Integrable φ (Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) γn) :=
      (MeasureTheory.integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ)) φ).mpr h
    simpa [γn, gaussianMeasureEuc_eq_map] using hmap
  · intro h
    have hmap : Integrable φ (Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) γn) := by
      simpa [γn, gaussianMeasureEuc_eq_map] using h
    exact (MeasureTheory.integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ)) φ).mp hmap


/-! #### Integration by parts under Gaussian measure -/

/-- **Gaussian integration by parts (Stein identity)**:
for the standard Gaussian measure `γ` on `ℝⁿ` and `C¹` functions `f`, `h`,
  `∫ (∂ᵢf)(x) h(x) dγ(x) + ∫ f(x) (∂ᵢh)(x) dγ(x) = ∫ f(x) xᵢ h(x) dγ(x)`,
provided `f h` and its derivative have polynomial growth (in the coordinate model) and
`(∂ᵢf) h`, `f (∂ᵢh)` are `γ`-integrable.

This is `gaussianIBP_poly` (in `Gaussian.IBP.PolyGrowth.Coordinate`),
`E[zᵢ g(z)] = E[∂ᵢ g(z)]`, applied to `g = f h` with the product rule, and transferred along
`WithLp.toLp 2`. -/
lemma gaussian_integration_by_parts {n : ℕ} (f h : GaussianSpaceEuc n → ℝ) (i : Fin n)
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hfh_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖(fun y : Fin n → ℝ => f (WithLp.toLp 2 y) * h (WithLp.toLp 2 y)) z‖ ≤
        C * (1 + ‖z‖^m))
    (hfh_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖fderiv ℝ (fun y : Fin n → ℝ => f (WithLp.toLp 2 y) * h (WithLp.toLp 2 y)) z‖ ≤
        C * (1 + ‖z‖^m))
    (hdf_h_int : MeasureTheory.Integrable (fun x => eGrad f x i * h x) (gaussianMeasureEuc n))
    (hf_dh_int : MeasureTheory.Integrable (fun x => f x * eGrad h x i) (gaussianMeasureEuc n)) :
    ∫ x, eGrad f x i * h x ∂gaussianMeasureEuc n +
      ∫ x, f x * eGrad h x i ∂gaussianMeasureEuc n =
    ∫ x, f x * x.ofLp i * h x ∂gaussianMeasureEuc n := by
  let f' : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let h' : (Fin n → ℝ) → ℝ := fun y => h (WithLp.toLp 2 y)
  let g' : (Fin n → ℝ) → ℝ := fun y => f' y * h' y
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- The measure gaussianMeasureEuc n is the pushforward of γn under toLp 2
  have h_measure : gaussianMeasureEuc n = γn.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := rfl
  have hf' : ContDiff ℝ 1 f' := hf.comp PiLp.contDiff_toLp
  have hh' : ContDiff ℝ 1 h' := hh.comp PiLp.contDiff_toLp
  have hf'_diff : Differentiable ℝ f' := hf'.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hh'_diff : Differentiable ℝ h' := hh'.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hg'_diff : Differentiable ℝ g' := (hf'_diff.mul hh'_diff)
  -- Product rule for `gradient'` (`gradient'_mul`).
  have h_grad_g' : ∀ z, gradient' g' z i =
      f' z * gradient' h' z i + h' z * gradient' f' z i := by
    intro z
    have h_eq : g' = f' * h' := rfl
    rw [h_eq, gradient'_mul f' h' z (hf'_diff z) (hh'_diff z) i]
    ring
  -- Change variables in each integral
  have h_lhs1 : ∫ x, eGrad f x i * h x ∂gaussianMeasureEuc n =
      ∫ y, eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y) ∂γn := by
    rw [h_measure, MeasureTheory.integral_map_equiv]
    simp only [MeasurableEquiv.coe_toLp, eGrad]
  have h_lhs2 : ∫ x, f x * eGrad h x i ∂gaussianMeasureEuc n =
      ∫ y, f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i ∂γn := by
    rw [h_measure, MeasureTheory.integral_map_equiv]
    simp only [MeasurableEquiv.coe_toLp, eGrad]
  have h_rhs : ∫ x, f x * x.ofLp i * h x ∂gaussianMeasureEuc n =
      ∫ y, y i * g' y ∂γn := by
    rw [h_measure, MeasureTheory.integral_map_equiv]
    simp only [MeasurableEquiv.coe_toLp, g', f', h', mul_comm, mul_left_comm]
  -- Gaussian integration by parts in coordinates.
  have h_ibp := gaussianIBP_poly g' i hg'_diff hfh_growth hfh_grad_growth
  rw [h_lhs1, h_lhs2, h_rhs]
  -- Use the product rule to identify the gradient' term
  have h_grad_int : ∫ y, gradient' g' y i ∂γn =
      ∫ y, (eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y) +
        f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i) ∂γn := by
    refine MeasureTheory.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro y
    have h_grad_g'_y := h_grad_g' y
    have h_eGrad_f : eGrad f (WithLp.toLp 2 y) i = gradient' f' y i := by
      simp only [eGrad, f']
    have h_eGrad_h : eGrad h (WithLp.toLp 2 y) i = gradient' h' y i := by
      simp only [eGrad, h']
    simp only
    rw [h_grad_g'_y, h_eGrad_f, h_eGrad_h]
    ring
  -- Transfer integrability to `γn`.
  have h_lhs1_int : MeasureTheory.Integrable
      (fun y => eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y)) γn := by
    exact (integrable_comp_toLp_iff (n := n) (φ := fun x => eGrad f x i * h x)).2 hdf_h_int
  have h_lhs2_int : MeasureTheory.Integrable
      (fun y => f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i) γn := by
    exact (integrable_comp_toLp_iff (n := n) (φ := fun x => f x * eGrad h x i)).2 hf_dh_int
  have h_sum : ∫ y, eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y) ∂γn +
      ∫ y, f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i ∂γn =
      ∫ y, (eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y) +
        f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i) ∂γn := by
    simpa using (MeasureTheory.integral_add h_lhs1_int h_lhs2_int).symm
  have h_ibp' : ∫ y, y i * g' y ∂γn = ∫ y, gradient' g' y i ∂γn := h_ibp
  calc
    ∫ y, eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y) ∂γn +
        ∫ y, f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i ∂γn
        = ∫ y, (eGrad f (WithLp.toLp 2 y) i * h (WithLp.toLp 2 y) +
            f (WithLp.toLp 2 y) * eGrad h (WithLp.toLp 2 y) i) ∂γn := h_sum
    _ = ∫ y, y i * g' y ∂γn := by
      have h_grad_int' := h_grad_int.symm
      exact h_grad_int'.trans h_ibp'.symm

/-- **Integration by parts under Gaussian measure**: `∫ f · Lg dγ = -∫ ∇f · ∇g dγ`, for `f` of
class `C¹` and `g` of class `C²` such that `f`, `g` and the relevant derivatives have polynomial
growth.

This is the self-adjointness of the Ornstein–Uhlenbeck generator `L` with respect to the
Gaussian measure; equivalently, `∫ f · Lg dγ = -∫ Γ(f, g) dγ`. It is
`gaussianIBP_ouGenerator` (in `Gaussian.Borell.BivariateIBP.Generator`), proved on the
coordinate model `Fin n → ℝ`, transferred along `WithLp.toLp 2`. -/
lemma integral_mul_ouGeneratorEuc {n : ℕ} (f g : GaussianSpaceEuc n → ℝ)
    (hf_diff : ContDiff ℝ 1 f) (hg_diff : ContDiff ℝ 2 g)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖^m))
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, f x * ouGeneratorEuc g x ∂gaussianMeasureEuc n =
      -∫ x, carreduChampEuc f g x ∂gaussianMeasureEuc n := by
  -- Define coordinate versions: f' = f ∘ toLp, g' = g ∘ toLp
  let f' : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let g' : (Fin n → ℝ) → ℝ := fun y => g (WithLp.toLp 2 y)
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  -- The measure gaussianMeasureEuc n is the pushforward of γn under toLp 2
  have h_measure : gaussianMeasureEuc n = γn.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := rfl

  -- Change of variables for the LHS integral
  have h_lhs : ∫ x, f x * ouGeneratorEuc g x ∂gaussianMeasureEuc n =
      ∫ y, f' y * ouGenerator g' y ∂γn := by
    rw [h_measure, MeasureTheory.integral_map_equiv]
    simp only [f', g', MeasurableEquiv.coe_toLp, ouGeneratorEuc]

  -- Change of variables for the RHS integral
  have h_rhs : ∫ x, carreduChampEuc f g x ∂gaussianMeasureEuc n =
      ∫ y, ∑ i, gradient' f' y i * gradient' g' y i ∂γn := by
    rw [h_measure, MeasureTheory.integral_map_equiv]
    simp only [f', g', MeasurableEquiv.coe_toLp, carreduChampEuc, eGrad]

  rw [h_lhs, h_rhs]

  have hf'_diff : ContDiff ℝ 1 f' := hf_diff.comp PiLp.contDiff_toLp
  have hg'_diff : ContDiff ℝ 2 g' := hg_diff.comp PiLp.contDiff_toLp

  -- Polynomial growth for f' (`polyGrowth_toLp_convert'`)
  have hf'_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖f' z‖ ≤ C * (1 + ‖z‖^m) :=
    polyGrowth_toLp_convert' hf_growth

  have hg'_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖g' z‖ ≤ C * (1 + ‖z‖^m) :=
    polyGrowth_toLp_convert' hg_growth
  have hf'_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ f' z‖ ≤ C * (1 + ‖z‖^m) := by
    simpa [f'] using polyGrowth_fderiv_toLp_convert' hf_diff hf_grad_growth

  have hg'_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ g' z‖ ≤ C * (1 + ‖z‖^m) := by
    simpa [g'] using polyGrowth_fderiv_toLp_convert' (f := g) (n := n) (hf_diff := hg_diff.of_le (by norm_num)) hg_grad_growth

  have hg'_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖iteratedFDeriv ℝ 2 g' z‖ ≤ C * (1 + ‖z‖^m) := by
    simpa [g'] using polyGrowth_iteratedFDeriv2_toLp_convert' (n := n) (g := g) hg_diff hg_hess_growth

  exact gaussianIBP_ouGenerator f' g' hf'_diff hg'_diff hf'_growth hg'_growth
    hf'_grad_growth hg'_grad_growth hg'_hess_growth



end Gaussian
