import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Gaussian.Calculus.Arithmetic
import Gaussian.Bivariate.Product

/-!
# Elementary facts for bivariate Gaussian calculations

Small facts used in bivariate Gaussian calculations, for instance the orthant and crossing
probabilities of `Gaussian.Borell.Crossing`:

* measurability of the coordinate projections `projFstPi`, `projSndPi` of `Fin n → ℝ × ℝ`
  and of the events built from them;
* the correlation bounds that follow from `-1 < ρ < 1`, collected in the structure
  `CorrelationBundle`;
* the arccos identities `cos (arccos ρ) = ρ` and `sin (arccos ρ) = √(1-ρ²)`, with
  `0 < arccos ρ < π`, collected in the structure `ArccosBundle`;
* products and nestings of indicators as indicators of intersections;
* polar-angle interval bounds used in orthant calculations.
-/

namespace Gaussian.BivariateGaussianHelpers

open Real _root_.MeasureTheory

noncomputable section

/-! ## Pi-space projections

Measurability facts for the first/second coordinate projections `projFstPi`, `projSndPi` of
`Fin n → ℝ × ℝ`.
-/

/-- `projFstPi` and `projSndPi` are both measurable. -/
lemma measurable_projPi {n : ℕ} :
    Measurable (projFstPi (n := n)) ∧ Measurable (projSndPi (n := n)) :=
  ⟨Gaussian.measurable_projFstPi, Gaussian.measurable_projSndPi⟩

/-- For measurable `A`, the event `{projFstPi xy ∈ A ∧ projSndPi xy ∈ A}` is measurable. -/
lemma measurableSet_both_mem {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet {xy : Fin n → ℝ × ℝ | projFstPi xy ∈ A ∧ projSndPi xy ∈ A} :=
  Gaussian.measurableSet_projPi_both_mem A hA

/-- For measurable `A`, the crossing event `{projFstPi xy ∈ A ∧ projSndPi xy ∉ A}` is
measurable. -/
lemma measurableSet_crossing {n : ℕ} (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasurableSet {xy : Fin n → ℝ × ℝ | projFstPi xy ∈ A ∧ projSndPi xy ∉ A} :=
  Gaussian.measurableSet_projPi_crossing A hA

/-! ## Correlation coefficient bounds

Consequences of `ρ ∈ (-1, 1)`.
-/

/-- Convert `-1 < ρ < 1` to `|ρ| < 1`. -/
lemma abs_lt_one_of_neg_one_lt_and_lt_one {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : |ρ| < 1 :=
  abs_lt.mpr hρ

/-- Convert `-1 < ρ < 1` to `-1 ≤ ρ ≤ 1`. -/
lemma neg_one_le_and_le_one_of_strict {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : -1 ≤ ρ ∧ ρ ≤ 1 :=
  ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩

/-- The facts about a correlation `ρ ∈ (-1, 1)` used in bivariate Gaussian calculations:
`|ρ| < 1`, `-1 ≤ ρ ≤ 1`, `0 < 1 - ρ²` and `0 < √(1 - ρ²)`. -/
structure CorrelationBundle (ρ : ℝ) where
  abs_lt_one : |ρ| < 1
  neg_one_le : -1 ≤ ρ
  le_one : ρ ≤ 1
  one_sub_sq_pos : 0 < 1 - ρ ^ 2
  sqrt_one_sub_sq_pos : 0 < Real.sqrt (1 - ρ ^ 2)

/-- Every `ρ` with `-1 < ρ < 1` satisfies all the facts of `CorrelationBundle ρ`. -/
theorem correlation_bundle {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : CorrelationBundle ρ := by
  let habs := abs_lt_one_of_neg_one_lt_and_lt_one hρ
  exact
    { abs_lt_one := habs
      neg_one_le := le_of_lt hρ.1
      le_one := le_of_lt hρ.2
      one_sub_sq_pos := one_sub_sq_pos_of_abs_lt_one ρ habs
      sqrt_one_sub_sq_pos := sigma_pos_of_abs_lt_one ρ habs }

/-! ## Arccos trigonometry

The identities for `γ = arccos ρ` used in bivariate Gaussian orthant probability calculations.
-/

/-- `arccos ρ > 0` when `ρ < 1`. -/
lemma arccos_pos_of_lt_one {ρ : ℝ} (hρ : ρ < 1) : 0 < Real.arccos ρ :=
  Real.arccos_pos.mpr hρ

/-- `arccos ρ < π` when `-1 < ρ` and `ρ ≤ 1`. -/
lemma arccos_lt_pi_of_neg_one_lt {ρ : ℝ} (hρ_lo : -1 < ρ) (hρ_hi : ρ ≤ 1) : Real.arccos ρ < Real.pi := by
  have h := Real.arccos_lt_arccos (x := -1) (y := ρ) (by linarith) hρ_lo hρ_hi
  simpa using h.trans_le (by simp only [Real.arccos_neg_one, le_refl])

/-- `cos(arccos ρ) = ρ` when `-1 ≤ ρ ≤ 1`. -/
lemma cos_arccos' {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1) : Real.cos (Real.arccos ρ) = ρ :=
  Real.cos_arccos hρ.1 hρ.2

/-- `sin(arccos ρ) = √(1 - ρ²)` for any `ρ`. -/
lemma sin_arccos' (ρ : ℝ) : Real.sin (Real.arccos ρ) = Real.sqrt (1 - ρ ^ 2) :=
  Real.sin_arccos ρ

/-- An angle `γ` (by default `arccos ρ`) with `0 < γ < π`, `cos γ = ρ` and
`sin γ = √(1 - ρ²)`, as used in bivariate Gaussian orthant probability calculations. -/
structure ArccosBundle (ρ : ℝ) where
  γ : ℝ := Real.arccos ρ
  pos : 0 < γ
  lt_pi : γ < Real.pi
  cos_eq : Real.cos γ = ρ
  sin_eq : Real.sin γ = Real.sqrt (1 - ρ ^ 2)

/-- For `-1 < ρ < 1`, the angle `γ = arccos ρ` with its properties as an `ArccosBundle ρ`. -/
def arccos_bundle {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : ArccosBundle ρ where
  pos := arccos_pos_of_lt_one hρ.2
  lt_pi := arccos_lt_pi_of_neg_one_lt hρ.1 (le_of_lt hρ.2)
  cos_eq := cos_arccos' (neg_one_le_and_le_one_of_strict hρ)
  sin_eq := sin_arccos' ρ

/-! ## Indicator set equalities

Helpers for indicator function and set membership manipulations.
-/

/-- `1[P x] · 1[Q x] = 1[P x ∧ Q x]`. -/
lemma indicator_mul_eq_indicator_inter {α : Type*} (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (fun x => (if P x then (1 : ℝ) else 0) * (if Q x then (1 : ℝ) else 0)) =
      (fun x => if P x ∧ Q x then (1 : ℝ) else 0) := by
  funext x
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

/-- `(if Q x then 1[P x] else 0) = 1[P x ∧ Q x]`. -/
lemma indicator_nested_eq_indicator_inter {α : Type*} (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (fun x => if Q x then (if P x then (1 : ℝ) else 0) else 0) =
      (fun x => if P x ∧ Q x then (1 : ℝ) else 0) := by
  funext x
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

/-! ## Polar coordinate angle bounds

Interval facts for polar angles used in orthant probability calculations.
-/

/-- The interval `(-π/2, γ - π/2)` is contained in `(-π, π)` when `0 < γ < π`. -/
lemma polar_angle_interval_subset {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt_pi : γ < Real.pi) :
    Set.Ioo (-(Real.pi / 2)) (γ - Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := by
  intro θ hθ
  constructor
  · have h : -Real.pi < -(Real.pi / 2) := by linarith [Real.pi_pos]
    exact lt_of_lt_of_le h (le_of_lt hθ.1)
  · have h : γ - Real.pi / 2 < Real.pi := by linarith
    exact lt_trans hθ.2 h

/-- `cos θ > 0` when `θ ∈ (-π/2, π/2)`. -/
lemma cos_pos_of_mem_Ioo' {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo hθ

end

end Gaussian.BivariateGaussianHelpers
