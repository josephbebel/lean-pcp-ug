import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Gauge.SignedKernelGauge
import Grassmann.BilinearForms.Fiber.Filter.SoftTensorFilter

/-! Actual finite translation tapes for the three-flattening polynomial filter. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The signed coefficient of one factor `I - 2^j T`, including an unused
uniform walk sample on the identity branch. -/
def cutoffFactorWeight {Z : Type*} [Fintype Z] (j : ℕ) (t : Bool × Z) : ℝ :=
  (if t.1 then -(2 : ℝ) ^ j else 1) / Fintype.card Z

/-- A factor either makes its actual sampled walk step or makes no step. -/
def cutoffFactorShift {p q r : ℕ} {Z : Type*}
    (shift : Z → TensorSpace p q r) (t : Bool × Z) : TensorSpace p q r :=
  if t.1 then shift t.2 else 0

/-- Exact total variation of the single signed walk factor. -/
theorem sum_abs_cutoffFactorWeight {Z : Type*} [Fintype Z] [Nonempty Z] (j : ℕ) :
    (∑ t : Bool × Z, |cutoffFactorWeight j t|) = 1 + (2 : ℝ) ^ j := by
  have hc : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cutoffFactorWeight,
    Bool.false_eq_true, ite_false, ite_true, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), abs_one,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card Z) : (0 : ℝ) ≤ Fintype.card Z), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Signed spectral evaluation of one factor, before taking absolute values. -/
theorem sum_cutoffFactorWeight_character {p q r : ℕ} {Z : Type*}
    [Fintype Z] [Nonempty Z] (j : ℕ) (shift : Z → TensorSpace p q r)
    (A : TensorSpace p q r) :
    (∑ t : Bool × Z, cutoffFactorWeight j t * tensorCharacter A (cutoffFactorShift shift t)) =
      1 - (2 : ℝ) ^ j * Probability.avg (fun z => tensorCharacter A (shift z)) := by
  have hc : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cutoffFactorWeight,
    cutoffFactorShift, Bool.false_eq_true, ite_false, ite_true]
  have hz : tensorCharacter A 0 = 1 := by
    change matrixCharacter _ 0 = 1
    simp [matrixCharacter]
  simp only [hz, mul_one, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Probability.avg]
  field_simp
  ring

/-- Independent factor tapes multiply coefficients and add physical shifts. -/
def cutoffTapeWeight {Z : Type*} [Fintype Z] (t : Fin 5 → Bool × Z) : ℝ :=
  ∏ j, cutoffFactorWeight j.val (t j)

def cutoffTapeShift {p q r : ℕ} {Z : Type*}
    (shift : Z → TensorSpace p q r) (t : Fin 5 → Bool × Z) : TensorSpace p q r :=
  ∑ j, cutoffFactorShift shift (t j)

/-- The five independent signed factors have total variation exactly 4590. -/
theorem sum_abs_cutoffTapeWeight {Z : Type*} [Fintype Z] [Nonempty Z] :
    (∑ t : Fin 5 → Bool × Z, |cutoffTapeWeight t|) = 4590 := by
  simp only [cutoffTapeWeight, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun (j : Fin 5) (t : Bool × Z) => |cutoffFactorWeight j.val t|)]
  simp_rw [sum_abs_cutoffFactorWeight]
  norm_num [Fin.prod_univ_succ]

/-- Character multiplication for the actual finite sum of translations. -/
theorem tensorCharacter_finset_sum {p q r : ℕ} {I : Type*}
    (A : TensorSpace p q r) (s : Finset I) (v : I → TensorSpace p q r) :
    tensorCharacter A (∑ i ∈ s, v i) = ∏ i ∈ s, tensorCharacter A (v i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    change matrixCharacter _ 0 = 1
    simp [matrixCharacter]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi,
      tensorCharacter_add, ih]

/-- Finite distributivity preserves the signed polynomial exactly. -/
theorem sum_cutoffTapeWeight_character {p q r : ℕ} {Z : Type*}
    [Fintype Z] [Nonempty Z] (shift : Z → TensorSpace p q r) (A : TensorSpace p q r) :
    (∑ t : Fin 5 → Bool × Z, cutoffTapeWeight t * tensorCharacter A (cutoffTapeShift shift t)) =
      rankCutoffPolynomial (Probability.avg (fun z => tensorCharacter A (shift z))) := by
  simp only [cutoffTapeWeight, cutoffTapeShift, tensorCharacter_finset_sum,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin 5) (t : Bool × Z) =>
    cutoffFactorWeight j.val t * tensorCharacter A (cutoffFactorShift shift t))]
  simp_rw [sum_cutoffFactorWeight_character]
  unfold rankCutoffPolynomial
  exact Fin.prod_univ_eq_prod_range
    (fun j => 1 - (2 : ℝ) ^ j * Probability.avg (fun z => tensorCharacter A (shift z))) 5

/-- The matrix walk's actual pair tape has the exact inverse-rank bias. -/
theorem avg_pair_matrixCharacter_outerProduct {s t : ℕ} (A : MatrixSpace s t) :
    Probability.avg (fun z : (Fin t → F2) × (Fin s → F2) =>
      matrixCharacter A (outerProduct z.2 z.1)) = ((2 : ℝ) ^ A.rank)⁻¹ := by
  have h := rankOneMatrixWalk_matrixCharacter A 0
  simp only [rankOneMatrixWalk, zero_add, matrixCharacter_apply_zero, mul_one] at h
  rw [← h]
  unfold Probability.avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro b hb
  ring

abbrev tensorUWalkTape (p q r : ℕ) := (Fin (q * r) → F2) × (Fin p → F2)
abbrev tensorVWalkTape (p q r : ℕ) := (Fin (p * r) → F2) × (Fin q → F2)
abbrev tensorUVWalkTape (p q r : ℕ) := (Fin r → F2) × (Fin (p * q) → F2)

def tensorUWalkShift {p q r : ℕ} (z : tensorUWalkTape p q r) : TensorSpace p q r :=
  (tensorFlattenU p q r).symm (outerProduct z.2 z.1)

def tensorVWalkShift {p q r : ℕ} (z : tensorVWalkTape p q r) : TensorSpace p q r :=
  (tensorFlattenV p q r).symm (outerProduct z.2 z.1)

def tensorUVWalkShift {p q r : ℕ} (z : tensorUVWalkTape p q r) : TensorSpace p q r :=
  (tensorFlattenUV p q r).symm (outerProduct z.2 z.1)

theorem avg_tensorCharacter_UWalkShift {p q r : ℕ} (A : TensorSpace p q r) :
    Probability.avg (fun z : tensorUWalkTape p q r => tensorCharacter A (tensorUWalkShift z)) =
      ((2 : ℝ) ^ (tensorFlattenU p q r A).rank)⁻¹ := by
  simp only [tensorCharacter_eq_matrixCharacter_tensorFlattenU,
    tensorUWalkShift, Equiv.apply_symm_apply]
  exact avg_pair_matrixCharacter_outerProduct _

theorem avg_tensorCharacter_VWalkShift {p q r : ℕ} (A : TensorSpace p q r) :
    Probability.avg (fun z : tensorVWalkTape p q r => tensorCharacter A (tensorVWalkShift z)) =
      ((2 : ℝ) ^ (tensorFlattenV p q r A).rank)⁻¹ := by
  simp only [tensorCharacter_eq_matrixCharacter_tensorFlattenV,
    tensorVWalkShift, Equiv.apply_symm_apply]
  exact avg_pair_matrixCharacter_outerProduct _

theorem avg_tensorCharacter_UVWalkShift {p q r : ℕ} (A : TensorSpace p q r) :
    Probability.avg (fun z : tensorUVWalkTape p q r => tensorCharacter A (tensorUVWalkShift z)) =
      ((2 : ℝ) ^ (tensorFlattenUV p q r A).rank)⁻¹ := by
  simp only [tensorCharacter, tensorUVWalkShift, Equiv.apply_symm_apply]
  exact avg_pair_matrixCharacter_outerProduct _

/-- Fifteen independent signed factors, grouped by their three flattenings. -/
abbrev tensorFilterTape (p q r : ℕ) :=
  (Fin 5 → Bool × tensorUWalkTape p q r) ×
    (Fin 5 → Bool × tensorVWalkTape p q r) × (Fin 5 → Bool × tensorUVWalkTape p q r)

def tensorFilterWeight {p q r : ℕ} (z : tensorFilterTape p q r) : ℝ :=
  cutoffTapeWeight z.1 * cutoffTapeWeight z.2.1 * cutoffTapeWeight z.2.2

def tensorFilterShift {p q r : ℕ} (z : tensorFilterTape p q r) : TensorSpace p q r :=
  cutoffTapeShift tensorUWalkShift z.1 + cutoffTapeShift tensorVWalkShift z.2.1 +
    cutoffTapeShift tensorUVWalkShift z.2.2

/-- The actual three-cut signed tape has total variation exactly `4590^3`. -/
theorem sum_abs_tensorFilterWeight {p q r : ℕ} :
    (∑ z : tensorFilterTape p q r, |tensorFilterWeight z|) = (4590 : ℝ) ^ 3 := by
  simp only [tensorFilterWeight, abs_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_abs_cutoffTapeWeight]
  norm_num

/-- Exact signed spectral calculation for the actual three flattening walks. -/
theorem sum_tensorFilterWeight_character {p q r : ℕ} (A : TensorSpace p q r) :
    (∑ z : tensorFilterTape p q r, tensorFilterWeight z * tensorCharacter A (tensorFilterShift z)) =
      tensorSoftMultiplier A := by
  simp only [tensorFilterWeight, tensorFilterShift, tensorCharacter_add, Fintype.sum_prod_type]
  have regroup (u : Fin 5 → Bool × tensorUWalkTape p q r)
      (v : Fin 5 → Bool × tensorVWalkTape p q r)
      (w : Fin 5 → Bool × tensorUVWalkTape p q r) :
      cutoffTapeWeight u * cutoffTapeWeight v * cutoffTapeWeight w *
        (tensorCharacter A (cutoffTapeShift tensorUWalkShift u) *
          tensorCharacter A (cutoffTapeShift tensorVWalkShift v) *
          tensorCharacter A (cutoffTapeShift tensorUVWalkShift w)) =
      (cutoffTapeWeight u * tensorCharacter A (cutoffTapeShift tensorUWalkShift u)) *
        (cutoffTapeWeight v * tensorCharacter A (cutoffTapeShift tensorVWalkShift v)) *
        (cutoffTapeWeight w * tensorCharacter A (cutoffTapeShift tensorUVWalkShift w)) := by ring
  simp_rw [regroup]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_cutoffTapeWeight_character,
    avg_tensorCharacter_UWalkShift, avg_tensorCharacter_VWalkShift, avg_tensorCharacter_UVWalkShift]
  rfl

/-- Appending the normalized annihilator tape realizes complete projection
before the actual three-flattening filter. -/
def tensorFilteredProjectionWeight {p q r : ℕ} (D : Submodule F2 (TensorSpace p q r))
    (z : tensorFilterTape p q r × TensorSpace p q r) : ℝ :=
  tensorFilterWeight z.1 * tensorProjectionKernel D z.2

def tensorFilteredProjectionShift {p q r : ℕ}
    (z : tensorFilterTape p q r × TensorSpace p q r) : TensorSpace p q r :=
  tensorFilterShift z.1 + z.2

theorem sum_abs_tensorFilteredProjectionWeight {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) :
    (∑ z, |tensorFilteredProjectionWeight D z|) = (4590 : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  simp only [tensorFilteredProjectionWeight, abs_mul,
    ← Finset.mul_sum, tensorProjectionKernel_mass, mul_one, sum_abs_tensorFilterWeight]

/-- The tape's added shift is exactly composition with the complete projector. -/
theorem tensorSignedTranslate_filteredProjection {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSignedTranslate (tensorFilteredProjectionWeight D) tensorFilteredProjectionShift f x =
      tensorSignedTranslate tensorFilterWeight tensorFilterShift (tensorSubmoduleProjection D f) x := by
  unfold tensorSignedTranslate tensorFilteredProjectionWeight tensorFilteredProjectionShift
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← tensorSignedTranslate_projectionKernel D f (x + tensorFilterShift t)]
  unfold tensorSignedTranslate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [id_eq, add_assoc]
  ring

/-- The constructed finite tape has exactly the required softened multiplier,
including the literal complete-subspace support indicator. -/
theorem tensorFourierCoeff_filteredProjection {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r) :
    tensorFourierCoeff
      (tensorSignedTranslate (tensorFilteredProjectionWeight D) tensorFilteredProjectionShift f) A =
      (if A ∈ D then (1 : ℝ) else 0) * tensorSoftMultiplier A * tensorFourierCoeff f A := by
  have heq : tensorSignedTranslate (tensorFilteredProjectionWeight D) tensorFilteredProjectionShift f =
      tensorSignedTranslate tensorFilterWeight tensorFilterShift (tensorSubmoduleProjection D f) := by
    funext x
    exact tensorSignedTranslate_filteredProjection D f x
  rw [heq, tensorFourierCoeff_tensorSignedTranslate, sum_tensorFilterWeight_character,
    tensorFourierCoeff_tensorSubmoduleProjection]
  by_cases h : A ∈ D <;> simp [h]

/-- The actual translation tape realizes the already defined softened Fourier
projection pointwise, not just an operator with a similar multiplier. -/
theorem tensorSignedTranslate_filteredProjection_eq_softTensorProjection {p q r : ℕ}
    (D : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) :
    tensorSignedTranslate (tensorFilteredProjectionWeight D) tensorFilteredProjectionShift f x =
      softTensorProjection (Finset.univ.filter (fun A => A ∈ D)) f x := by
  rw [tensorFourier_inversion
    (tensorSignedTranslate (tensorFilteredProjectionWeight D) tensorFilteredProjectionShift f) x]
  simp only [tensorFourierCoeff_filteredProjection, softTensorProjection, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases h : A ∈ D <;> simp [h]

/-- Section 5.3: the actual soft high-strip operator works for every gauge.
All coefficients are those of the original bounded function. -/
theorem tensorSoftSubspace_gaugeOperator_le {p q r : ℕ}
    (D H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (u : H → ℝ) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity H f x ≤ Delta) :
    (∑ B : TensorSpace p q r,
      (∑ h : H, u h * ((if B + h.1 ∈ D then (1 : ℝ) else 0) *
        tensorSoftMultiplier (B + h.1) * tensorFourierCoeff f (B + h.1))) ^ 2) ≤
      (4590 : ℝ) ^ 6 * Delta * ∑ h : H, u h ^ 2 := by
  have h := tensorSignedTranslate_gaugeOperator_le (tensorFilteredProjectionWeight D)
    tensorFilteredProjectionShift f hf H u Delta hDelta
  simp only [tensorFourierCoeff_filteredProjection, sum_abs_tensorFilteredProjectionWeight] at h
  convert h using 1
  norm_num

/-- Equation (11) for the actual three-flattening polynomial filter: its
vector-valued fourth moment costs at most `4590^12`, uniformly in the family. -/
theorem softTensorProjection_squareFunction_le {p q r : ℕ} {I : Type*} [Fintype I]
    (v : I → TensorSpace p q r → ℝ) :
    Probability.avg (fun x => (∑ i, softTensorProjection Finset.univ (v i) x ^ 2) ^ 2) ≤
      (4590 : ℝ) ^ 12 * Probability.avg (fun x => (∑ i, v i x ^ 2) ^ 2) := by
  have h := tensorSignedTranslate_squareFunction_le
    (tensorFilteredProjectionWeight (⊤ : Submodule F2 (TensorSpace p q r)))
    tensorFilteredProjectionShift v
  simp only [tensorSignedTranslate_filteredProjection_eq_softTensorProjection,
    Submodule.mem_top, Finset.filter_true, sum_abs_tensorFilteredProjectionWeight] at h
  convert h using 1
  norm_num

end Grassmann.BilinearForms
