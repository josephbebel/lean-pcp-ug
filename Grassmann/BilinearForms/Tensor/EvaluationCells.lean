import Grassmann.BilinearForms.Tensor.Fourier

/-!
# Evaluation cells of tensor sign subgroups

For a finite multiplicative subgroup `H` of sign functions on tensors, the evaluation cell of a
character `λ : H →* {±1}` is the set of tensors `T` with `h T = λ h` for all `h ∈ H`. This file
expands the cell indicator by character orthogonality as
`|H| · 1_{cell}(T) = ∑_{h ∈ H} λ(h) h(T)` and deduces that the indicator has pure-tensor Fourier
support whenever every element of `H` does. This is an input to the exact tensor common-frame
theorem `tensorCommonFrame`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

noncomputable instance tensorSignSubgroupFintype {p r q : ℕ}
    (H : Subgroup (TensorSpace p r q → Sign)) : Fintype H :=
  Fintype.ofFinite H

noncomputable instance tensorSignCharacterDecidableEq {p r q : ℕ}
    (H : Subgroup (TensorSpace p r q → Sign)) : DecidableEq (H →* Sign) :=
  Classical.decEq _

/-- Evaluation at a tensor `T`, as a character `h ↦ h T` of the sign subgroup `H`. -/
def tensorSubgroupEvaluation {p r q : ℕ}
    (H : Subgroup (TensorSpace p r q → Sign)) (T : TensorSpace p r q) : H →* Sign where
  toFun h := h.1 T
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The indicator of the evaluation cell of `λ`: true at `T` when evaluation at `T` equals `λ`
on `H`. -/
def tensorEvaluationCell {p r q : ℕ}
    (H : Subgroup (TensorSpace p r q → Sign)) (lambda : H →* Sign)
    (T : TensorSpace p r q) : Bool := by
  classical
  exact decide (tensorSubgroupEvaluation H T = lambda)

/-- The real character `h ↦ λ(h) μ(h)` of `H`; it is trivial exactly when `λ = μ`. -/
def tensorEvaluationComparisonCharacter {p r q : ℕ}
    {H : Subgroup (TensorSpace p r q → Sign)} (lambda mu : H →* Sign) : H →* ℝ where
  toFun h := (lambda h : ℝ) * (mu h : ℝ)
  map_one' := by
    norm_num
  map_mul' a b := by
    simp only [map_mul, Sign.coe_mul]
    ring

theorem tensorEvaluationComparisonCharacter_eq_one_iff {p r q : ℕ}
    {H : Subgroup (TensorSpace p r q → Sign)} (lambda mu : H →* Sign) :
    tensorEvaluationComparisonCharacter lambda mu = 1 ↔ lambda = mu := by
  constructor
  · intro hcharacter
    ext h
    have hreal : (lambda h : ℝ) * (mu h : ℝ) = 1 := by
      have := DFunLike.congr_fun hcharacter h
      exact this
    have hsign : lambda h * mu h = 1 := by
      apply Subtype.ext
      exact hreal
    have hvalue := mul_eq_one_iff_eq_inv.mp hsign
    change lambda h = mu h at hvalue
    exact congrArg Subtype.val hvalue
  · rintro rfl
    ext h
    exact congrArg Subtype.val (Sign.mul_self (lambda h))

/-- Orthogonality of sign characters: `∑_{h ∈ H} λ(h) μ(h)` is `|H|` if `λ = μ` and `0`
otherwise. -/
theorem sum_tensorEvaluationComparisonCharacter {p r q : ℕ}
    {H : Subgroup (TensorSpace p r q → Sign)} (lambda mu : H →* Sign) :
    ∑ h : H, tensorEvaluationComparisonCharacter lambda mu h =
      if lambda = mu then Fintype.card H else 0 := by
  classical
  rw [sum_hom_units]
  simp only [tensorEvaluationComparisonCharacter_eq_one_iff]

/-- Character orthogonality expands the evaluation-cell indicator:
`|H| · 1_{cell(λ)}(T) = ∑_{h ∈ H} λ(h) h(T)`. -/
theorem card_mul_tensorEvaluationCellReal_eq_sum {p r q : ℕ}
    (H : Subgroup (TensorSpace p r q → Sign)) (lambda : H →* Sign)
    (T : TensorSpace p r q) :
    (Fintype.card H : ℝ) * (if tensorEvaluationCell H lambda T then 1 else 0) =
      ∑ h : H, (lambda h : ℝ) * (h.1 T : ℝ) := by
  classical
  have hsum := sum_tensorEvaluationComparisonCharacter lambda
    (tensorSubgroupEvaluation H T)
  change (Fintype.card H : ℝ) *
      (if decide (tensorSubgroupEvaluation H T = lambda) then 1 else 0) = _
  rw [show (∑ h : H, (lambda h : ℝ) * (h.1 T : ℝ)) =
      ∑ h : H, tensorEvaluationComparisonCharacter lambda
        (tensorSubgroupEvaluation H T) h by rfl]
  rw [hsum]
  by_cases heq : tensorSubgroupEvaluation H T = lambda
  · subst lambda
    simp
  · have hne : lambda ≠ tensorSubgroupEvaluation H T := Ne.symm heq
    simp [heq, hne]

/-- Every evaluation-cell indicator has pure-tensor Fourier support when every
subgroup element does. -/
theorem tensorEvaluationCell_degreeOne {p r q : ℕ}
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1)
    (lambda : H →* Sign) :
    IsZeroOneTensorDegreeOne (tensorEvaluationCell H lambda) := by
  intro A hA
  have hfun :
      (fun T : TensorSpace p r q =>
        (Fintype.card H : ℝ) * (if tensorEvaluationCell H lambda T then 1 else 0)) =
      fun T => ∑ h : H, (lambda h : ℝ) * (h.1 T : ℝ) := by
    funext T
    exact card_mul_tensorEvaluationCellReal_eq_sum H lambda T
  have hcoeff := congrArg
    (fun f : TensorSpace p r q → ℝ => tensorFourierCoeff f A) hfun
  rw [tensorFourierCoeff_const_mul, tensorFourierCoeff_sum] at hcoeff
  have hzero :
      ∑ h : H, tensorFourierCoeff
        (fun T : TensorSpace p r q => (lambda h : ℝ) * (h.1 T : ℝ)) A = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    rw [tensorFourierCoeff_const_mul, hdegree h A hA, mul_zero]
  rw [hzero] at hcoeff
  have hcard : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hcoeff).resolve_left hcard

end
end Grassmann.BilinearForms
