import Boolean.FiniteGroup.Basic
import ForMathlib.Analysis.Complex.ConjAbsCompat
import Mathlib.Basic.NNReal.Defs

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Averages

Shared complex-valued finite averages for the filtered-diagonal Fourier expansion.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Uniform average of a complex-valued function on a finite type. -/
def filteredDiagCavg
    {α : Type*} [Fintype α]
    (f : α → ℂ) : ℂ :=
  (∑ x : α, f x) / (Fintype.card α : ℂ)

lemma filteredDiagCavg_eq_of_constant
    {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℂ} {c : ℂ}
    (h : ∀ x, f x = c) :
    filteredDiagCavg f = c := by
  unfold filteredDiagCavg
  have hsum : (∑ x : α, f x) = ∑ _x : α, c := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    exact h x
  rw [hsum, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : (Fintype.card α : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  field_simp [hcard]
  rw [Finset.card_univ]
  ring

lemma filteredDiagCavg_comm
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℂ) :
    filteredDiagCavg (fun x : α => filteredDiagCavg (fun y : β => f x y))
      =
    filteredDiagCavg (fun y : β => filteredDiagCavg (fun x : α => f x y)) := by
  unfold filteredDiagCavg
  simp only [div_eq_mul_inv]
  rw [show
      (∑ x : α, (∑ y : β, f x y) * (Fintype.card β : ℂ)⁻¹) *
        (Fintype.card α : ℂ)⁻¹
        =
      (∑ x : α, ∑ y : β, f x y) * (Fintype.card β : ℂ)⁻¹ *
        (Fintype.card α : ℂ)⁻¹ by
        rw [← Finset.sum_mul]]
  rw [show
      (∑ y : β, (∑ x : α, f x y) * (Fintype.card α : ℂ)⁻¹) *
        (Fintype.card β : ℂ)⁻¹
        =
      (∑ y : β, ∑ x : α, f x y) * (Fintype.card α : ℂ)⁻¹ *
        (Fintype.card β : ℂ)⁻¹ by
        rw [← Finset.sum_mul]]
  rw [Finset.sum_comm]
  ring

lemma filteredDiagCavg_sum
    {α β : Type*} [Fintype α] [Fintype β]
    (f : β → α → ℂ) :
    filteredDiagCavg (fun x : α => ∑ y : β, f y x)
      =
    ∑ y : β, filteredDiagCavg (fun x : α => f y x) := by
  unfold filteredDiagCavg
  simp only [div_eq_mul_inv]
  rw [Finset.sum_comm]
  rw [← Finset.sum_mul]

lemma filteredDiagCavg_const_mul_mul
    {α : Type*} [Fintype α]
    (c d : ℂ) (f : α → ℂ) :
    filteredDiagCavg (fun x : α => c * f x * d)
      =
    c * filteredDiagCavg f * d := by
  unfold filteredDiagCavg
  rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

/-- Weighted average of a complex-valued function against an `NNReal` probability mass. -/
def filteredDiagCWavg
    {α : Type*} [Fintype α]
    (μ : α → NNReal) (f : α → ℂ) : ℂ :=
  ∑ x : α, (μ x : ℂ) * f x

lemma filteredDiagCavg_CWavg_comm
    {α β : Type*} [Fintype α] [Fintype β]
    (μ : β → NNReal) (f : α → β → ℂ) :
    filteredDiagCavg (fun x : α => filteredDiagCWavg μ (fun y : β => f x y))
      =
    filteredDiagCWavg μ (fun y : β => filteredDiagCavg (fun x : α => f x y)) := by
  unfold filteredDiagCavg filteredDiagCWavg
  have hsum :
      (∑ x : α, ∑ y : β, (μ y : ℂ) * f x y)
        =
      ∑ y : β, (μ y : ℂ) * ∑ x : α, f x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _hy
    rw [Finset.mul_sum]
  rw [hsum]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro y _hy
  ring

lemma filteredDiagCWavg_sum
    {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → NNReal) (f : β → α → ℂ) :
    filteredDiagCWavg μ (fun x : α => ∑ y : β, f y x)
      =
    ∑ y : β, filteredDiagCWavg μ (fun x : α => f y x) := by
  unfold filteredDiagCWavg
  calc
    ∑ x : α, (μ x : ℂ) * (∑ y : β, f y x)
        =
      ∑ x : α, ∑ y : β, (μ x : ℂ) * f y x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
    _ =
      ∑ y : β, ∑ x : α, (μ x : ℂ) * f y x := by
        rw [Finset.sum_comm]

lemma filteredDiagCWavg_const_mul_mul
    {α : Type*} [Fintype α]
    (μ : α → NNReal) (c d : ℂ) (f : α → ℂ) :
    filteredDiagCWavg μ (fun x : α => c * f x * d)
      =
    c * filteredDiagCWavg μ f * d := by
  unfold filteredDiagCWavg
  calc
    ∑ x : α, (μ x : ℂ) * (c * f x * d)
        =
      ∑ x : α, c * ((μ x : ℂ) * f x) * d := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ =
      c * (∑ x : α, (μ x : ℂ) * f x) * d := by
        rw [show
            (∑ x : α, c * ((μ x : ℂ) * f x) * d)
              =
            (∑ x : α, c * ((μ x : ℂ) * f x)) * d by
              rw [← Finset.sum_mul]]
        rw [← Finset.mul_sum]

end

end UniqueGames.ConstantRegime
