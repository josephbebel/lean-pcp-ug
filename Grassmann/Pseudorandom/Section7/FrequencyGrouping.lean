import Grassmann.Pseudorandom.AppendixA.Inequalities
import Grassmann.HGraph.CharacterOrthogonality

/-!
# Four-frequency target grouping

Finite identities for the four-frequency Fourier diagonal
`∑ c₄ c₃ c₂ c₁ · [f₄ + f₃ + f₂ + f₁ = 0]` over an `F₂`-module of frequencies. Over `F₂` the
zero-sum constraint determines the fourth frequency (`fourFrequencyDiagonal_eq_threeFrequencySum`),
and, with the frequencies mapped into an `F₂`-module of targets, the diagonal regroups by the
common target `t = f₁ + f₃` into `∑_t (∑ c₃ c₁ [f₁ + f₃ = t]) · (∑ c₄ c₂ [f₄ = f₂ + t])`
(`fourFrequencyDiagonal_eq_targetInnerProduct`). This regrouping is the Fubini step before the
Cauchy–Schwarz inequality in equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- `∑_{l,r} first l · second r · [l = r + target] = ∑_r second r · first (r + target)`. -/
theorem sum_pair_mul_indicator_eq_convolution
    {Frequency : Type u} [Fintype Frequency] [DecidableEq Frequency]
    [AddCommGroup Frequency]
    (first second : Frequency → ℝ) (target : Frequency) :
    (∑ left, ∑ right,
        first left * second right * (if left = right + target then 1 else 0)) =
      ∑ right, second right * first (right + target) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro right _
  rw [Finset.sum_eq_single (right + target)]
  · rw [ite_eq_left rfl]
    ring
  · intro left _ hleft
    rw [ite_eq_right hleft]
    ring
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ _)).elim

/-- Over `F₂`, `fourth + third + second + first = 0` holds if and only if
`fourth = second + (first + third)`. -/
theorem fourFrequencyZero_iff_fourth_eq_second_add_target
    {T : Type u} [AddCommGroup T] [Module F2 T]
    (fourth third second first : T) :
    fourth + third + second + first = 0 ↔
      fourth = second + (first + third) := by
  rw [show fourth + third + second + first =
      fourth + (second + (first + third)) by abel]
  exact add_eq_zero_iff_eq_of_f2 fourth (second + (first + third))

/-- Over an `F₂`-module, the zero-sum constraint determines the fourth frequency, which is
`first + second + third`; summing it out turns the four-coefficient Fourier diagonal of equation
(29) into a sum over three frequencies. -/
theorem fourFrequencyDiagonal_eq_threeFrequencySum
    {Frequency : Type u} [Fintype Frequency] [DecidableEq Frequency]
    [AddCommGroup Frequency] [Module F2 Frequency]
    (firstCoefficient secondCoefficient thirdCoefficient fourthCoefficient :
      Frequency → ℝ) :
    (∑ third, ∑ second, ∑ first, ∑ fourth,
        firstCoefficient first * secondCoefficient second *
            thirdCoefficient third * fourthCoefficient fourth *
          (if first + second + third + fourth = 0 then 1 else 0)) =
      ∑ third, ∑ second, ∑ first,
        firstCoefficient first * secondCoefficient second *
          thirdCoefficient third *
            fourthCoefficient (first + second + third) := by
  classical
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  rw [Finset.sum_eq_single (first + second + third)]
  · rw [ite_eq_left]
    · ring
    · exact add_self_eq_zero_of_f2 _
  · intro fourth _ hfourth
    rw [ite_eq_right]
    · ring
    · intro hzero
      apply hfourth
      have hsum : first + second + third = fourth := by
        rw [← add_eq_zero_iff_eq_of_f2 (first + second + third) fourth]
        exact hzero
      exact hsum.symm
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ _)).elim

/-- Regrouping of a four-frequency diagonal, with frequencies mapped into an `F₂`-module `Target`,
by the target `t = firstMap f₁ + thirdMap f₃`: the diagonal equals
`∑_t (∑ c₃ c₁ [firstMap f₁ + thirdMap f₃ = t]) · (∑ c₄ c₂ [fourthMap f₄ = secondMap f₂ + t])`.
-/
theorem fourFrequencyDiagonal_eq_targetInnerProduct
    {Frequency : Type u} {Target : Type v}
    [Fintype Frequency] [Fintype Target]
    [DecidableEq Target] [AddCommGroup Target] [Module F2 Target]
    (coefficientFourth coefficientFirst coefficientSecond coefficientThird :
      Frequency → ℝ)
    (fourthMap firstMap secondMap thirdMap : Frequency → Target) :
    (∑ fourth, ∑ first, ∑ second, ∑ third,
      coefficientFourth fourth * coefficientThird third *
          coefficientSecond second * coefficientFirst first *
        (if fourthMap fourth + thirdMap third + secondMap second +
              firstMap first = 0 then 1 else 0)) =
      ∑ target,
        (∑ first, ∑ third,
          coefficientThird third * coefficientFirst first *
            (if firstMap first + thirdMap third = target then 1 else 0)) *
        (∑ fourth, ∑ second,
          coefficientFourth fourth * coefficientSecond second *
            (if fourthMap fourth = secondMap second + target then 1 else 0)) := by
  classical
  let sourceTargetEquiv :
      Frequency × (Frequency × (Frequency × (Frequency × Target))) ≃
        Target × (Frequency × (Frequency × (Frequency × Frequency))) :=
    { toFun := fun source =>
        (source.2.2.2.2,
          (source.2.1, (source.2.2.2.1, (source.1, source.2.2.1))))
      invFun := fun grouped =>
        (grouped.2.2.2.1,
          (grouped.2.1, (grouped.2.2.2.2, (grouped.2.2.1, grouped.1))))
      left_inv := by
        rintro ⟨fourth, first, second, third, target⟩
        rfl
      right_inv := by
        rintro ⟨target, first, third, fourth, second⟩
        rfl }
  let sourceWeight :
      Frequency × (Frequency × (Frequency × (Frequency × Target))) → ℝ :=
    fun source =>
      (if firstMap source.2.1 + thirdMap source.2.2.2.1 = source.2.2.2.2 then
          coefficientThird source.2.2.2.1 * coefficientFirst source.2.1
        else 0) *
      (if fourthMap source.1 = secondMap source.2.2.1 + source.2.2.2.2 then
          coefficientFourth source.1 * coefficientSecond source.2.2.1
        else 0)
  let groupedWeight :
      Target × (Frequency × (Frequency × (Frequency × Frequency))) → ℝ :=
    fun grouped =>
      (if firstMap grouped.2.1 + thirdMap grouped.2.2.1 = grouped.1 then
          coefficientThird grouped.2.2.1 * coefficientFirst grouped.2.1
        else 0) *
      (if fourthMap grouped.2.2.2.1 = secondMap grouped.2.2.2.2 + grouped.1 then
          coefficientFourth grouped.2.2.2.1 * coefficientSecond grouped.2.2.2.2
        else 0)
  calc
    _ = ∑ fourth, ∑ first, ∑ second, ∑ third, ∑ target,
        (if firstMap first + thirdMap third = target then
            coefficientThird third * coefficientFirst first
          else 0) *
        (if fourthMap fourth = secondMap second + target then
            coefficientFourth fourth * coefficientSecond second
          else 0) := by
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      have hzero := fourFrequencyZero_iff_fourth_eq_second_add_target
        (fourthMap fourth) (thirdMap third) (secondMap second) (firstMap first)
      by_cases hfrequency : fourthMap fourth =
          secondMap second + (firstMap first + thirdMap third)
      · rw [ite_eq_left (hzero.mpr hfrequency)]
        simp [hfrequency]
        ring
      · rw [ite_eq_right (fun h => hfrequency (hzero.mp h))]
        have hne : ∀ target, firstMap first + thirdMap third = target →
            fourthMap fourth ≠ secondMap second + target := by
          intro target htarget
          subst target
          exact hfrequency
        rw [mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro target _
        by_cases htarget : firstMap first + thirdMap third = target
        · rw [ite_eq_right (hne target htarget), mul_zero]
        · simp [htarget]
    _ = ∑ source :
          Frequency × (Frequency × (Frequency × (Frequency × Target))),
        sourceWeight source := by
      simp only [Fintype.sum_prod_type]
      rfl
    _ = ∑ grouped :
          Target × (Frequency × (Frequency × (Frequency × Frequency))),
        groupedWeight grouped := by
      apply Fintype.sum_equiv sourceTargetEquiv
      intro source
      rfl
    _ = _ := by
      simp only [groupedWeight, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro target _
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro second _
      by_cases hfirst : firstMap first + thirdMap third = target
      · by_cases hfourth : fourthMap fourth = secondMap second + target
        · simp [hfirst, hfourth]
        · simp [hfirst, hfourth]
      · simp [hfirst]

end Grassmann.Pseudorandom
