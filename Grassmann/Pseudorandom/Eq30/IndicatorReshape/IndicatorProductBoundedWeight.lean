import Grassmann.Pseudorandom.Theorem215.GeneralCaseEndpoint
import Grassmann.Pseudorandom.Section7.FrequencyMaps

/-!
# The cleared equation-(29) indicator product

Part of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The indicator product `Eq29.ClearedFrequency.indicatorProduct` of a
cleared equation-(29) frequency lies in `[-1, 1]`. It is nonzero only when the four matched blocks
are forced (`P2 = Y2`, `Y5 = P5`, `S0 = 0`, `X1 = 0`), and it is exactly the `0/1` indicator of
these equalities (`indicatorProduct_eq_if_forced`). The file also defines the forced support and
the record `ForcedProduct` of the nine free blocks, with its cardinality.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- The cleared indicator product is at most `1`. -/
theorem Eq29.ClearedFrequency.indicatorProduct_le_one
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.indicatorProduct freq ≤ 1 := by
  have h := abs_cleanKIndicatorProduct_le_one
    freq.W1 freq.W1 freq.W1 freq.W1
    freq.Y2 freq.P2 freq.Y2
    freq.Z3 freq.Z3 freq.Z3
    freq.B4 freq.B4
    freq.Y5 freq.P5 freq.P5
    freq.T6 freq.T6
    freq.Q0 freq.S0 freq.Q0 freq.S0 freq.Q0
    freq.D0pp freq.D0pp freq.D0pp
    freq.N1 freq.X1 freq.X1 freq.N1
  unfold Eq29.ClearedFrequency.indicatorProduct
  exact (abs_le.mp h).2

/-- The cleared indicator product is at least `-1`. -/
theorem Eq29.ClearedFrequency.neg_one_le_indicatorProduct
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (-1 : ℝ) ≤ Eq29.ClearedFrequency.indicatorProduct freq := by
  have h := abs_cleanKIndicatorProduct_le_one
    freq.W1 freq.W1 freq.W1 freq.W1
    freq.Y2 freq.P2 freq.Y2
    freq.Z3 freq.Z3 freq.Z3
    freq.B4 freq.B4
    freq.Y5 freq.P5 freq.P5
    freq.T6 freq.T6
    freq.Q0 freq.S0 freq.Q0 freq.S0 freq.Q0
    freq.D0pp freq.D0pp freq.D0pp
    freq.N1 freq.X1 freq.X1 freq.N1
  unfold Eq29.ClearedFrequency.indicatorProduct
  exact (abs_le.mp h).1

/-- The cleared indicator product has absolute value at most `1`. -/
theorem Eq29.ClearedFrequency.abs_indicatorProduct_le_one
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    |Eq29.ClearedFrequency.indicatorProduct freq| ≤ 1 := by
  unfold Eq29.ClearedFrequency.indicatorProduct
  exact abs_cleanKIndicatorProduct_le_one
    freq.W1 freq.W1 freq.W1 freq.W1
    freq.Y2 freq.P2 freq.Y2
    freq.Z3 freq.Z3 freq.Z3
    freq.B4 freq.B4
    freq.Y5 freq.P5 freq.P5
    freq.T6 freq.T6
    freq.Q0 freq.S0 freq.Q0 freq.S0 freq.Q0
    freq.D0pp freq.D0pp freq.D0pp
    freq.N1 freq.X1 freq.X1 freq.N1

/-- If the cleared indicator product is nonzero, then `P2 = Y2`: the two-sum forcing
`(a+y)_2 = (a)_2`, read off `section7TwoSumIndicator` inside `section7AYZIndicator`. -/
theorem Eq29.ClearedFrequency.P2_eq_Y2_of_indicatorProduct_ne_zero
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1)
    (h : Eq29.ClearedFrequency.indicatorProduct freq ≠ 0) :
    freq.P2 = freq.Y2 := by
  unfold Eq29.ClearedFrequency.indicatorProduct cleanKIndicatorProduct
    section7AYZIndicator section7ThreeSumTwoSumIndicator section7TwoSumIndicator at h
  by_contra hne
  apply h
  simp [hne]

/-- If the cleared indicator product is nonzero, then `Y5 = P5`: the two-sum forcing
`(y+z)_5 = (y)_5` inside `section7AYZIndicator`. -/
theorem Eq29.ClearedFrequency.Y5_eq_P5_of_indicatorProduct_ne_zero
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1)
    (h : Eq29.ClearedFrequency.indicatorProduct freq ≠ 0) :
    freq.Y5 = freq.P5 := by
  unfold Eq29.ClearedFrequency.indicatorProduct cleanKIndicatorProduct
    section7AYZIndicator section7TwoSumPairIndicator section7TwoSumIndicator at h
  by_contra hne
  apply h
  simp [hne]

/-- If the cleared indicator product is nonzero, then `S0 = 0`. This is the zero-sum forcing
`(p + d + e)_{Δ₀'} = 0` inside `section7Delta0PrimeIndicator` of `section7PQIndicator`, which with
`P0 := Q0`, `D0 := S0`, `E0 := Q0` reads `Q0 + S0 + Q0 = S0 = 0`. -/
theorem Eq29.ClearedFrequency.S0_eq_zero_of_indicatorProduct_ne_zero
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1)
    (h : Eq29.ClearedFrequency.indicatorProduct freq ≠ 0) :
    freq.S0 = 0 := by
  unfold Eq29.ClearedFrequency.indicatorProduct cleanKIndicatorProduct
    section7PQIndicator section7Delta0PrimeIndicator at h
  by_contra hne
  apply h
  have hzero :
      ¬ (∀ i, freq.Q0 i + freq.S0 i + freq.Q0 i = 0) := by
    intro hall
    apply hne
    funext i
    have := hall i
    have hfin : freq.S0 i = 0 := by
      have h2 : freq.Q0 i + freq.S0 i + freq.Q0 i = freq.S0 i := by
        rw [add_comm (freq.Q0 i) (freq.S0 i), add_assoc,
          add_self_eq_zero_of_f2, add_zero]
      rw [h2] at this
      exact this
    simpa using hfin
  simp [hzero]

/-- If the cleared indicator product is nonzero, then `X1 = 0`. This is the zero-sum forcing
`(p + d + e)_{Δ₁} = 0` inside `section7Delta1Indicator` of `section7PQIndicator`, which with
`P1 := N1`, `Dp1 := X1`, `Ep1 := N1` reads `N1 + X1 + N1 = X1 = 0`. -/
theorem Eq29.ClearedFrequency.X1_eq_zero_of_indicatorProduct_ne_zero
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1)
    (h : Eq29.ClearedFrequency.indicatorProduct freq ≠ 0) :
    freq.X1 = 0 := by
  unfold Eq29.ClearedFrequency.indicatorProduct cleanKIndicatorProduct
    section7PQIndicator section7Delta1Indicator at h
  by_contra hne
  apply h
  have hzero :
      ¬ (∀ i, freq.N1 i + freq.X1 i + freq.N1 i = 0) := by
    intro hall
    apply hne
    funext i
    have := hall i
    have hfin : freq.X1 i = 0 := by
      have h2 : freq.N1 i + freq.X1 i + freq.N1 i = freq.X1 i := by
        rw [add_comm (freq.N1 i) (freq.X1 i), add_assoc,
          add_self_eq_zero_of_f2, add_zero]
      rw [h2] at this
      exact this
    simpa using hfin
  simp [hzero]

/-- The cleared indicator product is the `0/1` indicator of `P2 = Y2 ∧ Y5 = P5 ∧ S0 = 0 ∧ X1 = 0`.
The remaining factors of `cleanKIndicatorProduct` are `1`, because their characters are assembled
from equal block frequencies. -/
theorem Eq29.ClearedFrequency.indicatorProduct_eq_if_forced
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.indicatorProduct freq =
      (if freq.P2 = freq.Y2 ∧ freq.Y5 = freq.P5 ∧ freq.S0 = 0 ∧ freq.X1 = 0
        then (1 : ℝ) else 0) := by
  have hS0 :
      (∀ i, freq.Q0 i + freq.S0 i + freq.Q0 i = 0) ↔ freq.S0 = 0 := by
    constructor
    · intro hall
      funext i
      have := hall i
      have h2 : freq.Q0 i + freq.S0 i + freq.Q0 i = freq.S0 i := by
        rw [add_comm (freq.Q0 i) (freq.S0 i), add_assoc,
          add_self_eq_zero_of_f2, add_zero]
      rw [h2] at this
      simpa using this
    · intro h i
      rw [h]
      simp
      rw [add_self_eq_zero_of_f2]
  have hX1 :
      (∀ i, freq.N1 i + freq.X1 i + freq.N1 i = 0) ↔ freq.X1 = 0 := by
    constructor
    · intro hall
      funext i
      have := hall i
      have h2 : freq.N1 i + freq.X1 i + freq.N1 i = freq.X1 i := by
        rw [add_comm (freq.N1 i) (freq.X1 i), add_assoc,
          add_self_eq_zero_of_f2, add_zero]
      rw [h2] at this
      simpa using this
    · intro h i
      rw [h]
      simp
      rw [add_self_eq_zero_of_f2]
  unfold Eq29.ClearedFrequency.indicatorProduct cleanKIndicatorProduct
    section7AYZIndicator section7ThreeSumTwoSumIndicator section7TwoSumIndicator
    section7TwoSumPairIndicator section7PairIndicator section7ThreeSumIndicator
    section7PQIndicator section7Delta0PrimeIndicator
    section7Delta0DoublePrimeIndicator section7Delta1Indicator
  simp only [section7TwoSumIndicator, ite_true, hS0, hX1, one_mul, mul_one]
  by_cases hP2 : freq.P2 = freq.Y2 <;>
    by_cases hY5 : freq.Y5 = freq.P5 <;>
    by_cases hS : freq.S0 = 0 <;>
    by_cases hX : freq.X1 = 0 <;>
    simp [hP2, hY5, hS, hX]

/-- The forced support: the finite set of cleared equation-(29) frequencies with `P2 = Y2`,
`Y5 = P5`, `S0 = 0` and `X1 = 0`, on which the indicator product is `1`. -/
def Eq29.ClearedFrequency.forcedSupport
    (V : Type*) [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Finset
      (Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :=
  Finset.univ.filter
    (fun freq =>
      freq.P2 = freq.Y2 ∧ freq.Y5 = freq.P5 ∧ freq.S0 = 0 ∧ freq.X1 = 0)

/-- The nine free blocks of a cleared equation-(29) frequency on the forced support, where
`P2 = Y2`, `Y5 = P5`, `S0 = 0` and `X1 = 0` determine the other four. These blocks are split into
shared and private roles in equation (30). -/
structure Eq29.ClearedFrequency.ForcedProduct
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) where
  W1 : Fin sigma1 → V
  Y2 : Fin sigma2 → V
  Z3 : Fin sigma3 → V
  B4 : Fin sigma4 → V
  Y5 : Fin phi5 → V
  T6 : Fin phi6 → V
  Q0 : Fin psi7a → V
  D0pp : Fin d0Right → V
  N1 : Fin delta1 → V

/-- The nine free blocks as an iterated product type. -/
abbrev Eq29.ClearedFrequency.ForcedProductTuple
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :=
  (Fin sigma1 → V) ×
    (Fin sigma2 → V) ×
      (Fin sigma3 → V) ×
        (Fin sigma4 → V) ×
          (Fin phi5 → V) ×
            (Fin phi6 → V) ×
              (Fin psi7a → V) ×
                (Fin d0Right → V) ×
                  (Fin delta1 → V)

/-- `ForcedProduct` is equivalent to the iterated product `ForcedProductTuple`. -/
def Eq29.ClearedFrequency.forcedProductEquivTuple
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :
    Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 ≃
      Eq29.ClearedFrequency.ForcedProductTuple V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1 where
  toFun freq :=
    (freq.W1, freq.Y2, freq.Z3, freq.B4, freq.Y5, freq.T6, freq.Q0,
      freq.D0pp, freq.N1)
  invFun
    | (W1, Y2, Z3, B4, Y5, T6, Q0, D0pp, N1) =>
        {
          W1 := W1
          Y2 := Y2
          Z3 := Z3
          B4 := B4
          Y5 := Y5
          T6 := T6
          Q0 := Q0
          D0pp := D0pp
          N1 := N1 }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    intro freq
    rcases freq with ⟨W1, Y2, Z3, B4, Y5, T6, Q0, D0pp, N1⟩
    rfl

instance Eq29.ClearedFrequency.instFintypeForcedProduct
    (V : Type*) [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype
      (Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :=
  Fintype.ofEquiv
    (Eq29.ClearedFrequency.ForcedProductTuple V sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1)
    (Eq29.ClearedFrequency.forcedProductEquivTuple V sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm

/-- `ForcedProduct` has `|V| ^ (sigma1 + ⋯ + delta1)` elements. -/
@[simp] theorem Eq29.ClearedFrequency.card_forcedProduct
    (V : Type*) [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype.card
        (Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1) =
      Fintype.card V ^
        (sigma1 + sigma2 + sigma3 + sigma4 + phi5 + phi6 + psi7a + d0Right +
          delta1) := by
  classical
  rw [Fintype.card_congr
    (Eq29.ClearedFrequency.forcedProductEquivTuple V sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)]
  simp [Eq29.ClearedFrequency.ForcedProductTuple, Fintype.card_prod,
    Nat.pow_add, Nat.add_assoc]

/-- The cleared equation-(29) frequency with the given free blocks and the forced blocks
`P2 := Y2`, `P5 := Y5`, `S0 := 0`, `X1 := 0`. -/
def Eq29.ClearedFrequency.ofForcedProduct
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 where
  W1 := freq.W1
  P2 := freq.Y2
  Y2 := freq.Y2
  Z3 := freq.Z3
  B4 := freq.B4
  Y5 := freq.Y5
  P5 := freq.Y5
  T6 := freq.T6
  Q0 := freq.Q0
  S0 := 0
  D0pp := freq.D0pp
  N1 := freq.N1
  X1 := 0


end Fourier.NormalForm
end Grassmann.Pseudorandom
