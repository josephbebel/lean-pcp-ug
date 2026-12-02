import Grassmann.Pseudorandom.Eq29.Fourier.Kernel

/-!
# The frequencies of equation (29) as printed

In TR18-006, Section 7, the first frequency of equation (29) contains the translations `S+Q` and
`X+N`.  This file keeps both, unlike the cleared version `eq29ClearedT1`, which drops `S` and `X`
from the first factor.  With the printed first frequency and an orthogonal pairing, the four
frequencies sum to zero exactly when `P2 = Y2` and `Y5 = P5`, with no condition on `S0` or `X1`
(`Eq29.PaperFrequency.frequencySum_eq_zero_iff_matches`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- The first frequency of equation (29) as printed, `(S+Q, D, X+N, W, P, Y, T)`. -/
def eq29PaperT1
    {V : Type*} [AddCommGroup V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (W1 : Fin sigma1 → V) (P2 : Fin sigma2 → V)
    (Y5 : Fin phi5 → V) (T6 : Fin phi6 → V)
    (S0 Q0 : Fin psi7a → V) (D0pp : Fin d0Right → V)
    (X1 N1 : Fin delta1 → V) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  eq29ClearedT1 W1 P2 Y5 T6 (fun i => S0 i + Q0 i) D0pp
    (fun i => X1 i + N1 i)

namespace Eq29.PaperFrequency

/-- The printed first frequency `eq29PaperT1` evaluated on the blocks of an equation-(29)
frequency record. -/
def T1
    {V : Type*} [AddCommGroup V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  eq29PaperT1 freq.W1 freq.P2 freq.Y5 freq.T6 freq.S0 freq.Q0
    freq.D0pp freq.X1 freq.N1

/-- The zero-frequency indicator of equation (29) with the printed first frequency.  Only the two
duplicated blocks remain as constraints; `S0` and `X1` are free. -/
def indicatorProduct
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) : ℝ :=
  cleanKIndicatorProduct
    freq.W1 freq.W1 freq.W1 freq.W1
    freq.Y2 freq.P2 freq.Y2
    freq.Z3 freq.Z3 freq.Z3
    freq.B4 freq.B4
    freq.Y5 freq.P5 freq.P5
    freq.T6 freq.T6
    (fun i => freq.S0 i + freq.Q0 i) freq.S0 freq.Q0 freq.S0 freq.Q0
    freq.D0pp freq.D0pp freq.D0pp
    (fun i => freq.X1 i + freq.N1 i) freq.X1 freq.X1 freq.N1

end Eq29.PaperFrequency

/-- The algebraic content of equation (29) as printed: with the `S+Q` and `X+N` translations kept
in the first factor, the four frequencies sum to the assembled clean-`K` frequency, with no
residual term in `S` or `X`. -/
theorem eq29Paper_frequency_sum_eq_cleanKCharacterFrequency
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (fun i =>
        Eq29.PaperFrequency.T1 freq i +
            Eq29.ClearedFrequency.T2 freq i +
          Eq29.ClearedFrequency.T3 freq i +
            Eq29.ClearedFrequency.T4 freq i) =
      cleanKCharacterFrequency
        freq.W1 freq.W1 freq.W1 freq.W1
        freq.Y2 freq.P2 freq.Y2
        freq.Z3 freq.Z3 freq.Z3
        freq.B4 freq.B4
        freq.Y5 freq.P5 freq.P5
        freq.T6 freq.T6
        (fun i => freq.S0 i + freq.Q0 i) freq.S0 freq.Q0 freq.S0 freq.Q0
        freq.D0pp freq.D0pp freq.D0pp
        (fun i => freq.X1 i + freq.N1 i) freq.X1 freq.X1 freq.N1 := by
  apply cleanKCharacterFrequency_eq_of_block_eq <;> intro i <;>
    simp [Eq29.PaperFrequency.T1, eq29PaperT1,
      Eq29.ClearedFrequency.T2, Eq29.ClearedFrequency.T3,
      Eq29.ClearedFrequency.T4,
      eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index,
      cleanKAYZ_A2Index, cleanKAYZ_Y2Index, cleanKAYZ_A3Index,
      cleanKAYZ_Z3Index, cleanKAYZ_A4Index, cleanKAYZ_Y5Index,
      cleanKAYZ_Z5Index, cleanKAYZ_Y6Index, cleanKPQ_P0Index,
      cleanKPQ_Q0Index, cleanKPQ_Z0Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, cleanKPQ_P1Index, cleanKPQ_Q1Index,
      add_self_eq_zero_of_f2, add_comm, add_left_comm]

/-- The indicator `indicatorProduct` is `1` exactly when `P2 = Y2` and `Y5 = P5`; `S0` and `X1`
are unrestricted. -/
theorem Eq29.PaperFrequency.indicatorProduct_eq_if_matches
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.PaperFrequency.indicatorProduct freq =
      (if freq.P2 = freq.Y2 ∧ freq.Y5 = freq.P5 then (1 : ℝ) else 0) := by
  unfold Eq29.PaperFrequency.indicatorProduct cleanKIndicatorProduct
    section7AYZIndicator section7ThreeSumTwoSumIndicator section7TwoSumIndicator
    section7TwoSumPairIndicator section7PairIndicator section7ThreeSumIndicator
    section7PQIndicator section7Delta0PrimeIndicator
    section7Delta0DoublePrimeIndicator section7Delta1Indicator
  by_cases hP2 : freq.P2 = freq.Y2 <;>
    by_cases hY5 : freq.Y5 = freq.P5 <;>
    simp [section7TwoSumIndicator, hP2, hY5, add_self_eq_zero_of_f2,
      add_comm, add_left_comm]

/-- For an orthogonal pairing on `V`, the four equation-(29) frequencies, with the printed first
frequency, sum to zero at every coordinate if and only if `P2 = Y2` and `Y5 = P5`. -/
theorem Eq29.PaperFrequency.frequencySum_eq_zero_iff_matches
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (∀ i,
        Eq29.PaperFrequency.T1 freq i +
              Eq29.ClearedFrequency.T2 freq i +
            Eq29.ClearedFrequency.T3 freq i +
          Eq29.ClearedFrequency.T4 freq i = 0) ↔
      freq.P2 = freq.Y2 ∧ freq.Y5 = freq.P5 := by
  have hindicator :
      Eq29.PaperFrequency.indicatorProduct freq =
        if ∀ i,
            Eq29.PaperFrequency.T1 freq i +
                  Eq29.ClearedFrequency.T2 freq i +
                Eq29.ClearedFrequency.T3 freq i +
              Eq29.ClearedFrequency.T4 freq i = 0
          then 1 else 0 := by
    unfold Eq29.PaperFrequency.indicatorProduct
    rw [cleanKIndicatorProduct_eq_if_cleanKCharacterFrequency_eq_zero B hB]
    rw [← eq29Paper_frequency_sum_eq_cleanKCharacterFrequency freq]
  rw [Eq29.PaperFrequency.indicatorProduct_eq_if_matches] at hindicator
  constructor
  · intro hzero
    by_contra hmatches
    rw [ite_eq_right hmatches, ite_eq_left hzero] at hindicator
    norm_num at hindicator
  · intro hmatches
    by_contra hzero
    rw [ite_eq_left hmatches, ite_eq_right hzero] at hindicator
    norm_num at hindicator

end Fourier.NormalForm
end Grassmann.Pseudorandom
