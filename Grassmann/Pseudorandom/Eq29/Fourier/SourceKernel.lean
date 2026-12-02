import Grassmann.Pseudorandom.Eq29.Fourier.Frequency

/-!
# Source tuples for equation (29) as printed

This file places the eleven free blocks of equation (29) of TR18-006, Section 7, with the printed
first frequency (which keeps `S` and `X`), into the source tuples of the four coefficient maps
`K1`–`K4` (`Eq29.PaperFrequency.kSourceFourOfProduct`).  The blocks are recovered from the four
tuples, and for an orthogonal pairing the four dual actions sum to zero
(`Eq29.PaperFrequency.kSourceFourOfProduct_sum_eq_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

namespace Eq29.PaperFrequency

/-- The eleven free blocks of equation (29) as printed, including `S` and `X`. -/
structure Product
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) where
  W1 : Fin sigma1 → V
  Y2 : Fin sigma2 → V
  Z3 : Fin sigma3 → V
  B4 : Fin sigma4 → V
  Y5 : Fin phi5 → V
  T6 : Fin phi6 → V
  S0 : Fin psi7a → V
  Q0 : Fin psi7a → V
  D0pp : Fin d0Right → V
  X1 : Fin delta1 → V
  N1 : Fin delta1 → V
  deriving DecidableEq

/-- The eleven blocks of `Product` as an iterated product type. -/
abbrev ProductTuple
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :=
  (Fin sigma1 → V) ×
    (Fin sigma2 → V) ×
      (Fin sigma3 → V) ×
        (Fin sigma4 → V) ×
          (Fin phi5 → V) ×
            (Fin phi6 → V) ×
              (Fin psi7a → V) ×
                (Fin psi7a → V) ×
                  (Fin d0Right → V) ×
                    (Fin delta1 → V) ×
                      (Fin delta1 → V)

/-- The block record `Product` is equivalent to the iterated product `ProductTuple`. -/
def productEquivTuple
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :
    Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
      ProductTuple V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 where
  toFun freq :=
    (freq.W1, freq.Y2, freq.Z3, freq.B4, freq.Y5, freq.T6, freq.S0, freq.Q0,
      freq.D0pp, freq.X1, freq.N1)
  invFun
    | (W1, Y2, Z3, B4, Y5, T6, S0, Q0, D0pp, X1, N1) =>
        { W1 := W1
          Y2 := Y2
          Z3 := Z3
          B4 := B4
          Y5 := Y5
          T6 := T6
          S0 := S0
          Q0 := Q0
          D0pp := D0pp
          X1 := X1
          N1 := N1 }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    intro freq
    rcases freq with ⟨W1, Y2, Z3, B4, Y5, T6, S0, Q0, D0pp, X1, N1⟩
    rfl

instance instFintypeProduct
    (V : Type*) [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype
      (Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :=
  Fintype.ofEquiv
    (ProductTuple V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1)
    (productEquivTuple V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1).symm

noncomputable instance instFintypeClearedSourceFour
    {V : Type*} [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype
      (Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :=
  by
    unfold Eq29.ClearedSourceFour
    letI : Fintype
        (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → V) :=
      Pi.instFintype
    letI : Fintype
        (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) :=
      Pi.instFintype
    letI : Fintype
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V) :=
      Pi.instFintype
    letI : Fintype
        (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 → V) :=
      Pi.instFintype
    exact instFintypeProd _ _

/-- The equation-(29) frequency record determined by the eleven free blocks: the duplicated
blocks are matched by `P2 := Y2` and `P5 := Y5`. -/
def ofProduct
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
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
  S0 := freq.S0
  D0pp := freq.D0pp
  N1 := freq.N1
  X1 := freq.X1

end Eq29.PaperFrequency

/-- The source tuple of `K1` for the printed first frequency, which carries the translated blocks
`S+Q` and `X+N`. -/
def eq29PaperK1SourceOf
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 →
      V :=
  eq29ClearedK1SourceOf
    { freq with
      Q0 := fun i => freq.S0 i + freq.Q0 i
      N1 := fun i => freq.X1 i + freq.N1 i }

/-- The printed first frequency is the dual action of the cleared `K1` map on the translated
source tuple `eq29PaperK1SourceOf`. -/
theorem Eq29.PaperFrequency.T1_eq_dualFrequencyAction_K1Map
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.PaperFrequency.T1 freq =
      dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
        (eq29PaperK1SourceOf freq) := by
  exact T1_eq_dualFrequencyAction_eq29ClearedK1Map
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    { freq with
      Q0 := fun i => freq.S0 i + freq.Q0 i
      N1 := fun i => freq.X1 i + freq.N1 i }

/-- The four source tuples of `K1`–`K4` determined by the eleven free blocks. -/
def Eq29.PaperFrequency.kSourceFourOfProduct
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1) :
    Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 :=
  let full := Eq29.PaperFrequency.ofProduct freq
  (eq29PaperK1SourceOf full, eq29ClearedK2SourceOf full,
    eq29ClearedK3SourceOf full, eq29ClearedK4SourceOf full)

/-- The eleven free blocks are determined by their four source tuples. -/
theorem Eq29.PaperFrequency.kSourceFourOfProduct_injective
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Function.Injective
      (Eq29.PaperFrequency.kSourceFourOfProduct :
        Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 →
          Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5
            phi6 psi7a d0Right delta1) := by
  intro a b h
  have h1 := congrArg (fun source => source.1) h
  have h2 := congrArg (fun source => source.2.1) h
  have h3 := congrArg (fun source => source.2.2.1) h
  have h4 := congrArg (fun source => source.2.2.2) h
  have hW : a.W1 = b.W1 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y1 i)
  have hY : a.Y2 = b.Y2 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y2 i)
  have hZ : a.Z3 = b.Z3 := by
    funext i
    exact congrFun h2 (eq29ClearedK2_Z3 i)
  have hB : a.B4 = b.B4 := by
    funext i
    exact congrFun h3 (eq29ClearedK3_A4 i)
  have hY5 : a.Y5 = b.Y5 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y5 i)
  have hT : a.T6 = b.T6 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y6 i)
  have hS : a.S0 = b.S0 := by
    funext i
    exact congrFun h3 (eq29ClearedK3_PQ0 i)
  have hQ : a.Q0 = b.Q0 := by
    funext i
    exact congrFun h4 (eq29ClearedK4_Q0 i)
  have hD : a.D0pp = b.D0pp := by
    funext i
    exact congrFun h1 (eq29ClearedK1_P0pp i)
  have hX : a.X1 = b.X1 := by
    funext i
    exact congrFun h3 (eq29ClearedK3_PQ1 i)
  have hN : a.N1 = b.N1 := by
    funext i
    exact congrFun h4 (eq29ClearedK4_N1 i)
  cases a
  cases b
  simp_all

/-- For an orthogonal pairing on `V`, the dual actions of `K1`–`K4` on the four source tuples
of any choice of the eleven free blocks sum to zero at every coordinate. -/
theorem Eq29.PaperFrequency.kSourceFourOfProduct_sum_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1) :
    let source := Eq29.PaperFrequency.kSourceFourOfProduct freq
    ∀ i,
      dualFrequencyAction
            (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) source.1 i +
          dualFrequencyAction
              (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.1 i +
        dualFrequencyAction
              (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.2.1 i +
          dualFrequencyAction
              (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.2.2 i = 0 := by
  let full := Eq29.PaperFrequency.ofProduct freq
  have hzero :=
    (Eq29.PaperFrequency.frequencySum_eq_zero_iff_matches B hB full).2
      (by simp [full, Eq29.PaperFrequency.ofProduct])
  dsimp [Eq29.PaperFrequency.kSourceFourOfProduct]
  rw [← Eq29.PaperFrequency.T1_eq_dualFrequencyAction_K1Map
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 full]
  rw [← T2_eq_dualFrequencyAction_eq29ClearedK2Map
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 full]
  rw [← T3_eq_dualFrequencyAction_eq29ClearedK3Map
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 full]
  rw [← T4_eq_dualFrequencyAction_eq29ClearedK4Map
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 full]
  exact hzero

end Fourier.NormalForm
end Grassmann.Pseudorandom
