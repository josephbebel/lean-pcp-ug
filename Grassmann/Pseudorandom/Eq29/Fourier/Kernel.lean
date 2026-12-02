import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap
import Grassmann.Pseudorandom.Eq30.IndicatorReshape.TermOnePointwiseDomination

/-!
# Zero-frequency kernel of equation (29)

In Section 7 of Khot–Minzer–Safra (ECCC TR18-006), equation (29) sums over four source tuples
whose frequencies under the cleaned coefficient maps `eq29ClearedK1Map`, …, `eq29ClearedK4Map`
add up to zero. This file characterizes that zero-sum condition by the forced relations
`P2 = Y2`, `Y5 = P5`, `S0 = 0`, `X1 = 0` (`Eq29.ClearedFrequency.frequencySum_eq_zero_iff_forced`),
and shows that the map `kSourceFourOfForcedProduct` from the free blocks to source tuples is
injective and lands in the zero-sum kernel.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- The four cleared equation-(29) frequencies sum to zero at every coordinate if and only if
the duplicated blocks agree (`P2 = Y2`, `Y5 = P5`) and the unpaired blocks vanish (`S0 = 0`,
`X1 = 0`). -/
theorem Eq29.ClearedFrequency.frequencySum_eq_zero_iff_forced
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (∀ i,
        Eq29.ClearedFrequency.T1 freq i +
              Eq29.ClearedFrequency.T2 freq i +
            Eq29.ClearedFrequency.T3 freq i +
          Eq29.ClearedFrequency.T4 freq i = 0) ↔
      freq.P2 = freq.Y2 ∧ freq.Y5 = freq.P5 ∧ freq.S0 = 0 ∧ freq.X1 = 0 := by
  have hindicator :
      Eq29.ClearedFrequency.indicatorProduct freq =
        if ∀ i,
            Eq29.ClearedFrequency.T1 freq i +
                  Eq29.ClearedFrequency.T2 freq i +
                Eq29.ClearedFrequency.T3 freq i +
              Eq29.ClearedFrequency.T4 freq i = 0
          then 1 else 0 := by
    unfold Eq29.ClearedFrequency.indicatorProduct
    rw [cleanKIndicatorProduct_eq_if_cleanKCharacterFrequency_eq_zero B hB]
    rw [← eq29Cleared_frequency_sum_eq_cleanKCharacterFrequency
      freq.W1 freq.P2 freq.Y2 freq.Z3 freq.B4 freq.Y5 freq.P5 freq.T6
      freq.Q0 freq.S0 freq.D0pp freq.N1 freq.X1]
    rfl
  rw [Eq29.ClearedFrequency.indicatorProduct_eq_if_forced] at hindicator
  constructor
  · intro hzero
    by_contra hforced
    rw [ite_eq_right hforced, ite_eq_left hzero] at hindicator
    norm_num at hindicator
  · intro hforced
    by_contra hzero
    rw [ite_eq_left hforced, ite_eq_right hzero] at hindicator
    norm_num at hindicator

/-- The product of the four source spaces of the cleared equation-(29) maps, in the paper's
order `(K1, K2, K3, K4)`. -/
abbrev Eq29.ClearedSourceFour
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :=
  (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V) ×
    (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) ×
      (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) ×
        (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a delta1 → V)

/-- The four source tuples of the frequency `ofForcedProduct freq`, built from the nine free
blocks `freq` by filling in the forced relations. -/
def Eq29.ClearedFrequency.kSourceFourOfForcedProduct
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 :=
  let full := Eq29.ClearedFrequency.ofForcedProduct freq
  (eq29ClearedK1SourceOf full, eq29ClearedK2SourceOf full,
    eq29ClearedK3SourceOf full, eq29ClearedK4SourceOf full)

/-- The nine free equation-(29) blocks are recovered uniquely from their four
cleared source tuples.  Seven are read from `K1`, with `Z3` read from `K2` and
`B4` from `K3`. -/
theorem Eq29.ClearedFrequency.kSourceFourOfForcedProduct_injective
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Function.Injective
      (Eq29.ClearedFrequency.kSourceFourOfForcedProduct :
        Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a d0Right delta1 →
          Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5
            phi6 psi7a d0Right delta1) := by
  intro a b h
  have h1 := congrArg (fun source => source.1) h
  have h2 := congrArg (fun source => source.2.1) h
  have h3 := congrArg (fun source => source.2.2.1) h
  have hW : a.W1 = b.W1 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y1 i)
  have hY : a.Y2 = b.Y2 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y2 i)
  have hZ : a.Z3 = b.Z3 := by
    funext i
    exact congrFun h2 (eq29ClearedK2_Z3 i)
  have hB4 : a.B4 = b.B4 := by
    funext i
    exact congrFun h3 (eq29ClearedK3_A4 i)
  have hY5 : a.Y5 = b.Y5 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y5 i)
  have hT : a.T6 = b.T6 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_Y6 i)
  have hQ : a.Q0 = b.Q0 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_P0 i)
  have hD : a.D0pp = b.D0pp := by
    funext i
    exact congrFun h1 (eq29ClearedK1_P0pp i)
  have hN : a.N1 = b.N1 := by
    funext i
    exact congrFun h1 (eq29ClearedK1_P1 i)
  cases a
  cases b
  simp_all

/-- Every source tuple `kSourceFourOfForcedProduct freq` lies in the zero-sum kernel of the four
cleared coefficient maps. This is one direction of the parametrization of the equation-(29)
kernel. -/
theorem Eq29.ClearedFrequency.kSourceFourOfForcedProduct_sum_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency.ForcedProduct V sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1) :
    let source := Eq29.ClearedFrequency.kSourceFourOfForcedProduct freq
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
  let full := Eq29.ClearedFrequency.ofForcedProduct freq
  have hzero :=
    (Eq29.ClearedFrequency.frequencySum_eq_zero_iff_forced B hB full).2
      (by simp [full, Eq29.ClearedFrequency.ofForcedProduct])
  dsimp [Eq29.ClearedFrequency.kSourceFourOfForcedProduct]
  rw [← T1_eq_dualFrequencyAction_eq29ClearedK1Map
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
