import Grassmann.Pseudorandom.Eq30.FirstThird.ConditionedSquares

/-!
# Conditioned M1/M3 square mass in equation (30)

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), in the bound of `Term₁` (Lemma 7.2), which pairs
`M₁` with `M₃`. This file defines the shifted M1 and M3 Fourier coefficients, the two
character-conditioned squares of Lemma 7.2 built from them, and the resulting M1/M3 square mass
`conditionedFirstThirdMass`. The `M₁` square is conditioned on its frequencies on the `P`-Delta
batch `p_{Δ[2:m]}` and the GammaBar batch `u_{Γ̄}`, the `M₃` square on the `Q`-Delta batch
`q_{Δ[2:m]}` and GammaBar.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The M1 Fourier coefficient at a shifted frequency: the Fourier coefficient of the first
common-ambient factor at the frequency whose static part is `staticFrequency` and whose live part
is the `K1`-translated live frequency `firstTranslatedLiveFrequency data hnormal fourthStatic
roles`, transported to form-(18) coordinates. -/
noncomputable def MainTheorem.Eq30.firstShiftedCoefficient
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V)
    (staticFrequency : data.source.simultaneousStaticIndex A → V) : ℝ :=
  fourierCoeff B
      (CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 0)
      (dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
        (Sum.elim staticFrequency
          (MainTheorem.Eq30.firstTranslatedLiveFrequency data hnormal
            fourthStatic roles)))

/-- The M3 Fourier coefficient at a shifted frequency: as `firstShiftedCoefficient`, for the third
common-ambient factor and the `K3`-translated live frequency
`thirdTranslatedLiveFrequency data hnormal fourthStatic roles`. -/
noncomputable def MainTheorem.Eq30.thirdShiftedCoefficient
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V)
    (staticFrequency : data.source.simultaneousStaticIndex A → V) : ℝ :=
  fourierCoeff B
      (CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 2)
      (dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
        (Sum.elim staticFrequency
          (MainTheorem.Eq30.thirdTranslatedLiveFrequency data hnormal
            fourthStatic roles)))

/-- The M1 Fourier square conditioned on its `P`-Delta and GammaBar frequencies: the sum over
`key` of the square of the sum, over static frequencies whose (`P`-Delta, GammaBar) frequency
equals `key`, of the shifted M1 coefficient times the static character of the outer assignment. -/
noncomputable def MainTheorem.Eq30.conditionedFirstSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) : ℝ :=
  ∑ key : MainTheorem.Eq30.StaticDelta data V ×
      MainTheorem.Eq30.StaticGammaBar data V,
    (∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
      MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
          fourthStatic roles staticFrequency *
        MainTheorem.Eq30.staticBatchCharacter data B staticFrequency
          (((((outer, 0), 0), 0), 0)) *
        if (MainTheorem.Eq30.staticPDeltaFrequency data staticFrequency,
            MainTheorem.Eq30.staticGammaBarFrequency data staticFrequency) = key
          then 1 else 0) ^ 2

/-- The M3 Fourier square conditioned on its `Q`-Delta and GammaBar frequencies, defined as
`conditionedFirstSquare` with the shifted M3 coefficient. -/
noncomputable def MainTheorem.Eq30.conditionedThirdSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) : ℝ :=
  ∑ key : MainTheorem.Eq30.StaticDelta data V ×
      MainTheorem.Eq30.StaticGammaBar data V,
    (∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
      MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
          fourthStatic roles staticFrequency *
        MainTheorem.Eq30.staticBatchCharacter data B staticFrequency
          (((((outer, 0), 0), 0), 0)) *
        if (MainTheorem.Eq30.staticQDeltaFrequency data staticFrequency,
            MainTheorem.Eq30.staticGammaBarFrequency data staticFrequency) = key
          then 1 else 0) ^ 2

/-- The M1/M3 square mass of Lemma 7.2 after orthogonality: the average over the outer static
assignment of the sum, over the fourth static frequency and the roles, of the product of the
conditioned M1 and M3 squares. -/
noncomputable def MainTheorem.Eq30.conditionedFirstThirdMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ fourthStatic : Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition → V,
      ∑ roles : MainTheorem.Eq30.TermOneRoles data V,
        MainTheorem.Eq30.conditionedFirstSquare data hnormal B F
            outer fourthStatic roles *
          MainTheorem.Eq30.conditionedThirdSquare data hnormal B F
            outer fourthStatic roles)

end Grassmann.Pseudorandom
