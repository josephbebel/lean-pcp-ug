import Grassmann.Pseudorandom.Eq30.StaticBatch.RowSquares

/-!
# Static character orthogonality in equation (30)

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). In equation (30) the squared source fibers of the first
and third rows `M1` and `M3` of the four-row correlation are expanded as partial Fourier sums over
the static coordinates. This file averages these squares over the shared `GammaBar` coordinates and
over the private `Delta` coordinates of the row (the `P`-block for `M1`, the `Q`-block for `M3`).
Character orthogonality turns each average into a pair sum over frequencies restricted to pairs
with equal `GammaBar` and `Delta` components (`firstStaticAverages`, `thirdStaticAverages`), and
these guarded pair sums regroup into sums of squares over the joint frequency fibers
(`firstPairRegroup`, `thirdPairRegroup`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Finite Fubini: an outer average over `Gamma` moves inside a `Delta` average and two finite
sums. -/
theorem avg_gamma_inside_two_sums
    {Gamma Delta First Second : Type*}
    [Fintype Gamma] [Fintype Delta] [Fintype First] [Fintype Second]
    [Nonempty Gamma] [Nonempty Delta]
    (f : Gamma → Delta → First → Second → ℝ) :
    Probability.avg (fun gamma =>
      Probability.avg (fun delta => ∑ first, ∑ second, f gamma delta first second)) =
      Probability.avg (fun delta =>
        ∑ first, ∑ second, Probability.avg (fun gamma => f gamma delta first second)) := by
  rw [Probability.avg_avg_comm]
  simp_rw [Probability.avg_sum_comm]

/-- Expanding the square of a finite sum gives its ordered pair sum. -/
theorem sum_sq_eq_two_sums
    {Frequency : Type*} [Fintype Frequency] (f : Frequency → ℝ) :
    (∑ frequency, f frequency) ^ 2 =
      ∑ first, ∑ second, f first * f second := by
  rw [pow_two, Finset.sum_mul_sum]

/-- Finite Fubini moves an average inside two nested sums. -/
theorem avg_inside_two_sums
    {Delta First Second : Type*}
    [Fintype Delta] [Fintype First] [Fintype Second]
    (f : Delta → First → Second → ℝ) :
    Probability.avg (fun delta => ∑ first, ∑ second, f delta first second) =
      ∑ first, ∑ second, Probability.avg (fun delta => f delta first second) := by
  simp_rw [Probability.avg_sum_comm]

/-- Two character guards regroup a signed pair sum into squares on their
joint frequency fibers. -/
theorem sum_guardedCharacterPairs_eq_fiberSquares
    {Frequency First Second : Type*}
    [Fintype Frequency] [Fintype First] [Fintype Second]
    [DecidableEq First] [DecidableEq Second]
    (coefficient character : Frequency → ℝ)
    (first : Frequency → First) (second : Frequency → Second) :
    (∑ x, ∑ y,
        coefficient x * coefficient y * character x * character y *
          (if first x = first y then 1 else 0) *
          (if second x = second y then 1 else 0)) =
      ∑ key : First × Second,
        (∑ x, coefficient x * character x *
          (if (first x, second x) = key then 1 else 0)) ^ 2 := by
  classical
  let weight : Frequency → ℝ := fun x => coefficient x * character x
  have regroup := sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
    weight weight (fun x => (first x, second x))
      (fun x => (first x, second x))
  calc
    (∑ x, ∑ y,
        coefficient x * coefficient y * character x * character y *
          (if first x = first y then 1 else 0) *
          (if second x = second y then 1 else 0)) =
        ∑ x, ∑ y, weight x * weight y *
          (if (first x, second x) = (first y, second y) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            by_cases hfirst : first x = first y <;>
              by_cases hsecond : second x = second y <;>
                simp [weight, hfirst, hsecond]; ring
    _ = ∑ key : First × Second,
          (∑ x, weight x *
            (if (first x, second x) = key then 1 else 0)) ^ 2 := by
          rw [regroup]
          apply Finset.sum_congr rfl
          intro key _
          rw [pow_two]
    _ = _ := by
          rfl

/-- The `M1` guarded pair mass: the double sum over static frequencies `x, y` of the products of
the shifted `M1` coefficients and static characters at `x` and `y`, restricted to pairs with equal
`P`-`Delta` and `GammaBar` frequency components. -/
noncomputable def MainTheorem.Eq30.firstGuardedPairMass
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
  ∑ x, ∑ y,
    MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
          fourthStatic roles x *
        MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
          fourthStatic roles y *
      MainTheorem.Eq30.staticBatchCharacter data B x (((((outer, 0), 0), 0), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B y (((((outer, 0), 0), 0), 0)) *
    (if MainTheorem.Eq30.staticPDeltaFrequency data x =
        MainTheorem.Eq30.staticPDeltaFrequency data y then 1 else 0) *
    if MainTheorem.Eq30.staticGammaBarFrequency data x =
        MainTheorem.Eq30.staticGammaBarFrequency data y then 1 else 0

/-- The `M3` guarded pair mass: the double sum over static frequencies `x, y` of the products of
the shifted `M3` coefficients and static characters at `x` and `y`, restricted to pairs with equal
`Q`-`Delta` and `GammaBar` frequency components. -/
noncomputable def MainTheorem.Eq30.thirdGuardedPairMass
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
  ∑ x, ∑ y,
    MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
          fourthStatic roles x *
        MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
          fourthStatic roles y *
      MainTheorem.Eq30.staticBatchCharacter data B x (((((outer, 0), 0), 0), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B y (((((outer, 0), 0), 0), 0)) *
    (if MainTheorem.Eq30.staticQDeltaFrequency data x =
        MainTheorem.Eq30.staticQDeltaFrequency data y then 1 else 0) *
    if MainTheorem.Eq30.staticGammaBarFrequency data x =
        MainTheorem.Eq30.staticGammaBarFrequency data y then 1 else 0

/-- For an orthogonal pairing `B`, averaging the `M1` static Fourier square over `GammaBar` and the
`P`-`Delta` coordinates gives `firstGuardedPairMass`. -/
theorem MainTheorem.Eq30.firstStaticAverages
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.firstForm18StaticSquare data hnormal B F
        outer fourthStatic roles =
      MainTheorem.Eq30.firstGuardedPairMass data hnormal B F
        outer fourthStatic roles := by
  classical
  unfold MainTheorem.Eq30.firstForm18StaticSquare
    MainTheorem.Eq30.firstGuardedPairMass
    MainTheorem.Eq30.doubleAverageSquare
  simp_rw [sum_sq_eq_two_sums]
  unfold MainTheorem.Eq30.firstTranslatedStaticAssignment
  simp_rw [avg_gamma_inside_two_sums]
  simp_rw [MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar data B hB]
  simp_rw [avg_inside_two_sums]
  simp_rw [MainTheorem.Eq30.avg_withoutGamma_pDelta_pair data B hB]

/-- For an orthogonal pairing `B`, averaging the `M3` static Fourier square over `GammaBar` and the
`Q`-`Delta` coordinates gives `thirdGuardedPairMass`. -/
theorem MainTheorem.Eq30.thirdStaticAverages
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.thirdForm18StaticSquare data hnormal B F
        outer fourthStatic roles =
      MainTheorem.Eq30.thirdGuardedPairMass data hnormal B F
        outer fourthStatic roles := by
  classical
  unfold MainTheorem.Eq30.thirdForm18StaticSquare
    MainTheorem.Eq30.thirdGuardedPairMass
    MainTheorem.Eq30.doubleAverageSquare
  simp_rw [sum_sq_eq_two_sums]
  unfold MainTheorem.Eq30.thirdTranslatedStaticAssignment
  simp_rw [avg_gamma_inside_two_sums]
  simp_rw [MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar data B hB]
  simp_rw [avg_inside_two_sums]
  simp_rw [MainTheorem.Eq30.avg_withoutGamma_qDelta_pair data B hB]

/-- The `M1` guarded pair mass equals `conditionedFirstSquare`, the sum of squares of the `M1`
coefficient sums over the joint (`P`-`Delta`, `GammaBar`) frequency fibers. -/
theorem MainTheorem.Eq30.firstPairRegroup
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
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.firstGuardedPairMass data hnormal B F
        outer fourthStatic roles =
      MainTheorem.Eq30.conditionedFirstSquare data hnormal B F
        outer fourthStatic roles := by
  classical
  unfold MainTheorem.Eq30.firstGuardedPairMass
  rw [sum_guardedCharacterPairs_eq_fiberSquares]
  unfold MainTheorem.Eq30.conditionedFirstSquare
  rfl

/-- The `M3` guarded pair mass equals `conditionedThirdSquare`, the sum of squares of the `M3`
coefficient sums over the joint (`Q`-`Delta`, `GammaBar`) frequency fibers. -/
theorem MainTheorem.Eq30.thirdPairRegroup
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
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.thirdGuardedPairMass data hnormal B F
        outer fourthStatic roles =
      MainTheorem.Eq30.conditionedThirdSquare data hnormal B F
        outer fourthStatic roles := by
  classical
  unfold MainTheorem.Eq30.thirdGuardedPairMass
  rw [sum_guardedCharacterPairs_eq_fiberSquares]
  unfold MainTheorem.Eq30.conditionedThirdSquare
  rfl

end Grassmann.Pseudorandom
