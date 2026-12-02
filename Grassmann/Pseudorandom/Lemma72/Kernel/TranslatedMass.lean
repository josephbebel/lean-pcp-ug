import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.StaticBatch.Orthogonality

/-!
# Lemma 7.2 translated frequency kernel

Expansion of the conditioned M1/M3 squares into the four Fourier frequencies
to which the paper applies its coupled `V₁,V₃` change of variables.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- One M1 guarded Fourier-pair summand before averaging the surviving outer
static batches. -/
noncomputable def MainTheorem.Eq30.translatedFirstPairSummand
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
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
    (roles : MainTheorem.Eq30.TermOneRoles data V)
    (first second : data.source.simultaneousStaticIndex A → V) : ℝ :=
  MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
        fourthStatic roles first *
      MainTheorem.Eq30.firstShiftedCoefficient data hnormal B F
        fourthStatic roles second *
    MainTheorem.Eq30.staticBatchCharacter data B first
      (((((outer, 0), 0), 0), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B second
      (((((outer, 0), 0), 0), 0)) *
    (if MainTheorem.Eq30.staticPDeltaFrequency data first =
        MainTheorem.Eq30.staticPDeltaFrequency data second then 1 else 0) *
    if MainTheorem.Eq30.staticGammaBarFrequency data first =
        MainTheorem.Eq30.staticGammaBarFrequency data second then 1 else 0

/-- One M3 guarded Fourier-pair summand before averaging the surviving outer
static batches. -/
noncomputable def MainTheorem.Eq30.translatedThirdPairSummand
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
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
    (roles : MainTheorem.Eq30.TermOneRoles data V)
    (third fourth : data.source.simultaneousStaticIndex A → V) : ℝ :=
  MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
        fourthStatic roles third *
      MainTheorem.Eq30.thirdShiftedCoefficient data hnormal B F
        fourthStatic roles fourth *
    MainTheorem.Eq30.staticBatchCharacter data B third
      (((((outer, 0), 0), 0), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B fourth
      (((((outer, 0), 0), 0), 0)) *
    (if MainTheorem.Eq30.staticQDeltaFrequency data third =
        MainTheorem.Eq30.staticQDeltaFrequency data fourth then 1 else 0) *
    if MainTheorem.Eq30.staticGammaBarFrequency data third =
        MainTheorem.Eq30.staticGammaBarFrequency data fourth then 1 else 0

/-- The four-frequency translated kernel immediately before the paper's
private-role relabeling and triangular basis-invariance step. -/
noncomputable def MainTheorem.Eq30.translatedFirstThirdFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ := by
  classical
  exact
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      ∑ fourthStatic : Basis26.FourthRow.StaticIndex
          data.source.sharedA2 data.source.finePartition → V,
        ∑ roles : MainTheorem.Eq30.TermOneRoles data V,
          (∑ first : data.source.simultaneousStaticIndex A → V,
            ∑ second : data.source.simultaneousStaticIndex A → V,
              MainTheorem.Eq30.translatedFirstPairSummand
                data hnormal B F outer fourthStatic roles first second) *
          ∑ third : data.source.simultaneousStaticIndex A → V,
            ∑ fourth : data.source.simultaneousStaticIndex A → V,
              MainTheorem.Eq30.translatedThirdPairSummand
                data hnormal B F outer fourthStatic roles third fourth)

/-- Expanding the two conditioned squares and applying finite Fubini produces
the translated four-frequency kernel exactly. -/
theorem MainTheorem.Eq30.conditionedFirstThirdMass_eq_translatedFrequencyMass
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
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.conditionedFirstThirdMass data hnormal B F =
      MainTheorem.Eq30.translatedFirstThirdFrequencyMass
        data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.conditionedFirstThirdMass
    MainTheorem.Eq30.translatedFirstThirdFrequencyMass
  apply congrArg Probability.avg
  funext outer
  apply Finset.sum_congr rfl
  intro fourthStatic _
  apply Finset.sum_congr rfl
  intro roles _
  rw [← MainTheorem.Eq30.firstPairRegroup
    data hnormal B F outer fourthStatic roles]
  rw [← MainTheorem.Eq30.thirdPairRegroup
    data hnormal B F outer fourthStatic roles]
  unfold MainTheorem.Eq30.firstGuardedPairMass
    MainTheorem.Eq30.thirdGuardedPairMass
    MainTheorem.Eq30.translatedFirstPairSummand
    MainTheorem.Eq30.translatedThirdPairSummand
  rfl

end Grassmann.Pseudorandom
