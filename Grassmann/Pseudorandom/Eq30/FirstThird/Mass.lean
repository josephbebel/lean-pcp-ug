import Grassmann.Pseudorandom.Eq30.GammaCauchy
import Grassmann.Pseudorandom.Eq30.ResidualTranslation
import Grassmann.Pseudorandom.Eq30.SourceRoles

/-!
# The M1/M3 mass of equation (30) in Lemma 7.2 roles

This file defines the M1/M3 square mass of equation (30) in Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), the quantity bounded in
Lemma 7.2. The eleven equation-(29) frequency blocks are grouped into the shared, private-left
and residual roles of Lemma 7.2 (`MainTheorem.Eq30.TermOneRoles`), and the mass is
`MainTheorem.Eq30.firstThirdRoleMass`. The file also shows, by finite Fubini, that the product
of the separate M1 and M3 Delta averages equals one average over independent pairs of Delta
assignments (`firstThirdSeparatedMass_eq_deltaPairMass`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The paper's Lemma 7.2 decomposition of the eleven equation-(29) frequency
blocks into shared `(W,Y,D)`, private M1, and residual M3 roles. -/
abbrev MainTheorem.Eq30.TermOneRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedFrequency.TermOneShared V data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.a7ComplementCount ×
    Eq29.ClearedFrequency.TermOneLeft V data.source.a7Rank
        data.source.delta1Count data.source.sharedA2.n5 data.source.sharedA2.n6 ×
      Eq29.PaperFrequency.TermOneResidual V data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.a7Rank data.source.delta1Count

/-- The average of `first x * third y` over independent `x, y` in the same finite type. -/
noncomputable def MainTheorem.Eq30.independentPairProductAvg
    {Delta : Type*} [Fintype Delta] (first third : Delta → ℝ) : ℝ :=
  Probability.avg (fun pair : Delta × Delta => first pair.1 * third pair.2)

/-- Finite Fubini: the product of the averages of `first` and `third` is their
independent-pair product average. -/
theorem MainTheorem.Eq30.avg_mul_avg_eq_independentPairProductAvg
    {Delta : Type*} [Fintype Delta] [Nonempty Delta]
    (first third : Delta → ℝ) :
    Probability.avg first * Probability.avg third =
      MainTheorem.Eq30.independentPairProductAvg first third := by
  unfold MainTheorem.Eq30.independentPairProductAvg
  calc
    Probability.avg first * Probability.avg third =
        Probability.avg (fun deltaP => Probability.avg (fun deltaQ => first deltaP * third deltaQ)) :=
      (avg_avg_mul_separable first third).symm
    _ = Probability.avg (fun pair : Delta × Delta => first pair.1 * third pair.2) :=
      (Probability.avg_prod_eq_avg_avg
        (f := fun deltaP deltaQ => first deltaP * third deltaQ)).symm

/-- The joint M1/M3 square mass over the two private-Delta assignments, for fixed outer and
`GammaBar` values and fixed K1 and K3 frequencies. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.firstThirdDeltaPairMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (firstFrequency : MainTheorem.Eq30.K1Frequency data V)
    (thirdFrequency : MainTheorem.Eq30.K3Frequency data V) : ℝ :=
  MainTheorem.Eq30.independentPairProductAvg
    (MainTheorem.Eq30.firstDeltaFiberSquare
      data B F rows outer gammaBarValues firstFrequency)
    (MainTheorem.Eq30.thirdDeltaFiberSquare
      data hnormal B F rows outer gammaBarValues thirdFrequency)

/-- The product of the separated M1 and M3 square averages at one source. -/
noncomputable def MainTheorem.Eq30.firstThirdSeparatedMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (firstFrequency : MainTheorem.Eq30.K1Frequency data V)
    (thirdFrequency : MainTheorem.Eq30.K3Frequency data V) : ℝ :=
  Probability.avg (MainTheorem.Eq30.firstDeltaFiberSquare
      data B F rows outer gammaBarValues firstFrequency) *
    Probability.avg (MainTheorem.Eq30.thirdDeltaFiberSquare
      data hnormal B F rows outer gammaBarValues thirdFrequency)

/-- Finite Fubini: the product of the separate M1 and M3 Delta square averages equals the joint
Delta-pair mass. -/
theorem MainTheorem.Eq30.firstThirdSeparatedMass_eq_deltaPairMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (firstFrequency : MainTheorem.Eq30.K1Frequency data V)
    (thirdFrequency : MainTheorem.Eq30.K3Frequency data V) :
    MainTheorem.Eq30.firstThirdSeparatedMass
        data hnormal B F rows outer gammaBarValues firstFrequency thirdFrequency =
      MainTheorem.Eq30.firstThirdDeltaPairMass
        data hnormal B F rows outer gammaBarValues firstFrequency thirdFrequency := by
  unfold MainTheorem.Eq30.firstThirdSeparatedMass
  unfold MainTheorem.Eq30.firstThirdDeltaPairMass
  exact MainTheorem.Eq30.avg_mul_avg_eq_independentPairProductAvg _ _

/-- The M1/M3 mass of equation (30) in Lemma 7.2 role coordinates: the average over the outer
static values of the sum over roles of the product of two square masses. The first is the
average, over `GammaBar` and Delta values, of the squared first-row source fiber at the K1 image
of the role's K1 frequency; the second is the same for the third row and K3. Each row keeps its
own `GammaBar` average, and no fourth-row static frequency appears: in equation (30) the
`Psi7b`, private-Delta and `GammaBar` Cauchy–Schwarz steps have already removed the outer sigma
translations. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.firstThirdRoleMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ roles : MainTheorem.Eq30.TermOneRoles data V,
      let paper :=
        (Eq29.PaperFrequency.productEquivTermOneRoles V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count).symm roles
      let source := Eq29.PaperFrequency.kSourceFourOfProduct paper
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRowSourceFiber data B F
                (data.paperRows hnormal) 0
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 delta 0)
                (dualFrequencyAction
                  (Basis26.FirstRow.k1Map data) source.1) ^ 2)) *
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRowSourceFiber data B F
                (data.paperRows hnormal) 2
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 delta)
                (dualFrequencyAction
                  (Basis26.ThirdRow.k3Map data) source.2.2.1) ^ 2)))

end Grassmann.Pseudorandom
