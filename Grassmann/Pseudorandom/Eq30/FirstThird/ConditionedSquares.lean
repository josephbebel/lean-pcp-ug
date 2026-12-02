import Grassmann.Pseudorandom.Eq30.FirstThird.Mass
import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierSquare
import Grassmann.Pseudorandom.Eq30.StaticBatch.DeltaCharacter

/-!
# Translated first- and third-row frequencies for equation (30)

This file belongs to the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), which bounds the first term of
equation (30). A choice of the Lemma 7.2 roles (`MainTheorem.Eq30.TermOneRoles`) determines an
equation-(29) frequency and from it the M1 and M3 source frequencies
(`firstThirdSourceFrequencies`). Here `K_s` is the block of live variables on which the factor
`λ_s` of row `M_s` is Fourier-expanded (§7), and the static coordinates are the remaining ones.
Adding the translation contributed by the K4 block and the fourth-row static coordinates gives
the first- and third-row live target frequencies
(`firstTranslatedLiveFrequency`, `thirdTranslatedLiveFrequency`). The file proves that each
translation is the sum of its K4 part and its static part
(`firstResidualFrequencyShift_eq_k4_add_static`, `thirdResidualFrequencyShift_eq_k4_add_static`),
and defines the averaged square `doubleAverageSquare` of a two-parameter amplitude.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The equation-(29) frequency corresponding to a choice of the three Lemma 7.2 roles. -/
noncomputable def MainTheorem.Eq30.paperFrequencyOfTermOneRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :=
  (Eq29.PaperFrequency.productEquivTermOneRoles V
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count).symm roles

/-- The M1 and M3 source frequencies (on the K1 and K3 blocks) determined by the Lemma 7.2
roles. -/
noncomputable def MainTheorem.Eq30.firstThirdSourceFrequencies
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    MainTheorem.Eq30.K1Frequency data V × MainTheorem.Eq30.K3Frequency data V :=
  (Eq29.PaperFrequency.termOneK1SourceOfRoles roles.1 roles.2.1 roles.2.2,
    Eq29.PaperFrequency.termOneK3SourceOfRoles roles.1 roles.2.1 roles.2.2)

/-- The square of a two-parameter amplitude, averaged over both parameters. -/
noncomputable def MainTheorem.Eq30.doubleAverageSquare
    {First Second : Type*} [Fintype First] [Fintype Second]
    (amplitude : First → Second → ℝ) : ℝ :=
  Probability.avg (fun first => Probability.avg (fun second => amplitude first second ^ 2))

/-- Pointwise equal amplitudes have the same averaged square. -/
theorem MainTheorem.Eq30.doubleAverageSquare_congr
    {First Second : Type*} [Fintype First] [Fintype Second]
    (first second : First → Second → ℝ)
    (h : ∀ x y, first x y = second x y) :
    MainTheorem.Eq30.doubleAverageSquare first =
      MainTheorem.Eq30.doubleAverageSquare second := by
  unfold MainTheorem.Eq30.doubleAverageSquare
  apply congrArg Probability.avg
  funext x
  apply congrArg Probability.avg
  funext y
  rw [h]

/-- The dual frequency action of a map out of a sum `Left ⊕ Right` is additive over the two
sides: acting on `Sum.elim left right` equals the sum of the actions on `Sum.elim left 0` and
`Sum.elim 0 right`. -/
theorem MainTheorem.Eq30.dualFrequencyAction_sum_elim
    {Left Right Target : Type*} {V : Type v}
    [Fintype Left] [DecidableEq Left] [Fintype Right] [DecidableEq Right]
    [Fintype Target] [AddCommMonoid V] [Module F2 V]
    (shift : ((Left ⊕ Right → F2) →ₗ[F2] (Target → F2)))
    (left : Left → V) (right : Right → V) :
    dualFrequencyAction shift (Sum.elim left right) =
      dualFrequencyAction shift (Sum.elim left (0 : Right → V)) +
        dualFrequencyAction shift (Sum.elim (0 : Left → V) right) := by
  classical
  have hsplit :
      Sum.elim left right =
        Sum.elim left (0 : Right → V) + Sum.elim (0 : Left → V) right := by
    funext source
    cases source <;> simp
  calc
    dualFrequencyAction shift (Sum.elim left right) =
        dualFrequencyAction shift
          (Sum.elim left (0 : Right → V) +
            Sum.elim (0 : Left → V) right) :=
      congrArg (dualFrequencyAction shift) hsplit
    _ = _ := by
      funext target
      exact congrFun
        (dualFrequencyAction_add shift
          (Sum.elim left (0 : Right → V))
          (Sum.elim (0 : Left → V) right))
        target

/-- The first-row residual translation written as a sum of its K4 part and its fourth-row static
part. -/
noncomputable def MainTheorem.Eq30.firstResidualSplitShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.K1Frequency data V := by
  classical
  let full := (Eq29.PaperFrequency.kSourceFourOfProduct paper, static)
  exact
    dualFrequencyAction
        (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
        (Sum.elim full.1.2.2.2 0) +
      dualFrequencyAction
        (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
        (Sum.elim 0 full.2)

/-- The third-row residual translation written as a sum of its K4 part and its fourth-row static
part. -/
noncomputable def MainTheorem.Eq30.thirdResidualSplitShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.K3Frequency data V := by
  classical
  let full := (Eq29.PaperFrequency.kSourceFourOfProduct paper, static)
  exact
    dualFrequencyAction
        (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
        (Sum.elim full.1.2.2.2 0) +
      dualFrequencyAction
        (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
        (Sum.elim 0 full.2)

/-- The first-row residual translation equals `firstResidualSplitShift`, the sum of its K4 and
fourth-row static parts. -/
theorem MainTheorem.Eq30.firstResidualFrequencyShift_eq_k4_add_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.firstResidualFrequencyShift data hnormal static paper =
      MainTheorem.Eq30.firstResidualSplitShift data hnormal static paper := by
  classical
  unfold MainTheorem.Eq30.firstResidualFrequencyShift
    MainTheorem.Eq30.firstResidualSplitShift Eq29.fullFourthFrequency
  rw [MainTheorem.Eq30.dualFrequencyAction_sum_elim]
  dsimp only
  apply congrArg₂ (· + ·)
  · congr 1
  · congr 1

/-- The third-row residual translation equals `thirdResidualSplitShift`, the sum of its K4 and
fourth-row static parts. -/
theorem MainTheorem.Eq30.thirdResidualFrequencyShift_eq_k4_add_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.thirdResidualFrequencyShift data hnormal static paper =
      MainTheorem.Eq30.thirdResidualSplitShift data hnormal static paper := by
  classical
  unfold MainTheorem.Eq30.thirdResidualFrequencyShift
    MainTheorem.Eq30.thirdResidualSplitShift Eq29.fullFourthFrequency
  rw [MainTheorem.Eq30.dualFrequencyAction_sum_elim]
  dsimp only
  apply congrArg₂ (· + ·)
  · congr 1
  · congr 1

/-- The static assignment of the translated M1 amplitude: the given outer, `GammaBar` (`u_{Γ̄}`)
and Delta values, with the Delta values in the first (`p_{Δ[2:m]}`) Delta batch and zero `Psi7b`
(`z_{Ψ₇b}`) and second Delta batch. -/
def MainTheorem.Eq30.firstTranslatedStaticAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBar 0 delta 0

/-- The static assignment of the translated M3 amplitude: the given outer, `GammaBar` and Delta
values, with the Delta values in the second (`q_{Δ[2:m]}`) Delta batch and zero `Psi7b` and
first Delta batch. -/
def MainTheorem.Eq30.thirdTranslatedStaticAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBar 0 0 delta

/-- The first-row live target frequency: the image under the K1 map of the M1 source frequency
translated by the K4 and fourth-row static frequency. -/
noncomputable def MainTheorem.Eq30.firstTranslatedLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction (Basis26.FirstRow.k1Map data)
    ((MainTheorem.Eq30.firstThirdSourceFrequencies data roles).1 +
      MainTheorem.Eq30.firstResidualFrequencyShift data hnormal fourthStatic
        (MainTheorem.Eq30.paperFrequencyOfTermOneRoles data roles))

/-- The third-row live target frequency: the image under the K3 map of the M3 source frequency
translated by the K4 and fourth-row static frequency. -/
noncomputable def MainTheorem.Eq30.thirdTranslatedLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction (Basis26.ThirdRow.k3Map data)
    ((MainTheorem.Eq30.firstThirdSourceFrequencies data roles).2 +
      MainTheorem.Eq30.thirdResidualFrequencyShift data hnormal fourthStatic
        (MainTheorem.Eq30.paperFrequencyOfTermOneRoles data roles))

end Grassmann.Pseudorandom
