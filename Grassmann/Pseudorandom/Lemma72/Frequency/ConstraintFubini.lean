import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FirstThird.ShearMass

/-!
# Lemma 7.2 physical-constraint Fubini

The outer and two GammaBar averages in the first/third factor are independent
of the physical four-source zero constraint. This file moves those averages
inside the constrained source sum before the Fourier squares are expanded.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The three static averages commute with the physical four-source
constraint sum. -/
theorem MainTheorem.Eq30.avg_physicalConstraintSum_comm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (weight : MainTheorem.Eq30.StaticOuter data V →
      MainTheorem.Eq30.StaticGammaBar data V →
      MainTheorem.Eq30.StaticGammaBar data V →
      MainTheorem.Eq30.SourceTuple data V → ℝ) :
    Probability.avg (fun outer =>
      Probability.avg (fun firstGamma =>
        Probability.avg (fun thirdGamma =>
          data.source.physicalConstraintSum A hnormal data.hUsup
            (weight outer firstGamma thirdGamma)))) =
      data.source.physicalConstraintSum A hnormal data.hUsup
        (fun source => Probability.avg (fun outer =>
          Probability.avg (fun firstGamma =>
            Probability.avg (fun thirdGamma =>
              weight outer firstGamma thirdGamma source)))) := by
  unfold Basis26.Source.physicalConstraintSum
  simp_rw [Probability.avg_sum_comm, avg_mul_right]

/-- A reindexed physical constraint sum in the paper's
shared/private/residual role coordinates, retaining the fourth-static
frequency outside. -/
noncomputable def MainTheorem.Eq30.termOneRoleConstraintSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (weight : MainTheorem.Eq30.SourceTuple data V → ℝ) : ℝ := by
  classical
  exact ∑ static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V,
    ∑ roles : MainTheorem.Eq30.TermOneRoles data V,
      weight
        (MainTheorem.Eq30.translatedSource data hnormal static
          ((Eq29.PaperFrequency.productEquivTermOneRoles V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count).symm roles))

/-- The Equation-(29) paper product in a reindexed physical constraint sum is
exactly the shared/private/residual `TermOneRoles` carrier. -/
theorem MainTheorem.Eq30.paperConstraintSum_eq_termOneRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (weight : MainTheorem.Eq30.SourceTuple data V → ℝ) :
    data.source.paperReindexedConstraintSum A hnormal data.hUsup weight =
      MainTheorem.Eq30.termOneRoleConstraintSum
        data hnormal weight := by
  classical
  unfold Basis26.Source.paperReindexedConstraintSum
    MainTheorem.Eq30.termOneRoleConstraintSum
  apply Finset.sum_congr rfl
  intro static _
  unfold MainTheorem.Eq30.translatedSource
  rw [← Equiv.sum_comp
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)]
  simp

end Grassmann.Pseudorandom
