import Grassmann.Pseudorandom.Eq30.Diagonal.SignedPaperReindex
import Grassmann.Pseudorandom.Eq30.ResidualTranslation
import Grassmann.Pseudorandom.Eq30.Roles

/-!
# Role reindexing of the signed equation-(29) sum

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The sum over the eleven equation-(29) frequency
blocks is reindexed by three roles: the frequency shared by the factors M1 and M3, the private M1
frequency, and the residual M3 frequency (`signedPaperSum_eq_termOneRoles`). The fourth static
frequency remains inside the signed amplitude. In these coordinates the translated M1 source does
not depend on the residual role and the translated M3 source does not depend on the private M1
role (`translatedTermOneSources`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The signed sum over the eleven equation-(29) blocks equals the iterated sum over the three
frequency roles used by Lemma 7.2 (shared, left, residual). The `S,Q` and `X,N` triangular
changes of variables are the equivalence `productEquivTermOneRoles`. -/
theorem MainTheorem.Eq30.signedPaperSum_eq_termOneRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    (∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      MainTheorem.Eq30.signedPaperFrequencyAmplitude
        data hnormal B F rows static paper) =
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.a7ComplementCount,
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.source.a7Rank data.source.delta1Count
            data.source.sharedA2.n5 data.source.sharedA2.n6,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count,
            MainTheorem.Eq30.signedPaperFrequencyAmplitude
              data hnormal B F rows static
                ((Eq29.PaperFrequency.productEquivTermOneRoles V
                  data.source.sharedA2.n1 data.source.sharedA2.n2
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.sharedA2.n5 data.source.sharedA2.n6
                  data.source.a7Rank data.source.a7ComplementCount
                  data.source.delta1Count).symm
                    (shared, left, residual)) := by
  classical
  rw [← Equiv.sum_comp
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro shared _
  rw [Fintype.sum_prod_type]

/-- In the role coordinates `(shared, left, residual)`, the translated source frequency differs
from the role-defined one only by the retained fourth-frequency shift: the first (M1) source equals
`termOneK1SourceOfRoles shared left r' + firstResidualFrequencyShift` for every residual `r'`, and
the third (M3) source equals `termOneK3SourceOfRoles shared l' residual +
thirdResidualFrequencyShift` for every left role `l'`. So the M1 source is independent of the
residual role, and the M3 source is independent of the private M1 role. -/
theorem MainTheorem.Eq30.translatedTermOneSources
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count) :
    let paper :=
      (Eq29.PaperFrequency.productEquivTermOneRoles V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count).symm (shared, left, residual)
    let source := MainTheorem.Eq30.translatedSource data hnormal static paper
    (∀ otherResidual : Eq29.PaperFrequency.TermOneResidual V
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.a7Rank data.source.delta1Count,
      source.1.1 =
        Eq29.PaperFrequency.termOneK1SourceOfRoles
            shared left otherResidual +
          MainTheorem.Eq30.firstResidualFrequencyShift
            data hnormal static paper) ∧
      ∀ otherLeft : Eq29.ClearedFrequency.TermOneLeft V
          data.source.a7Rank data.source.delta1Count
          data.source.sharedA2.n5 data.source.sharedA2.n6,
        source.1.2.2.1 =
          Eq29.PaperFrequency.termOneK3SourceOfRoles
              shared otherLeft residual +
            MainTheorem.Eq30.thirdResidualFrequencyShift
              data hnormal static paper := by
  dsimp only
  constructor
  · intro otherResidual
    rw [MainTheorem.Eq30.translatedSource_first]
    apply congrArg (fun frequency => frequency +
      MainTheorem.Eq30.firstResidualFrequencyShift data hnormal static _)
    exact Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
      shared left residual otherResidual
  · intro otherLeft
    rw [MainTheorem.Eq30.translatedSource_third]
    apply congrArg (fun frequency => frequency +
      MainTheorem.Eq30.thirdResidualFrequencyShift data hnormal static _)
    exact Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
      shared left otherLeft residual

end Grassmann.Pseudorandom
