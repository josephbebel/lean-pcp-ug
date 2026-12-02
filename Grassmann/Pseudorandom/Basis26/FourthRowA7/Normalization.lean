import Grassmann.Pseudorandom.Basis26.FourthRow.SourceLayout
import Grassmann.Pseudorandom.NormalForm.LiveProjectionBasis
import Grassmann.Pseudorandom.Basis26.FourthRow.AmbientRange

/-!
# Basis-(26) fourth-row normalization

Part of §7 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006): choosing the matrix `M₄` (up to row operations) so that its rows
display basis (26) and the factor `λ₄` of equation (29) reads its live variables `K₄` through
the cleared map (the map with the `σ(·)` shifts removed).

For a `Basis26.NormalForm` record `data`, this file chooses a full-row-rank matrix with the same
row space as the fourth factor map whose live coefficient map is the `K4` map of equation (29)
read off the `K4` source rows (`exists_fourthRow_with_basis26Law`). It uses the counts of the
basis-(26) source `data.source` (matched to the record's counts by `data.countsMatch`) and the
range identity `Basis26.FourthRow.ambientLiveMap_range`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `K4` source rows fit in `Fin idx.1`, stated at the counts of `data.source`: the Term 2
rank bound `termTwoFourthRowK4Tail_le_dataRank`, rewritten along `data.countsMatch`. -/
theorem Basis26.NormalForm.sourceK4Tail_le_dataRank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.source.sharedA2.n1 + data.source.sharedA2.n3 +
        data.source.sharedA2.n5 + data.source.a7Rank) +
      (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
        data.source.sharedA2.n6 + data.source.delta1Count) ≤ idx.1 := by
  have h := termTwoFourthRowK4Tail_le_dataRank data
  rw [data.countsMatch.sigma1_eq,
    data.countsMatch.sigma2_eq,
    data.countsMatch.sigma3_eq,
    data.countsMatch.sigma4_eq,
    data.countsMatch.phi5_eq,
    data.countsMatch.phi6_eq,
    data.countsMatch.psi7a_eq,
    data.countsMatch.delta1_eq] at h
  exact h

/-- Restriction of a vector over `Fin idx.1` to the eight `K4` source rows, at the counts of
`data.source`. -/
noncomputable def Basis26.NormalForm.sourceK4Map
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Eq29.ClearedK4Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.delta1Count → F2) :=
  LinearMap.funLeft F2 F2
    (termTwoFourthRowK4SourceRow
      (Basis26.NormalForm.sourceK4Tail_le_dataRank data))

/-- The ambient fourth-row live map `Basis26.FourthRow.ambientLiveMap` for the Lemma A.2 data and
fine partition of `data.source`. -/
noncomputable def Basis26.NormalForm.fourthAmbientLiveMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      (CleanKVariableIndex data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) :=
  Basis26.FourthRow.ambientLiveMap A hnormal data.hUsup
    data.source.sharedA2 data.source.finePartition

/-- The `K4` map `Basis26.FourthRow.k4Map` at the counts of `data.source`. -/
def Basis26.NormalForm.fourthK4Map
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedK4Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.delta1Count → F2) →ₗ[F2]
      (CleanKVariableIndex data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) :=
  Basis26.FourthRow.k4Map data.source.sharedA2
    data.source.finePartition

/-- On the row space of the fourth factor map, `fourthAmbientLiveMap` has the same range as the
`K4` map. -/
theorem Basis26.NormalForm.fourthLiveRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    LinearMap.range
        ((data.fourthAmbientLiveMap hnormal).domRestrict
          (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace) =
      LinearMap.range data.fourthK4Map := by
  exact Basis26.FourthRow.ambientLiveMap_range A hnormal data.hUsup
    data.source.sharedA2 data.source.finePartition


/-- There is a full-row-rank matrix `C4` with the same row space as the fourth factor map such
that `fourthAmbientLiveMap` composed with `C4` is the `K4` map composed with restriction to the
`K4` source rows (`sourceK4Map`). -/
theorem exists_fourthRow_with_basis26Law
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C4 : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C4.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace ∧
        (data.fourthAmbientLiveMap hnormal).comp
            ((C4 : FullRowRankMap
                (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          data.fourthK4Map.comp
            (Basis26.NormalForm.sourceK4Map data) := by
  apply exists_fullRowRankMap_liveProjection_eq_comp
    (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace
    (data.fourthAmbientLiveMap hnormal)
    data.fourthK4Map
    (Basis26.k4Map_injective
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (Basis26.NormalForm.fourthLiveRange data hnormal)
    (termTwoFourthRowK4SourceRow
      (Basis26.NormalForm.sourceK4Tail_le_dataRank data))
    (by
      intro a b hab
      apply termTwoFourthRowK4TailOffset_injective
      have hv := congrArg Fin.val hab
      dsimp only [termTwoFourthRowK4SourceRow] at hv
      omega)
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin idx.1)

end Grassmann.Pseudorandom
