import Grassmann.Pseudorandom.Basis26.SecondRow.K2Factorization
import Grassmann.Pseudorandom.Eq30.SourceRoles

/-!
# Lemma 7.3 of Khot–Minzer–Safra: the K2 frequency of the second row

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The K2 frequency built from the Term 2
roles is identified with the frequency at which the second row is read in the basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- If the K2 source frequency of the roles `(shared, left, residual)` is the image of `T`
under the K2 coordinates of the second row, then its image under the K2 map
`eq29ClearedK2Map` is the image of `T` under the coordinates of the second row in the basis
(26). The proof uses `Basis26.NormalForm.secondRowLiveCoordinates_factorization`. -/
theorem termTwoSecondRowFrequency_eq_canonical
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermTwoShared V
      data.source.sharedA2.n1 data.source.sharedA2.n3 data.source.sharedA2.n5
      data.source.a7Rank)
    (left : Eq29.ClearedFrequency.TermTwoLeft V
      data.source.sharedA2.n2 data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count)
    (residual : Eq29.PaperFrequency.TermTwoResidual V
      data.source.a7ComplementCount data.source.a7Rank data.source.delta1Count)
    (T : Fin idx.1 → V)
    (hsource :
      Eq29.PaperFrequency.termTwoK2SourceOfRoles shared left residual =
        dualFrequencyAction (data.secondRowK2Coordinates hnormal) T) :
    dualFrequencyAction
        (eq29ClearedK2Map data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count)
        (Eq29.PaperFrequency.termTwoK2SourceOfRoles shared left residual) =
      dualFrequencyAction (data.secondRowLiveCoordinates hnormal) T := by
  rw [hsource, dualFrequencyAction_comp,
    ← data.secondRowLiveCoordinates_factorization hnormal]

end Grassmann.Pseudorandom
