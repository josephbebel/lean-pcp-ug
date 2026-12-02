import Grassmann.Pseudorandom.Eq30.RowMaps

/-!
# Source rows of the fourth-row `K4` map

In the proof of Theorem 2.15 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), the second term (Term 2, Lemma 7.3) uses a rank layout
`termTwoRankLayoutFrequency` whose last block lists the shared and left roles in the order
`W, Z, P, Q, Y, B, T, N`. The `K4` map of equation (29) orders the same roles as
`W, Y, Z, B, P, T, Q, N`. This file defines the linear map reading the `K4` source rows
(`termTwoFourthRowK4SourceMap`) and proves that, applied to the rank-layout frequency, it
returns the role tuple `termTwoK4SourceOfRoles`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `K4` source rows fit in `Fin idx.1`: this follows from the Term 2 rank bound
`data.termTwoRankBlocks_le`. -/
theorem termTwoFourthRowK4Tail_le_dataRank
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
        data.HN.carriers.phi6 + data.HN.carriers.delta1) ≤ idx.1 := by
  have h := data.termTwoRankBlocks_le
  unfold FinePartition.FourthRowRank.termTwoRankBlocksFit
    FinePartition.FourthRowRank.termTwoRankBlockCount at h
  omega

/-- Restriction of a vector over `Fin idx.1` to the eight `K4` source rows
`termTwoFourthRowK4SourceRow`. -/
noncomputable def termTwoFourthRowK4SourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Eq29.ClearedK4Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.delta1 → F2) :=
  LinearMap.funLeft F2 F2
    (termTwoFourthRowK4SourceRow
      (termTwoFourthRowK4Tail_le_dataRank data))

/-- Reading the `K4` source rows of the Term 2 rank-layout frequency gives the `K4` source tuple
`termTwoK4SourceOfRoles` of its roles. -/
theorem termTwoFourthRowK4SourceMap_rankLayout_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (pref :
      Fin (idx.1 -
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V)
    (Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a)
    (left :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1)
    (freq :
      Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    dualFrequencyAction (termTwoFourthRowK4SourceMap data)
        (termTwoRankLayoutFrequency data pref Qt shared left) =
      termTwoK4SourceOfRoles data shared left freq := by
  classical
  funext k
  rw [termTwoFourthRowK4SourceMap, dualFrequencyAction_funLeft_apply]
  have hidx :
      Fin.cast (termTwoPrefixRankLayout_data data).symm
          (termTwoFourthRowK4SourceRow
            (termTwoFourthRowK4Tail_le_dataRank data) k) =
        Fin.natAdd
          (idx.1 -
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                  data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                  data.HN.carriers.phi6 + data.HN.carriers.delta1))))
          (Fin.natAdd
            (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b)
            (termTwoFourthRowK4TailIndex k)) := by
    apply Fin.ext
    simp [termTwoFourthRowK4SourceRow]
    have hsplit := termTwoPrefixRankLayout_data data
    omega
  unfold termTwoRankLayoutFrequency
  rw [finTupleCast_apply, hidx]
  rw [Fin.append_right, Fin.append_right]
  rcases k with (((((j | j) | j) | j) | j) | j) | (j | j) <;>
    simp [termTwoFourthRowK4TailIndex,
      termTwoSharedTail, termTwoLeftTail, termTwoK4SourceOfRoles,
      eq29ClearedK4SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles]

end Grassmann.Pseudorandom
