import Grassmann.Pseudorandom.Basis26.FourthRow.AmbientRange
import Grassmann.Pseudorandom.Basis26.K4SourceLayout
import Grassmann.Pseudorandom.NormalForm.LiveProjectionBasis

/-!
# A fourth matrix adapted to basis (26)

For the fourth factor of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), this file chooses a full-row-rank matrix `C₃` with the
same row space as the fourth factor map (`M₄`, Lean index `3`) whose live coefficient map (the
coordinates on the Fourier variables `K₄` of §7, which enter the cleared equation (29)) is the
cleared `K₄` map of equation (29), i.e. the map with the `σ(·)` shifts removed, read off the
eight `K₄` source rows (`termTwoFourthRowK4SourceRow`). The first-row analogue is
`Basis26.RoutingData.exists_physicalFirstRow_display`.

The theorem takes the ingredients `(A, hnormal, hUsup, S, H)` rather than a `Basis26.NormalForm`
record, because `Basis26.exists_normalForm` uses it to choose the fourth row of that record and
to prove the field `Basis26.NormalForm.fourthRowBasis26K4Display`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The cleared fourth-row `K₄` map `eq29ClearedK4Map` of equation (29) is injective. -/
theorem Basis26.k4Map_injective
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1) := by
  intro x y hxy
  apply
    dualFrequencyAction_eq29ClearedK4Map_injective
      (V := F2) sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
  rw [dualFrequencyAction_eq_linearMap_apply,
    dualFrequencyAction_eq_linearMap_apply]
  exact hxy

/-- The eight `K₄` source rows are pairwise distinct. -/
theorem termTwoFourthRowK4SourceRow_injective
    {i sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (hfit :
      (sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1) ≤ i) :
    Function.Injective
      (termTwoFourthRowK4SourceRow (sigma1 := sigma1) (sigma2 := sigma2)
        (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (delta1 := delta1) hfit) := by
  intro a b hab
  apply termTwoFourthRowK4TailOffset_injective
  have hv := congrArg Fin.val hab
  dsimp only [termTwoFourthRowK4SourceRow] at hv
  omega

/-- There is a full-row-rank matrix `C₃` with the same row space as the fourth factor map such
that the ambient live map composed with `C₃` equals the `K₄` map `Basis26.FourthRow.k4Map`
composed with restriction to the eight `K₄` source rows. The hypothesis `hfit` says these rows
fit in `Fin i`.

The proof applies `exists_fullRowRankMap_liveProjection_eq_comp` to the range identity
`Basis26.FourthRow.ambientLiveMap_range` and the injectivity of the `K₄` map. -/
theorem Basis26.exists_fourthRowWithBasis26Law
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (hfit :
      (S.n1 + S.n3 + S.n5 + S.a7RangeRank H) +
          (S.n2 + S.n4 + S.n6 + Nat.card H.delta1) ≤ i) :
    ∃ C3 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace ∧
        (Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H).comp
            ((C3 : FullRowRankMap
                (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) =
          (Basis26.FourthRow.k4Map S H).comp
            (LinearMap.funLeft F2 F2 (termTwoFourthRowK4SourceRow hfit)) := by
  classical
  apply exists_fullRowRankMap_liveProjection_eq_comp
    (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace
    (Basis26.FourthRow.ambientLiveMap A hnormal hUsup S H)
    (Basis26.FourthRow.k4Map S H)
    (Basis26.k4Map_injective S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
      (S.a7RangeRank H) (S.a7ComplementRank H) (Nat.card H.delta1))
    (Basis26.FourthRow.ambientLiveMap_range A hnormal hUsup S H)
    (termTwoFourthRowK4SourceRow hfit)
    (termTwoFourthRowK4SourceRow_injective hfit)
    (by
      rw [FullRowRankMap.finrank_rowSpace]
      exact Fintype.card_fin i)

end Grassmann.Pseudorandom
