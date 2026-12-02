import Grassmann.Pseudorandom.Basis26.FirstRow.Space
import Grassmann.Pseudorandom.Basis26.Routing.Data

/-!
# Third-row matched-coordinate readout

Form-(18) facts about the third rowspace in the basis-(26) construction of §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). Here `blockRenaming` is a bijection from the form-(18) variable index to the
static/live index `CleanKAmbientSplitIndex` of basis (26), whose positions are called slots;
"clean" refers to the `σ`-free rows of (26). If the renaming sends the clean `K₃` `P`/`Q` slots
(live and static) back to matched mixed-pair form-(18) variables `pⱼ`, `qⱼ`, then every vector
of the third rowspace has equal form-(18) coordinates on the two copies of each matched pair.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
**Third-rowspace matched live `P`/`Q` coordinates.**
If `blockRenaming` satisfies `Basis26.RoutingData.matchedPQRoutes`, i.e. it sends each clean
`K₃` `P`/`Q` live pair back to a matched mixed-left/mixed-right pair `pⱼ`, `qⱼ` of form-(18)
variables, then every `x` in the third rowspace has equal form-(18) coordinates
(`NormalForm.ambientBasis` repr) on the `P` and `Q` copies of each live slot.
-/
theorem Basis26.thirdRow_repr_matchedPQ_of_routes
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {g r v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (blockRenaming :
      Eq29.AmbientSourceIndex A U ≃
        CleanKAmbientSplitIndex g r v deltaTail omega1 omega2 gamma gammaBar w
          psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (hRoutes : Basis26.RoutingData.matchedPQRoutes A U blockRenaming)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace) :
    (∀ j : Fin psi7a,
      (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm
            (Sum.inr (Sum.inr (cleanKPQ_P0Index
              (d0Right := d0Right) (delta1 := delta1) j)))) =
        (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm
            (Sum.inr (Sum.inr (cleanKPQ_Q0Index
              (d0Right := d0Right) (delta1 := delta1) j))))) ∧
    (∀ j : Fin d0Right,
      (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm
            (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex
              (psi7a := psi7a) (delta1 := delta1) j)))) =
        (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm
            (Sum.inr (Sum.inr (cleanKPQ_Q0ppIndex
              (psi7a := psi7a) (delta1 := delta1) j))))) ∧
    (∀ j : Fin delta1,
      (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm
            (Sum.inr (Sum.inr (cleanKPQ_P1Index
              (psi7a := psi7a) (d0Right := d0Right) j)))) =
        (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm
            (Sum.inr (Sum.inr (cleanKPQ_Q1Index
              (psi7a := psi7a) (d0Right := d0Right) j))))) := by
  have hdiag :
      ∀ mi : Grassmann.Pseudorandom.NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A,
        (NormalForm.ambientBasis
            A hnormal hPairDis hUsup).repr x
            (Sum.inl
              (Sum.inl
                (Grassmann.Pseudorandom.NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi))) =
          (NormalForm.ambientBasis
            A hnormal hPairDis hUsup).repr x
            (Sum.inl
              (Sum.inl
                (Grassmann.Pseudorandom.NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))) :=
    fun mi =>
      Grassmann.Pseudorandom.NormalForm.rowTwo_ambient_repr_mixed_eq
        A hnormal hPairDis hUsup hx mi
  rcases hRoutes with ⟨hP0Q0, hP0ppQ0pp, hP1Q1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rcases hP0Q0 j with ⟨mi, hP, hQ⟩
    rw [hP, hQ]
    exact hdiag mi
  · intro j
    rcases hP0ppQ0pp j with ⟨mi, hP, hQ⟩
    rw [hP, hQ]
    exact hdiag mi
  · intro j
    rcases hP1Q1 j with ⟨mi, hP, hQ⟩
    rw [hP, hQ]
    exact hdiag mi

/-- **Third-rowspace matched static `P`/`Q` coordinates.** If `blockRenaming` satisfies
`Basis26.RoutingData.matchedStaticPQRoutes`, which identifies each private static `P`/`Q` pair
of equation (30) (a static coordinate read by only one factor of `Term₁` or `Term₂`) with one
mixed source coordinate `p + q`, then every `x` in the third rowspace has equal form-(18)
coordinates on the `P` and `Q` copies of every private static slot. -/
theorem Basis26.thirdRow_repr_matchedStaticPQ_of_routes
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {g r v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (blockRenaming :
      Eq29.AmbientSourceIndex A U ≃
        CleanKAmbientSplitIndex g r v deltaTail omega1 omega2 gamma gammaBar w
          psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (hRoutes : Basis26.RoutingData.matchedStaticPQRoutes A U blockRenaming)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace) :
    ∀ slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2,
      (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm (Sum.inl
            (cleanKStaticPrivatePIndex g r v deltaTail omega1 omega2 gamma
              gammaBar w psi7b slot))) =
        (NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x
          (blockRenaming.symm (Sum.inl
            (cleanKStaticPrivateQIndex g r v deltaTail omega1 omega2 gamma
              gammaBar w psi7b slot))) := by
  intro slot
  rcases hRoutes slot with ⟨mi, hP, hQ⟩
  rw [hP, hQ]
  exact
    NormalForm.rowTwo_ambient_repr_mixed_eq
      A hnormal hPairDis hUsup hx mi



end

end Grassmann.Pseudorandom
