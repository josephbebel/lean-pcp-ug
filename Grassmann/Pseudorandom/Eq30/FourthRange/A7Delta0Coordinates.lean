import Grassmann.Pseudorandom.Eq30.FourthRange.A7RangeCoordinates
import Grassmann.Pseudorandom.FinePartition.FullA2.MatchedP
import Grassmann.Pseudorandom.Basis26.SecondRow.A7QSplit

/-!
# The two `Δ₀` coordinates of the A₇ coefficient vector

Here `A₇ = {z_k : k ∈ Ψ₇}` is the seventh family of basis (19), and the A₇ change of coordinates
is the split of §5.5 Step 2 along the map `f : z_{Ψ₇} → p_{Δ₀}`, which also changes the `p_{Δ₀}`
coordinates. The *`q`-side* refinement repeats that change of the `p_{Δ₀}` basis on the matched
`q_{Δ₀}` basis (a simultaneous change, as in Lemma A.3, so that `pᵢ + qᵢ` stays in `M₃`).

The A₇ range coordinate (`Sum.inr (Sum.inl (Sum.inl range))`) of the full A₇ coefficient vector
is computed in `Grassmann.Pseudorandom.Eq30.FourthRange.A7RangeCoordinates`. This file computes
the two matched `Δ₀` coordinates: the `p`-side A₇ codomain block `Sum.inr (Sum.inr delta0)` and
the `q`-side refined block `Sum.inl (Sum.inr delta0)`. Each vanishes when a corresponding input
block vanishes, which is what the `Δ₀'`/`Δ₀''` readouts of the fourth row (`M₄` in basis (26))
need:

* `fullA7CoordinateEquiv_apply_fourthKernel_a7Codomain`: every vector of the fourth-row kernel
  `fourthA2Kernel` (the form-(18) coefficient vectors of `rowspan(M₄)` with zero Lemma A.2
  projection) has zero A₇ codomain coordinate. Both inputs of the A₇ shear vanish there:
  the `z₇` block because the Lemma A.2 projection is zero, and the matched `p_{Δ₀}` block by
  `FinePartition.A8.deltaZeroProjection_kernel` (the `hWP_le` field of the Lemma A.3
  partition).
* `fullA7SimultaneousCoordinateEquiv_qDelta0_eq_zero`: the `q`-side refinement reads its `Δ₀`
  coordinates from the matched `q_{Δ₀}` coordinates alone, so a vector with no `q_{Δ₀}` component
  has zero coordinates there.

The lemma and block numbering are those of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- **The fourth-row kernel has zero A₇ codomain coordinate.** The A₇ shear acts on the pair
`(z₇, p_{Δ₀})`, and a vector of `fourthA2Kernel` has both components zero: `z₇` because its
Lemma A.2 projection vanishes, and `p_{Δ₀}` by the Lemma A.3 condition `hWP_le`. -/
theorem FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_fourthKernel_a7Codomain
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
    (coefficient : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (delta0 : S.a7CodomainIndex H) :
    S.fullA7CoordinateEquiv A hnormal hUsup H
        ((coefficient :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2)
        (Sum.inr (Sum.inr delta0)) = 0 := by
  let coeff :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2 :=
    ((coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis) : _)
  let core :=
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U coeff)
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inl core
  have hmatched :
      S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H coeff = matched :=
    S.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel A hnormal hUsup H
      coefficient
  let separated :=
    Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H) matched
  let pair :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2
      (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).2)
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply, hmatched]
  change S.a7CoefficientCoordinateEquiv H pair (Sum.inr delta0) = 0
  have hz : pair.1 = 0 := by
    ext j
    change separated (Sum.inr (Sum.inl j)) = 0
    unfold separated
    rw [Finsupp.equivMapDomain_apply]
    have hinverse :
        (S.separateA7CoefficientIndexEquiv H).symm (Sum.inr (Sum.inl j)) =
          Sum.inr (Sum.inr j) := rfl
    rw [hinverse]
    unfold matched
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    cases hk
  have hd : pair.2 = 0 := by
    ext d
    change separated (Sum.inr (Sum.inr d)) = 0
    unfold separated
    rw [Finsupp.equivMapDomain_apply]
    have hinverse :
        (S.separateA7CoefficientIndexEquiv H).symm (Sum.inr (Sum.inr d)) =
          S.fullA2FineMatchedPIndex H
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))) := rfl
    rw [hinverse, ← hmatched,
      S.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate A hnormal hUsup H]
    have hdelta0_d :
        H.pBasis.repr
            (FinePartition.A8.corePRead A (hPairDis := hPairDis) coefficient)
            (H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl d))))) = 0 := by
      have hdelta0 :=
        FinePartition.A8.deltaZeroProjection_kernel A H coefficient
      have h := congrArg (fun v : H.delta0 →₀ F2 => v d) hdelta0
      simpa [FinePartition.Wiring.finePartitionDelta0Proj] using h
    exact hdelta0_d
  have hpair : pair = 0 := Prod.ext hz hd
  rw [hpair, map_zero]
  rfl

/-- **The `q`-side `Δ₀` refinement reads only the matched `q_{Δ₀}` block.** If an A₇
coefficient vector has zero matched `q_{Δ₀}` coordinates, then its refined `Δ₀` coordinates all
vanish. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_qDelta0_eq_zero
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.fullA7CoefficientIndex H →₀ F2)
    (hx : ∀ d : H.delta0,
      x (Sum.inl (S.a7QRestIndex H
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))))) = 0)
    (delta0 : S.qDelta0SplitIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H x (Sum.inl (Sum.inr delta0)) = 0 := by
  have hzero :
      (Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.domLCongr (M := F2) (R := F2) (S.separateQDelta0Equiv H)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1))).2 = 0 := by
    ext d
    rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    have hinverse :
        (S.separateQDelta0Equiv H).symm (Sum.inr d) =
          S.a7QRestIndex H (Sum.inl (Sum.inl (Sum.inl (Sum.inl d)))) := rfl
    rw [hinverse, Finsupp.fst_sumFinsuppLEquivProdFinsupp]
    exact hx d
  rw [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply]
  change
    S.a7SimultaneousRestCoordinateEquiv H
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1) (Sum.inr delta0) = 0
  rw [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  change
    (S.qDelta0CoordinateEquiv H
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.domLCongr (S.separateQDelta0Equiv H)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1))).2)) delta0 = 0
  rw [hzero, map_zero]
  rfl

end Grassmann.Pseudorandom
