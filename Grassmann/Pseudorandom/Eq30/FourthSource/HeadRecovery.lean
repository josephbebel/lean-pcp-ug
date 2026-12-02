import Grassmann.Pseudorandom.Eq30.FourthSource.HeadSupport

/-!
# Recovering the head coordinates of a fourth source

Part of the `M₄` side (Term₂, `λ₄` paired with `λ₂`) of equation (30) in §7 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). A *fourth
source* is a coefficient vector of the rows of `M₄` in the `K4 ⊕ Static` coefficient basis
(`Basis26.FourthRow.CoefficientSplitIndex`), and the fourth-row live map
`Basis26.Source.fourthSourceLiveMap` sends it to its *live* coordinates of basis (26), the `K_s`
variables in which the `λ_s` are Fourier-expanded. The *head* blocks are the first six Lemma A.2
families `A₁ … A₆` of basis (19), as opposed to the seventh block `A₇`.

The live map has a left inverse on the head: evaluating the live frequency of a fourth source at
the clean `a`/`y`/`z` pivot of a head index (its `CleanKAYZIndex` coordinate, "clean" meaning
with the `σ(·)` terms removed) returns that head coordinate of the source
(`Basis26.Source.fourthSourceLiveMap_apply_headLivePivot`). The proof expands the source in the
fourth-row live/static coefficient basis; the `A₇` atoms and the post-A2 kernel (the lifts of
`A₈ … A₁₃`) contribute nothing at these pivots.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- For every fourth source frequency `f` and head index `head`, `fourthSourceLiveMap` at
the pivot `fourthHeadLivePivot head` is the head coordinate `f (Sum.inl (Sum.inl head))`. -/
theorem Basis26.Source.fourthSourceLiveMap_apply_headLivePivot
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
    (source : Basis26.Source A hPairDis)
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthSourceLiveMap A hnormal hUsup f
        (source.fourthHeadLivePivot head) =
      f (Sum.inl (Sum.inl head)) := by
  classical
  let b := Basis26.FourthRow.liveStaticCoefficientBasis
    source.sharedA2 source.finePartition
  let coefficient := b.equivFun.symm f
  let target :
      Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition :=
    Sum.inl (Sum.inl head)
  let pivot : Basis26.FourthRow.LiveIndex
      source.sharedA2 source.finePartition :=
    source.fourthHeadLivePivot head
  have hrepr (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      b.repr coefficient j = f j :=
    congrFun (b.equivFun.apply_symm_apply f) j
  have hbasis (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      source.fourthCoefficientLiveMap A hnormal hUsup (b j) pivot =
        if j = target then 1 else 0 := by
    rcases j with (row | (range | deltaOne)) | (psi | rest)
    · have hsingle := congrFun
        (source.fourthSourceLiveMap_single_head
          A hnormal hUsup row)
        pivot
      change source.fourthCoefficientLiveMap A hnormal hUsup
          (b.equivFun.symm (Pi.single (Sum.inl (Sum.inl row)) 1))
          pivot =
        source.fourthHeadAtom A hnormal hUsup row
          (Sum.inr pivot) at hsingle
      have hsource :
          b.equivFun.symm (Pi.single (Sum.inl (Sum.inl row)) 1) =
            b (Sum.inl (Sum.inl row)) := by
        simp
      rw [hsource] at hsingle
      rw [hsingle,
        source.fourthHeadAtom_apply_headLivePivot A hnormal hUsup]
      simp [target]
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range]
      rw [source.fourthCoefficientLiveMap_a7Lift_headPivot_eq_zero
        A hnormal hUsup]
      simp [target]
    · rw [source.fourthCoefficientLiveMap_headPivot_eq_zero_of_kernel
        A hnormal hUsup
        (hkernel :=
          Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
            A source.sharedA2 source.finePartition deltaOne)]
      simp [target]
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel]
      rw [source.fourthCoefficientLiveMap_a7Lift_headPivot_eq_zero
        A hnormal hUsup]
      simp [target]
    · rw [source.fourthCoefficientLiveMap_headPivot_eq_zero_of_kernel
        A hnormal hUsup
        (hkernel :=
          Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
            A source.sharedA2 source.finePartition rest)]
      simp [target]
  change source.fourthCoefficientLiveMap A hnormal hUsup coefficient pivot =
    f target
  calc
    _ = source.fourthCoefficientLiveMap A hnormal hUsup
          (∑ j, (b.repr coefficient) j • b j) pivot := by
      exact congrArg
        (fun x => source.fourthCoefficientLiveMap A hnormal hUsup x pivot)
        (b.sum_repr coefficient).symm
    _ = ∑ j, (b.repr coefficient) j •
          source.fourthCoefficientLiveMap A hnormal hUsup (b j) pivot := by
      rw [map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
    _ = ∑ j, (b.repr coefficient) j •
          (if j = target then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hbasis j]
    _ = b.repr coefficient target := by
      simp
    _ = f target := hrepr target

end Grassmann.Pseudorandom
