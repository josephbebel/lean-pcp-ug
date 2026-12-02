import Grassmann.Pseudorandom.Eq30.FourthRange.Head

/-!
# Recovering the A₇ range coordinates of a fourth source

This file belongs to the treatment of `M₄` in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The `Z0` pivots are the live
coordinates `z_{Ψ₇a}` of `A₇a`, the range part of the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19)
after the split of §5.5 Step 2. The fourth-row source live map, evaluated at a `Z0` pivot, returns
the corresponding A₇ range coordinate of the source frequency
(`Basis26.Source.fourthSourceLiveMap_apply_a7RangeZ`). The proof expands the source in the
fourth-row live/static coefficient basis; the Lemma A.2 atoms of the first six blocks
`A₁ … A₆`, the A₇ kernel atoms and the fourth-row kernel contribute nothing at `Z0`, and the A₇
range atoms form an identity matrix there.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- For every fourth source frequency `f`, the fourth source live map at the `Z0` pivot `range`
is the A₇ range coordinate `f (Sum.inl (Sum.inr (Sum.inl range)))`. -/
theorem Basis26.Source.fourthSourceLiveMap_apply_a7RangeZ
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
    (range : Fin source.a7Rank) :
    source.fourthSourceLiveMap A hnormal hUsup f
        (Sum.inr (cleanKPQ_Z0Index range)) =
      f (Sum.inl (Sum.inr (Sum.inl range))) := by
  classical
  let b := Basis26.FourthRow.liveStaticCoefficientBasis
    source.sharedA2 source.finePartition
  let coefficient := b.equivFun.symm f
  let target :
      Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition :=
    Sum.inl (Sum.inr (Sum.inl range))
  have hrepr (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      b.repr coefficient j = f j :=
    congrFun (b.equivFun.apply_symm_apply f) j
  have hbasis (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      source.fourthCoefficientLiveMap A hnormal hUsup (b j)
          (Sum.inr (cleanKPQ_Z0Index range)) =
        if j = target then 1 else 0 := by
    rcases j with (head | (row | deltaOne)) | (psi | rest)
    · have hsingle := congrFun
        (source.fourthSourceLiveMap_single_head
          A hnormal hUsup head)
        (Sum.inr (cleanKPQ_Z0Index range))
      change source.fourthCoefficientLiveMap A hnormal hUsup
          (b.equivFun.symm (Pi.single (Sum.inl (Sum.inl head)) 1))
          (Sum.inr (cleanKPQ_Z0Index range)) =
        source.fourthHeadAtom A hnormal hUsup head
          (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) at hsingle
      have hsource :
          b.equivFun.symm (Pi.single (Sum.inl (Sum.inl head)) 1) =
            b (Sum.inl (Sum.inl head)) := by
        simp
      rw [hsource] at hsingle
      rw [hsingle]
      change source.fourthCoefficientLiveMap A hnormal hUsup
          (source.sharedA2.a2CoefficientLift source.finePartition
            (Basis26.FourthRow.headA2Index A source.sharedA2 head))
          (Sum.inr (cleanKPQ_Z0Index range)) =
        if (Sum.inl (Sum.inl head) :
            Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
              source.finePartition) = target then 1 else 0
      rw [source.fourthCoefficientLiveMap_head_apply_a7RangeZ
        A hnormal hUsup]
      simp [target]
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range]
      rw [source.fourthCoefficientLiveMap_a7Range_apply_a7RangeZ
        A hnormal hUsup]
      simp [target]
    · rw [source.fourthCoefficientLiveMap_a7RangeZ_eq_zero_of_kernel
        A hnormal hUsup
        (hkernel :=
          Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
            A source.sharedA2 source.finePartition deltaOne)]
      simp [target]
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel]
      rw [source.fourthCoefficientLiveMap_a7Kernel_apply_a7RangeZ
        A hnormal hUsup]
      simp [target]
    · rw [source.fourthCoefficientLiveMap_a7RangeZ_eq_zero_of_kernel
        A hnormal hUsup
        (hkernel :=
          Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
            A source.sharedA2 source.finePartition rest)]
      simp [target]
  change source.fourthCoefficientLiveMap A hnormal hUsup coefficient
      (Sum.inr (cleanKPQ_Z0Index range)) = f target
  calc
    _ = source.fourthCoefficientLiveMap A hnormal hUsup
          (∑ j, (b.repr coefficient) j • b j)
          (Sum.inr (cleanKPQ_Z0Index range)) := by
      exact congrArg
        (fun x => source.fourthCoefficientLiveMap A hnormal hUsup x
          (Sum.inr (cleanKPQ_Z0Index range)))
        (b.sum_repr coefficient).symm
    _ = ∑ j, (b.repr coefficient) j •
          source.fourthCoefficientLiveMap A hnormal hUsup (b j)
            (Sum.inr (cleanKPQ_Z0Index range)) := by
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
