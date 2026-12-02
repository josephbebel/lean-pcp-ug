import Grassmann.Pseudorandom.Eq30.FourthSource.DeltaOneReadout

/-!
# Fourth-source post-A2 kernel support

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The fourth coefficient source (a
coefficient vector of the rows of `M₄` in the `K4 ⊕ Static` basis
`Basis26.FourthRow.CoefficientSplitIndex`) splits into the Lemma A.2 coordinates and the post-A2
kernel `NormalForm.BlockCount.fourthA2Kernel`, the coefficient vectors left after removing the
seven Lemma A.2 blocks `A₁ … A₇` (spanned by lifts of `A₈ … A₁₃`). The Lemma A.2 coordinates are
the head blocks `A₁ … A₆`, the `A₇a` range coordinates (`Ψ₇a`) and the `A₇b` kernel coordinates
`Psi7b` (`z_{Ψ₇b}`) of the §5.5 Step 2 split of `A₇`. This file proves
(`coefficient_mem_fourthA2Kernel_of_a2Source_zero`) that if the head, `A₇`-range and `Psi7b`
coordinates vanish, the reconstructed coefficient lies in that kernel. The source-signature
argument of (30) (`Grassmann.Pseudorandom.Eq30.FourthSource.Signature`) uses this kernel
membership.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `A₇` range/kernel change of §5.5 Step 2 (`shearedCoefficientBasis`) does not move a
basis vector of the post-A2 kernel. -/
theorem Basis26.FourthRow.shearedCoefficientBasis_apply_kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    Basis26.FourthRow.shearedCoefficientBasis S H (Sum.inr j) =
      Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H
        (Sum.inr j) := by
  change
    (((Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.trans
      (Basis26.FourthRow.shearedCoordinateEquiv S H)).symm
        (Finsupp.single (Sum.inr j) 1)) =
      Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H
        (Sum.inr j)
  apply (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.injective
  rw [(Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr_self]
  rw [show
    ((Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.trans
      (Basis26.FourthRow.shearedCoordinateEquiv S H)).symm =
        (Basis26.FourthRow.shearedCoordinateEquiv S H).symm.trans
          (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.symm
      by rfl]
  rw [LinearEquiv.trans_apply,
    (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.apply_symm_apply]
  apply (Basis26.FourthRow.shearedCoordinateEquiv S H).injective
  rw [(Basis26.FourthRow.shearedCoordinateEquiv S H).apply_symm_apply]
  simp [Basis26.FourthRow.shearedCoordinateEquiv]

/-- The kernel summand of the complete coefficient basis, viewed in the
coefficient space, is the post-A2 kernel basis `fourthKernelBasisInCoefficientSpace`. -/
theorem Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernelInCoefficientSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H
        (Sum.inr j) =
      Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace
        A H j := by
  rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  rfl

/-- The `Delta1` vectors of `liveStaticCoefficientBasis` lie in the post-A2 kernel, although
they are indexed in its live summand: by `shearedCoefficientBasis_apply_kernel` they are vectors
of the `A₈` family of the post-A2 kernel basis `fourthKernelBasis`. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : Fin (Nat.card H.delta1)) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inl (Sum.inr (Sum.inr j))) ∈
      NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis,
    Module.Basis.reindex_apply]
  change Basis26.FourthRow.shearedCoefficientBasis S H
      (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        ((Basis26.FourthRow.deltaOneIndexEquiv H).symm j)))))) ∈ _
  rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel]
  rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernelInCoefficientSpace]
  exact (Basis26.FourthKernelBasis.fourthKernelBasis A H
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      ((Basis26.FourthRow.deltaOneIndexEquiv H).symm j)))))).property

/-- Every basis vector of `liveStaticCoefficientBasis` after the `A₇` kernel (`Psi7b`) block
lies in the post-A2 kernel. These are the `A₉ … A₁₃` generators, indexed by `Δ_{[2:m]}`,
`Ω₁ ∪ Ω₂`, `Ω₂` and the pure-left pullback. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (rest :
      (((H.deltaTail ⊕ (H.omega1 ⊕ H.omega2)) ⊕ H.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis))) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr rest)) ∈
      NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
  rcases rest with (((tail | omega) | terminal) | residual)
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis,
      Module.Basis.reindex_apply]
    change Basis26.FourthRow.shearedCoefficientBasis S H
        (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr tail))))) ∈ _
    rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel]
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernelInCoefficientSpace]
    exact (Basis26.FourthKernelBasis.fourthKernelBasis A H
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr tail))))).property
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis,
      Module.Basis.reindex_apply]
    change Basis26.FourthRow.shearedCoefficientBasis S H
        (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega)))) ∈ _
    rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel]
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernelInCoefficientSpace]
    exact (Basis26.FourthKernelBasis.fourthKernelBasis A H
      (Sum.inl (Sum.inl (Sum.inr omega)))).property
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis,
      Module.Basis.reindex_apply]
    change Basis26.FourthRow.shearedCoefficientBasis S H
        (Sum.inr (Sum.inl (Sum.inr terminal))) ∈ _
    rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel]
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernelInCoefficientSpace]
    exact (Basis26.FourthKernelBasis.fourthKernelBasis A H
      (Sum.inl (Sum.inr terminal))).property
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis,
      Module.Basis.reindex_apply]
    change Basis26.FourthRow.shearedCoefficientBasis S H
        (Sum.inr (Sum.inr residual)) ∈ _
    rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel]
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernelInCoefficientSpace]
    exact (Basis26.FourthKernelBasis.fourthKernelBasis A H
      (Sum.inr residual)).property

/-- If every Lemma A.2 coordinate of a fourth source (head, `A₇` range and `Psi7b`) vanishes,
then the coefficient reconstructed from that source belongs to the post-A2 kernel. -/
theorem Basis26.FourthRow.coefficient_mem_fourthA2Kernel_of_a2Source_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (f : Basis26.FourthRow.CoefficientSplitIndex S H → F2)
    (hhead : ∀ head : Basis26.FourthRow.HeadIndex S,
      f (Sum.inl (Sum.inl head)) = 0)
    (hrange : ∀ range : Fin (S.a7RangeRank H),
      f (Sum.inl (Sum.inr (Sum.inl range))) = 0)
    (hpsi : ∀ psi : Fin (S.a7KernelRank H),
      f (Sum.inr (Sum.inl psi)) = 0) :
    (Basis26.FourthRow.liveStaticCoefficientBasis S H).equivFun.symm f ∈
      NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
  let b := Basis26.FourthRow.liveStaticCoefficientBasis S H
  let coefficient := b.equivFun.symm f
  have hrepr (j : Basis26.FourthRow.CoefficientSplitIndex S H) :
      b.repr coefficient j = f j := by
    exact congrFun (b.equivFun.apply_symm_apply f) j
  change coefficient ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis
  unfold NormalForm.BlockCount.fourthA2Kernel
  rw [LinearMap.mem_ker]
  let projection :=
    NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  calc
    projection coefficient =
        projection (∑ j, (b.repr coefficient) j • b j) := by
      exact congrArg projection (b.sum_repr coefficient).symm
    _ = ∑ j, (b.repr coefficient) j • projection (b j) := by
      rw [map_sum]
      simp only [map_smul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rcases j with (head | (range | deltaOne)) | (psi | rest)
      · rw [hrepr, hhead, zero_smul]
      · rw [hrepr, hrange, zero_smul]
      · have hmem :=
          Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
            A S H deltaOne
        unfold NormalForm.BlockCount.fourthA2Kernel at hmem
        rw [LinearMap.mem_ker] at hmem
        change projection (b (Sum.inl (Sum.inr (Sum.inr deltaOne)))) = 0 at hmem
        rw [hmem, smul_zero]
      · rw [hrepr, hpsi, zero_smul]
      · have hmem :=
          Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
            A S H rest
        unfold NormalForm.BlockCount.fourthA2Kernel at hmem
        rw [LinearMap.mem_ker] at hmem
        change projection (b (Sum.inr (Sum.inr rest))) = 0 at hmem
        rw [hmem, smul_zero]

end Grassmann.Pseudorandom
