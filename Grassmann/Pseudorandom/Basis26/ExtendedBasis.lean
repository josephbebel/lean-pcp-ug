import Grassmann.Pseudorandom.Basis26.MappedBasis

/-!
# Basis (26) on the original ambient space

The basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), §5.5, on the original ambient space. The original ambient basis
`NormalForm.ambientBasis` already contains the two canonical kernel completions used to pull the
form-(18) basis back through the first-three and fourwise quotients. This file extends the
coordinate change to basis (26) (the Lemma A.2 and Lemma A.3 coordinate changes, the Step-2
split of `A₇` and the Step-3 treatment of `A₁₁`, the families `{z_k + σ(p,u) | k ∈ Ψ₇}` and
`{q_j + σ(v,u) | j ∈ Ω₂}` of the basis of `rowspan(M₄)`) by the identity on those kernel
coordinates and composes it with the representation map of `NormalForm.ambientBasis`, so that the
coordinates of `basis26OriginalAmbientBasisDirect` are by definition the transformed ambient
coordinates (`basis26OriginalAmbientBasisDirect_repr` is `rfl`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Extends a coordinate equivalence `e` of finitely supported functions by the identity on two
further kernel blocks: `((old ⊕ first) ⊕ fourwise) →₀ F2 ≃ ((new ⊕ first) ⊕ fourwise) →₀ F2`.
Both the original-ambient basis and the simultaneous Step-2 refinement (the change of `p_{Δ₀}`
repeated on `q_{Δ₀}`) use this extension. -/
noncomputable def extendFinsuppLinearEquivByTwoKernelBlocks
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2)) :
    (((oldIndex ⊕ firstKernel) ⊕ fourwiseKernel) →₀ F2) ≃ₗ[F2]
      (((newIndex ⊕ firstKernel) ⊕ fourwiseKernel) →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
    (((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans <|
        (e.prodCongr (LinearEquiv.refl F2 _)).trans
          (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm).prodCongr
      (LinearEquiv.refl F2 _)).trans
        (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- Extending a coordinate equivalence by two kernel blocks sends an old-block
singleton to the canonical old-block embedding of its transformed
coefficients. -/
@[simp]
theorem extendFinsuppLinearEquivByTwoKernelBlocks_single_old
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (j : oldIndex) (a : F2) :
    extendFinsuppLinearEquivByTwoKernelBlocks
        (firstKernel := firstKernel) (fourwiseKernel := fourwiseKernel) e
        (Finsupp.single (Sum.inl (Sum.inl j)) a) =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (e (Finsupp.single j a)) := by
  ext ((k | k) | k)
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
    change (e (Finsupp.single j a)) k =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (e (Finsupp.single j a))
        ((Function.Embedding.inl.trans Function.Embedding.inl) k)
    exact (Finsupp.embDomain_apply_self
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (e (Finsupp.single j a)) k).symm
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
    rw [Finsupp.embDomain_of_notMem_range]
    rintro ⟨x, h⟩
    simp at h
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
    rw [Finsupp.embDomain_of_notMem_range]
    rintro ⟨x, h⟩
    simp at h

/-- Extending a coordinate equivalence by two kernel blocks fixes every
first-kernel coordinate vector. -/
@[simp]
theorem extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (k : firstKernel) (a : F2) :
    extendFinsuppLinearEquivByTwoKernelBlocks
        (fourwiseKernel := fourwiseKernel) e
        (Finsupp.single (Sum.inl (Sum.inr k)) a) =
      Finsupp.single (Sum.inl (Sum.inr k)) a := by
  ext ((j | j) | j)
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]

/-- Extending a coordinate equivalence by two kernel blocks fixes every
fourwise-kernel coordinate vector. -/
@[simp]
theorem extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (k : fourwiseKernel) (a : F2) :
    extendFinsuppLinearEquivByTwoKernelBlocks
        (firstKernel := firstKernel) e
        (Finsupp.single (Sum.inr k) a) =
      Finsupp.single (Sum.inr k) a := by
  ext ((j | j) | j)
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]
  · simp [extendFinsuppLinearEquivByTwoKernelBlocks]

/-- Extend the basis-(26) coordinate change from the first-three
quotient to the original ambient, acting identically on the first-three and
fourwise kernel coordinates. -/
noncomputable def FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) ≃ₗ[F2]
      (((S.fullA7CoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) := by
  exact extendFinsuppLinearEquivByTwoKernelBlocks
    (S.fullBasis26CoordinateEquiv A hnormal hUsup H)

/-- The basis (26) of the original generated ambient space: its coordinate map is the
representation map of `NormalForm.ambientBasis` followed by
`fullBasis26OriginalCoordinateEquiv`. -/
noncomputable def FinePartition.SevenBlockData.basis26OriginalAmbientBasisDirect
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis
      ((S.fullA7CoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
      F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  Module.Basis.ofRepr
    ((NormalForm.ambientBasis
      A hnormal hPairDis hUsup).repr.trans
        (S.fullBasis26OriginalCoordinateEquiv A hnormal hUsup H))

/-- The coordinates of `basis26OriginalAmbientBasisDirect` are the `NormalForm.ambientBasis`
coordinates transformed by `fullBasis26OriginalCoordinateEquiv`. -/
theorem FinePartition.SevenBlockData.basis26OriginalAmbientBasisDirect_repr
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    (S.basis26OriginalAmbientBasisDirect A hnormal hUsup H).repr x =
      S.fullBasis26OriginalCoordinateEquiv A hnormal hUsup H
        ((NormalForm.ambientBasis
          A hnormal hPairDis hUsup).repr x) := by
  rfl

end Grassmann.Pseudorandom
