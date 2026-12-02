import Grassmann.Pseudorandom.Basis26.ExtendedBasis

/-!
# Kernel-block extension identities

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). A
coordinate change on the form-(18) variables is extended to the original ambient space by the
identity on the two kernel blocks (`extendFinsuppLinearEquivByTwoKernelBlocks`). This file
records how the extension acts on embedded form-(18) vectors and on transformed coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Extending a coordinate equivalence `e` by the two kernel blocks commutes with the embedding of
the old block: an embedded vector `v` is sent to the embedding of `e v`. -/
theorem Basis26.extendByKernelBlocks_apply_fullVariables
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (v : oldIndex →₀ F2) :
    extendFinsuppLinearEquivByTwoKernelBlocks
        (firstKernel := firstKernel) (fourwiseKernel := fourwiseKernel) e
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) v) =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl) (e v) := by
  simp [extendFinsuppLinearEquivByTwoKernelBlocks, Finsupp.embDomain_trans_apply]

/-- A transformed old-block coordinate of the extension depends only on the old-block part of the
coordinates; both kernel blocks are ignored. -/
theorem Basis26.extendByKernelBlocks_apply_oldCoordinate
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (coords : ((oldIndex ⊕ firstKernel) ⊕ fourwiseKernel) →₀ F2)
    (j : newIndex) :
    extendFinsuppLinearEquivByTwoKernelBlocks e coords
        (Sum.inl (Sum.inl j)) =
      e (((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) j := by
  simp [extendFinsuppLinearEquivByTwoKernelBlocks]

end Grassmann.Pseudorandom
