import Grassmann.Pseudorandom.Basis26.FirstRowSupport.OuterAxes

/-!
# Quotient-kernel support away from Q-Omega

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the basis vectors of the two quotient-kernel
blocks (the first-three and the fourwise intersection) are static and have zero coordinate on
both static Q-Omega blocks.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A basis vector of the first-three intersection kernel block has zero coordinate on both
static Q-Omega blocks. -/
theorem Basis26.Source.firstKernelAtom_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2) (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  rcases omega with omega | omega <;>
    simp [staticKernel, Basis26.Source.qOmegaStaticIndex,
      Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
      cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]

/-- A basis vector of the fourwise intersection kernel block has zero coordinate on both static
Q-Omega blocks. -/
theorem Basis26.Source.fourwiseKernelAtom_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2) (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  rcases omega with omega | omega <;>
    simp [staticKernel, Basis26.Source.qOmegaStaticIndex,
      Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
      cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]

end Grassmann.Pseudorandom
