import Grassmann.Pseudorandom.Basis26.Private.StaticCoordinates

/-!
# Private `Δ` coordinates in basis (26)

The `P`- and `Q`-copies of the private coordinates `Δ_[2:m]` in the simultaneous static index of
the basis (26) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*, ECCC TR18-006, §5.5), as used in equation (30). The file also shows that the basis
vectors of the two quotient kernels (first-three and fourwise intersections) have no component
on either copy.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The static index of the `P`-copy of the private coordinate `Δ_delta` in the simultaneous
basis. -/
def Basis26.Source.pDeltaStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticIndex A :=
  source.privatePStaticIndex A (Sum.inl (Sum.inl delta))

/-- The static index of the `Q`-copy of the private coordinate `Δ_delta` in the simultaneous
basis. -/
def Basis26.Source.qDeltaStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (delta : Fin source.deltaTailCount) :
    source.simultaneousStaticIndex A :=
  source.privateQStaticIndex A (Sum.inl (Sum.inl delta))

/-- The static index of a private `Δ_[2:m]` coordinate: the `P`-copy on `Sum.inl`, the `Q`-copy
on `Sum.inr`. -/
def Basis26.Source.privateDeltaStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    Fin source.deltaTailCount ⊕ Fin source.deltaTailCount →
      source.simultaneousStaticIndex A
  | Sum.inl delta => source.pDeltaStaticIndex A delta
  | Sum.inr delta => source.qDeltaStaticIndex A delta

/-- A first-three quotient-kernel basis vector has zero coordinate on either private `Δ` copy. -/
theorem Basis26.Source.firstKernelAtom_privateDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0 := by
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
  rcases slot with delta | delta
  · simp [staticKernel, Basis26.Source.privateDeltaStaticIndex,
      Basis26.Source.pDeltaStaticIndex, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex]
  · simp [staticKernel, Basis26.Source.privateDeltaStaticIndex,
      Basis26.Source.qDeltaStaticIndex, Basis26.Source.privateQStaticIndex,
      cleanKStaticPrivateQIndex, cleanKStaticDeltaTailQIndex]

/-- A fourwise quotient-kernel basis vector has zero coordinate on either private `Δ` copy. -/
theorem Basis26.Source.fourwiseKernelAtom_privateDelta_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0 := by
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
  rcases slot with delta | delta
  · simp [staticKernel, Basis26.Source.privateDeltaStaticIndex,
      Basis26.Source.pDeltaStaticIndex, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex]
  · simp [staticKernel, Basis26.Source.privateDeltaStaticIndex,
      Basis26.Source.qDeltaStaticIndex, Basis26.Source.privateQStaticIndex,
      cleanKStaticPrivateQIndex, cleanKStaticDeltaTailQIndex]

end Grassmann.Pseudorandom
