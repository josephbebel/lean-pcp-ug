import Grassmann.Pseudorandom.Basis26.GraphBasis

/-!
# Residual ordering of the simultaneous basis

The simultaneous A₇ basis of the basis-(26) construction (Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion*, Section 5.5 and Appendix A), the basis after the Step
2 change of §5.5 (which splits `A₇` into `A₇a`, `A₇b` and changes the `p_{Δ₀}` basis, simultaneously
on the matched `q_{Δ₀}` copy), already contains every block of the paper with its coordinates. This
file reassociates its index type as `residual ⊕ AYZ` (`AYZ` collects the `a`, `y` and `z` blocks),
with the residual part in the order used by the residual routing of equation (29). The reordering is
a pure `Sum` reassociation (`FinePartition.SevenBlockData.separateSimultaneousResidualEquiv`); no
cardinality equivalence or new basis choice occurs.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `P`-copy residual block of the simultaneous basis: the matched `p` coordinates after the
A₇ change (the split `Δ₀` block and the other Lemma A.3 blocks) followed by the pure-left `u`
coordinates. -/
abbrev FinePartition.SevenBlockData.simultaneousPIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  (S.qDelta0SplitIndex H ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) ⊕
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A

/-- The `Q`-copy residual block of the simultaneous basis: the matched `q` coordinates after the
A₇ change (the split `Δ₀` block and the other Lemma A.3 blocks) followed by the pure-right `w`
coordinates. -/
abbrev FinePartition.SevenBlockData.simultaneousQIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  (S.qDelta0SplitIndex H ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) ⊕
    NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A

/-- The index type of the `z_{Ψ₇}` block (the pivots of `A₇`), split by Step 2 into its range
part `Ψ₇a` and kernel part `Ψ₇b`. -/
abbrev FinePartition.SevenBlockData.simultaneousZ7Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  S.a7DomainIndex H

/-- The index type of the two kernel blocks of the original ambient space: bases of the
intersection of the first three rowspaces and of the fourwise intersection. -/
abbrev Basis26.GraphKernelIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :=
  Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- The non-AYZ part of the simultaneous basis index, in the input order of the residual
equivalence of equation (29): core, `P` copy, `Q` copy, `z_{Ψ₇}` split, and the two intersection
kernels. -/
abbrev FinePartition.SevenBlockData.simultaneousResidualIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  ((FinePartition.MatchedCoreCoordinates.CoreVIndex A ⊕
      (S.simultaneousPIndex H ⊕ S.simultaneousQIndex H)) ⊕
    S.simultaneousZ7Index H) ⊕ Basis26.GraphKernelIndex A

/-- The `Sum` reassociation that puts the `P`/`Q` heads and the `z_{Ψ₇}` block into residual order
and moves AYZ to the end.

It is stated for arbitrary types, so that elaborating its pattern matches does not unfold the
submodules and graph ranges of the geometric index types. -/
def simultaneousResidualReassocEquiv
    (V PTail PStatic QTail QStatic AYZ P0 Q0 Z R G : Type*) :
    ((((((V ⊕ ((PTail ⊕ PStatic) ⊕ (QTail ⊕ QStatic))) ⊕ AYZ) ⊕ Q0) ⊕
        (Z ⊕ P0)) ⊕ R) ⊕ G) ≃
      ((((V ⊕ (((P0 ⊕ PTail) ⊕ PStatic) ⊕
        ((Q0 ⊕ QTail) ⊕ QStatic))) ⊕ Z) ⊕ (R ⊕ G)) ⊕ AYZ) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl v))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl v)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl pTail))))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        (Sum.inl (Sum.inr pTail))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inl (Sum.inr pureLeft))))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        (Sum.inr pureLeft)))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl qTail))))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inr qTail))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight))))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inr pureRight)))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr ayz)))) =>
      Sum.inr ayz
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr qDelta0))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl qDelta0))))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl z7))) =>
      Sum.inl (Sum.inl (Sum.inr z7))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr pDelta0))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        (Sum.inl (Sum.inl pDelta0))))))
    | Sum.inl (Sum.inr firstKernel) =>
      Sum.inl (Sum.inr (Sum.inl firstKernel))
    | Sum.inr fourwiseKernel =>
      Sum.inl (Sum.inr (Sum.inr fourwiseKernel))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl v))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl v)))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        (Sum.inl (Sum.inl pDelta0)))))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inr pDelta0)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        (Sum.inl (Sum.inr pTail)))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl pTail)))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        (Sum.inr pureLeft))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inl (Sum.inr pureLeft)))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl qDelta0)))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr qDelta0)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inr qTail)))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl qTail)))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inr pureRight))))) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight)))))))
    | Sum.inl (Sum.inl (Sum.inr z7)) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl z7)))
    | Sum.inl (Sum.inr (Sum.inl firstKernel)) =>
      Sum.inl (Sum.inr firstKernel)
    | Sum.inl (Sum.inr (Sum.inr fourwiseKernel)) =>
      Sum.inr fourwiseKernel
    | Sum.inr ayz =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr ayz))))
  left_inv x := by
    rcases x with (((((base | qDelta0) | (z7 | pDelta0)) | firstKernel) |
      fourwiseKernel))
    · rcases base with rest | ayz
      · rcases rest with v | sides
        · rfl
        · rcases sides with p | q
          · rcases p with pTail | pureLeft <;> rfl
          · rcases q with qTail | pureRight <;> rfl
      · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with residual | ayz
    · rcases residual with coreZ | kernels
      · rcases coreZ with coreSides | z7
        · rcases coreSides with v | sides
          · rfl
          · rcases sides with p | q
            · rcases p with d0Tail | pureLeft
              · rcases d0Tail with pDelta0 | pTail <;> rfl
              · rfl
            · rcases q with d0Tail | pureRight
              · rcases d0Tail with qDelta0 | qTail <;> rfl
              · rfl
        · rfl
      · rcases kernels with firstKernel | fourwiseKernel <;> rfl
    · rfl

/-- The simultaneous original-ambient basis index, reassociated as `residual ⊕ AYZ`. Each
summand keeps its constructor: the two range/complement `Δ₀` copies become the `P` and `Q`
heads, and the range/kernel copy becomes the `z_{Ψ₇}` head. -/
def FinePartition.SevenBlockData.separateSimultaneousResidualEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    ((S.fullA7SimultaneousCoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
      (S.simultaneousResidualIndex A H ⊕
        Fourier.NormalForm.CleanKAYZCopiesIndex
          S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :=
  simultaneousResidualReassocEquiv
    (FinePartition.MatchedCoreCoordinates.CoreVIndex A)
    (FinePartition.A7.CoefficientShear.FineNonDeltaIndex H)
    (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (FinePartition.A7.CoefficientShear.FineNonDeltaIndex H)
    (NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (Fourier.NormalForm.CleanKAYZCopiesIndex
      S.n1 S.n2 S.n3 S.n4 S.n5 S.n6)
    (S.qDelta0SplitIndex H)
    (S.qDelta0SplitIndex H)
    (S.simultaneousZ7Index H)
    (Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))

end Grassmann.Pseudorandom
