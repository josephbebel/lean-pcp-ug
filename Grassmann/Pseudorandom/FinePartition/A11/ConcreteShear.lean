import Grassmann.Pseudorandom.FinePartition.A11.ConcreteLift
import Grassmann.Pseudorandom.FinePartition.A11.CoordinateBasis

/-!
# Concrete A₁₁ shear

Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), for the concrete family A₁₁ = {q_j + σ(v,u,w) : j ∈ Ω₂} of basis
(19). The general image/kernel shear of `FinePartition.A11.CoordinateBasis` is applied to the
subspace `fineA11Submodule` spanned by the Lemma A.3 lifts of the A₁₁ rows, with the pure-left
`u` coordinates as the projected component. The image part is the `u` contribution absorbed
into A₁₂ = {u_i + σ(v,w) : i ∈ Γ}; the kernel part is the retained A₁₁ coefficient subspace.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The rank of the pure-left `u` projection on `fineA11Submodule`: the number of A₁₁
directions absorbed into the enlarged A₁₂ block. -/
noncomputable def FinePartition.A11.ConcreteShear.fineA11AbsorbedCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  Module.finrank F2
    (LinearMap.range
      (FinePartition.GraphSplits.a11Projection (FinePartition.A11.ConcreteLift.fineA11Submodule A H)))

/-- The dimension of the kernel of the pure-left `u` projection on `fineA11Submodule`: the number
of A₁₁ rows retained after removing their `u` image. -/
noncomputable def FinePartition.A11.ConcreteShear.fineA11RetainedCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  Module.finrank F2
    (LinearMap.ker
      (FinePartition.GraphSplits.a11Projection (FinePartition.A11.ConcreteLift.fineA11Submodule A H)))

/-- The Step-3 image/kernel split accounts for all `|Ω₂|` original A₁₁ rows. -/
theorem FinePartition.A11.ConcreteShear.fineA11_absorbed_add_retained
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    FinePartition.A11.ConcreteShear.fineA11AbsorbedCount A H +
        FinePartition.A11.ConcreteShear.fineA11RetainedCount A H =
      Fintype.card H.omega2 := by
  let C := FinePartition.A11.ConcreteLift.fineA11Submodule A H
  let : AddCommGroup C := Submodule.addCommGroup C
  let f := FinePartition.GraphSplits.a11Projection C
  let hC : Module.Finite F2 C :=
    FinePartition.A11.ConcreteLift.fineA11Submodule_moduleFinite A H
  have hnullity :
      Module.finrank F2 (LinearMap.range f) +
          Module.finrank F2 (LinearMap.ker f) =
        Module.finrank F2 C :=
    @LinearMap.finrank_range_add_finrank_ker F2 C _ _ _ _ _ _ _ _ hC f
  rw [show Module.finrank F2 C = Fintype.card H.omega2 from
    FinePartition.A11.ConcreteLift.fineA11Submodule_finrank A H] at hnullity
  exact hnullity

/-- The Step-3 sheared basis of `fineA11Submodule`, indexed by the image and kernel of its
pure-left `u` projection (`CoordinateBasis.shearedCoordinateBasis`). -/
noncomputable def FinePartition.A11.ConcreteShear.fineA11ShearedBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :=
  by
    let C := FinePartition.A11.ConcreteLift.fineA11Submodule A H
    letI hRange : Module.Finite F2
        (LinearMap.range (FinePartition.GraphSplits.a11Projection C)) :=
      FinePartition.A11.ConcreteLift.fineA11ProjectionRange_moduleFinite A H
    letI hKernel : Module.Finite F2
        (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :=
      FinePartition.A11.ConcreteLift.fineA11ProjectionKernel_moduleFinite A H
    exact @FinePartition.A11.CoordinateBasis.shearedCoordinateBasis
      _ _ _ _ _ _ _ _ C hRange hKernel

/-- A retained A₁₁ basis vector, viewed in the full form-(18) coefficient space. -/
noncomputable def FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (k : FinePartition.A11.CoordinateBasis.KernelIndex
      (FinePartition.A11.ConcreteLift.fineA11Submodule A H)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2 :=
  by
    let C := FinePartition.A11.ConcreteLift.fineA11Submodule A H
    letI hKernel : Module.Finite F2
        (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :=
      FinePartition.A11.ConcreteLift.fineA11ProjectionKernel_moduleFinite A H
    exact (((@FinePartition.A11.CoordinateBasis.kernelBasis
        _ _ _ _ _ _ _ _ C hKernel k : C) :
        FinePartition.FourthRowRank.PureLeftCoeff A ×
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))).2

/-- Every retained A₁₁ coefficient has zero pure-left `u` readout. -/
theorem FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient_pureLeft_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (k : FinePartition.A11.CoordinateBasis.KernelIndex
      (FinePartition.A11.ConcreteLift.fineA11Submodule A H)) :
    FinePartition.FourthRowRank.pureLeftProj A U
      (FinePartition.A11.ConcreteShear.fineA11RetainedCoefficient A H k) = 0 := by
  let C := FinePartition.A11.ConcreteLift.fineA11Submodule A H
  let hKernel : Module.Finite F2
      (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :=
    FinePartition.A11.ConcreteLift.fineA11ProjectionKernel_moduleFinite A H
  let c : C := @FinePartition.A11.CoordinateBasis.kernelBasis
    _ _ _ _ _ _ _ _ C hKernel k
  have hc : FinePartition.GraphSplits.a11Projection C c = 0 :=
    @FinePartition.A11.CoordinateBasis.projection_apply_kernelBasis
      _ _ _ _ _ _ _ _ C hKernel k
  have hgraph := FinePartition.A11.ConcreteLift.fineA11Submodule_fst_eq_pureLeftProj_snd A H c
  change ((c : FinePartition.FourthRowRank.PureLeftCoeff A ×
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))).1 = 0 at hc
  rw [hgraph] at hc
  exact hc

end Grassmann.Pseudorandom
