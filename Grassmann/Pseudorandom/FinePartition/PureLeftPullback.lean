import Grassmann.Pseudorandom.FinePartition.Core.PQLift

/-!
# Pure-left pullback basis

Lemma 5.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), completes the basis (19) of `rowspan(M₄)` with the families
`A₁₂ = {u_i + σ(v,w) | i ∈ Γ}` and `A₁₃`, a basis of `rowspan(M₄) ∩ Span(v,w)`. After the
Lemma A.2 blocks `A₁`–`A₇` and the core `p/q` rows (the Lemma A.3 blocks `A₈`–`A₁₁`) have
been removed, `A₁₂` consists of lifts of a basis of the image of the remaining fourth-row
(`M₄`) vectors under the pure-left projection (onto the `u` coordinates of form (18)), and
`A₁₃` is a basis of the kernel of that projection. This file constructs their union,
`pureLeftPullbackBasis`, as a basis of the fourth-row residual after the `p/q` block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- The images of the canonical range-basis lifts are linearly independent in
the ambient codomain. -/
theorem linearMapRangeBasisLift_projected_linearIndependent
    {K : Type u} {E : Type v} {F : Type w}
    [DivisionRing K] [AddCommGroup E] [AddCommGroup F]
    [Module K E] [Module K F]
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)] :
    LinearIndependent K (f ∘ linearMapRangeBasisLift f) := by
  have hbasis : LinearIndependent K
      (fun j => (linearMapRangeFinBasis f j : F)) :=
    submoduleBasis_coe_linearIndependent
      (LinearMap.range f) (linearMapRangeFinBasis f)
  convert hbasis using 1
  funext j
  exact linearMapRangeBasisLift_apply f j

/-- The `A₁₂` index `Γ`: one pivot for every dimension of the range of the remaining
pure-left projection. -/
abbrev FinePartition.PureLeftPullback.A12Index
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)

/-- The kernel of the remaining pure-left projection is finite-dimensional. -/
theorem FinePartition.PureLeftPullback.pureLeftResidualKernel_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Module.Finite F2
      (LinearMap.ker
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup
      ↥(LinearMap.ker
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) :=
    Submodule.addCommGroup _
  have hfinite :
      FiniteDimensional F2 ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    FinePartition.CorePQLift.fourthAfterPQ_moduleFinite A
      (U := U) (hPairDis := hPairDis)
  exact @FiniteDimensional.of_injective F2 _ _ _ _ _ _ _
    (LinearMap.ker
      (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)).subtype
    (Submodule.subtype_injective _) hfinite

/-- The range of the remaining pure-left projection is finite-dimensional. -/
theorem FinePartition.PureLeftPullback.pureLeftResidualRange_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Module.Finite F2
      (LinearMap.range
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) := by
  let : Module.Finite F2 F2 := Module.Finite.self F2
  let : Module.Finite F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
    Module.Finite.finsupp
  exact Submodule.finiteDimensional_of_le
    (K := F2) (V := FinePartition.FourthRowRank.PureLeftCoeff A)
    (S₁ := LinearMap.range
      (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis))
    (S₂ := ⊤) le_top

/-- The `A₁₃` index: `Fin` of the dimension of the kernel of the remaining pure-left
projection. -/
abbrev FinePartition.PureLeftPullback.A13Index
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  Fin (Module.finrank F2
    (LinearMap.ker
      (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)))

/-- The canonical basis of the remaining pure-left projection image. -/
noncomputable def FinePartition.PureLeftPullback.a12ImageBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Module.Basis (FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis)) F2
      (LinearMap.range
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  letI : Module.Finite F2
      (LinearMap.range
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) :=
    FinePartition.PureLeftPullback.pureLeftResidualRange_moduleFinite A
      (U := U) (hPairDis := hPairDis)
  exact linearMapRangeFinBasis
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)

/-- Canonical `A₁₂` representatives of the basis of the remaining pure-left image. -/
noncomputable def FinePartition.PureLeftPullback.a12Lift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis) →
      FinePartition.FourthRowRank.fourthAfterPQ A hPairDis := by
  intro j
  exact Classical.choose (FinePartition.PureLeftPullback.a12ImageBasis A j).2

/-- Canonical `A₁₃` basis vectors, included in the fourth-row residual after the `p/q`
block. -/
noncomputable def FinePartition.PureLeftPullback.a13BasisInclusion
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    FinePartition.PureLeftPullback.A13Index A (hPairDis := hPairDis) →
      FinePartition.FourthRowRank.fourthAfterPQ A hPairDis := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  letI : Module.Finite F2
      (LinearMap.ker
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) :=
    FinePartition.PureLeftPullback.pureLeftResidualKernel_moduleFinite A
      (U := U) (hPairDis := hPairDis)
  exact linearMapKernelBasisInclusion
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)

/-- The index `A₁₂ ⊕ A₁₃` of the basis of the fourth-row residual after the `p/q` block. -/
abbrev FinePartition.PureLeftPullback.PureLeftPullbackIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis) ⊕
    FinePartition.PureLeftPullback.A13Index A (hPairDis := hPairDis)

/-- The `A₁₂ ∪ A₁₃` pullback basis of the fourth-row residual after the `p/q` block. -/
@[irreducible]
noncomputable def FinePartition.PureLeftPullback.pureLeftPullbackBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Module.Basis (FinePartition.PureLeftPullback.PureLeftPullbackIndex A
      (hPairDis := hPairDis)) F2
      (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  let f := FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
  letI : AddCommGroup ↥(LinearMap.ker f) := Submodule.addCommGroup _
  letI : Module.Finite F2 (LinearMap.range f) :=
    FinePartition.PureLeftPullback.pureLeftResidualRange_moduleFinite A
      (U := U) (hPairDis := hPairDis)
  letI : Module.Finite F2 (LinearMap.ker f) :=
    FinePartition.PureLeftPullback.pureLeftResidualKernel_moduleFinite A
      (U := U) (hPairDis := hPairDis)
  exact NormalForm.PullbackBasis.pullbackCompletionBasis f
    (FinePartition.PureLeftPullback.a12Lift A (hPairDis := hPairDis))
    (FinePartition.PureLeftPullback.a13BasisInclusion A (hPairDis := hPairDis))
    (by
      have hbasis : LinearIndependent F2
          (fun j => ((FinePartition.PureLeftPullback.a12ImageBasis A j : LinearMap.range f) :
            FinePartition.FourthRowRank.PureLeftCoeff A)) :=
        submoduleBasis_coe_linearIndependent
          (LinearMap.range f) (FinePartition.PureLeftPullback.a12ImageBasis A)
      rw [show
        f ∘ FinePartition.PureLeftPullback.a12Lift A =
          fun j => ((FinePartition.PureLeftPullback.a12ImageBasis A j : LinearMap.range f) :
            FinePartition.FourthRowRank.PureLeftCoeff A) by
        funext j
        exact Classical.choose_spec (FinePartition.PureLeftPullback.a12ImageBasis A j).2]
      exact hbasis)
    (by
      rw [Submodule.map_span, ← Set.range_comp]
      have hfun :
          f ∘ FinePartition.PureLeftPullback.a12Lift A =
            fun j => ((FinePartition.PureLeftPullback.a12ImageBasis A j : LinearMap.range f) :
              FinePartition.FourthRowRank.PureLeftCoeff A) := by
        funext j
        exact Classical.choose_spec (FinePartition.PureLeftPullback.a12ImageBasis A j).2
      rw [hfun]
      exact submodule_span_subtype_basis_eq
        (LinearMap.range f) (FinePartition.PureLeftPullback.a12ImageBasis A))
    (linearMapKernelBasisInclusion_linearIndependent f)
    (linearMapKernelBasisInclusion_span f)

/-- The left branch of the residual basis is exactly the chosen `A₁₂` lift. -/
theorem FinePartition.PureLeftPullback.pureLeftPullbackBasis_apply_a12
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (j : FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis)) :
    FinePartition.PureLeftPullback.pureLeftPullbackBasis A
        (Sum.inl j : FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)) =
      FinePartition.PureLeftPullback.a12Lift A (hPairDis := hPairDis) j := by
  unfold FinePartition.PureLeftPullback.pureLeftPullbackBasis
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply,
    Sum.elim_inl]

/-- The right branch of the residual basis is exactly the included `A₁₃`
kernel basis. -/
theorem FinePartition.PureLeftPullback.pureLeftPullbackBasis_apply_a13
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (j : FinePartition.PureLeftPullback.A13Index A (hPairDis := hPairDis)) :
    FinePartition.PureLeftPullback.pureLeftPullbackBasis A
        (Sum.inr j : FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)) =
      FinePartition.PureLeftPullback.a13BasisInclusion A (hPairDis := hPairDis) j := by
  unfold FinePartition.PureLeftPullback.pureLeftPullbackBasis
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply,
    Sum.elim_inr]

/-- The pure-left projection of every `A₁₂` basis vector is the corresponding vector of the
canonical basis of the pure-left image. -/
theorem FinePartition.PureLeftPullback.pureLeftProjOnA12Lift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (j : FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
        (FinePartition.PureLeftPullback.a12Lift A (hPairDis := hPairDis) j) =
      FinePartition.PureLeftPullback.a12ImageBasis A j := by
  exact Classical.choose_spec (FinePartition.PureLeftPullback.a12ImageBasis A j).2

/-- Every `A₁₃` basis vector is killed by the remaining pure-left projection. -/
theorem FinePartition.PureLeftPullback.pureLeftProjOnA13BasisInclusion
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (j : FinePartition.PureLeftPullback.A13Index A (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
        (FinePartition.PureLeftPullback.a13BasisInclusion A (hPairDis := hPairDis) j) = 0 := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup
      ↥(LinearMap.ker
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) :=
    Submodule.addCommGroup _
  let : Module.Finite F2
      (LinearMap.ker
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)) :=
    FinePartition.PureLeftPullback.pureLeftResidualKernel_moduleFinite A
      (U := U) (hPairDis := hPairDis)
  exact (linearMapKernelFinBasis
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis) j).2

end Grassmann.Pseudorandom
