import Grassmann.Pseudorandom.FinePartition.PureLeftPullback

/-!
# Fourth-row kernel basis

Part of the construction of basis (19)/(26) in Khot–Minzer–Safra, "Pseudorandom sets in
Grassmann graph have near-perfect expansion" (ECCC TR18-006), §§5.4–5.5. This file gives a basis
of the kernel of the fourth-row A2 projection (`NormalForm.BlockCount.fourthA2Kernel`; the A2
projection keeps the `a, y, z` coordinates to which Lemma A.2 applies, so its kernel is the part
of `rowspan(M₄)` in the core variables `v, p, u, q, w`), indexed by `A₈ … A₁₁ ⊕ (A₁₂ ⊕ A₁₃)`.
The `A₈ … A₁₁` vectors are the Lemma A.3 lifts of a basis of the core `P`/`Q` block
(`FinePartition.CorePQLift.fineCorePQLift`), and the `A₁₂`/`A₁₃` vectors (Lemma 5.4) are a basis
of the kernel of the core `P`/`Q` projection. The file also computes the coordinates of a
kernel vector in the `A₈ … A₁₁` directions.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

/-- The `A₁₂`/`A₁₃` residual basis, included into the kernel of the fourth-row A2 projection. -/
noncomputable def Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    FinePartition.PureLeftPullback.PureLeftPullbackIndex A (hPairDis := hPairDis) →
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  fun s => FinePartition.PureLeftPullback.pureLeftPullbackBasis A s

/-- The included `A₁₂`/`A₁₃` residual basis is linearly independent in the kernel of the A2
projection. -/
theorem Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    LinearIndependent F2
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
        (hPairDis := hPairDis)) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  exact submoduleBasis_coe_linearIndependent
    (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis)
    (FinePartition.PureLeftPullback.pureLeftPullbackBasis A)

/-- The included `A₁₂`/`A₁₃` basis spans the kernel of the core `P`/`Q` projection on the
kernel of the A2 projection. -/
theorem Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_span
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Submodule.span F2
        (Set.range
          (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
            (hPairDis := hPairDis))) =
      FinePartition.FourthRowRank.fourthAfterPQ A hPairDis := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  exact submodule_span_subtype_basis_eq
    (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis)
    (FinePartition.PureLeftPullback.pureLeftPullbackBasis A)

/-- The index type of the basis of the A2-projection kernel: the `A₈ … A₁₁` index followed by
the `A₁₂`/`A₁₃` index. -/
abbrev Basis26.FourthKernelBasis.FourthKernelBasisIndex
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
  FinePartition.CorePQLift.FineCorePQIndex H ⊕
    FinePartition.PureLeftPullback.PureLeftPullbackIndex A (hPairDis := hPairDis)

/-- The `A₈ … A₁₁ ⊕ A₁₂ ⊕ A₁₃` basis of the kernel of the fourth-row A2 projection, completing
the `A₈ … A₁₁` lifts by the `A₁₂`/`A₁₃` basis. -/
@[irreducible]
noncomputable def Basis26.FourthKernelBasis.fourthKernelBasis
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
    Module.Basis (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) F2
      (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let f := FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
  exact NormalForm.PullbackBasis.pullbackCompletionBasis f
    (FinePartition.CorePQLift.fineCorePQLift A H)
    (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A (hPairDis := hPairDis))
    (FinePartition.CorePQLift.fineCorePQLift_projected_linearIndependent A H)
    (FinePartition.CorePQLift.fineCorePQLift_map_span A H)
    (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_linearIndependent A
      (hPairDis := hPairDis))
    (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_span A
      (hPairDis := hPairDis))

/-- The `A₈ … A₁₁` part of the A2-projection kernel basis consists of the Lemma A.3 lifts
`FinePartition.CorePQLift.fineCorePQLift`. -/
theorem Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine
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
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    Basis26.FourthKernelBasis.fourthKernelBasis A H
        (Sum.inl j : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) =
      FinePartition.CorePQLift.fineCorePQLift A H j := by
  unfold Basis26.FourthKernelBasis.fourthKernelBasis
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply,
    Sum.elim_inl]

/-- The `A₁₂`/`A₁₃` part of the A2-projection kernel basis is the `A₁₂`/`A₁₃` residual
basis. -/
theorem Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual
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
    (s : FinePartition.PureLeftPullback.PureLeftPullbackIndex A (hPairDis := hPairDis)) :
    Basis26.FourthKernelBasis.fourthKernelBasis A H
        (Sum.inr s : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) =
      Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
        (hPairDis := hPairDis) s := by
  unfold Basis26.FourthKernelBasis.fourthKernelBasis
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply,
    Sum.elim_inr]

/-- The core `P`/`Q` projection of a vector of the A2-projection kernel, as an element of the
core `P`/`Q` block. -/
def Basis26.FourthKernelBasis.corePQOfFourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    NormalForm.BlockCount.corePQBlock A hPairDis :=
  ⟨FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis x,
    ⟨x.1, x.property, rfl⟩⟩

/-- For a vector of the A2-projection kernel, its `A₈ … A₁₁` coordinates in the fourth kernel
basis are the Lemma A.3 `wBasis` coordinates of its core `P`/`Q` projection. -/
theorem Basis26.FourthKernelBasis.fourthKernelBasis_repr_fine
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
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (j : FinePartition.CorePQLift.FineCorePQIndex H) :
    (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr x (Sum.inl j) =
      H.wBasis.repr
        (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x) j := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let projection :=
    FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
  let lift := FinePartition.CorePQLift.fineCorePQLift A H
  let residual :=
    Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion
      A (hPairDis := hPairDis)
  let y : NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ∑ k, (H.wBasis.repr
      (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k • lift k
  have hprojection : projection x = projection y := by
    unfold y
    rw [map_sum]
    simp_rw [map_smul]
    simp_rw [show ∀ k, projection (lift k) = H.wBasis k by
      intro k
      exact FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H k]
    calc
      projection x =
          (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x :
            NormalForm.BlockCount.CoreP A ×
              NormalForm.BlockCount.CoreQ A) := rfl
      _ = ↑(∑ k, (H.wBasis.repr
            (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k •
          H.wBasis k) := congrArg Subtype.val
            (H.wBasis.sum_repr
              (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)).symm
      _ = ∑ k, (H.wBasis.repr
            (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k •
          (H.wBasis k :
            NormalForm.BlockCount.CoreP A ×
              NormalForm.BlockCount.CoreQ A) := by
        change
          (NormalForm.BlockCount.corePQBlock A hPairDis).subtype
              (∑ k, (H.wBasis.repr
                (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k •
                H.wBasis k) =
            ∑ k, (H.wBasis.repr
              (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k •
              (NormalForm.BlockCount.corePQBlock A hPairDis).subtype
                (H.wBasis k)
        rw [map_sum]
        simp
  let b :=
    NormalForm.PullbackBasis.pullbackCompletionBasis projection lift residual
      (FinePartition.CorePQLift.fineCorePQLift_projected_linearIndependent A H)
      (FinePartition.CorePQLift.fineCorePQLift_map_span A H)
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_linearIndependent
        A (hPairDis := hPairDis))
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_span
        A (hPairDis := hPairDis))
  have hcoordinate : b.repr x (Sum.inl j) = b.repr y (Sum.inl j) :=
    NormalForm.PullbackBasis.pullbackCompletionBasis_repr_inl_eq_of_map_eq
      projection lift residual
      (FinePartition.CorePQLift.fineCorePQLift_projected_linearIndependent A H)
      (FinePartition.CorePQLift.fineCorePQLift_map_span A H)
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_linearIndependent
        A (hPairDis := hPairDis))
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion_span
        A (hPairDis := hPairDis))
      hprojection j
  rw [Basis26.FourthKernelBasis.fourthKernelBasis]
  change b.repr x (Sum.inl j) =
    H.wBasis.repr
      (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x) j
  rw [hcoordinate]
  have hlift (k : FinePartition.CorePQLift.FineCorePQIndex H) :
      b.repr (lift k) = Finsupp.single (Sum.inl k) 1 := by
    have hbapply : b (Sum.inl k) = lift k := by
      unfold b NormalForm.PullbackBasis.pullbackCompletionBasis
      simp only [Module.Basis.mk_apply, Sum.elim_inl]
    rw [← hbapply, b.repr_self]
  change b.repr y (Sum.inl j) =
    H.wBasis.repr
      (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x) j
  calc
    b.repr y (Sum.inl j) =
        (∑ k, (H.wBasis.repr
            (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k •
          b.repr (lift k)) (Sum.inl j) := by
      unfold y
      rw [map_sum]
      simp
    _ = ∑ k, (H.wBasis.repr
            (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k *
          (Finsupp.single (Sum.inl k) 1) (Sum.inl j) := by
      let evaluation :
          ((FinePartition.CorePQLift.FineCorePQIndex H ⊕
            FinePartition.PureLeftPullback.PureLeftPullbackIndex
              A (hPairDis := hPairDis)) →₀ F2) →ₗ[F2] F2 :=
        Finsupp.lapply (Sum.inl j)
      change evaluation
          (∑ k, (H.wBasis.repr
            (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x)) k •
            b.repr (lift k)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hlift]
      rfl
    _ = H.wBasis.repr
        (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A x) j := by
      classical
      simp [Finsupp.single_apply]

/-- Membership in the fourth-row kernel of the A2 projection means that the retained
Lemma A.2 projection of the underlying form-(18) coefficient is zero. -/
theorem Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (hkernel :
      coefficient ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U coefficient.1 = 0 := by
  change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
      A hPairDis coefficient = 0 at hkernel
  unfold NormalForm.Assembly.generatedFactorFourthA2ProjectionMap at hkernel
  simp only [LinearMap.comp_apply] at hkernel
  exact (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
    (by simpa using hkernel)

end Grassmann.Pseudorandom
