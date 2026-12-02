import Grassmann.Pseudorandom.FinePartition.Core.PQLiftChoice

/-!
# Core P/Q pullback basis

In §5.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), after the Lemma A.2 blocks `A₁ … A₇` (the `a, y, z` part) are split
off, the remaining fourth-row (`M₄`) coefficient vectors form `fourthA2Kernel`, the kernel of the
fourth-row Lemma A.2 projection. Their image in the core `P × Q` block (the matched `p`, `q`
variables of form (18)) carries a triangular partition of Lemma A.3, whose basis `wBasis`
consists of the families `A₈ … A₁₁` of basis (19). This file chooses representatives in
`fourthA2Kernel` for every `A₈ … A₁₁` basis row and completes them by a basis of the residual
kernel `fourthAfterPQ`, giving `fineCorePQPullbackBasis`. It is the second nested pullback basis
in the construction of basis (26) of §5.5.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- A basis of a submodule remains linearly independent after inclusion in the
ambient module.  It is stated generically so that the concrete fine-partition type does not
enter the elaboration of `LinearIndependent.map'`. -/
theorem submoduleBasis_coe_linearIndependent
    {K : Type u} {V : Type v} {ι : Type w}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (b : Module.Basis ι K W) :
    LinearIndependent K (fun j => (b j : V)) := by
  exact LinearIndependent.map' b.linearIndependent W.subtype
    (Submodule.ker_subtype W)

/-- The images in `P × Q` of the chosen lifts `fineCorePQLift` are linearly independent: they
are the vectors of the Lemma A.3 basis `H.wBasis`. -/
theorem FinePartition.CorePQLift.fineCorePQLift_projected_linearIndependent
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
    LinearIndependent F2
      ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) ∘
        FinePartition.CorePQLift.fineCorePQLift A H) := by
  have hrows : LinearIndependent F2
      (fun j : FinePartition.CorePQLift.FineCorePQIndex H =>
        ((H.wBasis j : NormalForm.BlockCount.corePQBlock A hPairDis) :
          NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)) :=
    submoduleBasis_coe_linearIndependent
      (NormalForm.BlockCount.corePQBlock A hPairDis) H.wBasis
  convert hrows using 1
  funext j
  exact FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H j

/-- The chosen lifts map onto the whole core `P × Q` image `corePQBlock`. -/
theorem FinePartition.CorePQLift.fineCorePQLift_map_span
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
    (Submodule.span F2 (Set.range (FinePartition.CorePQLift.fineCorePQLift A H))).map
        (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) =
      LinearMap.range
        (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) := by
  rw [Submodule.map_span, ← Set.range_comp]
  have hfun :
      (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) ∘
          FinePartition.CorePQLift.fineCorePQLift A H =
        fun j : FinePartition.CorePQLift.FineCorePQIndex H =>
          ((H.wBasis j : NormalForm.BlockCount.corePQBlock A hPairDis) :
            NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A) := by
    funext j
    exact FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H j
  rw [hfun]
  have hBlock :
      NormalForm.BlockCount.corePQBlock A hPairDis =
        LinearMap.range
          (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, v.2, rfl⟩
  rw [← hBlock]
  exact submodule_span_subtype_basis_eq
    (NormalForm.BlockCount.corePQBlock A hPairDis) H.wBasis

/-- `fourthA2Kernel`, the kernel of the fourth-row Lemma A.2 projection, is finite-dimensional. -/
instance FinePartition.CorePQLift.fourthA2Kernel_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Module.Finite F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  exact Submodule.finiteDimensional_of_le
    (K := F2)
    (V := NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (S₁ := NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (S₂ := ⊤) le_top

/-- The fourth-row residual `fourthAfterPQ` (the kernel of the core `P × Q` projection on
`fourthA2Kernel`) is finite-dimensional. -/
instance FinePartition.CorePQLift.fourthAfterPQ_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    Module.Finite F2 (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  exact Submodule.finiteDimensional_of_le
    (K := F2) (V := NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (S₁ := FinePartition.FourthRowRank.fourthAfterPQ A hPairDis)
    (S₂ := ⊤) le_top

/-- Index of a basis of the residual `fourthAfterPQ`. -/
abbrev FinePartition.CorePQLift.FourthAfterPQBasisIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  Module.Basis.ofVectorSpaceIndex F2
    (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis)

/-- A basis of the residual `fourthAfterPQ`, included into `fourthA2Kernel`. -/
noncomputable def FinePartition.CorePQLift.fourthAfterPQBasisInclusion
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    FinePartition.CorePQLift.FourthAfterPQBasisIndex A
        (U := U) (hPairDis := hPairDis) →
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  fun j => Module.Basis.ofVectorSpace F2
    (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) j

/-- The included residual basis is linearly independent in `fourthA2Kernel`. -/
theorem FinePartition.CorePQLift.fourthAfterPQBasisInclusion_linearIndependent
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
      (FinePartition.CorePQLift.fourthAfterPQBasisInclusion A (hPairDis := hPairDis)) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  exact submoduleBasis_coe_linearIndependent
    (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis)
    (Module.Basis.ofVectorSpace F2
      (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis))

/-- The included residual basis spans exactly `fourthAfterPQ`. -/
theorem FinePartition.CorePQLift.fourthAfterPQBasisInclusion_span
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
          (FinePartition.CorePQLift.fourthAfterPQBasisInclusion A (hPairDis := hPairDis))) =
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
    (Module.Basis.ofVectorSpace F2
      (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis))

/-- The index of the lifted Lemma A.3 rows (`A₈ … A₁₁`) followed by the residual kernel rows.
Naming this dependent sum avoids repeated normalization of the Lemma A.3 partition type where
the basis is used. -/
abbrev FinePartition.CorePQLift.FineCorePQPullbackIndex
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
    FinePartition.CorePQLift.FourthAfterPQBasisIndex A
      (U := U) (hPairDis := hPairDis)

/-- The basis of `fourthA2Kernel` made of the lifts of the `A₈ … A₁₁` rows followed by the
residual basis of `fourthAfterPQ`. -/
@[irreducible]
noncomputable def FinePartition.CorePQLift.fineCorePQPullbackBasis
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
    Module.Basis (FinePartition.CorePQLift.FineCorePQPullbackIndex A H)
      F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let f := FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
  exact NormalForm.PullbackBasis.pullbackCompletionBasis
    f
    (FinePartition.CorePQLift.fineCorePQLift A H)
    (FinePartition.CorePQLift.fourthAfterPQBasisInclusion A (hPairDis := hPairDis))
    (FinePartition.CorePQLift.fineCorePQLift_projected_linearIndependent A H)
    (FinePartition.CorePQLift.fineCorePQLift_map_span A H)
    (FinePartition.CorePQLift.fourthAfterPQBasisInclusion_linearIndependent A
      (hPairDis := hPairDis))
    (FinePartition.CorePQLift.fourthAfterPQBasisInclusion_span A
      (hPairDis := hPairDis))

theorem FinePartition.CorePQLift.fineCorePQPullbackBasis_apply_fine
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
    FinePartition.CorePQLift.fineCorePQPullbackBasis A H
        (Sum.inl j : FinePartition.CorePQLift.FineCorePQPullbackIndex A H) =
      FinePartition.CorePQLift.fineCorePQLift A H j := by
  unfold FinePartition.CorePQLift.fineCorePQPullbackBasis
  simp only [NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply,
    Sum.elim_inl]

end Grassmann.Pseudorandom
