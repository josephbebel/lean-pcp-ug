import Grassmann.Pseudorandom.FinePartition.SevenBlockData
import Grassmann.Pseudorandom.FinePartition.Descent.Recursion
import Grassmann.Pseudorandom.FinePartition.Core.Block
import Grassmann.Pseudorandom.NormalForm.Blocks.Counts

/-!
# The Lemma A.3 triangular partition of the §5.5 core block

Section 5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the core block `W = NormalForm.BlockCount.corePQBlock A hPairDis`
(the matched `p`/`q` part of `rowspan(M₄)` in the form-(18) variables, §5.4)
with the triangular partition of Lemma A.3 (`FinePartition.TriangularPartition`), whose index
blocks are `Δ₀` (the unused indices), `Δ₁, Δtail = Δ₂ ∪ … ∪ Δ_m, Ω₁, Ω₂`; these index the
families `A₈, …, A₁₁` of basis (19). This file derives from such a partition `H`:

* `FinePartition.Wiring.exists_generalFinePartition`: a partition `H` exists;
* `FinePartition.Wiring.finePartitionDelta0Proj`: the projection of core `p`-vectors onto the
  `Δ₀` coordinates of `H`;
* `FinePartition.Wiring.exists_A7GraphMap_generalDelta0Codomain` and
  `FinePartition.Wiring.exists_A7GraphMap_generalDelta0RankSplit`: the §5.5 Step 2 graph map of
  the block `A₇ = {z_k + σ(·) : k ∈ Ψ₇}` with codomain `Δ₀`, and its rank split
  `Δ₀ = Δ₀' ⊕ Δ₀''`;
* `FinePartition.Wiring.GeneralFineDeltaOmegaRouting` and its existence: the six block sizes
  `|Δ₀'|, |Δ₀''|, |Δ₁|, |Δtail|, |Ω₁|, |Ω₂|` with an equivalence of the mixed core index onto
  the corresponding sum of `Fin` types;
* `Eq29.coreBlockCountDecomposition_generalFine`: the resulting decomposition of the second and
  third core counts, used for equation (29).

The matched core-coordinate spaces are set up in `Grassmann.Pseudorandom.FinePartition.Core.Block`
and the partition is constructed in `Grassmann.Pseudorandom.FinePartition.Descent.Recursion`.
-/

namespace Grassmann.Pseudorandom

open Module
open Boolean

noncomputable section

/-- The `Δ₁` block of a fine triangular partition is finite. -/
instance FinePartition.TriangularPartition.fintype_delta1
    {K P Q : Type*} [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
    [Module K P] [Module K Q] [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : FinePartition.TriangularPartition hPQ W) :
    Fintype H.delta1 :=
  Fintype.ofInjective
    (fun i : H.delta1 =>
      H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
    (fun _ _ h => by
      have h' := congrArg H.partition h
      simpa using h')

/-- The `Δtail` block of a fine triangular partition is finite. -/
instance FinePartition.TriangularPartition.fintype_deltaTail
    {K P Q : Type*} [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
    [Module K P] [Module K Q] [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : FinePartition.TriangularPartition hPQ W) :
    Fintype H.deltaTail :=
  Fintype.ofInjective
    (fun i : H.deltaTail =>
      H.partition.symm (Sum.inl (Sum.inl (Sum.inr i))))
    (fun _ _ h => by
      have h' := congrArg H.partition h
      simpa using h')

/-- The `Ω₁` block of a fine triangular partition is finite. -/
instance FinePartition.TriangularPartition.fintype_omega1
    {K P Q : Type*} [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
    [Module K P] [Module K Q] [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : FinePartition.TriangularPartition hPQ W) :
    Fintype H.omega1 :=
  Fintype.ofInjective
    (fun i : H.omega1 =>
      H.partition.symm (Sum.inl (Sum.inr i)))
    (fun _ _ h => by
      have h' := congrArg H.partition h
      simpa using h')

/-- The `Ω₂` block of a fine triangular partition is finite. -/
instance FinePartition.TriangularPartition.fintype_omega2
    {K P Q : Type*} [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
    [Module K P] [Module K Q] [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (H : FinePartition.TriangularPartition hPQ W) :
    Fintype H.omega2 :=
  Fintype.ofInjective
    (fun i : H.omega2 =>
      H.partition.symm (Sum.inr i))
    (fun _ _ h => by
      have h' := congrArg H.partition h
      simpa using h')

/--
**Lemma A.3 for the §5.5 core block.** The core block
`W = NormalForm.BlockCount.corePQBlock A hPairDis` admits a triangular partition
(`FinePartition.TriangularPartition`). Besides `Δ₀` its blocks are:

* `Δ₁`, the pivots `p_i + σ(q)` of the block `A₈`;
* `Δtail = Δ₂ ∪ ... ∪ Δ_m`, the triangular tail of fresh `q`-coordinates of the block `A₉`;
* `Ω₁`, the first terminal block of `A₁₀`;
* `Ω₂`, the terminal block shared by `A₁₀` and `A₁₁`, including the pure-`q` row of `A₁₁`.

The tail `Δtail` may be nonempty.
-/
theorem FinePartition.Wiring.exists_generalFinePartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Nonempty
      (FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) := by
  obtain ⟨H, _hsemantic, _hbasis⟩ :=
    FinePartition.exists_matchedTriangularPartition
      (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
      (LinearEquiv.refl F2 (NormalForm.BlockCount.CoreP A))
      (NormalForm.BlockCount.corePQBlock A hPairDis)
  exact ⟨H⟩

/-- Reassociation of the five blocks `Δ₀, Δ₁, Δtail, Ω₁, Ω₂` into `Δ₀ ⊕ rest`, mapping each
block to itself. -/
def FinePartition.Wiring.fiveBlockHeadEquiv
    (delta0 delta1 deltaTail omega1 omega2 : Type*) :
    ((((delta0 ⊕ delta1) ⊕ deltaTail) ⊕ omega1) ⊕ omega2) ≃
      delta0 ⊕ (((delta1 ⊕ deltaTail) ⊕ omega1) ⊕ omega2) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl x))) => Sum.inl x
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr x))) =>
        Sum.inr (Sum.inl (Sum.inl (Sum.inl x)))
    | Sum.inl (Sum.inl (Sum.inr x)) => Sum.inr (Sum.inl (Sum.inl (Sum.inr x)))
    | Sum.inl (Sum.inr x) => Sum.inr (Sum.inl (Sum.inr x))
    | Sum.inr x => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl x => Sum.inl (Sum.inl (Sum.inl (Sum.inl x)))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl x))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr x)))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr x))) => Sum.inl (Sum.inl (Sum.inr x))
    | Sum.inr (Sum.inl (Sum.inr x)) => Sum.inl (Sum.inr x)
    | Sum.inr (Sum.inr x) => Sum.inr x
  left_inv x := by
    rcases x with (((x | x) | x) | x) | x <;> rfl
  right_inv x := by
    rcases x with x | (((x | x) | x) | x) <;> rfl

/-- The matched basis of `H` as a `PDelta0BasisChange`: its `Δ₀` block is `H.delta0` and its
complement is the sum `Δ₁ ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂` of the other blocks of `H`, reindexed by
`fiveBlockHeadEquiv`. Used to rename the ambient coordinates in equation (29). -/
noncomputable def NormalForm.BlockCount.PDelta0BasisChange.ofGeneralFinePartition
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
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
    NormalForm.BlockCount.PDelta0BasisChange A hPairDis where
  delta0 := H.delta0
  delta1 := (((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2)
  pBasis := H.pBasis.reindex
    (H.partition.trans
      (FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
        H.omega1 H.omega2))

/--
**§5.5 Step 2: projection onto the `Δ₀` coordinates of `H`.**

A core `p`-coordinate vector is expanded in the matched basis `H.pBasis` and only its
`H.delta0` coordinates are kept. This is the analogue of `NormalForm.BlockCount.pDelta0Proj`
for the partition `H`; the blocks `Δ₁`, `Δtail`, `Ω₁`, `Ω₂` lie in its kernel.
-/
def FinePartition.Wiring.finePartitionDelta0Proj
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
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
    NormalForm.BlockCount.CoreP A →ₗ[F2] (H.delta0 →₀ F2) :=
  (Finsupp.lcomapDomain
      (fun s : H.delta0 =>
        H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl s)))))
      (show Function.Injective
          (fun s : H.delta0 =>
            H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl s))))) from by
        intro x y h
        have h' := congrArg H.partition h
        simpa using h')).comp H.pBasis.repr.toLinearMap

/-- The §5.5 Step 2 graph map of the block `A₇` with codomain the `Δ₀` block of `H`: a lift of
the index of the seven Lemma A.2 blocks `A₁, …, A₇` into the coefficient submodule, and a linear
map `fZ'` from the `A₇` range space to `H.delta0 →₀ F2` whose value on each spanning vector of
the range is `finePartitionDelta0Proj H` applied to the core projection of the lift. Stated as a
structure so that `exists_generalDelta0GraphMapData` can be destructured without re-elaborating
the existential. -/
structure FinePartition.GraphSplitsGeneralDelta0GraphMapData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) where
  lift :
    FourCorrelation.Lemma52.SevenBlockIndex
        (Fin S.n1) (Fin S.n2) (Fin S.n3) (Fin S.n4) (Fin S.n5) (Fin S.n6)
          (Fin S.n7) →
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis
  fZ' :
    ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2 S.a3
        S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan) →ₗ[F2]
      (H.delta0 →₀ F2)
  map_basis :
    ∀ k : Fin S.n7,
      fZ' ⟨NormalForm.BlockCount.a7Z7RangeVec A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2
            S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan k,
          Submodule.subset_span ⟨k, rfl⟩⟩ =
        (FinePartition.Wiring.finePartitionDelta0Proj H).comp
          ((Finsupp.lcomapDomain
              (M := F2)
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U))
          ((lift (Sum.inr (Sum.inr k)) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))

-- The raised limits avoid a `whnf` timeout when `obtain` destructures the nested existential of
-- `NormalForm.BlockCount.exists_A7GraphMap_Z7Domain`, which needs the same override.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/--
**§5.5 Step 2: the `A₇` graph map with codomain `Δ₀`.**

There exist a lift of the Lemma A.2 seven-block index into the coefficient submodule and a
linear map `fZ'` from the `A₇` range space to `H.delta0 →₀ F2` such that, on each spanning vector
of the range, `fZ'` equals `finePartitionDelta0Proj H` applied to the core projection of the
lift. The map is obtained from `NormalForm.BlockCount.exists_A7GraphMap_Z7Domain` by composing
with `finePartitionDelta0Proj H`; it is the map `σ(p_{Δ₀})` of §5.5 Step 2 for the partition `H`.
-/
theorem FinePartition.Wiring.exists_A7GraphMap_generalDelta0Codomain
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    ∃ (lift :
        FourCorrelation.Lemma52.SevenBlockIndex
            (Fin S.n1) (Fin S.n2) (Fin S.n3) (Fin S.n4) (Fin S.n5) (Fin S.n6)
              (Fin S.n7) →
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
        (fZ' :
          ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2 S.a3
              S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan) →ₗ[F2]
            (H.delta0 →₀ F2)),
      ∀ k : Fin S.n7,
        fZ' ⟨NormalForm.BlockCount.a7Z7RangeVec A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2
              S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan k,
            Submodule.subset_span ⟨k, rfl⟩⟩ =
          (FinePartition.Wiring.finePartitionDelta0Proj H).comp
            ((Finsupp.lcomapDomain
                (M := F2)
                (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
                (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U))
            ((lift (Sum.inr (Sum.inr k)) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)) := by
  classical
  obtain ⟨lift, fZ, _hsec, hσ⟩ :=
    NormalForm.BlockCount.exists_A7GraphMap_Z7Domain A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2
      S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan S.hA S.hY S.hZ
  refine ⟨lift, (FinePartition.Wiring.finePartitionDelta0Proj H).comp fZ, ?_⟩
  intro k
  rw [LinearMap.comp_apply, hσ k]
  rfl

-- The raised limit avoids an `isDefEq` timeout when `obtain` destructures the existential of
-- `exists_A7GraphMap_generalDelta0Codomain`.
set_option maxHeartbeats 4000000 in
/-- The data of `exists_A7GraphMap_generalDelta0Codomain`, as a
`GraphSplitsGeneralDelta0GraphMapData`, exist. -/
theorem FinePartition.Wiring.exists_generalDelta0GraphMapData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Nonempty (FinePartition.GraphSplitsGeneralDelta0GraphMapData A S H) := by
  obtain ⟨lift, fZ', hmap⟩ :=
    FinePartition.Wiring.exists_A7GraphMap_generalDelta0Codomain A hPairDis S H
  exact ⟨{
    lift := lift
    fZ' := fZ'
    map_basis := hmap }⟩

-- The raised limits avoid an `isDefEq` timeout when `obtain` destructures the output of
-- `exists_generalDelta0GraphMapData`.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/--
**§5.5 Step 2: rank split of the `A₇` graph map.**

There is a linear map `fZ'` from the `A₇` range space to `H.delta0 →₀ F2` admitting a rank split
(`FinePartition.PQ.A7GraphRankSplit`): its domain splits by rank–nullity and its codomain
`Δ₀ = Δ₀' ⊕ Δ₀''` into the range and a complement. The blocks `Δ₁, Δtail, Ω₁, Ω₂` of `H` are
not involved.
-/
theorem FinePartition.Wiring.exists_A7GraphMap_generalDelta0RankSplit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
      Submodule.addCommGroup _
    ∃ (fZ' :
        ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2 S.a3
            S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan) →ₗ[F2]
          (H.delta0 →₀ F2)),
      Nonempty (FinePartition.PQ.A7GraphRankSplit (K := F2) fZ') := by
  classical
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  obtain ⟨D⟩ := FinePartition.Wiring.exists_generalDelta0GraphMapData A hPairDis S H
  let fZ' := D.fZ'
  have : FiniteDimensional F2 (H.delta0 →₀ F2) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne (R := F2) (ι := H.delta0))
  have : FiniteDimensional F2
      ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2 S.a3
          S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan) :=
    FiniteDimensional.span_of_finite F2 (Set.finite_range _)
  exact ⟨fZ', ⟨FinePartition.PQ.a7GraphRankSplit (K := F2) fZ'⟩⟩

/--
**Block counts of the fine partition `H`.**

The sizes `|Δ₀'|`, `|Δ₀''|` (from the rank split `hsplit` of `Δ₀`) and `|Δ₁|`, `|Δtail|`,
`|Ω₁|`, `|Ω₂|` (from `H`), with a split of `Δ₀` and an equivalence of the mixed core index
`GeneratedFactorFirstThreeForm18CorePIndex A` onto the sum of the six `Fin` blocks. The blocks
`Δtail` and `Ω₂` are kept separate, as in §5.5.
-/
structure FinePartition.Wiring.GeneralFineDeltaOmegaRouting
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
    {Z₇ : Type} [AddCommGroup Z₇] [Module F2 Z₇] [FiniteDimensional F2 Z₇]
    {fZ' : Z₇ →ₗ[F2] (H.delta0 →₀ F2)}
    (hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ') where
  /-- `|Δ₀'|`, the `Δ₀` pivots matched by the range of the `A₇` graph map. -/
  d0Left : ℕ
  /-- `|Δ₀''|`, the `Δ₀` pivots in the complement of that range. -/
  d0Right : ℕ
  /-- `|Δ₁|`, the graph-pivot block of `A₈`. -/
  delta1 : ℕ
  /-- `|Δtail|`, the triangular tail block of `A₉`. -/
  deltaTail : ℕ
  /-- `|Ω₁|`, the terminal block of `A₁₀` alone. -/
  omega1 : ℕ
  /-- `|Ω₂|`, the terminal block shared by `A₁₀` and `A₁₁`. -/
  omega2 : ℕ
  /-- `|Δ₀'| = |Ψ₇a|`, the rank of `fZ'` recorded by `hsplit`. -/
  hpsi : d0Left = hsplit.rank
  /-- `|Δ₀''|` is the size of the complement recorded by `hsplit`. -/
  hd0Right : d0Right = hsplit.d0Right
  /-- `delta1` is the cardinality of `H.delta1`. -/
  hdelta1 : delta1 = Nat.card H.delta1
  /-- `deltaTail` is the cardinality of `H.deltaTail`. -/
  hdeltaTail : deltaTail = Nat.card H.deltaTail
  /-- `omega1` is the cardinality of `H.omega1`. -/
  homega1 : omega1 = Nat.card H.omega1
  /-- `omega2` is the cardinality of `H.omega2`. -/
  homega2 : omega2 = Nat.card H.omega2
  /-- A split `Δ₀ ≃ Δ₀' ⊕ Δ₀''`. -/
  delta0Split : H.delta0 ≃ (Fin d0Left ⊕ Fin d0Right)
  /-- An equivalence of the mixed core index with the six blocks. In
  `exists_generalFineDeltaOmegaRouting` it is built from `H.pBasis`, `H.partition` and the split
  of `H.delta0`. -/
  mixedIndexEquiv :
    NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃
      ((((Fin d0Left ⊕ Fin d0Right) ⊕ Fin delta1) ⊕ Fin deltaTail) ⊕
        (Fin omega1 ⊕ Fin omega2))

/-- The equivalence of the non-`Δ₀` blocks `Δ₁ ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂` of `H` with
`Fin R.delta1 ⊕ Fin R.deltaTail ⊕ Fin R.omega1 ⊕ Fin R.omega2`, built blockwise from the
cardinality fields of `R`, so that each block maps to the corresponding block. -/
noncomputable def FinePartition.Wiring.GeneralFineDeltaOmegaRouting.nonDeltaEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {H : FinePartition.TriangularPartition
      (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
      (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
      (NormalForm.BlockCount.corePQBlock A hPairDis)}
    {Z7 : Type} [AddCommGroup Z7] [Module F2 Z7] [FiniteDimensional F2 Z7]
    {fZ : Z7 →ₗ[F2] (H.delta0 →₀ F2)}
    {hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ}
    (R : FinePartition.Wiring.GeneralFineDeltaOmegaRouting A H hsplit) :
    (((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2) ≃
      (((Fin R.delta1 ⊕ Fin R.deltaTail) ⊕ Fin R.omega1) ⊕ Fin R.omega2) :=
  let delta1Equiv : H.delta1 ≃ Fin R.delta1 :=
    Fintype.equivFinOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using R.hdelta1.symm)
  let deltaTailEquiv : H.deltaTail ≃ Fin R.deltaTail :=
    Fintype.equivFinOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using R.hdeltaTail.symm)
  let omega1Equiv : H.omega1 ≃ Fin R.omega1 :=
    Fintype.equivFinOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using R.homega1.symm)
  let omega2Equiv : H.omega2 ≃ Fin R.omega2 :=
    Fintype.equivFinOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using R.homega2.symm)
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.sumCongr delta1Equiv deltaTailEquiv) omega1Equiv)
    omega2Equiv

-- The raised limits avoid `whnf`/`isDefEq` timeouts: the proof composes several large
-- equivalences (`H.pBasis.indexEquiv`, `H.partition`, `hsplit.codomainSplit`).
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/--
**Existence of the block counts `GeneralFineDeltaOmegaRouting`** for every fine partition `H`
and rank split `hsplit`.

`H.pBasis.indexEquiv` identifies the core `p` index with `H.ι`, `H.partition` splits it into
`Δ₀ ⊕ Δ₁ ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂`, `hsplit.codomainSplit` splits `Δ₀`, and the remaining blocks are
identified with `Fin` of their cardinalities.
-/
theorem FinePartition.Wiring.exists_generalFineDeltaOmegaRouting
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
    {Z₇ : Type} [AddCommGroup Z₇] [Module F2 Z₇] [FiniteDimensional F2 Z₇]
    {fZ' : Z₇ →ₗ[F2] (H.delta0 →₀ F2)}
    (hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ') :
    Nonempty
      (FinePartition.Wiring.GeneralFineDeltaOmegaRouting (A := A) (hPairDis := hPairDis) H hsplit) := by
  classical
  have hcard : Module.finrank F2 (H.delta0 →₀ F2) = Fintype.card H.delta0 :=
    Module.finrank_finsupp_self F2
  let delta0Split : H.delta0 ≃ (Fin hsplit.rank ⊕ Fin hsplit.d0Right) :=
    (Fintype.equivFin H.delta0).trans
      ((finCongr hcard.symm).trans hsplit.codomainSplit)
  let delta1N := Nat.card H.delta1
  let deltaTailN := Nat.card H.deltaTail
  let omega1N := Nat.card H.omega1
  let omega2N := Nat.card H.omega2
  let delta1Equiv : H.delta1 ≃ Fin delta1N :=
    Fintype.equivFinOfCardEq (by simp [delta1N, Nat.card_eq_fintype_card])
  let deltaTailEquiv : H.deltaTail ≃ Fin deltaTailN :=
    Fintype.equivFinOfCardEq (by simp [deltaTailN, Nat.card_eq_fintype_card])
  let omega1Equiv : H.omega1 ≃ Fin omega1N :=
    Fintype.equivFinOfCardEq (by simp [omega1N, Nat.card_eq_fintype_card])
  let omega2Equiv : H.omega2 ≃ Fin omega2N :=
    Fintype.equivFinOfCardEq (by simp [omega2N, Nat.card_eq_fintype_card])
  have eCoreP :
      NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃ H.ι :=
    (H.pBasis.indexEquiv (Finsupp.basisSingleOne)).symm
  let eBlocks :
      (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2) ≃
        (((((Fin hsplit.rank ⊕ Fin hsplit.d0Right) ⊕ Fin delta1N) ⊕
          Fin deltaTailN) ⊕ Fin omega1N) ⊕ Fin omega2N)) :=
    Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr delta0Split delta1Equiv)
          deltaTailEquiv)
        omega1Equiv)
      omega2Equiv
  let eTarget :
      (((((Fin hsplit.rank ⊕ Fin hsplit.d0Right) ⊕ Fin delta1N) ⊕
          Fin deltaTailN) ⊕ Fin omega1N) ⊕ Fin omega2N) ≃
        ((((Fin hsplit.rank ⊕ Fin hsplit.d0Right) ⊕ Fin delta1N) ⊕
          Fin deltaTailN) ⊕ (Fin omega1N ⊕ Fin omega2N)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)
  let mixedIndexEquiv :
      NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃
        ((((Fin hsplit.rank ⊕ Fin hsplit.d0Right) ⊕ Fin delta1N) ⊕
          Fin deltaTailN) ⊕ (Fin omega1N ⊕ Fin omega2N)) :=
    (eCoreP.trans H.partition).trans (eBlocks.trans eTarget)
  exact ⟨{
    d0Left := hsplit.rank
    d0Right := hsplit.d0Right
    delta1 := delta1N
    deltaTail := deltaTailN
    omega1 := omega1N
    omega2 := omega2N
    hpsi := rfl
    hd0Right := rfl
    hdelta1 := rfl
    hdeltaTail := rfl
    homega1 := rfl
    homega2 := rfl
    delta0Split := delta0Split
    mixedIndexEquiv := mixedIndexEquiv }⟩

/--
**§5.5 count decomposition of the core blocks for the fine partition.**

Given block counts `R` of the fine partition `H` and `γ + γ̄ = pureLeftCount A`,
`thirdCoreCount A = |Δ₀'| + |Δ₀''| + |Δ₁| + |Δtail| + |Ω₁| + |Ω₂| + γ + γ̄ + pureRightCount A`
and `secondCoreCount A = coreIntersectionCount A + |Δ₀'| + ... + |Ω₂| + pureRightCount A`.

This is the count argument of §5.2: both core indices contain the mixed index
`GeneratedFactorFirstThreeForm18CorePIndex A`, whose cardinality is the sum of the six block
sizes by `R.mixedIndexEquiv`.
-/
theorem Eq29.coreBlockCountDecomposition_generalFine {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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
    {Z₇ : Type} [AddCommGroup Z₇] [Module F2 Z₇] [FiniteDimensional F2 Z₇]
    {fZ' : Z₇ →ₗ[F2] (H.delta0 →₀ F2)}
    (hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ')
    (R : FinePartition.Wiring.GeneralFineDeltaOmegaRouting (A := A) (hPairDis := hPairDis) H hsplit)
    {gamma gammaBar : ℕ}
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A) :
    NormalForm.BlockCounts.thirdCoreCount A =
        R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 +
          gamma + gammaBar + NormalForm.BlockCounts.pureRightCount A ∧
      NormalForm.BlockCounts.secondCoreCount A =
          NormalForm.BlockCounts.coreIntersectionCount A +
          R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 +
          NormalForm.BlockCounts.pureRightCount A := by
  classical
  have hmixCard :
      Nat.card (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A) =
        R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 := by
    rw [Nat.card_congr R.mixedIndexEquiv]
    simp only [Nat.card_sum, Nat.card_fin]
    ring
  constructor
  · rw [NormalForm.BlockCounts.thirdCoreCount_eq, hmixCard, ← hgamma]
    ring
  · rw [NormalForm.BlockCounts.secondCoreCount_eq, hmixCard]
    ring


end

end Grassmann.Pseudorandom
