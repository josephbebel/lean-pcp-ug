import Grassmann.Pseudorandom.Basis26.FourthRow.KernelBasis
import Grassmann.Pseudorandom.FinePartition.A8Absorption

/-!
# Fourth-row coefficient basis

A basis of the fourth-row form-(18) coefficient submodule (coefficient vectors of `M₄`'s rows
in the form-(18) variables), for the construction of basis (26) in Khot–Minzer–Safra,
"Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006), §§5.3–5.5.
The seven-block family of Lemma A.2 (the families `A₁ … A₇` of basis (19)) is a basis of the
image of the fourth-row A2 projection, the projection onto the `a, y, z` variables to which
Lemma A.2 applies. This file chooses coefficient-space lifts of its rows, normalized so that
their `p_{Δ₁}` coordinate vanishes, and completes them with the basis
`Basis26.FourthKernelBasis.fourthKernelBasis` of the kernel of the A2 projection, indexed by
`A₈ … A₁₁ ⊕ A₁₂ ⊕ A₁₃` (`Basis26.FourthCoefficientBasis.fourthCoefficientBasis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The index type of the Lemma A.2 seven-block family `A₁ … A₇`. -/
abbrev FinePartition.SevenBlockData.a2Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :=
  FourCorrelation.Lemma52.SevenBlockIndex
    (Fin S.n1) (Fin S.n2) (Fin S.n3) (Fin S.n4) (Fin S.n5) (Fin S.n6)
      (Fin S.n7)

/-- Every row of the seven-block family has a preimage under the Lemma A.2 projection in the
fourth-row coefficient submodule. -/
theorem FinePartition.SevenBlockData.a2CoefficientLift_exists
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : S.a2Index) :
    ∃ x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis x =
        AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j := by
  have hj :
      AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j ∈
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis := by
    rw [← S.hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  rw [← NormalForm.Assembly.generatedFactor_fourthA2ProjectionMap_range_eq A hPairDis]
    at hj
  exact hj

/-- A coefficient-space lift of each Lemma A.2 row, normalized by adding `A₈` rows (the
row operation the paper applies before Step 2 of §5.5) so that its `p_{Δ₁}` coordinate
vanishes. -/
noncomputable def FinePartition.SevenBlockData.a2CoefficientLift
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    S.a2Index →
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
  fun j => FinePartition.A8.absorb A H
    (Classical.choose (S.a2CoefficientLift_exists j))

/-- Every chosen Lemma A.2 coefficient lift has the exact prescribed seven-block
projection. -/
theorem FinePartition.SevenBlockData.a2Projection_apply_coefficientLift
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) :
    NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (S.a2CoefficientLift H j) =
      AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
        S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j := by
  rw [FinePartition.SevenBlockData.a2CoefficientLift,
    FinePartition.A8.a2Projection_absorb]
  exact Classical.choose_spec (S.a2CoefficientLift_exists j)

/-- Every normalized Lemma A.2 lift has zero matched `p_{Δ₁}` coordinate. -/
theorem FinePartition.SevenBlockData.deltaOneProjection_apply_coefficientLift
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) (j : S.a2Index) :
    FinePartition.A8.deltaOneProjection H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (S.a2CoefficientLift H j)) = 0 := by
  exact FinePartition.A8.deltaOneProjection_absorb A H
    (Classical.choose (S.a2CoefficientLift_exists j))

/-- The `p_{Δ₀}` coordinate of a fourth-row coefficient is determined by its
Lemma A.2 projection.  Thus the correction attached to a Lemma A.2 row is independent of
the chosen coefficient-space lift. -/
theorem FinePartition.deltaZeroProjection_eq_of_a2Projection_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x y : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hxy :
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis x =
        NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis y) :
    FinePartition.Wiring.finePartitionDelta0Proj H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis x) =
      FinePartition.Wiring.finePartitionDelta0Proj H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis y) := by
  let difference : NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ⟨x - y, by
      calc
        NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis (x - y) =
            NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis x -
              NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis y :=
          map_sub _ x y
        _ = 0 := sub_eq_zero.mpr hxy⟩
  have hzero := FinePartition.A8.deltaZeroProjection_kernel A H difference
  change FinePartition.Wiring.finePartitionDelta0Proj H
      (NormalForm.BlockCount.corePProjOnFourth A hPairDis (x - y)) = 0 at hzero
  apply sub_eq_zero.mp
  calc
    FinePartition.Wiring.finePartitionDelta0Proj H
          (NormalForm.BlockCount.corePProjOnFourth A hPairDis x) -
        FinePartition.Wiring.finePartitionDelta0Proj H
          (NormalForm.BlockCount.corePProjOnFourth A hPairDis y) =
      FinePartition.Wiring.finePartitionDelta0Proj H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis x -
          NormalForm.BlockCount.corePProjOnFourth A hPairDis y) :=
      (map_sub _ _ _).symm
    _ = FinePartition.Wiring.finePartitionDelta0Proj H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis (x - y)) := by
      exact congrArg (FinePartition.Wiring.finePartitionDelta0Proj H)
        (map_sub (NormalForm.BlockCount.corePProjOnFourth A hPairDis) x y).symm
    _ = 0 := hzero

/-- The chosen Lemma A.2 lifts have linearly independent projected rows. -/
theorem FinePartition.SevenBlockData.a2CoefficientLift_projected_linearIndependent
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    LinearIndependent F2
      ((NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) ∘
        S.a2CoefficientLift H) := by
  rw [show
    (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) ∘
        S.a2CoefficientLift H =
      AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
        S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 by
    funext j
    exact S.a2Projection_apply_coefficientLift H j]
  exact AppendixA2.sevenBlockFamily_linearIndependent_of_components
    S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
    S.hA S.hY S.hZ

/-- The chosen Lemma A.2 lifts map onto the full range of the A2 projection. -/
theorem FinePartition.SevenBlockData.a2CoefficientLift_map_span
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    (Submodule.span F2 (Set.range (S.a2CoefficientLift H))).map
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) =
      LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rw [show
    (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) ∘
        S.a2CoefficientLift H =
      AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
        S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 by
    funext j
    exact S.a2Projection_apply_coefficientLift H j]
  rw [S.hspan,
    ← NormalForm.Assembly.generatedFactor_fourthA2ProjectionMap_range_eq A hPairDis]

/-- The inclusion of the complete kernel basis of the A2 projection into the fourth-row
coefficient submodule. -/
noncomputable def Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis :=
  fun s => Basis26.FourthKernelBasis.fourthKernelBasis A H s

/-- The complete kernel basis remains independent in fourth-row coefficient
space. -/
theorem Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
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
      (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace A H) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  exact submoduleBasis_coe_linearIndependent
    (NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (Basis26.FourthKernelBasis.fourthKernelBasis A H)

/-- The complete kernel basis spans exactly the kernel of the A2 projection. -/
theorem Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace_span
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Submodule.span F2
        (Set.range (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace A H)) =
      LinearMap.ker
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  exact submodule_span_subtype_basis_eq
    (NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (Basis26.FourthKernelBasis.fourthKernelBasis A H)

/-- The index type of the fourth-row coefficient basis: the seven-block Lemma A.2 index
followed by the index of the kernel basis. -/
abbrev Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :=
  S.a2Index ⊕ Basis26.FourthKernelBasis.FourthKernelBasisIndex A H

/-- The basis of the fourth-row form-(18) coefficient submodule formed by the Lemma A.2
coefficient lifts and the kernel basis of the A2 projection. -/
@[irreducible]
noncomputable def Basis26.FourthCoefficientBasis.fourthCoefficientBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis (Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H) F2
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  exact NormalForm.PullbackBasis.pullbackCompletionBasis q (S.a2CoefficientLift H)
    (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace A H)
    (S.a2CoefficientLift_projected_linearIndependent H)
    (S.a2CoefficientLift_map_span H)
    (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace_linearIndependent A H)
    (Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace_span A H)

/-- The Lemma A.2 part of the fourth coefficient basis consists of the chosen normalized lifts
of the seven-block rows. -/
theorem Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_a2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : S.a2Index) :
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H (Sum.inl j) =
      S.a2CoefficientLift H j := by
  rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  rfl

/-- The kernel part of the fourth coefficient basis is the fourth kernel basis. -/
theorem Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H (Sum.inr j) =
      Basis26.FourthKernelBasis.fourthKernelBasis A H j := by
  rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  rfl

/-- For a coefficient in the kernel of the A2 projection, its coordinates in the kernel part of
the fourth coefficient basis are its coordinates in the fourth kernel basis. -/
theorem Basis26.FourthCoefficientBasis.fourthCoefficientBasis_repr_kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (j : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H) :
    (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr
        (x :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) (Sum.inr j) =
      (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr x j := by
  classical
  let fullBasis :=
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H
  let kernelBasis :=
    Basis26.FourthKernelBasis.fourthKernelBasis A H
  have hsum :
      (x :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) =
        ∑ k, (kernelBasis.repr x) k • fullBasis (Sum.inr k) := by
    calc
      (x :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) =
          ↑(∑ k, (kernelBasis.repr x) k • kernelBasis k) := by
            exact congrArg Subtype.val (kernelBasis.sum_repr x).symm
      _ = ∑ k, (kernelBasis.repr x) k • fullBasis (Sum.inr k) := by
        change
          (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype
              (∑ k, (kernelBasis.repr x) k • kernelBasis k) =
            ∑ k, (kernelBasis.repr x) k • fullBasis (Sum.inr k)
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul]
        congr 1
        rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel]
        exact congrArg Subtype.val
          (show kernelBasis k = Basis26.FourthKernelBasis.fourthKernelBasis A H k by rfl)
  change (fullBasis.repr
      (x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis))
      (Sum.inr j) = kernelBasis.repr x j
  rw [hsum]
  simp only [map_sum, map_smul, fullBasis.repr_self]
  rcases j with (((j | j) | (j | j)) | j) | (j | j) <;>
    simp [Finsupp.single_apply]

end Grassmann.Pseudorandom
