import Grassmann.Pseudorandom.FinePartition.A7.Wiring
import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientBasis

/-!
# The A₇ coefficient graph map

In Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), the seventh Lemma A.2 block A₇ = {z_k : k ∈ Ψ₇} of basis (19) is
written as a graph over its `z_{Ψ₇}` coordinates with values in the `p_{Δ₀}` coordinates; the
paper then splits A₇ into A₇a (lifts of a basis of the range, `k ∈ Ψ₇a`) and A₇b (a basis of the
kernel, `k ∈ Ψ₇b`). This file defines that linear map, `a7CoefficientGraphMap`, from the chosen
coefficient lifts of the A₇ rows (the same lifts used for the full fourth-row basis), and the
dimensions of its range, kernel and a complement of its range. Both the equation-(29)
construction and the A₇ coordinate change use this map and this rank split.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `p_{Δ₀}` coordinates of the chosen coefficient lift of the `k`-th row of the seventh
Lemma A.2 block. -/
@[irreducible]
noncomputable def FinePartition.SevenBlockData.a7CoefficientGraphValue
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (k : Fin S.n7) : H.delta0 →₀ F2 :=
  (FinePartition.Wiring.finePartitionDelta0Proj H)
    (NormalForm.BlockCount.corePProj A U
      ((S.a2CoefficientLift H (Sum.inr (Sum.inr k)) :
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis) :
        NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))

/-- The A₇ graph map `z_{Ψ₇} → p_{Δ₀}`, defined on the basis `z7CoordinateBasis` by
`a7CoefficientGraphValue` and extended linearly. -/
noncomputable def FinePartition.SevenBlockData.a7CoefficientGraphMap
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    ↥S.z7Submodule →ₗ[F2] (H.delta0 →₀ F2) :=
  S.z7CoordinateBasis.constr F2 (S.a7CoefficientGraphValue H)

/-- The rank of `a7CoefficientGraphMap` (the size of `Ψ₇a` and of `Δ₀'`). -/
noncomputable def FinePartition.SevenBlockData.a7RangeRank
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  Module.finrank F2 (LinearMap.range (S.a7CoefficientGraphMap H))

/-- The dimension of the kernel of `a7CoefficientGraphMap` (the size of `Ψ₇b`). -/
noncomputable def FinePartition.SevenBlockData.a7KernelRank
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  Module.finrank F2 (LinearMap.ker (S.a7CoefficientGraphMap H))

/-- The dimension of a complement of the range of `a7CoefficientGraphMap` in `p_{Δ₀}` (the
size of `Δ₀''`). -/
noncomputable def FinePartition.SevenBlockData.a7ComplementRank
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  Module.finrank F2
    (FinePartition.PQ.a7GraphCodomainComplement (K := F2) (S.a7CoefficientGraphMap H))

/-- The index `Ψ₇a ⊕ Ψ₇b` of the A₇ coordinates on the domain `z_{Ψ₇}`. -/
def FinePartition.SevenBlockData.a7DomainIndex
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
  Fin (S.a7RangeRank H) ⊕ Fin (S.a7KernelRank H)

/-- The index `Δ₀' ⊕ Δ₀''` of the A₇ coordinates on the codomain `p_{Δ₀}`: the range of the
graph map and a complement of it. -/
def FinePartition.SevenBlockData.a7CodomainIndex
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
  Fin (S.a7RangeRank H) ⊕ Fin (S.a7ComplementRank H)

/-- On the `k`-th basis vector of `z7Submodule`, the A₇ graph map is the `p_{Δ₀}` coordinate
vector of the corresponding Lemma A.2 coefficient lift. -/
theorem FinePartition.SevenBlockData.a7CoefficientGraphMap_apply_basis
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (k : Fin S.n7) :
    S.a7CoefficientGraphMap H (S.z7CoordinateBasis k) =
      S.a7CoefficientGraphValue H k := by
  exact S.z7CoordinateBasis.constr_basis F2 (S.a7CoefficientGraphValue H) k

end Grassmann.Pseudorandom
