import Grassmann.Pseudorandom.FinePartition.A2CoordinateBasis
import Grassmann.Pseudorandom.FinePartition.A7.BasisWiring
import Grassmann.Pseudorandom.FinePartition.Wiring

/-!
# The `z₇` block as the domain of the A7 graph map

Step 2 of Section 5.5 of Khot–Minzer–Safra (ECCC TR18-006) splits the seventh block of the
Lemma A.2 decomposition (`FinePartition.SevenBlockData`), the family `A₇ = {z_k : k ∈ Ψ₇}` of
basis (19), along the A7 graph map `z_{Ψ₇} → p_{Δ₀}` into the `Δ₀` coordinates of Lemma A.3.
The block has `n₇` coefficient coordinates `z₇`. This file defines the subspace `z7Submodule`
they span (the domain of the A7 graph map) and the basis `z7CoordinateBasis` of it indexed by
`Fin n₇`, so that the A7 coordinate change can be expressed in the Lemma A.2 coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `n₇` vectors of the seventh Lemma A.2 block, in the range of the fourth-row Lemma A.2
projection `generatedFactorFourthA2ProjectionMap`. The definition is irreducible so that later
declarations do not unfold the underlying term. -/
@[irreducible]
noncomputable def FinePartition.SevenBlockData.z7RangeFamily
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    Fin S.n7 →
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
  NormalForm.BlockCount.a7Z7RangeVec A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2 S.a3
    S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan

/-- The vectors `z7RangeFamily` are linearly independent. -/
theorem FinePartition.SevenBlockData.z7RangeFamily_linearIndependent
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    LinearIndependent F2 S.z7RangeFamily := by
  rw [FinePartition.SevenBlockData.z7RangeFamily]
  exact NormalForm.BlockCount.a7Z7RangeVec_linearIndependent
    A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5
      S.y6 S.z7 S.hspan S.hA S.hY S.hZ

/-- The span of `z7RangeFamily`: the domain of the A7 graph map for this seven-block
decomposition. -/
@[irreducible]
noncomputable def FinePartition.SevenBlockData.z7Submodule
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    Submodule F2
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
  Submodule.span F2 (Set.range S.z7RangeFamily)

/-- The basis of `z7Submodule` given by `z7RangeFamily`, indexed by `Fin n₇`. -/
@[irreducible]
noncomputable def FinePartition.SevenBlockData.z7CoordinateBasis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    Module.Basis (Fin S.n7) F2 ↥S.z7Submodule :=
  by
    rw [FinePartition.SevenBlockData.z7Submodule]
    exact linearIndependentSpanBasis S.z7RangeFamily
      S.z7RangeFamily_linearIndependent

/-- `z7Submodule` has dimension `n₇`. -/
theorem FinePartition.SevenBlockData.z7Submodule_finrank
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    Module.finrank F2 S.z7Submodule = S.n7 := by
  rw [Module.finrank_eq_card_basis S.z7CoordinateBasis]
  simp

@[simp] theorem FinePartition.SevenBlockData.z7CoordinateBasis_repr_self
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) (j : Fin S.n7) :
    S.z7CoordinateBasis.repr (S.z7CoordinateBasis j) = Finsupp.single j 1 :=
  S.z7CoordinateBasis.repr_self j

end Grassmann.Pseudorandom
