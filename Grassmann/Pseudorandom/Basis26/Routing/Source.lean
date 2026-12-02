import Grassmann.Pseudorandom.Basis26.Routing.SourceCore
import Grassmann.Pseudorandom.FinePartition.A7.CoefficientGraph
import Grassmann.Pseudorandom.FinePartition.Step3.PureLeftBasis

/-!
# Derived basis-(26) routing data

This module derives, from the shared source constructed in `SourceCore`, the A₇ rank split
(Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*: the split of `A₇` by the linear map `f : z_{Ψ₇} → p_{Δ₀}` read off its `p_{Δ₀}`
components), the fine `Δ`/`Ω` routing, and the named block counts used in basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The A₇ rank split of Step 2 of §5.5: the index splits `Ψ₇ = Ψ₇a ∪ Ψ₇b` and
`Δ₀ = Δ₀' ∪ Δ₀''` given by the rank of the A₇ graph map `f : z_{Ψ₇} → p_{Δ₀}`
(`a7CoefficientGraphMap`). -/
noncomputable def Basis26.Source.a7GraphSplit
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
      Submodule.addCommGroup _
    FinePartition.PQ.A7GraphRankSplit (K := F2)
      (source.sharedA2.a7CoefficientGraphMap source.finePartition) := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  letI : FiniteDimensional F2 (source.finePartition.delta0 →₀ F2) :=
    Module.Finite.of_basis
      (Finsupp.basisSingleOne (R := F2) (ι := source.finePartition.delta0))
  letI : FiniteDimensional F2 source.sharedA2.z7Submodule :=
    Module.Finite.of_basis source.sharedA2.z7CoordinateBasis
  exact FinePartition.PQ.a7GraphRankSplit (K := F2)
    (source.sharedA2.a7CoefficientGraphMap source.finePartition)

/-- The general fine routing derived from the same partition and graph split. -/
noncomputable def Basis26.Source.fineRouting
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
      Submodule.addCommGroup _
    FinePartition.Wiring.GeneralFineDeltaOmegaRouting A source.finePartition
      source.a7GraphSplit := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  letI : FiniteDimensional F2 source.sharedA2.z7Submodule :=
    Module.Finite.of_basis source.sharedA2.z7CoordinateBasis
  exact Nonempty.some
    (FinePartition.Wiring.exists_generalFineDeltaOmegaRouting
      (A := A) (hPairDis := hPairDis) source.finePartition
      source.a7GraphSplit)

/-- The rank of the A₇ graph map `f : z_{Ψ₇} → p_{Δ₀}`, i.e. `|Ψ₇a| = |Δ₀'|`. -/
noncomputable abbrev Basis26.Source.a7Rank
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  source.sharedA2.a7RangeRank source.finePartition

/-- The dimension of the kernel of the A₇ graph map `f`, i.e. `|Ψ₇b|`. -/
noncomputable abbrev Basis26.Source.a7KernelCount
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  source.sharedA2.a7KernelRank source.finePartition

/-- The dimension of a complement of the range of the A₇ graph map `f` in `p_{Δ₀}`, i.e.
`|Δ₀''|`. -/
noncomputable abbrev Basis26.Source.a7ComplementCount
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  source.sharedA2.a7ComplementRank source.finePartition

/-- The size of the `Δ₁` block of the source's fine partition. -/
abbrev Basis26.Source.delta1Count
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  Nat.card source.finePartition.delta1

/-- The size of the `Δ_{2:m}` (`deltaTail`) block of the source's fine partition. -/
def Basis26.Source.deltaTailCount
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  Nat.card source.finePartition.deltaTail

/-- The size of the `Ω₁` block of the source's fine partition. -/
def Basis26.Source.omega1Count
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  Nat.card source.finePartition.omega1

/-- The size of the `Ω₂` block of the source's fine partition. -/
def Basis26.Source.omega2Count
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) : ℕ :=
  Nat.card source.finePartition.omega2

/-- Exact equality between the numeric routing carrier and the concrete
basis-(26) source from which those counts were computed. -/
structure Basis26.CountsMatch
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (g rRows v gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b d0Right delta1 deltaTail omega1 omega2 : ℕ) : Prop where
  g_eq : g = Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
  rRows_eq : rRows = Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
  v_eq : v = NormalForm.BlockCounts.coreIntersectionCount A
  gamma_eq : gamma =
    FinePartition.A11.FinalPureLeftBasis.finalGammaCount A source.finePartition
  gammaBar_eq : gammaBar =
    FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A source.finePartition
  w_eq : w = NormalForm.BlockCounts.pureRightCount A
  sigma1_eq : sigma1 = source.sharedA2.n1
  sigma2_eq : sigma2 = source.sharedA2.n2
  sigma3_eq : sigma3 = source.sharedA2.n3
  sigma4_eq : sigma4 = source.sharedA2.n4
  phi5_eq : phi5 = source.sharedA2.n5
  phi6_eq : phi6 = source.sharedA2.n6
  psi7a_eq : psi7a = source.a7Rank
  psi7b_eq : psi7b = source.a7KernelCount
  d0Right_eq : d0Right = source.a7ComplementCount
  delta1_eq : delta1 = source.delta1Count
  deltaTail_eq : deltaTail = source.deltaTailCount
  omega1_eq : omega1 = source.omega1Count
  omega2_eq : omega2 = source.omega2Count

end Grassmann.Pseudorandom
