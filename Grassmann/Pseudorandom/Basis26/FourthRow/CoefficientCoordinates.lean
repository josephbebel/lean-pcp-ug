import Grassmann.Pseudorandom.Basis26.FourthRow.Types
import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientBasis
import Grassmann.Pseudorandom.NormalForm.BasisLiveRange
import Grassmann.Pseudorandom.FinePartition.A7.DomainCoordinates

/-!
# Fourth-row coefficient coordinates

Part of the construction of basis (26) in Khot–Minzer–Safra, "Pseudorandom sets in Grassmann
graph have near-perfect expansion" (ECCC TR18-006), at Step 2 of §5.5. The seventh block of
Lemma A.2, the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19), is the graph of the concrete A7
coefficient map `f : z_{Ψ₇} → p_{Δ₀}`. This file replaces its `Fin n7` coordinates (before the
A7 shear) by range-plus-kernel coordinates, the `A₇a` and `A₇b` parts of Step 2. Only the range
part is live (a coordinate on the Fourier variables `K₄` of §7) in the fourth row of basis
(26); the kernel part is static (held fixed).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Generic reassociation used by the `M₄` live/static split.  It preserves the
head and graph-range summands, transports the `Δ₁` index (the `A₈` block), and moves every
other summand to the static part. -/
def Basis26.FourthRow.graphLiveStaticEquiv
    {Head Rank Ker Delta1 Delta1' Tail Omega1 Omega2 Residual : Type*}
    (eDelta1 : Delta1 ≃ Delta1') :
    ((Head ⊕ (Rank ⊕ Ker)) ⊕
        (((((Delta1 ⊕ Tail) ⊕ (Omega1 ⊕ Omega2)) ⊕ Omega2) ⊕ Residual))) ≃
      ((Head ⊕ (Rank ⊕ Delta1')) ⊕
        (Ker ⊕ ((((Tail ⊕ (Omega1 ⊕ Omega2)) ⊕ Omega2) ⊕ Residual)))) where
  toFun
    | Sum.inl (Sum.inl head) => Sum.inl (Sum.inl head)
    | Sum.inl (Sum.inr (Sum.inl rank)) => Sum.inl (Sum.inr (Sum.inl rank))
    | Sum.inl (Sum.inr (Sum.inr ker)) => Sum.inr (Sum.inl ker)
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl d1)))) =>
      Sum.inl (Sum.inr (Sum.inr (eDelta1 d1)))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr tail)))) =>
      Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl tail))))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))) =>
      Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))))
    | Sum.inr (Sum.inl (Sum.inr terminal)) =>
      Sum.inr (Sum.inr (Sum.inl (Sum.inr terminal)))
    | Sum.inr (Sum.inr residual) => Sum.inr (Sum.inr (Sum.inr residual))
  invFun
    | Sum.inl (Sum.inl head) => Sum.inl (Sum.inl head)
    | Sum.inl (Sum.inr (Sum.inl rank)) => Sum.inl (Sum.inr (Sum.inl rank))
    | Sum.inl (Sum.inr (Sum.inr d1)) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (eDelta1.symm d1)))))
    | Sum.inr (Sum.inl ker) => Sum.inl (Sum.inr (Sum.inr ker))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl tail)))) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr tail))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega)))) =>
      Sum.inr (Sum.inl (Sum.inl (Sum.inr omega)))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr terminal))) =>
      Sum.inr (Sum.inl (Sum.inr terminal))
    | Sum.inr (Sum.inr (Sum.inr residual)) => Sum.inr (Sum.inr residual)
  left_inv x := by
    rcases x with (head | (rank | ker)) |
      ((((d1 | tail) | omega) | terminal) | residual) <;> simp
  right_inv x := by
    rcases x with (head | (rank | d1)) |
      (ker | ((((tail | omega) | terminal) | residual))) <;> simp

/-- The index of the first six Lemma A.2 coefficient blocks `A₁ … A₆` (the head), before the
`A₇` graph block. -/
abbrev Basis26.FourthRow.HeadIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :=
  (((((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4) ⊕ Fin S.n5) ⊕ Fin S.n6)

/-- Reassociate the seven Lemma A.2 blocks as the six-block fourth-row
head followed by the `A₇` block. -/
def Basis26.FourthRow.a2IndexEquivHead
    {n1 n2 n3 n4 n5 n6 n7 : ℕ} :
    FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n1) (Fin n2) (Fin n3) (Fin n4) (Fin n5) (Fin n6) (Fin n7) ≃
      ((((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕ Fin n5) ⊕ Fin n6) ⊕
        Fin n7) where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl (Sum.inl x))
    | Sum.inr (Sum.inl (Sum.inl x)) => Sum.inl (Sum.inl (Sum.inr x))
    | Sum.inr (Sum.inl (Sum.inr x)) => Sum.inl (Sum.inr x)
    | Sum.inr (Sum.inr x) => Sum.inr x
  invFun
    | Sum.inl (Sum.inl (Sum.inl x)) => Sum.inl x
    | Sum.inl (Sum.inl (Sum.inr x)) => Sum.inr (Sum.inl (Sum.inl x))
    | Sum.inl (Sum.inr x) => Sum.inr (Sum.inl (Sum.inr x))
    | Sum.inr x => Sum.inr (Sum.inr x)
  left_inv x := by
    rcases x with x | ((x | x) | x) <;> rfl
  right_inv x := by
    rcases x with ((x | x) | x) | x <;> rfl

/-- The complete fourth-row coefficient index after the A7 (Step 2) domain
basis change, before separating live and static coordinates. -/
abbrev Basis26.FourthRow.ShearedCoefficientIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  (Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H) ⊕
    Basis26.FourthKernelBasis.FourthKernelBasisIndex A H

/-- Apply the A7 range/kernel coordinate change inside the complete
fourth-row coefficient coordinate space. -/
noncomputable def Basis26.FourthRow.shearedCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H →₀ F2) ≃ₗ[F2]
      (Basis26.FourthRow.ShearedCoefficientIndex S H →₀ F2) := by
  let eA2 : (S.a2Index →₀ F2) ≃ₗ[F2]
      ((Basis26.FourthRow.HeadIndex S ⊕ Fin S.n7) →₀ F2) :=
    Finsupp.domLCongr (Basis26.FourthRow.a2IndexEquivHead
      (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
      (n5 := S.n5) (n6 := S.n6) (n7 := S.n7))
  let splitA2 : ((Basis26.FourthRow.HeadIndex S ⊕ Fin S.n7) →₀ F2) ≃ₗ[F2]
      ((Basis26.FourthRow.HeadIndex S →₀ F2) × (Fin S.n7 →₀ F2)) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let eA7 := S.a7DomainCoordinateEquiv H
  let joinA7 :
      ((Basis26.FourthRow.HeadIndex S →₀ F2) ×
        (S.a7DomainIndex H →₀ F2))
        ≃ₗ[F2]
      ((Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H) →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let eA2Sheared := eA2.trans
    (splitA2.trans
      (((LinearEquiv.refl F2
          (Basis26.FourthRow.HeadIndex S →₀ F2)).prodCongr eA7).trans
        joinA7))
  let splitFull : (Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H →₀ F2) ≃ₗ[F2]
      ((S.a2Index →₀ F2) ×
        (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2)) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let joinFull :
      (((Basis26.FourthRow.HeadIndex S ⊕ S.a7DomainIndex H) →₀ F2) ×
        (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2)) ≃ₗ[F2]
      (Basis26.FourthRow.ShearedCoefficientIndex S H →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  exact splitFull.trans
    ((eA2Sheared.prodCongr (LinearEquiv.refl F2
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2))).trans joinFull)

/-- The complete fourth-row coefficient basis after the A7
range/kernel change. -/
noncomputable def Basis26.FourthRow.shearedCoefficientBasis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Module.Basis (Basis26.FourthRow.ShearedCoefficientIndex S H) F2
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
  Module.Basis.ofRepr
    ((Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.trans
      (Basis26.FourthRow.shearedCoordinateEquiv S H))

/-- The static fourth-row coordinates after the A7 graph range is separated.
They consist of the A7 kernel (`A₇b`) followed by `A₉ … A₁₃` (indexed by `Δtail`,
`Ω₁ ∪ Ω₂`, `Ω₂` and the `A₁₂ ⊕ A₁₃` pullback index). -/
abbrev Basis26.FourthRow.StaticIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  Fin (S.a7KernelRank H) ⊕
    ((((H.deltaTail ⊕ (H.omega1 ⊕ H.omega2)) ⊕ H.omega2) ⊕
      FinePartition.PureLeftPullback.PureLeftPullbackIndex A (hPairDis := hPairDis)))

/-- The fourth-row coefficient index split as the live `K₄` index `K4Index` followed by the
static coordinates `StaticIndex`. -/
abbrev Basis26.FourthRow.CoefficientSplitIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  Basis26.FourthRow.K4Index S H ⊕ Basis26.FourthRow.StaticIndex S H

/-- Reassociate the A7-sheared coefficient index so the live summand is
exactly the index of the paper's fourth `K`-input `K₄`. -/
def Basis26.FourthRow.basisSplitEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.FourthRow.ShearedCoefficientIndex S H ≃
      Basis26.FourthRow.CoefficientSplitIndex S H := by
  exact Basis26.FourthRow.graphLiveStaticEquiv
    (Basis26.FourthRow.deltaOneIndexEquiv H)

/-- The fourth-row coefficient basis with the paper's `K₄` source as its
live summand. -/
noncomputable def Basis26.FourthRow.liveStaticCoefficientBasis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Module.Basis (Basis26.FourthRow.CoefficientSplitIndex S H) F2
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
  (Basis26.FourthRow.shearedCoefficientBasis S H).reindex
    (Basis26.FourthRow.basisSplitEquiv S H)

/-- In the final fourth-row coefficient basis, a normalized Lemma A.2 lift has the
A7-sheared coordinates of its corresponding seven-block singleton. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_repr_a2Lift
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : S.a2Index) :
    (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr
        (S.a2CoefficientLift H j) =
      Finsupp.mapDomain (Basis26.FourthRow.basisSplitEquiv S H)
        (Basis26.FourthRow.shearedCoordinateEquiv S H
          (Finsupp.single (Sum.inl j) 1)) := by
  rw [← Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_a2 A S H j]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis, Module.Basis.repr_reindex]
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  change
    Finsupp.mapDomain (Basis26.FourthRow.basisSplitEquiv S H)
        (((Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.trans
          (Basis26.FourthRow.shearedCoordinateEquiv S H))
            (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H (Sum.inl j))) = _
  rw [LinearEquiv.trans_apply,
    (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr_self]

/-- In the final fourth-row coefficient basis, a `Δ₁` lift (a row of `A₈`) is
exactly the live `N1` source row of equation (29). -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_repr_deltaOneLift
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (j : H.delta1) :
    (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr
        (FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl j)))) =
      Finsupp.single
        (Sum.inl
          (eq29ClearedK4_N1 (Basis26.FourthRow.deltaOneIndexEquiv H j))) 1 := by
  let fineIndex : FinePartition.CorePQLift.FineCorePQIndex H :=
    Sum.inl (Sum.inl (Sum.inl j))
  let kernelIndex : Basis26.FourthKernelBasis.FourthKernelBasisIndex A H :=
    Sum.inl fineIndex
  let coefficientIndex :
      Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H :=
    Sum.inr kernelIndex
  have hbasis :
      Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H coefficientIndex =
        FinePartition.CorePQLift.fineCorePQLift A H fineIndex := by
    rw [Basis26.FourthCoefficientBasis.fourthCoefficientBasis,
      NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
    rw [show coefficientIndex = Sum.inr kernelIndex from rfl]
    simp only [Sum.elim_inr]
    unfold Basis26.FourthCoefficientBasis.fourthKernelBasisInCoefficientSpace
    rw [Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis, Module.Basis.repr_reindex]
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  change Finsupp.mapDomain (Basis26.FourthRow.basisSplitEquiv S H)
      (((Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.trans
        (Basis26.FourthRow.shearedCoordinateEquiv S H))
          (FinePartition.CorePQLift.fineCorePQLift A H fineIndex)) = _
  rw [← hbasis, LinearEquiv.trans_apply,
    (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr_self]
  simp [coefficientIndex, kernelIndex, fineIndex,
    Basis26.FourthRow.shearedCoordinateEquiv,
    Basis26.FourthRow.basisSplitEquiv,
    Basis26.FourthRow.deltaOneIndexEquiv,
    Basis26.FourthRow.graphLiveStaticEquiv]
  rfl

end Grassmann.Pseudorandom
