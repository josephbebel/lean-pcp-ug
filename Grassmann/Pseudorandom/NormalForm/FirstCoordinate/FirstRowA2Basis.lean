import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteA2Partition
import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA7Normalization
import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompleteBasis26
import Grassmann.Pseudorandom.FinePartition.A7.CoordinateBasis

/-!
# Appendix A.2 coordinates of the first row

The four `y` families produced by the complete fourth-row normal form span the
entire form-(18) `y` axis.  They therefore give the semantic
`Sigma1, Sigma2, Phi5, Phi6` basis used by the first row in equation (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable (construction : CompleteBasis26 A)

/-- The complete Appendix A.2 `y` family spans every form-(18) `y` coordinate. -/
theorem CompleteBasis26.firstYFamily_span_eq_top
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Submodule.span F2
        (Set.range (AppendixA2.yFamily construction.fourth.y1 construction.fourth.y2
          construction.fourth.y5 construction.fourth.y6)) = ⊤ := by
  have hprojection :=
    map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
      construction.fourth.a1 construction.fourth.y1 construction.fourth.z1
      construction.fourth.a2 construction.fourth.y2 construction.fourth.a3
      construction.fourth.z3 construction.fourth.a4 construction.fourth.sigma4
      construction.fourth.y5 construction.fourth.z5 construction.fourth.y6
      construction.fourth.z7 construction.fourth.sigma4_mem
  rw [construction.fourth.a2Span] at hprojection
  rw [← hprojection]
  exact completeFourthA2_yImage_eq_top A hnormal construction.removedBlock
    construction.tripleIntersectionVanishes construction.complement
    construction.complement_disjoint construction.core_sup_complement

/-- The paper's `Sigma1, Sigma2, Phi5, Phi6` index of the first-row `y` axis. -/
abbrev CompleteBasis26.FirstYIndex :=
  ((Fin construction.fourth.n1 ⊕ Fin construction.fourth.n2) ⊕
    Fin construction.fourth.n5) ⊕ Fin construction.fourth.n6

/-- The paper's `Sigma1, Sigma2, Phi5, Phi6` basis of the first-row `y` axis. -/
noncomputable def CompleteBasis26.firstYBasis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Module.Basis construction.FirstYIndex F2
      (CompleteForm18YIndex A construction.removedBlock →₀ F2) :=
  Module.Basis.mk construction.fourth.yIndependent
    (by rw [construction.firstYFamily_span_eq_top hnormal])

@[simp] theorem CompleteBasis26.firstYBasis_apply
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (index : construction.FirstYIndex) :
    construction.firstYBasis hnormal index =
      AppendixA2.yFamily construction.fourth.y1 construction.fourth.y2
        construction.fourth.y5 construction.fourth.y6 index := by
  rw [CompleteBasis26.firstYBasis, Module.Basis.mk_apply]

/-- The A7-adapted split of the previously unused `Delta0` coordinates. -/
abbrev CompleteBasis26.FirstDelta0RangeIndex :=
  Fin (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap))

/-- The `Delta0` directions complementary to the A7 graph range. -/
abbrev CompleteBasis26.FirstDelta0ComplementIndex :=
  Fin construction.fourth.a7RankSplit.d0Right

/-- The full A7-adapted split of the previously unused `Delta0` coordinates. -/
abbrev CompleteBasis26.FirstDelta0Index :=
  construction.FirstDelta0RangeIndex ⊕ construction.FirstDelta0ComplementIndex

/-- The five matched `p` blocks in first-row paper order. -/
abbrev CompleteBasis26.FirstPIndex :=
  ((((construction.FirstDelta0Index ⊕ construction.fourth.core.partition.delta1) ⊕
      construction.fourth.core.partition.deltaTail) ⊕
    construction.fourth.core.partition.omega1) ⊕
  construction.fourth.core.partition.omega2)

/-- The A7 range/complement basis of the `Delta0` coefficient space. -/
noncomputable def CompleteBasis26.firstDelta0Basis :
    Module.Basis construction.FirstDelta0Index F2
      (construction.fourth.core.partition.delta0 →₀ F2) :=
  let W := completeForm18Coefficients A construction.removedBlock
    construction.tripleIntersectionVanishes construction.complement construction.complement_disjoint
  letI : AddCommGroup ↥W := W.addCommGroup
  letI : AddCommGroup ↥construction.fourth.a7Span :=
    Submodule.addCommGroup construction.fourth.a7Span
  letI : Module.Finite F2 (construction.fourth.core.partition.delta0 →₀ F2) :=
    Module.Finite.finsupp
  FinePartition.A7.CoordinateBasis.codomainSplitBasis (K := F2) construction.fourth.a7GraphMap

/-- The matched Appendix A.3 `p` basis, with `Delta0` further split by A7. -/
noncomputable def CompleteBasis26.firstPBasis :
    Module.Basis construction.FirstPIndex F2
      (CompleteForm18PQIndex A construction.removedBlock →₀ F2) := by
  let delta1Basis := Finsupp.basisSingleOne (R := F2)
    (ι := construction.fourth.core.partition.delta1)
  let delta01Basis := (construction.firstDelta0Basis.prod delta1Basis).map
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let tailBasis := Finsupp.basisSingleOne (R := F2)
    (ι := construction.fourth.core.partition.deltaTail)
  let deltaBasis := (delta01Basis.prod tailBasis).map
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let omega1Basis := Finsupp.basisSingleOne (R := F2)
    (ι := construction.fourth.core.partition.omega1)
  let initialBasis := (deltaBasis.prod omega1Basis).map
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let omega2Basis := Finsupp.basisSingleOne (R := F2)
    (ι := construction.fourth.core.partition.omega2)
  let partitionBasis := (initialBasis.prod omega2Basis).map
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  exact partitionBasis.map
    ((Finsupp.domLCongr construction.fourth.core.partition.partition).symm.trans
      construction.fourth.core.partition.pBasis.repr.symm)

end

end Grassmann.Pseudorandom.NormalForm.Generated
