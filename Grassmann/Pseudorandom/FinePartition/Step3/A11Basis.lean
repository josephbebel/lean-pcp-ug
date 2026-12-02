import Grassmann.Pseudorandom.FinePartition.Step3.PureLeftBasis
import Grassmann.Pseudorandom.FinePartition.PureLeftPullback
import Grassmann.Pseudorandom.NormalForm.Pullback.RangeBasis

/-!
# The final A₁₁ basis and its A₁₂ clearing

Part of Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). Step 3 splits `Span(A₁₁)`, where
`A₁₁ = {q_j + σ(·) : j ∈ Ω₂}` is the last Lemma A.3 family of basis (19), into a part merged
into `A₁₂ = {u_i + σ(v,w) : i ∈ Γ}` (enlarging `Γ`) and a part with no pure-left (`u`)
component, which is the new `A₁₁`; the result is basis (20).

This file first splits `A₁₁` by its pure-left readout (its `u` coefficients) modulo the range
spanned by the initial `A₁₂` pivots ("old Gamma" below, the original `Γ`). It then subtracts the
old-Gamma component of every normalized `A₁₁` row (the "A₁₂ clearing"). The quotient-image rows
are the chosen representatives that enlarge `Γ`, while the quotient-kernel rows have zero
pure-left coefficient and form the final `A₁₁` block on `Ω₂`.
-/

noncomputable section

namespace Grassmann.Pseudorandom



namespace FinePartition.A11.FinalA11Basis

open FinePartition.A11.ResidualGraph
open Grassmann.Pseudorandom.FinePartition.A11.FinalPureLeftBasis Boolean

/-- The index of the normalized `A₁₁` family: quotient-image rows (`AbsorbedGammaIndex H`,
which join `Γ`) followed by the retained quotient-kernel rows. -/
abbrev FinalA11Index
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :=
  AbsorbedGammaIndex H ⊕ Fin (retainedCount A H)

/-- The basis of the `A₁₁` coordinates adapted to `residualProjection A H` (the pure-left
readout modulo old Gamma): lifts of a basis of its range, then a basis of its kernel. -/
noncomputable def normalizedA11Basis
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
    Module.Basis (FinalA11Index A (hPairDis := hPairDis) H) F2
      (A11Coordinates H) :=
  NormalForm.PullbackBasis.rangeKernelBasis (residualProjection A H)
    (linearMapRangeFinBasis (residualProjection A H))
    (linearMapKernelFinBasis (residualProjection A H))

/-- A normalized image row reads out as the corresponding attained quotient
class. -/
theorem residualProjection_normalizedA11Basis_image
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (index : AbsorbedGammaIndex H) :
    residualProjection A H (normalizedA11Basis A H (Sum.inl index)) =
      (linearMapRangeFinBasis (residualProjection A H) index :
        ResidualPureLeft A (hPairDis := hPairDis)) := by
  exact (NormalForm.PullbackBasis.rangeKernelBasis_spec
    (residualProjection A H)
    (linearMapRangeFinBasis (residualProjection A H))
    (linearMapKernelFinBasis (residualProjection A H))).1 index

/-- A normalized retained row lies in the kernel of the residual A11 graph. -/
theorem residualProjection_normalizedA11Basis_kernel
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (index : Fin (retainedCount A H)) :
    residualProjection A H (normalizedA11Basis A H (Sum.inr index)) = 0 := by
  exact (NormalForm.PullbackBasis.rangeKernelBasis_spec
    (residualProjection A H)
    (linearMapRangeFinBasis (residualProjection A H))
    (linearMapKernelFinBasis (residualProjection A H))).2.1 index

/-- The old-Gamma part of an `A₁₁` pure-left readout: the readout minus the chosen
representative of its residual quotient class. -/
noncomputable def initialGammaComponent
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
    A11Coordinates H →ₗ[F2] InitialGammaRange A (hPairDis := hPairDis) where
  toFun coefficients := ⟨
    a11PureLeftMap A H coefficients -
      residualSection A (residualProjection A H coefficients), by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          residualSection_rightInverse]
        exact sub_self _⟩
  map_add' left right := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' scalar coefficients := by
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul]
    exact (smul_sub scalar _ _).symm

/-- The old-Gamma component is exactly the difference between the original
pure-left readout and the selected residual representative. -/
theorem coe_initialGammaComponent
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (coefficients : A11Coordinates H) :
    (initialGammaComponent A H coefficients :
        FinePartition.FourthRowRank.PureLeftCoeff A) =
      a11PureLeftMap A H coefficients -
        residualSection A (residualProjection A H coefficients) := rfl

/-- The `A₁₂` vector (in the fourth row space after the `p`/`q` blocks are removed) with a
prescribed old-Gamma pure-left coefficient. -/
noncomputable def initialGammaLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    InitialGammaRange A (hPairDis := hPairDis) →ₗ[F2]
      FinePartition.FourthRowRank.fourthAfterPQ A hPairDis :=
  (FinePartition.PureLeftPullback.a12ImageBasis A
      (hPairDis := hPairDis)).constr F2
    (FinePartition.PureLeftPullback.a12Lift A (hPairDis := hPairDis))

/-- The reconstructed `A₁₂` vector has exactly the prescribed old-Gamma
pure-left coefficient. -/
theorem pureLeftProjOnInitialGammaLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (coefficient : InitialGammaRange A (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
        (initialGammaLift A coefficient) =
      (coefficient : FinePartition.FourthRowRank.PureLeftCoeff A) := by
  let basis := FinePartition.PureLeftPullback.a12ImageBasis A
    (hPairDis := hPairDis)
  let left : InitialGammaRange A (hPairDis := hPairDis) →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis).comp
      (initialGammaLift A)
  let right : InitialGammaRange A (hPairDis := hPairDis) →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
    (InitialGammaRange A (hPairDis := hPairDis)).subtype
  change left coefficient = right coefficient
  apply LinearMap.congr_fun (basis.ext ?_) coefficient
  intro index
  change FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
      (initialGammaLift A (basis index)) = (basis index :
        FinePartition.FourthRowRank.PureLeftCoeff A)
  rw [initialGammaLift, basis.constr_basis]
  exact FinePartition.PureLeftPullback.pureLeftProjOnA12Lift A index

/-- The `A₁₁` row combination in the fourth-row Lemma A.2 kernel after subtracting its `A₁₂`
correction: `a11LiftMap` minus the `A₁₂` vector reconstructed from the old-Gamma
component. -/
noncomputable def clearedA11LiftMap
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
    A11Coordinates H →ₗ[F2] NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  a11LiftMap A H -
    (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype.comp
      ((initialGammaLift A).comp (initialGammaComponent A H))

/-- The pure-left readout of the `A₁₁` rows after subtracting the `A₁₂`/old-Gamma component,
defined directly on pure-left coefficients. -/
noncomputable def clearedPureLeftMap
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
    A11Coordinates H →ₗ[F2] FinePartition.FourthRowRank.PureLeftCoeff A :=
  a11PureLeftMap A H -
    (InitialGammaRange A (hPairDis := hPairDis)).subtype.comp
      (initialGammaComponent A H)

/-- Clearing leaves exactly the selected representative of the residual `A₁₁`
class. -/
theorem clearedPureLeftMap_apply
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (coefficients : A11Coordinates H) :
    clearedPureLeftMap A H coefficients =
      residualSection A (residualProjection A H coefficients) := by
  rw [clearedPureLeftMap, LinearMap.sub_apply, LinearMap.comp_apply]
  change a11PureLeftMap A H coefficients -
      (initialGammaComponent A H coefficients :
        FinePartition.FourthRowRank.PureLeftCoeff A) = _
  rw [coe_initialGammaComponent]
  abel

/-- The pure-left readout of the cleared `A₁₁` combination `clearedA11LiftMap` is
`clearedPureLeftMap`. -/
theorem pureLeftProjOnClearedA11LiftMap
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (coefficients : A11Coordinates H) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (((clearedA11LiftMap A H coefficients :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) =
      clearedPureLeftMap A H coefficients := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let projection : NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
    (FinePartition.FourthRowRank.pureLeftProj A U).comp
      ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype.comp
        (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype)
  change projection (clearedA11LiftMap A H coefficients) = _
  rw [clearedA11LiftMap, LinearMap.sub_apply, map_sub]
  change a11PureLeftMap A H coefficients -
      FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
        (initialGammaLift A (initialGammaComponent A H coefficients)) = _
  rw [pureLeftProjOnInitialGammaLift]
  rfl

/-- After clearing, an absorbed `A₁₁` row has the corresponding new-`Γ`
pure-left pivot. -/
theorem clearedPureLeftMap_normalizedA11Basis_image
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (index : AbsorbedGammaIndex H) :
    clearedPureLeftMap A H (normalizedA11Basis A H (Sum.inl index)) =
      finalGammaFamily A H (Sum.inr index) := by
  rw [clearedPureLeftMap_apply,
    residualProjection_normalizedA11Basis_image]
  rfl

/-- After clearing, every retained `A₁₁` row has zero pure-left coefficient.
This is the Step 3 annihilation needed before choosing `Γ̄`. -/
theorem clearedPureLeftMap_normalizedA11Basis_kernel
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
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (index : Fin (retainedCount A H)) :
    clearedPureLeftMap A H (normalizedA11Basis A H (Sum.inr index)) = 0 := by
  rw [clearedPureLeftMap_apply,
    residualProjection_normalizedA11Basis_kernel, map_zero]

end FinePartition.A11.FinalA11Basis

end Grassmann.Pseudorandom
