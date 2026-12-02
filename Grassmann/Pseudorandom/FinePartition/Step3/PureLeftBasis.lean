import Grassmann.Pseudorandom.FinePartition.A11.ResidualGraph

/-!
# The final `Gamma`/`GammaBar` basis after the A₁₁ absorption

In Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the family `A₁₂ = {u_i + σ(v,w) : i ∈ Γ}` of basis
(19), whose pivots are pure-left (`u`) vectors, is enlarged by part of
`A₁₁ = {q_j + σ(·) : j ∈ Ω₂}`: by representatives of the image of the residual A₁₁ graph
(`A11.ResidualGraph.residualProjection`, the pure-left readout of the `A₁₁` rows modulo the
initial `Gamma` space).  Those representatives are
independent modulo the initial `Gamma` space, so their union with the initial `Gamma` basis is
independent (`finalGammaFamily_linearIndependent`).  Extending that union to a basis gives the
paper's complement `Γ̄` (`GammaBar`), and the result is the basis `finalPureLeftBasis`.

The file also defines the block sizes `finalGammaCount`, `finalOmega2Count` and
`finalGammaBarCount`, proves the counting identities between them and the dimension bound
`fineNonDelta_add_finalGamma_le_fourthA2Kernel_finrank`, and reindexes the basis by
`Fin finalGammaCount ⊕ Fin finalGammaBarCount` (`finalPureLeftNumericBasis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom



namespace FinePartition.A11.FinalPureLeftBasis

open Grassmann.Pseudorandom.FinePartition.A11.ResidualGraph Boolean

/-- A linear choice of representatives for pure-left coefficients modulo the
initial A₁₂/`Gamma` range `InitialGammaRange`: a right inverse of the quotient map. -/
noncomputable def residualSection
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    ResidualPureLeft A (hPairDis := hPairDis) →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A := by
  let gamma := InitialGammaRange A (hPairDis := hPairDis)
  let quotient := gamma.mkQ
  let projective : Module.Projective F2
      (ResidualPureLeft A (hPairDis := hPairDis)) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace F2 _)
  exact Classical.choose
    (@LinearMap.exists_rightInverse_of_surjective F2 _
      (ResidualPureLeft A (hPairDis := hPairDis)) _ _
      (FinePartition.FourthRowRank.PureLeftCoeff A) _ _ projective quotient
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective gamma)))

/-- The selected representative has its prescribed quotient class. -/
theorem residualSection_rightInverse
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (x : ResidualPureLeft A (hPairDis := hPairDis)) :
    (InitialGammaRange A (hPairDis := hPairDis)).mkQ
        (residualSection A x) =
      x := by
  let gamma := InitialGammaRange A (hPairDis := hPairDis)
  let quotient := gamma.mkQ
  let projective : Module.Projective F2
      (ResidualPureLeft A (hPairDis := hPairDis)) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace F2 _)
  have hright := Classical.choose_spec
    (@LinearMap.exists_rightInverse_of_surjective F2 _
      (ResidualPureLeft A (hPairDis := hPairDis)) _ _
      (FinePartition.FourthRowRank.PureLeftCoeff A) _ _ projective quotient
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective gamma)))
  exact LinearMap.congr_fun hright x

/-- Indices of the initial A₁₂/`Gamma` pivots. -/
abbrev InitialGammaIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis)

/-- Indices of the representatives of the A₁₁ quotient image absorbed into `Gamma`. -/
abbrev AbsorbedGammaIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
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
  Fin (absorbedCount A H)

/-- Indices of the final `Gamma` family: the initial A₁₂ family followed by the absorbed
A₁₁ quotient-image representatives. -/
abbrev FinalGammaIndex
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
  InitialGammaIndex A (hPairDis := hPairDis) ⊕ AbsorbedGammaIndex H

/-- The initial A₁₂/`Gamma` pivot at one index of the chosen basis of the range. -/
noncomputable def initialGammaBasisVector
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (index : InitialGammaIndex A (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.PureLeftCoeff A := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  exact (linearMapRangeFinBasis
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis) index :
      FinePartition.FourthRowRank.PureLeftCoeff A)

/-- The initial A₁₂/`Gamma` pivots are linearly independent. -/
theorem initialGammaBasisVector_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :
    LinearIndependent F2 (initialGammaBasisVector A (hPairDis := hPairDis)) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  change LinearIndependent F2 (fun index =>
    (linearMapRangeFinBasis
      (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis) index :
        FinePartition.FourthRowRank.PureLeftCoeff A))
  exact linearIndependent_submodule_basis_coe _
    (linearMapRangeFinBasis
      (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis))

/-- Each initial A₁₂/`Gamma` pivot lies in the initial `Gamma` range. -/
theorem initialGammaBasisVector_mem
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (index : InitialGammaIndex A (hPairDis := hPairDis)) :
    initialGammaBasisVector A index ∈ InitialGammaRange A (hPairDis := hPairDis) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  change (linearMapRangeFinBasis
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis) index :
      FinePartition.FourthRowRank.PureLeftCoeff A) ∈
    LinearMap.range (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)
  exact (linearMapRangeFinBasis
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis) index).property

/-- The final `Gamma` family of pure-left coefficient vectors: the initial A₁₂ pivots and
the absorbed A₁₁ representatives. -/
noncomputable def finalGammaFamily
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
    FinalGammaIndex A (hPairDis := hPairDis) H →
      FinePartition.FourthRowRank.PureLeftCoeff A
  | Sum.inl index =>
      initialGammaBasisVector A index
  | Sum.inr index =>
      residualSection A
        (linearMapRangeFinBasis (residualProjection A H) index :
          ResidualPureLeft A (hPairDis := hPairDis))

/-- The initial `Gamma` pivots and the absorbed A₁₁ pivots are jointly independent. -/
theorem finalGammaFamily_linearIndependent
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
    LinearIndependent F2 (finalGammaFamily A H) := by
  let gamma := InitialGammaRange A (hPairDis := hPairDis)
  let quotient := gamma.mkQ
  let extension := fun index : AbsorbedGammaIndex H =>
    finalGammaFamily A H (Sum.inr index)
  let original := fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
    finalGammaFamily A H (Sum.inl index)
  have hextensionImage : quotient ∘ extension = fun index =>
      (linearMapRangeFinBasis (residualProjection A H) index :
        ResidualPureLeft A (hPairDis := hPairDis)) := by
    funext index
    exact residualSection_rightInverse A
      (linearMapRangeFinBasis (residualProjection A H) index :
        ResidualPureLeft A (hPairDis := hPairDis))
  have hextension : LinearIndependent F2 (quotient ∘ extension) := by
    rw [hextensionImage]
    exact linearIndependent_submodule_basis_coe _
      (linearMapRangeFinBasis (residualProjection A H))
  have horiginal : LinearIndependent F2 original := by
    change LinearIndependent F2 (initialGammaBasisVector A (hPairDis := hPairDis))
    exact initialGammaBasisVector_linearIndependent A
  have horiginalGamma :
      Submodule.span F2 (Set.range original) ≤ gamma := by
    rw [Submodule.span_le]
    rintro _ ⟨index, rfl⟩
    change initialGammaBasisVector A index ∈ InitialGammaRange A (hPairDis := hPairDis)
    exact initialGammaBasisVector_mem A index
  have hswapped : LinearIndependent F2 (Sum.elim extension original) :=
    NormalForm.PullbackBasis.linearIndependent_quotient_pullback_completion
      gamma extension original hextension horiginal horiginalGamma
  have hfamily : finalGammaFamily A H =
      (Sum.elim extension original) ∘ Equiv.sumComm _ _ := by
    funext index
    rcases index with index | index <;> rfl
  rw [hfamily]
  exact hswapped.comp (Equiv.sumComm _ _) (Equiv.sumComm _ _).injective

/-- Indices of `GammaBar`, the vectors that extend the final `Gamma` family to a basis of the
pure-left coefficient space. -/
abbrev FinalGammaBarIndex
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
  Module.Basis.sumExtendIndex (finalGammaFamily_linearIndependent A H)

/-- The paper's final pure-left basis, ordered as `Gamma` then `GammaBar`. -/
noncomputable def finalPureLeftBasis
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
    Module.Basis
      (FinalGammaIndex A (hPairDis := hPairDis) H ⊕
        FinalGammaBarIndex A (hPairDis := hPairDis) H) F2
      (FinePartition.FourthRowRank.PureLeftCoeff A) :=
  Module.Basis.sumExtend (finalGammaFamily_linearIndependent A H)

/-- Equivalence from the index set of the final `Gamma`/`GammaBar` basis to the
pure-left form-(18) coordinate index (both index bases of the same space). -/
noncomputable def finalPureLeftIndexEquiv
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
    (FinalGammaIndex A (hPairDis := hPairDis) H ⊕
        FinalGammaBarIndex A (hPairDis := hPairDis) H) ≃
      NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A :=
  (finalPureLeftBasis A H).indexEquiv
    (Finsupp.basisSingleOne (R := F2)
      (ι := NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A))

/-- `GammaBar` is finite because it injects, through the final basis index, into
the original finite pure-left coordinate index. -/
noncomputable instance finalGammaBarFinite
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
    Finite (FinalGammaBarIndex A (hPairDis := hPairDis) H) :=
  Finite.of_injective
    (fun gammaBar => finalPureLeftIndexEquiv A H (Sum.inr gammaBar))
    ((finalPureLeftIndexEquiv A H).injective.comp Sum.inr_injective)

/-- Size of the enlarged `Gamma` block: `fourthGamma` plus the number of absorbed A₁₁
representatives. -/
noncomputable def finalGammaCount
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  FinePartition.FourthRowRank.fourthGamma A hPairDis + absorbedCount A H

/-- Size of the part of the `Ω₂` (A₁₁) block that is not absorbed into `Gamma`. -/
noncomputable def finalOmega2Count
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  retainedCount A H

/-- Size of the `GammaBar` complement of the enlarged `Gamma` family. -/
noncomputable def finalGammaBarCount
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  Nat.card (FinalGammaBarIndex A (hPairDis := hPairDis) H)

/-- Absorbing the A₁₁ quotient image moves directions from `Ω₂` into `Gamma`:
`finalGammaCount + finalOmega2Count = fourthGamma + |Ω₂|`. -/
theorem finalGamma_add_finalOmega2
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
    finalGammaCount A H + finalOmega2Count A H =
      FinePartition.FourthRowRank.fourthGamma A hPairDis +
        Fintype.card H.omega2 := by
  rw [finalGammaCount, finalOmega2Count, Nat.add_assoc,
    absorbed_add_retained]

/-- The final `Gamma` and `GammaBar` blocks partition the pure-left coordinates:
`finalGammaCount + finalGammaBarCount = pureLeftCount`. -/
theorem finalGamma_add_finalGammaBar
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
    finalGammaCount A H + finalGammaBarCount A H =
      NormalForm.BlockCounts.pureLeftCount A := by
  have hcard := Nat.card_congr (finalPureLeftIndexEquiv A H)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hcard
  rw [NormalForm.BlockCounts.pureLeftCount, finalGammaCount, finalGammaBarCount]
  exact hcard

/-- The A₈–A₁₀ `p/q` directions together with the enlarged
final `Gamma` family fit in the post-Lemma-A.2 fourth-row kernel (the fourth-row coefficient
vectors left after the seven Lemma A.2 blocks `A₁, …, A₇` are removed):
`fineNonDeltaCount H + finalGammaCount ≤ dim fourthA2Kernel`.  The extra
`Gamma` directions are accounted for by the absorbed part of the A₁₁ block, whose size is at
most `|Ω₂|`. -/
theorem fineNonDelta_add_finalGamma_le_fourthA2Kernel_finrank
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
    FinePartition.FourthRowRank.fineNonDeltaCount H + finalGammaCount A H ≤
      Module.finrank F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let fPQ := FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
  let fU := FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
  have habsorbed : absorbedCount A H ≤ Fintype.card H.omega2 := by
    have hsplit := absorbed_add_retained A H
    omega
  have hFineAbsorbed :
      FinePartition.FourthRowRank.fineNonDeltaCount H + absorbedCount A H ≤
        Module.finrank F2 (LinearMap.range fPQ) := by
    have hBlock :
        NormalForm.BlockCount.corePQBlock A hPairDis = LinearMap.range fPQ := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨v.1, v.2, rfl⟩
    have hW := Module.finrank_eq_card_basis H.wBasis
    rw [← hBlock]
    simp only [Fintype.card_sum] at hW
    unfold FinePartition.FourthRowRank.fineNonDeltaCount
    omega
  have hGamma :
      FinePartition.FourthRowRank.fourthGamma A hPairDis ≤
        Module.finrank F2 (LinearMap.ker fPQ) := by
    change Module.finrank F2 (LinearMap.range fU) ≤
      Module.finrank F2 (LinearMap.ker fPQ)
    exact LinearMap.finrank_range_le fU
  have hRankNullity := LinearMap.finrank_range_add_finrank_ker (K := F2) fPQ
  rw [finalGammaCount]
  omega

/-- Reindex the final `Gamma` family by `Fin finalGammaCount`. -/
noncomputable def finalGammaEquivFin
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
    FinalGammaIndex A (hPairDis := hPairDis) H ≃ Fin (finalGammaCount A H) :=
  Fintype.equivFinOfCardEq (by
    simp [finalGammaCount, FinalGammaIndex])

/-- Reindex the final `GammaBar` complement by `Fin finalGammaBarCount`. -/
noncomputable def finalGammaBarEquivFin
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
    FinalGammaBarIndex A (hPairDis := hPairDis) H ≃ Fin (finalGammaBarCount A H) :=
  by
    let e := finalPureLeftIndexEquiv A H
    letI : Fintype (FinalGammaBarIndex A (hPairDis := hPairDis) H) :=
      Fintype.ofInjective
        (fun gammaBar => e (Sum.inr gammaBar))
        (e.injective.comp Sum.inr_injective)
    exact Fintype.equivFinOfCardEq (by
      simp [finalGammaBarCount, Nat.card_eq_fintype_card])

/-- The final pure-left basis with the two blocks reindexed by
`Fin finalGammaCount ⊕ Fin finalGammaBarCount`.  This is the coordinate basis of the
basis-(26) construction.  It is not a split of the original
pure-left coordinate axes by cardinality: its `Gamma` vectors are the Step 3 vectors. -/
noncomputable def finalPureLeftNumericBasis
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
    Module.Basis
      (Fin (finalGammaCount A H) ⊕ Fin (finalGammaBarCount A H)) F2
      (FinePartition.FourthRowRank.PureLeftCoeff A) :=
  (finalPureLeftBasis A H).reindex
    (Equiv.sumCongr (finalGammaEquivFin A H) (finalGammaBarEquivFin A H))

/-- The bijection of index sets underlying the final numeric basis, from the pure-left
form-(18) coordinate index to `Fin finalGammaCount ⊕ Fin finalGammaBarCount`.  It only
identifies index sets; the Step 3 coordinate change is
`finalPureLeftNumericCoordinateEquiv`. -/
noncomputable def finalPureLeftNumericIndexEquiv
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
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ≃
      (Fin (finalGammaCount A H) ⊕ Fin (finalGammaBarCount A H)) :=
  (finalPureLeftIndexEquiv A H).symm.trans
    (Equiv.sumCongr (finalGammaEquivFin A H) (finalGammaBarEquivFin A H))

/-- The coordinate change from the original pure-left coefficient space
to coordinates in `finalPureLeftNumericBasis`. -/
noncomputable def finalPureLeftNumericCoordinateEquiv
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
    FinePartition.FourthRowRank.PureLeftCoeff A ≃ₗ[F2]
      ((Fin (finalGammaCount A H) ⊕ Fin (finalGammaBarCount A H)) →₀ F2) :=
  (finalPureLeftNumericBasis A H).repr

/-- Every vector of the final numeric pure-left basis has its corresponding
unit coordinate. -/
@[simp] theorem finalPureLeftNumericCoordinateEquiv_basis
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
    (index : Fin (finalGammaCount A H) ⊕ Fin (finalGammaBarCount A H)) :
    finalPureLeftNumericCoordinateEquiv A H
        (finalPureLeftNumericBasis A H index) =
      Finsupp.single index 1 := by
  exact (finalPureLeftNumericBasis A H).repr_self index

/-- A final `Gamma` vector has the corresponding unit numeric coordinate. -/
@[simp] theorem finalPureLeftNumericCoordinateEquiv_gamma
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
    (index : FinalGammaIndex A (hPairDis := hPairDis) H) :
    finalPureLeftNumericCoordinateEquiv A H
        (finalPureLeftBasis A H (Sum.inl index)) =
      Finsupp.single (Sum.inl (finalGammaEquivFin A H index)) 1 := by
  change (finalPureLeftNumericBasis A H).repr
      (finalPureLeftBasis A H (Sum.inl index)) = _
  rw [show finalPureLeftBasis A H (Sum.inl index) =
      finalPureLeftNumericBasis A H
        (Sum.inl (finalGammaEquivFin A H index)) by
    simp [finalPureLeftNumericBasis]]
  exact (finalPureLeftNumericBasis A H).repr_self _

/-- A final `GammaBar` vector has the corresponding unit numeric coordinate.
This is the readout law used for the selected private rows of `M₁`. -/
@[simp] theorem finalPureLeftNumericCoordinateEquiv_gammaBar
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
    (index : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    finalPureLeftNumericCoordinateEquiv A H
        (finalPureLeftBasis A H (Sum.inr index)) =
      Finsupp.single (Sum.inr (finalGammaBarEquivFin A H index)) 1 := by
  change (finalPureLeftNumericBasis A H).repr
      (finalPureLeftBasis A H (Sum.inr index)) = _
  rw [show finalPureLeftBasis A H (Sum.inr index) =
      finalPureLeftNumericBasis A H
        (Sum.inr (finalGammaBarEquivFin A H index)) by
    simp [finalPureLeftNumericBasis]]
  exact (finalPureLeftNumericBasis A H).repr_self _

end FinePartition.A11.FinalPureLeftBasis

end Grassmann.Pseudorandom
