import Grassmann.Pseudorandom.FinePartition.Core.PQLiftChoice

/-!
# The A₁₁ rows modulo the A₁₂ range

In §5.5, Step 3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006) first clears from the rows of A₁₁ = {q_j + σ(v,u) : j ∈ Ω₂} every
pure-left (`u`) component that the rows of A₁₂ = {u_i + σ(v,w) : i ∈ Γ} already attain. The A₁₁
rows then define a linear map `residualProjection` from coordinates on the A₁₁ rows
(`A11Coordinates`, indexed by `Ω₂`) to the quotient `ResidualPureLeft` of the pure-left
coefficient space by the initial A₁₂ range `InitialGammaRange`. Its range is the part of A₁₁
that is absorbed into the enlarged A₁₂ (`Γ`) family, and its kernel is the A₁₁ block that is
kept. `absorbed_add_retained` is rank–nullity for this map: the two counts add up to `|Ω₂|`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.A11.ResidualGraph

/-- The pure-left coefficients attained by the A₁₂ rows before Step 3: the range of the
pure-left projection on the vectors of `fourthA2Kernel` with zero core `p,q` coordinates. -/
abbrev InitialGammaRange
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  LinearMap.range
    (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)

/-- The pure-left coefficient space modulo `InitialGammaRange`. -/
abbrev ResidualPureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U} :=
  (FinePartition.FourthRowRank.PureLeftCoeff A) ⧸
    InitialGammaRange A (hPairDis := hPairDis)

/-- Coordinates on the A₁₁ rows: finitely supported `F₂`-valued functions on `Ω₂`. -/
abbrev A11Coordinates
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
  H.omega2 →₀ F2

/-- The linear combination, with the given coordinates, of the chosen lifts of the A₁₁ rows to
`fourthA2Kernel`. -/
noncomputable def a11LiftMap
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
  Finsupp.linearCombination F2
    (fun j : H.omega2 => FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr j))

/-- The pure-left coefficients of a linear combination of the A₁₁ row lifts. -/
noncomputable def a11PureLeftMap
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
  (FinePartition.FourthRowRank.pureLeftProj A U).comp
    ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype.comp
      ((NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype.comp
        (a11LiftMap A H)))

/-- The A₁₁ map of Step 3: the pure-left coefficients of a combination of A₁₁ rows, modulo
the part `InitialGammaRange` that A₁₂ already attains. -/
noncomputable def residualProjection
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
    A11Coordinates H →ₗ[F2] ResidualPureLeft A (hPairDis := hPairDis) :=
  (InitialGammaRange A (hPairDis := hPairDis)).mkQ.comp (a11PureLeftMap A H)

/-- The number of A₁₁ directions moved into the enlarged A₁₂ (`Γ`) family: the rank of
`residualProjection`. -/
noncomputable def absorbedCount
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
  Module.finrank F2
    (LinearMap.range
      (residualProjection A H))

/-- The number of A₁₁ directions kept after clearing their A₁₂ component: the dimension of the
kernel of `residualProjection`. -/
noncomputable def retainedCount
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
  Module.finrank F2
    (LinearMap.ker
      (residualProjection A H))

/-- `absorbedCount + retainedCount = |Ω₂|` (rank–nullity for `residualProjection`). -/
theorem absorbed_add_retained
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
    absorbedCount A H + retainedCount A H =
      Fintype.card H.omega2 := by
  let C := A11Coordinates H
  let f := residualProjection A H
  let hC : Module.Finite F2 C :=
    Module.Finite.of_basis
      (Finsupp.basisSingleOne (R := F2) (ι := H.omega2))
  have hRankNullity :
      Module.finrank F2 (LinearMap.range f) +
          Module.finrank F2 (LinearMap.ker f) =
        Module.finrank F2 C :=
    @LinearMap.finrank_range_add_finrank_ker F2 C _ _ _ _ _ _ _ _ hC f
  calc
    absorbedCount A H + retainedCount A H = Module.finrank F2 C := hRankNullity
    _ = Fintype.card H.omega2 := by
      change Module.finrank F2 (H.omega2 →₀ F2) = Fintype.card H.omega2
      exact Module.finrank_eq_card_basis
        (Finsupp.basisSingleOne (R := F2) (ι := H.omega2))

end FinePartition.A11.ResidualGraph

end Grassmann.Pseudorandom
