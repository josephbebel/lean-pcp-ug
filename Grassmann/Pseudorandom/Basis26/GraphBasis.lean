import Grassmann.Pseudorandom.Basis26.ExtendedBasis
import Grassmann.Pseudorandom.Basis26.Routing.Source
import Grassmann.Pseudorandom.Basis26.CoordinateRefinement
import Grassmann.Pseudorandom.FinePartition.A7.CoordinateBasis

/-!
# Simultaneous A7 ambient coordinates

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A).

Step 2 of §5.5 splits the family `A₇` along the linear map `f : z_{Ψ₇} → p_{Δ₀}` (the *A7
graph*), replacing the basis of `p_{Δ₀}` by a basis of `range f` (indices `Δ₀'`) and of a chosen
complement (indices `Δ₀''`). The mapped basis (`Grassmann.Pseudorandom.Basis26.MappedBasis`)
already applies this change, the *A7 graph shear*, to `z_{Ψ₇}` (written `z₇`) and to the `p`-copy
of `Δ₀`. Since each `pᵢ + qᵢ` must stay a coordinate of `M₃`, the same change has to be made on
the `q`-copy `q_{Δ₀}` (the *q-side* `Δ₀` block); a change applied in this way to both copies is
called *simultaneous*. This file separates the `q`-side copy, applies the same range/complement
basis there, and assembles the resulting coordinate change into the ambient basis
`FinePartition.SevenBlockData.basis26SimultaneousOriginalAmbientBasis`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The coordinates left unchanged by the `A₇` change of Step 2 (`v`; the blocks `Δ₁`,
`Δ_[2:m]`, `Ω₁`, `Ω₂` of `p` together with `u`, and those of `q` together with `w`; the `a, y, z`
coordinates of the first six Lemma A.2 blocks), i.e. the remainder after `A₇` with the `q`-side
`Δ₀` block removed. Every block keeps its semantic index. -/
abbrev FinePartition.SevenBlockData.a7SimultaneousRestIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  (FinePartition.MatchedCoreCoordinates.CoreVIndex A ⊕
      (((FinePartition.A7.CoefficientShear.FineNonDeltaIndex H ⊕
          NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) ⊕
        (FinePartition.A7.CoefficientShear.FineNonDeltaIndex H ⊕
          NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)))) ⊕
    Fourier.NormalForm.CleanKAYZCopiesIndex
      S.n1 S.n2 S.n3 S.n4 S.n5 S.n6

/-- The reassociation of the complete remainder after A7 as
`remainder-without-qΔ₀ ⊕ qΔ₀`. This is a block reindex, not an equivalence chosen from
cardinalities. -/
def FinePartition.SevenBlockData.separateQDelta0Equiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7CoefficientRestIndex H ≃ S.a7SimultaneousRestIndex H ⊕ H.delta0 where
  toFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl (Sum.inl v))
    | Sum.inl (Sum.inr (Sum.inl left)) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inl left)))
    | Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0))))))) =>
      Sum.inr delta0
    | Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr delta1))))))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta1)))))))
    | Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr deltaTail)))))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr deltaTail)))))))
    | Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inr omega1))))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inr omega1))))))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr omega2)))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr omega2)))))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight))) =>
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight))))
    | Sum.inr clean => Sum.inl (Sum.inr clean)
  invFun
    | Sum.inl (Sum.inl (Sum.inl v)) => Sum.inl (Sum.inl v)
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl left))) =>
      Sum.inl (Sum.inr (Sum.inl left))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta1))))))) =>
      Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr delta1)))))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr deltaTail))))))) =>
      Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr deltaTail))))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inr omega1)))))) =>
      Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inr omega1)))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr omega2))))) =>
      Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr omega2))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight)))) =>
      Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight)))
    | Sum.inl (Sum.inr clean) => Sum.inr clean
    | Sum.inr delta0 =>
      Sum.inl (Sum.inr (Sum.inr
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0)))))))
  left_inv x := by
    rcases x with (v | (left | (q | pureRight))) | clean
    · rfl
    · rfl
    · rcases q with ((((delta0 | delta1) | deltaTail) | omega1) | omega2) <;> rfl
    · rfl
    · rfl
  right_inv x := by
    rcases x with ((v | (left | (nonDelta | pureRight))) | clean) | delta0
    · rfl
    · rfl
    · rcases nonDelta with (((delta1 | deltaTail) | omega1) | omega2) <;> rfl
    · rfl
    · rfl
    · rfl

/-- The two semantic branches of the q-side `Δ₀` block: the image of the A7
graph and its chosen complementary subspace. -/
abbrev FinePartition.SevenBlockData.qDelta0SplitIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  Fin (Module.finrank F2 (LinearMap.range (S.a7CoefficientGraphMap H))) ⊕
    Fin (Module.finrank F2
      (FinePartition.PQ.a7GraphCodomainComplement
        (S.a7CoefficientGraphMap H)))

/-- The coordinates of the `q`-side `Δ₀` coefficients in the A7 range/complement basis. -/
noncomputable def FinePartition.SevenBlockData.qDelta0CoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (H.delta0 →₀ F2) ≃ₗ[F2] (S.qDelta0SplitIndex H →₀ F2) := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  letI : Module.Finite F2 (H.delta0 →₀ F2) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne (R := F2) (ι := H.delta0))
  exact (FinePartition.A7.CoordinateBasis.codomainSplitBasis
    (S.a7CoefficientGraphMap H)).repr

/-- A basis vector in the q-side A7 split has its corresponding singleton
coordinate. -/
@[simp] theorem FinePartition.SevenBlockData.qDelta0CoordinateEquiv_apply_basis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.qDelta0SplitIndex H) :
    letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
      Submodule.addCommGroup _
    S.qDelta0CoordinateEquiv H
        (FinePartition.A7.CoordinateBasis.codomainSplitBasis
          (S.a7CoefficientGraphMap H) j) =
      Finsupp.single j 1 := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  let : Module.Finite F2 (H.delta0 →₀ F2) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne (R := F2) (ι := H.delta0))
  exact (FinePartition.A7.CoordinateBasis.codomainSplitBasis
    (S.a7CoefficientGraphMap H)).repr_self j

/-- The full A7 remainder after replacing the raw q-side `Δ₀` block by
its range/complement coordinates. -/
abbrev FinePartition.SevenBlockData.a7SimultaneousCoefficientRestIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  S.a7SimultaneousRestIndex H ⊕ S.qDelta0SplitIndex H

/-- The A7 range/complement coordinate change applied only to the separated `q`-side `Δ₀`
summand. -/
noncomputable def
    FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (S.a7CoefficientRestIndex H →₀ F2) ≃ₗ[F2]
      (S.a7SimultaneousCoefficientRestIndex H →₀ F2) :=
  Basis26.isolateAndRefineRightFinsuppEquiv
    (S.separateQDelta0Equiv H) (S.qDelta0CoordinateEquiv H)

/-- The complete simultaneous A7 coefficient index.  Its last four branches
are the sheared `(z₇,p_Δ₀)` coordinates; the q-side `Δ₀` range and
complement occur in the preceding remainder. -/
abbrev FinePartition.SevenBlockData.fullA7SimultaneousCoefficientIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  S.a7SimultaneousCoefficientRestIndex H ⊕ S.a7CoefficientIndex H

/-- The refinement of the complete coefficient system after A7 by the simultaneous `q`-side A7
split, leaving the four sheared summands unchanged. -/
noncomputable def FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (S.fullA7CoefficientIndex H →₀ F2) ≃ₗ[F2]
      (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  Basis26.refineLeftFinsuppEquiv (S.a7SimultaneousRestCoordinateEquiv H)

/-- The extension of the simultaneous `q`-side A7 refinement over the two kernel blocks (the `g`
and `r` rows removed in §5.1) used to lift the first-three quotient coordinates to the original
four-row ambient. -/
noncomputable def
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (((S.fullA7CoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) ≃ₗ[F2]
      (((S.fullA7SimultaneousCoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) := by
  exact extendFinsuppLinearEquivByTwoKernelBlocks
    (S.fullA7SimultaneousCoordinateEquiv H)

/-- The direct form-(18)-to-basis-(26) coordinate equivalence after both the `p`- and
the `q`-copy of `Δ₀` have been put in the same range/complement coordinates of Step 2. -/
noncomputable def
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) ≃ₗ[F2]
      (((S.fullA7SimultaneousCoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) :=
  (S.fullBasis26OriginalCoordinateEquiv A hnormal hUsup H).trans
    (S.fullA7SimultaneousOriginalRefinementEquiv A H)

/-- The basis of the original ambient space whose coordinates are the simultaneous A7
coordinates: `NormalForm.ambientBasis` composed with
`fullBasis26SimultaneousOriginalCoordinateEquiv`. Its static/live reindexing is the basis (26)
used for all four rows. -/
noncomputable def
    FinePartition.SevenBlockData.basis26SimultaneousOriginalAmbientBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Module.Basis
      ((S.fullA7SimultaneousCoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
      F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  Module.Basis.ofRepr
    ((NormalForm.ambientBasis
      A hnormal hPairDis hUsup).repr.trans
        (S.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup H))

end Grassmann.Pseudorandom
