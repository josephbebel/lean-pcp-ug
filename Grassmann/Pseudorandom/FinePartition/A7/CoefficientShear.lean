import Grassmann.Pseudorandom.FinePartition.Matched.CoreCoordinates
import Grassmann.Pseudorandom.FinePartition.A7.CoefficientGraph

/-!
# The A₇ coordinate change on the coefficient space

Step 2 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), splits the family A₇ = {z_k : k ∈ Ψ₇} of basis (19) into A₇a and
A₇b by changing coordinates on the pair `z_{Ψ₇} × p_{Δ₀}` according to the A₇ graph map
`a7CoefficientGraphMap`. This file defines that coordinate change for the chosen coefficient
lifts (`a7CoefficientCoordinateEquiv`), the reindexing that isolates `z_{Ψ₇} ⊕ p_{Δ₀}` among all
matched coefficient coordinates (`separateA7CoefficientIndexEquiv`), the resulting change of
coordinates on the full coefficient space (`fullA7CoordinateEquiv`), and the corresponding basis
of the ambient space `NormalForm.BlockCount.FirstThreeQuotientAmbient` (`fullA7AmbientBasis`).
Since the graph map is defined from the same lifts that define the fourth-row basis, the A₇
coordinate `z_{Ψ₇}` and its `p_{Δ₀}` correction are determined together.
-/

noncomputable section

namespace Finsupp

/-- Reindexing a `Finsupp.sumElim` of two blocks along maps `left`, `right` is reindexing along
any map `target` on the sum that agrees with them (with the blocks swapped). -/
theorem sumElim_mapDomain_reindex
    {M α β γ δ : Type*} [AddCommMonoid M]
    (left : β → γ) (right : α → δ) (target : α ⊕ β → γ ⊕ δ)
    (hLeft : Sum.inl ∘ left = target ∘ Sum.inr)
    (hRight : Sum.inr ∘ right = target ∘ Sum.inl)
    (x : α →₀ M) (y : β →₀ M) :
    sumElim (mapDomain left y) (mapDomain right x) =
      mapDomain target (sumElim x y) := by
  rw [sumElim_eq_add, sumElim_eq_add, mapDomain_add]
  rw [← mapDomain_comp, ← mapDomain_comp, ← mapDomain_comp,
    ← mapDomain_comp]
  rw [hLeft, hRight, add_comm]

end Finsupp

namespace Grassmann.Pseudorandom

open Boolean

/-- The index `(Ψ₇a ⊕ Ψ₇b) ⊕ (Δ₀' ⊕ Δ₀'')` of the A₇ coordinates on `z_{Ψ₇} × p_{Δ₀}`. -/
def FinePartition.SevenBlockData.a7CoefficientIndex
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
  S.a7DomainIndex H ⊕ S.a7CodomainIndex H

/-- The A₇ coordinate change on `z_{Ψ₇} × p_{Δ₀}` for the chosen coefficient lifts:
`coordinateEquivOfBasis` for the basis `z7CoordinateBasis` and the graph map
`a7CoefficientGraphMap`. -/
noncomputable def FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv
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
    ((Fin S.n7 →₀ F2) × (H.delta0 →₀ F2)) ≃ₗ[F2]
      (S.a7CoefficientIndex H →₀ F2) := by
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  let f := S.a7CoefficientGraphMap H
  letI : Module.Finite F2 (H.delta0 →₀ F2) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne (R := F2) (ι := H.delta0))
  letI : Module.Finite F2 S.z7Submodule :=
    Module.Finite.of_basis S.z7CoordinateBasis
  letI : Module.Finite F2 (LinearMap.range f) :=
    Module.Finite.of_injective (LinearMap.range f).subtype
      (Submodule.injective_subtype (LinearMap.range f))
  letI : Module.Finite F2 (LinearMap.ker f) :=
    Module.Finite.of_injective (LinearMap.ker f).subtype
      (Submodule.injective_subtype (LinearMap.ker f))
  exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis S.z7CoordinateBasis f

/-- The A₇ coordinates of a pure `p_{Δ₀}` vector: its coordinates in `codomainSplitBasis`,
placed in the `Δ₀' ⊕ Δ₀''` block. -/
noncomputable def FinePartition.SevenBlockData.a7Delta0Coordinates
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
    (delta : H.delta0 →₀ F2) : S.a7CoefficientIndex H →₀ F2 :=
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  Finsupp.mapDomain
    (fun j => (Sum.inr j : S.a7CoefficientIndex H))
    ((FinePartition.A7.CoordinateBasis.codomainSplitBasis
      (S.a7CoefficientGraphMap H)).repr delta)

/-- On a pure `p_{Δ₀}` vector, the A₇ coefficient change is `a7Delta0Coordinates`. -/
@[simp] theorem FinePartition.SevenBlockData.a7CoefficientCoordinates_delta0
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
    (delta : H.delta0 →₀ F2) :
    S.a7CoefficientCoordinateEquiv H (0, delta) =
      S.a7Delta0Coordinates H delta := by
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv]
  unfold FinePartition.SevenBlockData.a7Delta0Coordinates
    FinePartition.SevenBlockData.a7CoefficientIndex
  exact FinePartition.A7.BasisWiring.coordinateEquivOfBasis_apply_pureDelta0
    S.z7CoordinateBasis (S.a7CoefficientGraphMap H) delta

/-- The matched-core blocks other than `Δ₀`: `((Δ₁ ⊕ Δtail) ⊕ Ω₁) ⊕ Ω₂`, in the paper's
order. -/
abbrev FinePartition.A7.CoefficientShear.FineNonDeltaIndex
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
  (((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2)

/-- The index of all matched coefficient coordinates after Lemma A.2 that the A₇ coordinate
change leaves alone, i.e. all except `z_{Ψ₇}` and `p_{Δ₀}`. -/
abbrev FinePartition.SevenBlockData.a7CoefficientRestIndex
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
  (FinePartition.MatchedCoreCoordinates.CoreVIndex A ⊕
      (((FinePartition.A7.CoefficientShear.FineNonDeltaIndex H ⊕
          NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) ⊕
        (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H ⊕
          NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)))) ⊕
    Fourier.NormalForm.CleanKAYZCopiesIndex
      S.n1 S.n2 S.n3 S.n4 S.n5 S.n6

/-- The reindexing of the full matched Lemma A.2 coefficient index as
`a7CoefficientRestIndex ⊕ (Fin n₇ ⊕ Δ₀)`, isolating `z_{Ψ₇} ⊕ p_{Δ₀}`. Every other block keeps
its constructor and order. -/
def FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv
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
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H ≃
      S.a7CoefficientRestIndex H ⊕ (Fin S.n7 ⊕ H.delta0) := by
  let head := FinePartition.Wiring.fiveBlockHeadEquiv
    H.delta0 H.delta1 H.deltaTail H.omega1 H.omega2
  let exposeHead :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H ≃
        ((FinePartition.MatchedCoreCoordinates.CoreVIndex A ⊕
            ((((H.delta0 ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) ⊕
                NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) ⊕
              (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H ⊕
                NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)))) ⊕
          (Fourier.NormalForm.CleanKAYZCopiesIndex
              S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7)) :=
    Equiv.sumCongr
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr
          (Equiv.sumCongr head (Equiv.refl _))
          (Equiv.refl _)))
      (Equiv.refl _)
  let isolate :
      ((FinePartition.MatchedCoreCoordinates.CoreVIndex A ⊕
            ((((H.delta0 ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) ⊕
                NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) ⊕
              (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H ⊕
                NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)))) ⊕
          (Fourier.NormalForm.CleanKAYZCopiesIndex
              S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7)) ≃
        S.a7CoefficientRestIndex H ⊕ (Fin S.n7 ⊕ H.delta0) :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl (Sum.inl v))
        | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl d0)))) =>
          Sum.inr (Sum.inr d0)
        | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr nd)))) =>
          Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl nd))))
        | Sum.inl (Sum.inr (Sum.inl (Sum.inr u))) =>
          Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr u))))
        | Sum.inl (Sum.inr (Sum.inr qw)) =>
          Sum.inl (Sum.inl (Sum.inr (Sum.inr qw)))
        | Sum.inr (Sum.inl clean) => Sum.inl (Sum.inr clean)
        | Sum.inr (Sum.inr z7) => Sum.inr (Sum.inl z7)
      invFun := fun x => match x with
        | Sum.inl (Sum.inl (Sum.inl v)) => Sum.inl (Sum.inl v)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl nd)))) =>
          Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr nd))))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr u)))) =>
          Sum.inl (Sum.inr (Sum.inl (Sum.inr u)))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr qw))) =>
          Sum.inl (Sum.inr (Sum.inr qw))
        | Sum.inl (Sum.inr clean) => Sum.inr (Sum.inl clean)
        | Sum.inr (Sum.inl z7) => Sum.inr (Sum.inr z7)
        | Sum.inr (Sum.inr d0) =>
          Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl d0))))
      left_inv := by
        intro x
        rcases x with core | a2
        · rcases core with v | sides
          · rfl
          · rcases sides with left | right
            · rcases left with matched | u
              · rcases matched with d0 | nd <;> rfl
              · rfl
            · rfl
        · rcases a2 with clean | z7 <;> rfl
      right_inv := by
        intro x
        rcases x with rest | pair
        · rcases rest with core | clean
          · rcases core with v | sides
            · rfl
            · rcases sides with left | right
              · rcases left with nd | u <;> rfl
              · rfl
          · rfl
        · rcases pair with z7 | d0 <;> rfl }
  exact exposeHead.trans isolate

/-- The full coefficient index after the A₇ coordinate change:
`a7CoefficientRestIndex ⊕ a7CoefficientIndex`. -/
abbrev FinePartition.SevenBlockData.fullA7CoefficientIndex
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
  S.a7CoefficientRestIndex H ⊕ S.a7CoefficientIndex H

/-- The A₇ coordinate change on the full matched Lemma A.2 coordinates: isolate
`z_{Ψ₇} ⊕ p_{Δ₀}`, apply `a7CoefficientCoordinateEquiv` there, and leave all other blocks
fixed. -/
noncomputable def FinePartition.SevenBlockData.a7MatchedCoordinateEquiv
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
    (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) ≃ₗ[F2]
      (S.fullA7CoefficientIndex H →₀ F2) :=
  (Finsupp.domLCongr (S.separateA7CoefficientIndexEquiv H)).trans
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
      (((LinearEquiv.refl F2 _).prodCongr
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
          (S.a7CoefficientCoordinateEquiv H))).trans
            (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm))

/-- The coordinates of the full coefficient space after Lemma A.2, the core `p,q` matching and
the A₇ coordinate change. -/
noncomputable def FinePartition.SevenBlockData.fullA7CoordinateEquiv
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (S.fullA7CoefficientIndex H →₀ F2) :=
  (S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H).trans
    (S.a7MatchedCoordinateEquiv H)

/-- The basis of the first-three quotient ambient space whose coordinates are
`fullA7CoordinateEquiv` composed with `NormalForm.firstThreeBasis`. -/
noncomputable def FinePartition.SevenBlockData.fullA7AmbientBasis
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis (S.fullA7CoefficientIndex H) F2
      (NormalForm.BlockCount.FirstThreeQuotientAmbient A) :=
  Module.Basis.ofRepr
    ((NormalForm.firstThreeBasis
      A hnormal hPairDis hUsup).repr.trans
        (S.fullA7CoordinateEquiv A hnormal hUsup H))

end Grassmann.Pseudorandom
