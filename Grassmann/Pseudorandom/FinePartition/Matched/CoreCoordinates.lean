import Grassmann.Pseudorandom.FinePartition.FullA2.Coordinates
import Grassmann.Pseudorandom.FinePartition.Wiring

/-!
# Matched fine-partition core coordinates

Lemma A.3 of Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), used in §5.4, changes the `p` and `q` bases
simultaneously by one invertible matrix and partitions the common index set into
`Δ₀, Δ₁, Δ₂ ∪ … ∪ Δ_m, Ω₁, Ω₂`. An equivalence of their index types is not this coordinate
change: the map is given by `H.pBasis.repr` and `H.qBasis.repr`. This file applies those two
representation maps inside the complete form-(18) core `v,p,u,q,w` while leaving `v,u,w`
unchanged, and composes the result with the full Lemma A.2 change of the `a,y,z` coordinates
(`fullA2FineMatchedAmbientBasis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The index of the `v` coordinates (those common to `M₁` and `M₂`) of the generated form-(18)
core, which the Lemma A.3 change leaves unchanged. -/
abbrev FinePartition.MatchedCoreCoordinates.CoreVIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :=
  NormalForm.BlockBridge.VIndex
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The index of the Lemma A.3 matched basis, split into its five blocks
`Δ₀, Δ₁, Δ_{[2:m]}, Ω₁, Ω₂`. -/
abbrev FinePartition.MatchedCoreCoordinates.FineMatchedIndex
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
  ((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2)

/-- The complete core index after the matched `p/q` basis change: `v`, then the five Lemma A.3
blocks with `u`, then the five Lemma A.3 blocks with `w`. -/
abbrev FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex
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
  FinePartition.MatchedCoreCoordinates.CoreVIndex A ⊕
    (((FinePartition.MatchedCoreCoordinates.FineMatchedIndex H ⊕
        NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) ⊕
      (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H ⊕
        NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)))

/-- Simultaneous matched-basis coordinates on the complete form-(18)
core.  In particular, this uses the representation maps of `H.pBasis` and
`H.qBasis`; it is not `Finsupp.domLCongr` of a cardinality-chosen index map. -/
noncomputable def FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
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
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2) ≃ₗ[F2]
      (FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H →₀ F2) := by
  let v := FinePartition.MatchedCoreCoordinates.CoreVIndex A
  let p := NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A
  let u := NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A
  let q := NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A
  let w := NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A
  let blocks := FinePartition.MatchedCoreCoordinates.FineMatchedIndex H
  let pMatched : (p →₀ F2) ≃ₗ[F2] (blocks →₀ F2) :=
    H.pBasis.repr.trans (Finsupp.domLCongr H.partition)
  let qMatched : (q →₀ F2) ≃ₗ[F2] (blocks →₀ F2) :=
    H.qBasis.repr.trans (Finsupp.domLCongr H.partition)
  let splitOuter :
      (v ⊕ ((p ⊕ u) ⊕ (q ⊕ w)) →₀ F2) ≃ₗ[F2]
        (v →₀ F2) × (((p ⊕ u) ⊕ (q ⊕ w)) →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let splitSides :
      (((p ⊕ u) ⊕ (q ⊕ w)) →₀ F2) ≃ₗ[F2]
        ((p ⊕ u) →₀ F2) × ((q ⊕ w) →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let splitLeft :
      ((p ⊕ u) →₀ F2) ≃ₗ[F2] (p →₀ F2) × (u →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let splitRight :
      ((q ⊕ w) →₀ F2) ≃ₗ[F2] (q →₀ F2) × (w →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let combineLeft :
      ((blocks →₀ F2) × (u →₀ F2)) ≃ₗ[F2] ((blocks ⊕ u) →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let combineRight :
      ((blocks →₀ F2) × (w →₀ F2)) ≃ₗ[F2] ((blocks ⊕ w) →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let changeSides :
      (((p ⊕ u) →₀ F2) × ((q ⊕ w) →₀ F2)) ≃ₗ[F2]
        (((blocks ⊕ u) →₀ F2) × ((blocks ⊕ w) →₀ F2)) :=
    (splitLeft.trans ((pMatched.prodCongr (LinearEquiv.refl F2 _)).trans combineLeft)).prodCongr
      (splitRight.trans ((qMatched.prodCongr (LinearEquiv.refl F2 _)).trans combineRight))
  exact splitOuter |>.trans
    ((LinearEquiv.refl F2 _).prodCongr
      (splitSides.trans
        (changeSides.trans (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm))) |>.trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- Change the bases of the `p` and `q` summands of a core `v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))` while
leaving the `v`, `u` and `w` coordinates unchanged. -/
noncomputable def FinePartition.MatchedCoreCoordinates.changeCoreBases
    {v p u q w blocks : Type*}
    (pChange : (p →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (qChange : (q →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (x : (v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) →₀ F2) :
    (v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w))) →₀ F2 :=
  let splitOuter := Finsupp.sumFinsuppLEquivProdFinsupp F2 x
  let splitSides := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitOuter.2
  let splitLeft := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitSides.1
  let splitRight := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitSides.2
  let changedLeft := (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
    (pChange splitLeft.1, splitLeft.2)
  let changedRight := (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
    (qChange splitRight.1, splitRight.2)
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
    (splitOuter.1,
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm (changedLeft, changedRight))

/-- The explicit split/change/recombine formula underlying the matched-core
coordinate equivalence. -/
noncomputable def FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2) :
    FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H →₀ F2 :=
  FinePartition.MatchedCoreCoordinates.changeCoreBases
    ((Finsupp.domLCongr H.partition).toLinearMap.comp H.pBasis.repr.toLinearMap)
    ((Finsupp.domLCongr H.partition).toLinearMap.comp H.qBasis.repr.toLinearMap) x

/-- Splitting a finitely supported function carried by the left summand
recovers it on the left and gives zero on the right. -/
theorem FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl
    {α β : Type*} (x : α →₀ F2) :
    Finsupp.sumFinsuppLEquivProdFinsupp F2 (Finsupp.mapDomain Sum.inl x) =
      (x, (0 : β →₀ F2)) := by
  apply Prod.ext
  · ext j
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · ext j
    rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h

/-- Splitting a finitely supported function carried by the right summand gives
zero on the left and recovers it on the right. -/
theorem FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr
    {α β : Type*} (x : β →₀ F2) :
    Finsupp.sumFinsuppLEquivProdFinsupp F2 (Finsupp.mapDomain Sum.inr x) =
      ((0 : α →₀ F2), x) := by
  apply Prod.ext
  · ext j
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · ext j
    rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

/-- `changeCoreBases` sends a vector on the original `p` axes to its `pChange` image on the
changed `p` axes. -/
theorem FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_pAxis
    {v p u q w blocks : Type*}
    (pChange : (p →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (qChange : (q →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (x : p →₀ F2) :
    FinePartition.MatchedCoreCoordinates.changeCoreBases pChange qChange
        (Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inl (Finsupp.mapDomain Sum.inl x))) =
      Finsupp.mapDomain
        (fun j : blocks =>
          (Sum.inr (Sum.inl (Sum.inl j)) :
            v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w))))
        (pChange x) := by
  unfold FinePartition.MatchedCoreCoordinates.changeCoreBases
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  dsimp only
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  simp
  have hIncl : Function.Injective
      (fun j : blocks =>
        (Sum.inr (Sum.inl (Sum.inl j)) :
          v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w)))) := by
    intro a b h
    simpa using h
  ext j
  rcases j with common | ((mixed | pureLeft) | (rightMixed | pureRight))
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · rw [Finsupp.mapDomain_apply_of_injective hIncl]
    simp
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h
  · symm
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, h⟩
    simp at h

/-- The explicit matched-core coordinate formula sends the original `p` axis
to its representation in the fine partition basis. -/
theorem FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates_apply_pAxis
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
    (p : NormalForm.BlockCount.CoreP A) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates A H
        (Finsupp.mapDomain
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p) =
      Finsupp.mapDomain
        (fun j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H =>
          (Sum.inr (Sum.inl (Sum.inl j)) :
            FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H))
        (Finsupp.equivMapDomain H.partition (H.pBasis.repr p)) := by
  have hfactor :
      Finsupp.mapDomain
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p =
        Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inl (Finsupp.mapDomain Sum.inl p)) := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  rw [hfactor]
  unfold FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates
  exact FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_pAxis _ _ p

/-- The matched-core equivalence acts by the split/change/recombine formula
`fineMatchedCoreCoordinates`, so later proofs need not unfold its locally constructed proof
fields. -/
theorem FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H x =
      FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates A H x := by
  rfl

/-- The full index after Lemma A.2 on `a,y,z` and the Lemma A.3 matched basis change on the
core. -/
abbrev FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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
  FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H ⊕
    (Fourier.NormalForm.CleanKAYZCopiesIndex
      S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7)

/-- First apply the full Lemma A.2 change, then express both core blocks `p` and `q` in the
single matched `H.pBasis/H.qBasis` coordinate system of Lemma A.3. -/
noncomputable def FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv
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
      (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2) :=
  (S.fullA2DisplayedCoordinateEquiv A hnormal hUsup).trans
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
      (((FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H).prodCongr
        (LinearEquiv.refl F2 _)).trans
          (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm))

/-- The basis of the first-three quotient ambient space after both coordinate changes:
Lemma A.2 on `a,y,z`, and the matched Lemma A.3 bases on `p,q`. -/
noncomputable def FinePartition.SevenBlockData.fullA2FineMatchedAmbientBasis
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
    Module.Basis (FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H) F2
      (NormalForm.BlockCount.FirstThreeQuotientAmbient A) :=
  Module.Basis.ofRepr
    ((NormalForm.firstThreeBasis
      A hnormal hPairDis hUsup).repr.trans
        (S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H))

end Grassmann.Pseudorandom
