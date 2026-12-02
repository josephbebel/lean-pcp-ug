import Grassmann.Pseudorandom.NormalForm.Blocks.Count

/-!
# Shared seven-block data for §5.5

The data on which §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), refines the basis of `rowspan(M₄)`: the seven-block
family `A₁, …, A₇` that Lemma A.2 (Appendix A) produces for the subspace `W ⊆ A ⊕ Y ⊕ Z` read
off the fourth row, a basis change `D` of the matched `p` coordinates splitting off `Δ₀`, and
the A₇ graph map of Step 2, the linear map `f : z_{Ψ₇} → p_{Δ₀}` read off the `p_{Δ₀}`
components of the `A₇` rows, with its rank split `A₇ = A₇a ∪ A₇b`
(`FinePartition.SevenBlockData`). `FinePartition.exists_sevenBlockData` shows that such data
exists.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean

noncomputable section

/-- A seven-block family as produced by Lemma A.2: the `a`, `y`, `z` components of the families
`A₁, …, A₇` (of sizes `n1, …, n7`) spanning `W`, with linearly independent `a`-, `y`- and
`z`-pivot families (`hA`, `hY`, `hZ`) and the `σ` part of each `A₄` row in the span of the
`y_{Φ₁}`, `y_{Φ₅}` pivots (`sigma4_mem`). -/
structure FinePartition.SevenBlockFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) where
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  n6 : ℕ
  n7 : ℕ
  a1 : Fin n1 → (NormalForm.BlockCount.AIndex U →₀ F2)
  y1 : Fin n1 → (NormalForm.BlockCount.YIndex A →₀ F2)
  z1 : Fin n1 → (NormalForm.BlockCount.ZIndex A →₀ F2)
  a2 : Fin n2 → (NormalForm.BlockCount.AIndex U →₀ F2)
  y2 : Fin n2 → (NormalForm.BlockCount.YIndex A →₀ F2)
  a3 : Fin n3 → (NormalForm.BlockCount.AIndex U →₀ F2)
  z3 : Fin n3 → (NormalForm.BlockCount.ZIndex A →₀ F2)
  a4 : Fin n4 → (NormalForm.BlockCount.AIndex U →₀ F2)
  sigma4 : Fin n4 → (NormalForm.BlockCount.YIndex A →₀ F2)
  y5 : Fin n5 → (NormalForm.BlockCount.YIndex A →₀ F2)
  z5 : Fin n5 → (NormalForm.BlockCount.ZIndex A →₀ F2)
  y6 : Fin n6 → (NormalForm.BlockCount.YIndex A →₀ F2)
  z7 : Fin n7 → (NormalForm.BlockCount.ZIndex A →₀ F2)
  hspan :
    Submodule.span F2
        (Set.range
          (AppendixA2.sevenBlockFamily a1 y1 z1 a2 y2 a3 z3 a4 sigma4 y5 z5 y6
            z7)) =
      NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis
  hA : LinearIndependent F2 (AppendixA2.aFamily a1 a2 a3 a4)
  hY : LinearIndependent F2 (AppendixA2.yFamily y1 y2 y5 y6)
  hZ : LinearIndependent F2 (AppendixA2.zFamily z1 z3 z5 z7)
  sigma4_mem :
    ∀ j, sigma4 j ∈ Submodule.span F2 (Set.range (Sum.elim y1 y5))

/-- The domain `Z₇` of the A₇ graph map: the span of the `z` components of the `A₇` rows, a
subspace of the Lemma A.2 image (`NormalForm.BlockCount.a7Z7InRange`). -/
abbrev FinePartition.SevenBlockFamily.a7Domain
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockFamily A hPairDis) :=
  NormalForm.BlockCount.a7Z7InRange A hPairDis S.a1 S.y1 S.z1 S.a2 S.y2
    S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 S.hspan

/-- The type of A₇ graph maps for a given family and `p`-side basis change `D`: linear maps from
the domain `family.a7Domain` (the `z_{Ψ₇}` span) to `D.delta0 →₀ F2` (the `p_{Δ₀}`
coordinates). -/
def FinePartition.SevenBlockGraphMapType
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (family : FinePartition.SevenBlockFamily A hPairDis)
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis) : Type :=
  ↥family.a7Domain →ₗ[F2] (D.delta0 →₀ F2)

/-- The proposition that the A₇ graph map `f` admits a rank split
(`FinePartition.PQ.A7GraphRankSplit`), which divides `A₇` into `A₇a` and `A₇b`. -/
def FinePartition.SevenBlockRankSplitType
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (family : FinePartition.SevenBlockFamily A hPairDis)
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (f : FinePartition.SevenBlockGraphMapType A hPairDis family D) : Prop :=
  letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  Nonempty (FinePartition.PQ.A7GraphRankSplit (K := F2) f)

/-- The A₇ graph map `fZ'` together with a rank split of it, for a fixed seven-block family and
a fixed `p`-side basis change `D`. -/
structure FinePartition.SevenBlockGraphMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (family : FinePartition.SevenBlockFamily A hPairDis)
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis) where
  fZ' : FinePartition.SevenBlockGraphMapType A hPairDis family D
  rankSplit : FinePartition.SevenBlockRankSplitType A hPairDis family D fZ'

/-- The seven-block data of TR18-006 §5.5 used by the matched-partition construction and the
A₇ rank split: a Lemma A.2 seven-block family, a basis change `D` of the matched `p` coordinates
into `Δ₀` and its complement, and the A₇ graph map with its rank split.  The family is the parent
structure and the dependent A₇ graph map is a single field, so neither is normalized
repeatedly. -/
structure FinePartition.SevenBlockData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    extends FinePartition.SevenBlockFamily A hPairDis where
  D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis
  graph : FinePartition.SevenBlockGraphMap A hPairDis toSevenBlockFamily D

/-- The A₇ graph map `f : z_{Ψ₇} → p_{Δ₀}` of Step 2 carried by the seven-block data. -/
abbrev FinePartition.SevenBlockData.fZ'
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) := S.graph.fZ'

/-- The rank split of the A₇ graph map of the seven-block data (`|Ψ₇a| = |Δ₀'|` is the rank of
`fZ'`). -/
abbrev FinePartition.SevenBlockData.rankSplit
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) := S.graph.rankSplit

/-- The matched form-(18) `a`/`y`/`z` coordinate partition induced by this
specific seven-block family.  Its seven numeric blocks are definitionally
`S.n1, …, S.n7`; no second Lemma A.2 choice is made. -/
noncomputable def FinePartition.SevenBlockData.matchedPartition
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.BlockBridge.MatchedPartition
      (Module.Basis.ofVectorSpaceIndex F2 U)
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A) := by
  classical
  let W := NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis
  have hAspan :
      Submodule.span F2
          (Set.range (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4)) =
        threeWayAImage W := by
    have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayA
      (R := F2) S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
        S.y5 S.z5 S.y6 S.z7
    rw [S.hspan] at hmap
    exact hmap.symm
  have hYspan :
      Submodule.span F2
          (Set.range (AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6)) =
        W.map (threeWayY (R := F2)) := by
    have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
      (R := F2) S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
        S.y5 S.z5 S.y6 S.z7 S.sigma4_mem
    rw [S.hspan] at hmap
    exact hmap.symm
  have hZspan :
      Submodule.span F2
          (Set.range (AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7)) =
        W.map (threeWayZ (R := F2)) := by
    have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayZ
      (R := F2) S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
        S.y5 S.z5 S.y6 S.z7
    rw [S.hspan] at hmap
    exact hmap.symm
  let sigmaBasis :=
    (linearIndependentSpanBasis (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4)
      S.hA).map (LinearEquiv.ofEq _ _ hAspan)
  let phiBasis :=
    (linearIndependentSpanBasis (AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6)
      S.hY).map (LinearEquiv.ofEq _ _ hYspan)
  let psiBasis :=
    (linearIndependentSpanBasis (AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7)
      S.hZ).map (LinearEquiv.ofEq _ _ hZspan)
  exact {
    n1 := S.n1
    n2 := S.n2
    n3 := S.n3
    n4 := S.n4
    n5 := S.n5
    n6 := S.n6
    n7 := S.n7
    aEquiv :=
      (NormalForm.Assembly.generatedFactorFourthA2ThreeWayAProjectionBasis A
        hnormal hPairDis hUsup).indexEquiv sigmaBasis
    yEquiv :=
      (NormalForm.Assembly.generatedFactorFourthA2ThreeWayYProjectionBasis A
        hnormal hPairDis hUsup).indexEquiv phiBasis
    zEquiv :=
      (NormalForm.Assembly.generatedFactorFourthA2ThreeWayZProjectionBasis A
        hnormal hPairDis hUsup).indexEquiv psiBasis }


/--
**§5.5: the shared seven-block A₇ data and rank split.**

A single Lemma A.2 seven-block family over the concrete §5.5 fourth-row
three-way submodule `W = NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule`
gives the raw block families `a₁..z₇` and the A₇ rank split over the same
data.  The `Ψ₇` z-tail domain
  `Z₇ = NormalForm.BlockCount.a7Z7InRange … hspan` (with `finrank Z₇ = n₇`,
  `NormalForm.BlockCount.a7Z7InRange_finrank`) carries the A₇ graph map
  `fZ' : ↥Z₇ →ₗ (D.delta0 →₀ F2)` and its `FinePartition.PQ.A7GraphRankSplit`,
  whose `psi7a = d0Left = finrank(range fZ')` is internal to the split
  (`NormalForm.BlockCount.exists_A7GraphMap_pDelta0RankSplit`).

The `D : NormalForm.BlockCount.PDelta0BasisChange` is the Step 2 basis change of the matched
`p` coordinates into `Δ₀` and its complement.  No separate matched-partition record or
count equalities are stored: all later coordinates use the
seven block counts directly. -/
theorem FinePartition.exists_sevenBlockData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Nonempty (FinePartition.SevenBlockData A hPairDis) := by
  classical
  have : Fintype (Module.Basis.ofVectorSpaceIndex F2 U) := Fintype.ofFinite _
  have :
      Module.Finite F2
        ↥(NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :=
    Module.Finite.of_finite
  -- One seven-block family over the concrete §5.5 fourth-row three-way submodule.
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄, y₅, z₅,
    y₆, z₇, hA, hY, hZ, hσ, hspan⟩ :=
    AppendixA2.exists_fin_sevenBlockFamily (K := F2)
      (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
  obtain ⟨D⟩ := NormalForm.BlockCount.exists_pDelta0BasisChange A hPairDis
  obtain ⟨fZ', hsplit⟩ :=
    NormalForm.BlockCount.exists_A7GraphMap_pDelta0RankSplit A hPairDis a₁ y₁ z₁ a₂ y₂
      a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ D
  let family : FinePartition.SevenBlockFamily A hPairDis := {
    n1 := n₁
    n2 := n₂
    n3 := n₃
    n4 := n₄
    n5 := n₅
    n6 := n₆
    n7 := n₇
    a1 := a₁
    y1 := y₁
    z1 := z₁
    a2 := a₂
    y2 := y₂
    a3 := a₃
    z3 := z₃
    a4 := a₄
    sigma4 := σ₄
    y5 := y₅
    z5 := z₅
    y6 := y₆
    z7 := z₇
    hspan := hspan
    hA := hA
    hY := hY
    hZ := hZ
    sigma4_mem := hσ }
  exact ⟨{
    toSevenBlockFamily := family
    D := D
    graph := {
      fZ' := fZ'
      rankSplit := hsplit } }⟩


end

end Grassmann.Pseudorandom
