import Grassmann.Pseudorandom.Basis26.FirstRow.PrivateRange
import Grassmann.Pseudorandom.Basis26.FirstRow.K1PrivateAtoms
import Grassmann.Pseudorandom.Basis26.SecondRow.QRange
import Grassmann.Pseudorandom.Basis26.SecondRow.K2Atoms
import Grassmann.Pseudorandom.Basis26.ThirdRow.Routing

/-!
# Third-row matched coordinates in basis (26)

The construction of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006) changes the mixed `P` and `Q` coordinates (the
matched variables `p` of `M₁` and `q` of `M₂`, with `pᵢ + qᵢ` in `M₃`) by the same basis.
Consequently a third-row diagonal vector `p + q` is sent by the basis-(26) coordinate change to
the `P` head and the `Q` head (the coordinates of the matched `p` and `q` variables after that
change and the Step 2 refinement of §5.5) with one common coefficient vector, plus the
pure-left (`u`) term created by the Step-1 `p`-pivot shear, which absorbs `u` into the `p`
pivots (`Basis26.Source.mixedDiagonalCoordinates`); at every coordinate that the pure-left
atoms miss, only the two head terms remain
(`Basis26.Source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero`).
The matched heads are then identified with the `(p+q)` atoms of the `K₃` map
(`Basis26.Source.matchedK3AtomCoordinates`), the part `(p+q)_{Δ₀∪Δ₁}` of the live coordinates
`K₃` of the third line of (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The Lemma A.3 coordinate change sends an equal mixed `p`/`q` pair to equal fine-partition
coordinates on the two copies. -/
theorem Basis26.Source.fineMatchedCoreCoordinateEquiv_apply_mixedDiagonal
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
        A source.finePartition
        (Finsupp.mapDomain
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) p +
          Finsupp.mapDomain (NormalForm.BlockCount.coreQIndexIncl A) p) =
      Finsupp.mapDomain
          (fun j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex
              source.finePartition =>
            (Sum.inr (Sum.inl (Sum.inl j)) :
              FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex
                A source.finePartition))
          (Finsupp.equivMapDomain source.finePartition.partition
            (source.finePartition.pBasis.repr p)) +
        Finsupp.mapDomain
          (fun j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex
              source.finePartition =>
            (Sum.inr (Sum.inr (Sum.inl j)) :
              FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex
                A source.finePartition))
          (Finsupp.equivMapDomain source.finePartition.partition
            (source.finePartition.pBasis.repr p)) := by
  rw [map_add,
    Basis26.fineMatchedCoreCoordinateEquiv_apply_pAxis,
    Basis26.fineMatchedCoreCoordinateEquiv_apply_qAxis,
    source.basisMatch]

/-- The common Lemma A.3 basis and the `A₇` refinement of Step 2 give the matched `P` and `Q`
copies identical head-coordinate vectors. -/
theorem Basis26.Source.matchedHeadCoordinates_eq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    source.sharedA2.a7PHeadCoordinateEquiv source.finePartition p =
      source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p := by
  rw [FinePartition.SevenBlockData.a7PHeadCoordinateEquiv,
    FinePartition.SevenBlockData.a7QHeadCoordinateEquiv,
    source.basisMatch,
    FinePartition.SevenBlockData.fineA7QCoordinateEquiv]
  rfl

/-- The full simultaneous basis-(26) coordinate change sends a mixed diagonal `p + q` to the sum
of the `P`-head and `Q`-head embeddings of one common coefficient vector
`a7QHeadCoordinateEquiv p`, plus the image of the Step-1 pure-left correction
`step1PCorrection p`. -/
theorem Basis26.Source.mixedDiagonalCoordinates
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
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A) :
    source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition
          (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p)) =
      Finsupp.mapDomain
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
          (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p) +
        Finsupp.mapDomain
          (source.sharedA2.a7QHeadTargetIndex source.finePartition)
          (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p) +
        source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.a7PureLeftFullCoordinateMap source.finePartition
            (FinePartition.Step1.step1PCorrection A source.finePartition p)) := by
  let S := source.sharedA2
  let H := source.finePartition
  have hp (x : S.a7PHeadIndex H →₀ F2) :
      S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain (S.a7PHeadTargetIndex H) x) =
        Finsupp.mapDomain (S.a7SimultaneousPHeadTargetIndex H) x := by
    induction x using Finsupp.induction with
    | zero => simp
    | single_add j a x hj ha ih =>
        simp only [Finsupp.mapDomain_add, map_add]
        rw [ih, Finsupp.mapDomain_single,
          S.fullA7SimultaneousCoordinateEquiv_single_pHead H,
          Finsupp.mapDomain_single]
  rw [map_add, map_add,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pAxis,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis,
    map_add]
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    FinePartition.SevenBlockData.a7QFullCoordinateMap,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  rw [hp]
  dsimp only [S, H]
  rw [add_right_comm]
  apply congrArg₂ (fun x y => x + y)
  · apply congrArg₂ (fun x y => x + y)
    · exact congrArg
        (Finsupp.mapDomain
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition))
        (source.matchedHeadCoordinates_eq p)
    · rfl
  · rfl

/-- The mixed diagonal `p + q` at a coordinate `t` on which every pure-left atom has zero
coefficient (`hatom`): there its basis-(26) coordinate is that of the two head terms alone, the
pure-left term of `mixedDiagonalCoordinates` contributing nothing. -/
theorem Basis26.Source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero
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
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A)
    (t : source.simultaneousSplitIndex A)
    (hatom : ∀ (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
        (a : F2),
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl (Basis26.PureLeft.simultaneousIndex source.sharedA2
            source.finePartition u))) a) t = 0) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p)))) t =
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition)
              (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p) +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition)
              (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p))) t := by
  classical
  have hrefine : ∀ w : source.sharedA2.fullA7CoefficientIndex
      source.finePartition →₀ F2,
      source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) w) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition w) := by
    intro w
    induction w using Finsupp.induction with
    | zero => simp
    | single_add j b w hj hb ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single,
          show (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) from rfl,
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  have hcorr :
      source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.fullA7SimultaneousCoordinateEquiv
              source.finePartition
              (source.sharedA2.a7PureLeftFullCoordinateMap source.finePartition
                (FinePartition.Step1.step1PCorrection A source.finePartition
                  p)))) t = 0 := by
    have h := Basis26.Source.a7PureLeftFullCoordinateMap_apply_eq_zero source
      (FinePartition.Step1.step1PCorrection A source.finePartition p) t hatom
    rw [hrefine] at h
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact h
  rw [source.mixedDiagonalCoordinates A hnormal hUsup p, Finsupp.mapDomain_add,
    map_add, Finsupp.add_apply, hcorr, add_zero]

/-- The index map sending the three matched live `P`/`Q` blocks (`Δ₀'`, `Δ₀''`, `Δ₁`) to the
corresponding `(p+q)` indices `PQ0`, `PQ0pp`, `PQ1` of the `K₃` source. -/
def Basis26.Source.matchedK3Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
        Fin source.delta1Count) →
      Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
        source.a7ComplementCount source.delta1Count
  | Sum.inl (Sum.inl p0) => eq29ClearedK3_PQ0 p0
  | Sum.inl (Sum.inr p0pp) => eq29ClearedK3_PQ0pp p0pp
  | Sum.inr p1 => eq29ClearedK3_PQ1 p1

/-- A matched `P`/`Q` head pair becomes, after the final static/live permutation, the
corresponding two-coordinate `K₃` atom in the live coordinates. -/
theorem Basis26.Source.matchedK3AtomCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
      Fin source.delta1Count)) (a : F2) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
            (Sum.inl (Sum.inl
              (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
                (source.privateK1HeadIndex A j)))) a +
          Finsupp.single
            (Sum.inl (Sum.inl
              (source.sharedA2.a7QHeadTargetIndex source.finePartition
                (source.privateK1HeadIndex A j)))) a) =
      Finsupp.single
          (Sum.inr (eq29ClearedK3TargetP
            (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
            (source.matchedK3Index j))) a +
        Finsupp.single
          (Sum.inr (eq29ClearedK3TargetQ
            (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
            (source.matchedK3Index j))) a := by
  have hp :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
              (source.privateK1HeadIndex A j)))) =
        Sum.inr (eq29ClearedK3TargetP
          (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
          (source.matchedK3Index j)) := by
    have h := source.simultaneousStaticLiveEquiv_apply_privateK1Head A j
    rcases j with (p0 | p0pp) | p1 <;> exact h
  have hq :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition
              (source.privateK1HeadIndex A j)))) =
        Sum.inr (eq29ClearedK3TargetQ
          (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
          (source.matchedK3Index j)) := by
    rcases j with (q0 | q0pp) | q1
    · rfl
    · rfl
    · exact source.simultaneousStaticLiveEquiv_apply_q1Target A q1
  rw [map_add, Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hp, Finsupp.domLCongr_single, hq]

end Grassmann.Pseudorandom
