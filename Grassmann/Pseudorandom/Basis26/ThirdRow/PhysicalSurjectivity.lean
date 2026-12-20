import Grassmann.Pseudorandom.Basis26.ThirdRow.PhysicalRange

/-!
# The third-row range: reverse inclusion

Each `K₃` row `Basis26.Source.shearedK3Atom` (a row of the third line of basis (26) read on the
live coordinates `K₃ = (a, (p+q)_{Δ₀∪Δ₁})`) is the live image of a vector of the row space of
`M₃` (`Basis26.Source.shearedK3Atom_mem_thirdPhysicalLiveMap_range`). The four `a` blocks use the
Lemma A.2 basis, and the three matched blocks use the inverse `A₇` head-coordinate
equivalence (the Step 2 change of the matched `p`/`q` coordinates) on an equal `p`/`q` pair.
With the forward inclusion `Basis26.Source.thirdPhysicalLiveMap_range_le`, this gives the
third-row range of equation (26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006): the live coordinates of the row space of `M₃` are
exactly the range of the third-row map (`Basis26.Source.thirdPhysicalLiveMap_range`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open Grassmann.Pseudorandom.NormalForm.Assembly Boolean

/-- The `a` coordinate axis lies in the third quotient row space. -/
theorem Basis26.reprSymm_fullAAxisMap_mem_thirdRowSpace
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
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.symm
        (Basis26.fullAAxisMap A U a) ∈
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  have hUle : U ≤
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
    rw [← hUsup]
    exact le_sup_right
  induction a using Finsupp.induction with
  | zero => simp
  | single_add j c a hj hc ih =>
      rw [map_add, map_add]
      apply Submodule.add_mem _
      · rw [show Basis26.fullAAxisMap A U (Finsupp.single j c) =
            Finsupp.single (Basis26.FullAIndex A U j) c by
          simp [Basis26.fullAAxisMap],
          Module.Basis.repr_symm_single,
          NormalForm.firstThreeBasis_apply]
        apply Submodule.smul_mem _
        apply hUle
        exact (Module.Basis.ofVectorSpace F2 U j).property
      · exact ih

/-- The `j`-th mixed vector `p_j + q_j` of the form-(18) third-row family has, in the form-(18)
variable basis `NormalForm.firstThreeBasis`, coefficient `1` exactly at its `p_j` and `q_j`
variables. -/
theorem Basis26.repr_mixedThirdRowFamily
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
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U
          (Sum.inr (Sum.inl j))) =
      Finsupp.single
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U j) 1 +
        Finsupp.single
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U j) 1 := by
  rw [generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup,
    map_add]
  rw [(NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self,
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]

/-- The equal `p`/`q` diagonal lies in the third quotient row space. -/
theorem Basis26.reprSymm_mixedDiagonalAxis_mem_thirdRowSpace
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
    (p : NormalForm.BlockCount.CoreP A) :
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.symm
        (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p) ∈
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  let basis := NormalForm.firstThreeBasis A hnormal hPairDis hUsup
  let diagonal : NormalForm.BlockCount.CoreP A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
    Basis26.fullPAxisMap A U + Basis26.fullQAxisMap A U
  change basis.repr.symm (diagonal p) ∈ _
  induction p using Finsupp.induction with
  | zero => simp [diagonal]
  | single_add j c p hj hc ih =>
      rw [map_add, map_add]
      apply Submodule.add_mem _
      · have hcoordinate :
            basis.repr.symm (diagonal (Finsupp.single j c)) =
              c • NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
                A U (Sum.inr (Sum.inl j)) := by
          apply basis.repr.injective
          rw [LinearEquiv.apply_symm_apply, map_smul,
            Basis26.repr_mixedThirdRowFamily A hnormal hUsup j]
          simp [diagonal, Basis26.fullPAxisMap, Basis26.FullPIndex,
            NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def,
            Basis26.fullQAxisMap, Basis26.FullQIndex, smul_add]
        rw [hcoordinate]
        apply Submodule.smul_mem _
        simpa [NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace]
          using NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mem
            A hUsup (Sum.inr (Sum.inl j))
      · exact ih

/-- Every `K₃` row `shearedK3Atom k` is the live image of a vector of the row space of `M₃`. -/
theorem Basis26.Source.shearedK3Atom_mem_thirdPhysicalLiveMap_range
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
    (k : Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
      source.a7ComplementCount source.delta1Count) :
    (source.shearedK3Atom A k :
        source.simultaneousLiveIndex → F2) ∈
      LinearMap.range (source.thirdPhysicalLiveMap A hnormal hUsup) := by
  classical
  let basis := NormalForm.firstThreeBasis A hnormal hPairDis hUsup
  let diagonal : NormalForm.BlockCount.CoreP A →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
    Basis26.fullPAxisMap A U + Basis26.fullQAxisMap A U
  rcases k with aSource | matchedSource
  · let a := AppendixA2.aFamily source.sharedA2.a1 source.sharedA2.a2
        source.sharedA2.a3 source.sharedA2.a4 aSource
    let quotient : Basis26.TripleQuotientRowSpace A 2 :=
      ⟨basis.repr.symm (Basis26.fullAAxisMap A U a),
        Basis26.reprSymm_fullAAxisMap_mem_thirdRowSpace A hnormal hUsup a⟩
    obtain ⟨physical, hphysical⟩ := Basis26.toTripleQuotient_surjective A 2 quotient
    refine ⟨physical, ?_⟩
    rw [source.thirdPhysicalLiveMap_eq_quotientMap A hnormal hUsup,
      LinearMap.comp_apply, hphysical]
    funext live
    have hcoordinates := source.k3LinearCombinationCoordinates A hnormal hUsup
      (Finsupp.single (Sum.inl aSource) 1)
    simp only [Finsupp.linearCombination_single, one_smul] at hcoordinates
    have hlive := congrArg (fun x => x (Sum.inr live)) hcoordinates
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hlive
    change source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition (basis.repr quotient.1))))
        (Sum.inr live) = _
    rw [show basis.repr quotient.1 = Basis26.fullAAxisMap A U a by
      exact LinearEquiv.apply_symm_apply _ _]
    have hphysicalAtom :
        Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
              (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
                source.finePartition (Basis26.fullAAxisMap A U a))) =
          source.physicalK3Atom A hnormal hUsup (Sum.inl aSource) := by
      rcases aSource with firstThree | fourth <;> rfl
    rw [hphysicalAtom]
    exact hlive
  · let head := source.privateK1HeadIndex A matchedSource
    let p := (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition).symm
      (Finsupp.single head 1)
    let quotient : Basis26.TripleQuotientRowSpace A 2 :=
      ⟨basis.repr.symm (diagonal p),
        Basis26.reprSymm_mixedDiagonalAxis_mem_thirdRowSpace A hnormal hUsup p⟩
    obtain ⟨physical, hphysical⟩ := Basis26.toTripleQuotient_surjective A 2 quotient
    refine ⟨physical, ?_⟩
    rw [source.thirdPhysicalLiveMap_eq_quotientMap A hnormal hUsup,
      LinearMap.comp_apply, hphysical]
    funext live
    have hcoordinates := source.k3LinearCombinationCoordinates A hnormal hUsup
      (Finsupp.single (Sum.inr matchedSource) 1)
    simp only [Finsupp.linearCombination_single, one_smul] at hcoordinates
    have hlive := congrArg (fun x => x (Sum.inr live)) hcoordinates
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hlive
    have hp : source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p =
        Finsupp.single head 1 := by
      exact LinearEquiv.apply_symm_apply _ _
    have hmixed := source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero
      A hnormal hUsup p (Sum.inr live)
      (fun u a =>
        source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live A u a
          live)
    rw [hp, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hmixed
    change source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition (basis.repr quotient.1))))
        (Sum.inr live) = _
    rw [show basis.repr quotient.1 = diagonal p by
      exact LinearEquiv.apply_symm_apply _ _]
    rw [show diagonal p =
        Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p by
      rfl, hmixed]
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add]
    simpa [Basis26.Source.physicalK3Atom, head] using hlive

/-- One inclusion of the third-row range of equation (26): the range of the third-row map
`thirdRowMap` is contained in the range of the live-coordinate map of the row space of `M₃`. -/
theorem Basis26.Source.thirdRowMap_range_le_thirdPhysicalLiveMap_range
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
    (source : Basis26.Source A hPairDis) :
    LinearMap.range (source.thirdRowMap A) ≤
      LinearMap.range (source.thirdPhysicalLiveMap A hnormal hUsup) := by
  rw [Basis26.Source.thirdRowMap, range_frequencyCombination, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact source.shearedK3Atom_mem_thirdPhysicalLiveMap_range A hnormal hUsup k

/-- The third-row range of equation (26): the live coordinates of the row space of `M₃` form
exactly the range of the third-row map `thirdRowMap`. -/
theorem Basis26.Source.thirdPhysicalLiveMap_range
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
    (source : Basis26.Source A hPairDis) :
    LinearMap.range (source.thirdPhysicalLiveMap A hnormal hUsup) =
      LinearMap.range (source.thirdRowMap A) := by
  apply le_antisymm
  · exact source.thirdPhysicalLiveMap_range_le A hnormal hUsup
  · exact source.thirdRowMap_range_le_thirdPhysicalLiveMap_range A hnormal hUsup

end Grassmann.Pseudorandom
