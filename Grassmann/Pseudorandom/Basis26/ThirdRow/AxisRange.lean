import Grassmann.Pseudorandom.Basis26.ThirdRow.Map

/-!
# The `a` axis lies in the third-row range

Part of the third line `M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w` of basis (26) in §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). The `a` vectors of the four Lemma A.2 blocks `A₁, …, A₄` form a basis of the
`a` axis of form (18) (the span of the `a` coordinates, the variables that occur only in `M₃`),
and equation (26) sends them to the clean `K₃` rows, i.e. the rows of (26) without their `σ(·)`
terms. Hence the live coordinates (those of `K₃ = (a, (p+q)_{Δ₀∪Δ₁})`, on which `λ₃` is
Fourier-expanded) of every vector of the `a` axis lie in the range of the third-row map
`Basis26.Source.thirdRowMap` (`Basis26.Source.aAxisLive_mem_thirdRowMap_range`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- For every vector of the `a` axis, its live coordinates under the full basis-(26) coordinate
change lie in the range of the third-row map `thirdRowMap`. -/
theorem Basis26.Source.aAxisLive_mem_thirdRowMap_range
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
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    (fun live =>
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition (Basis26.fullAAxisMap A U a))))
        (Sum.inr live)) ∈
      LinearMap.range (source.thirdRowMap A) := by
  classical
  let S := source.sharedA2
  have hatom
      (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n3) ⊕ Fin S.n4)) :
      (fun live =>
        source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (S.fullA7SimultaneousCoordinateEquiv source.finePartition
              (S.fullBasis26CoordinateEquiv A hnormal hUsup source.finePartition
                (Basis26.fullAAxisMap A U
                  (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j)))))
          (Sum.inr live)) ∈
        LinearMap.range (source.thirdRowMap A) := by
    let k : Eq29.ClearedK3Index S.n1 S.n2 S.n3 S.n4 source.a7Rank
        source.a7ComplementCount source.delta1Count := Sum.inl j
    refine ⟨Pi.single k 1, ?_⟩
    funext live
    have hcoordinates := source.k3LinearCombinationCoordinates A hnormal hUsup
      (Finsupp.single k 1)
    simp only [Finsupp.linearCombination_single, one_smul] at hcoordinates
    have hlive := congrArg (fun x => x (Sum.inr live)) hcoordinates
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hlive
    rw [Basis26.Source.thirdRowMap, frequencyCombination_single]
    rcases j with clean | a4
    · simpa [k, Basis26.Source.physicalK3Atom] using hlive.symm
    · simpa [k, Basis26.Source.physicalK3Atom, AppendixA2.aFamily] using hlive.symm
  let b := S.aCoordinateBasis A hnormal hUsup
  have ha :
      a = ∑ j, (b.repr a j) • AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j := by
    calc
      a = ∑ j, (b.repr a j) • b j := (b.sum_repr a).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show b j = AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j by
          simp [b, S, FinePartition.SevenBlockData.aCoordinateBasis]]
  rw [ha]
  have hsum :
      (∑ j, (b.repr a j) • (fun live =>
        source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (S.fullA7SimultaneousCoordinateEquiv source.finePartition
              (S.fullBasis26CoordinateEquiv A hnormal hUsup source.finePartition
                (Basis26.fullAAxisMap A U
                  (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j)))))
          (Sum.inr live))) ∈
        LinearMap.range (source.thirdRowMap A) := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ (b.repr a j) (hatom j)
  convert hsum using 1
  funext live
  simp only [map_sum, map_smul]
  rw [Finsupp.mapDomain_finsetSum]
  simp only [map_sum, Finsupp.mapDomain_smul, map_smul]
  rw [Finset.sum_apply']
  simp only [Finsupp.smul_apply, Finset.sum_apply, Pi.smul_apply]
  rfl

end Grassmann.Pseudorandom
