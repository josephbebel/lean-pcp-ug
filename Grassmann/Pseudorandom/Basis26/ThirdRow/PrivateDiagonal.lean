import Grassmann.Pseudorandom.Basis26.Private.StaticCoordinates
import Grassmann.Pseudorandom.Basis26.ThirdRow.MatchedCoordinates

/-!
# Third-row diagonals on the private static coordinates

In the construction of basis (26) for §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the Lemma A.3 coordinate change sends one
matched head coordinate (the coordinate of a matched `p`/`q` variable) to both the `P` and the
`Q` copy of each `Δ_{[2:m]}`, `Ω₁` and `Ω₂` coordinate. Consequently the third-row diagonal
vector `Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p` has equal coefficients on the
`P` and `Q` copies of every private static coordinate of basis (26)
(`Basis26.Source.mixedDiagonal_privateStatic_eq`). A static coordinate (one held fixed in the
Fourier expansion) is *private* when only one factor of `Term₁` or `Term₂` in (30) reads it, so
that it can be averaged inside that factor; a "slot" is a position in the static/live index.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- For every `p : CoreP A` and every private static slot, the diagonal vector
`fullPAxisMap A U p + fullQAxisMap A U p`, written in the static/live coordinates of
basis (26), has the same coefficient on the `P` copy (`privatePStaticIndex`) and on the `Q` copy
(`privateQStaticIndex`) of the slot. -/
theorem Basis26.Source.mixedDiagonal_privateStatic_eq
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p))))
        (Sum.inl (source.privatePStaticIndex A slot)) =
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p))))
        (Sum.inl (source.privateQStaticIndex A slot)) := by
  rw [source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero A hnormal hUsup p
      (Sum.inl (source.privatePStaticIndex A slot))
      (fun u a => source.pureLeftAtom_privatePStatic_eq_zero A u a slot),
    source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero A hnormal hUsup p
      (Sum.inl (source.privateQStaticIndex A slot))
      (fun u a => source.pureLeftAtom_privateQStatic_eq_zero A u a slot)]
  let head := source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p
  let j := source.privateStaticHeadIndex A slot
  let outer :
      source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ↪
        ((source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  have hp := source.privateStaticPHead_route A slot
  have hq := source.privateStaticQHead_route A slot
  have hpInjective : Function.Injective
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition) := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    all_goals cases hxy
    all_goals rfl
  have hqInjective : Function.Injective
      (source.sharedA2.a7QHeadTargetIndex source.finePartition) := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    all_goals cases hxy
    all_goals rfl
  have hpNotQ :
      source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j ∉
        Set.range
          (source.sharedA2.a7QHeadTargetIndex source.finePartition) := by
    rintro ⟨k, hk⟩
    rcases k with k | k
    all_goals cases hk
  have hqNotP :
      source.sharedA2.a7QHeadTargetIndex source.finePartition j ∉
        Set.range
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition) := by
    rintro ⟨k, hk⟩
    rcases k with k | k
    all_goals cases hk
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain outer
          (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
              head +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        (Sum.inl (source.privatePStaticIndex A slot)) = _
  change
    (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        ((source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (source.privatePStaticIndex A slot))) =
      (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        ((source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (source.privateQStaticIndex A slot)))
  rw [show (source.simultaneousStaticLiveEquiv A).symm
        (Sum.inl (source.privatePStaticIndex A slot)) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j)) by
      exact (source.simultaneousStaticLiveEquiv A).symm_apply_eq.mpr hp.symm]
  rw [show (source.simultaneousStaticLiveEquiv A).symm
        (Sum.inl (source.privateQStaticIndex A slot)) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7QHeadTargetIndex source.finePartition j)) by
      exact (source.simultaneousStaticLiveEquiv A).symm_apply_eq.mpr hq.symm]
  have houter
      (k : source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition) :
      (Finsupp.mapDomain outer
          (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition) head +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
          (outer k) =
        (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition) head +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition) head) k := by
    exact Finsupp.mapDomain_apply_of_injective outer.injective _ _
  change
    (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        (outer
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j)) =
      (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        (outer (source.sharedA2.a7QHeadTargetIndex source.finePartition j))
  rw [houter, houter]
  simp only [Finsupp.add_apply]
  rw [Finsupp.mapDomain_apply_of_injective hpInjective,
    Finsupp.mapDomain_of_notMem_range _ _ hpNotQ,
    Finsupp.mapDomain_of_notMem_range _ _ hqNotP,
    Finsupp.mapDomain_apply_of_injective hqInjective]
  simp

end Grassmann.Pseudorandom
