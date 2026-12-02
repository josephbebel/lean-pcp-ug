import Grassmann.Pseudorandom.Basis26.ThirdRow.MatchedCoordinates
import Grassmann.Pseudorandom.Basis26.ThirdRow.Shear

/-!
# The third-row (`K₃`) atoms of basis (26)

This file is part of the §7 change of variables in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The third line of basis (26) is
`M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w`, and its part `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` holds the
*live* coordinates, those on which `λ₃` is Fourier-expanded in (27)–(29); the other coordinates
are *static* and held fixed. `K₃` is spanned by seven families of vectors: the `a` vectors of the
four Lemma A.2 blocks `A₁, …, A₄` and the three `(p+q)` families on `Δ₀'`, `Δ₀''` and `Δ₁`. Here
`Basis26.Source.physicalK3Atom` is the coordinate vector of such an atom in the simultaneous
basis index (the coordinates after the changes of basis that act on the matched `p` and `q`
bases alike, as in Lemma A.3 and Step 2 of §5.5), and `Basis26.Source.shearedK3Atom` is the
clean `K₃` row prescribed by equation (26), i.e. the row without its `σ(·)` terms. The main
result, `Basis26.Source.k3LinearCombinationCoordinates`, says that the static/live coordinate
equivalence sends every linear combination of the atoms to the same combination of the `K₃`
rows, placed in the live coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The simultaneous basis index: the full simultaneous `A₇` coefficient index (the coordinates
after Step 2 of §5.5), followed by the coordinates of the two blocks removed in §5.1, the rows
common to `M₁, M₂, M₃` (`generatedFactorFirstThreeIntersection`) and the rows common to all four
matrices (`generatedFactorFourwiseIntersection`). It is the index before the final static/live
permutation. -/
abbrev Basis26.Source.simultaneousBasisIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :=
  ((source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))

/-- The coordinate vector, in the simultaneous basis index, of one `K₃` atom: for the four `a`
blocks, the image of the `a` vector under the full basis-(26) coordinate change; for the
`(p+q)` families, the sum of the `P`-head and `Q`-head coordinates, i.e. the coordinates of the
matched `p` and `q` variables (`a7SimultaneousPHeadTargetIndex`, `a7QHeadTargetIndex`). -/
noncomputable def Basis26.Source.physicalK3Atom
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
    Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
        source.a7ComplementCount source.delta1Count →
      source.simultaneousBasisIndex A →₀ F2
  | Sum.inl (Sum.inl j) =>
      Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition
            (Basis26.fullAAxisMap A U
              (AppendixA2.aFamily source.sharedA2.a1 source.sharedA2.a2
                source.sharedA2.a3 source.sharedA2.a4 (Sum.inl j)))))
  | Sum.inl (Sum.inr j) =>
      Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition
            (Basis26.fullAAxisMap A U (source.sharedA2.a4 j))))
  | Sum.inr j =>
      Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
              (source.privateK1HeadIndex A j)))) 1 +
        Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition
              (source.privateK1HeadIndex A j)))) 1

/-- The live row of one `K₃` atom prescribed by equation (26): for an `a` vector, its live
coordinate among `a_{Σ₁}, …, a_{Σ₄}` (the blocks `A1, …, A4` of `CleanKAYZIndex`); for a
`(p+q)` atom, the sum of the cleared `P` and `Q` targets. Despite the name, no shear term
occurs: the fourth `a` vector `a₄ j` itself has no `y` part. -/
noncomputable def Basis26.Source.shearedK3Atom
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
        source.a7ComplementCount source.delta1Count →
      source.simultaneousLiveIndex →₀ F2
  | Sum.inl (Sum.inl j) =>
      Finsupp.single (Sum.inl (source.sharedA2.a2ACleanIndex (Sum.inl j))) 1
  | Sum.inl (Sum.inr j) =>
      Finsupp.single (Sum.inl (cleanKAYZ_A4Index j)) 1
  | Sum.inr j =>
      Finsupp.single
          (eq29ClearedK3TargetP
            (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
            (source.matchedK3Index j)) 1 +
        Finsupp.single
          (eq29ClearedK3TargetQ
            (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
            (source.matchedK3Index j)) 1

/-- The `K₃` coordinate law of equation (26): the static/live coordinate equivalence sends every
finite linear combination of the `K₃` atoms `physicalK3Atom` to the same combination of the
rows `shearedK3Atom`, in the live coordinates (static part zero). -/
theorem Basis26.Source.k3LinearCombinationCoordinates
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
    (w : Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
      source.a7ComplementCount source.delta1Count →₀ F2) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.linearCombination F2
          (source.physicalK3Atom A hnormal hUsup) w) =
      Finsupp.mapDomain Sum.inr
        (Finsupp.linearCombination F2
          (source.shearedK3Atom A) w) := by
  classical
  have hatom (k : Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
      source.a7ComplementCount source.delta1Count) :
      source.simultaneousStaticLiveCoordinateEquiv A
          (source.physicalK3Atom A hnormal hUsup k) =
        Finsupp.mapDomain Sum.inr
          (source.shearedK3Atom A k) := by
    rcases k with (j | j) | j
    · rw [Basis26.Source.physicalK3Atom,
        Basis26.Source.shearedK3Atom,
        source.cleanAAtomCoordinates A hnormal hUsup]
      rw [Finsupp.mapDomain_single]
    · rw [Basis26.Source.physicalK3Atom,
        Basis26.Source.shearedK3Atom,
        source.a4AtomCoordinates A hnormal hUsup,
        Finsupp.mapDomain_single]
    · rw [Basis26.Source.physicalK3Atom,
        Basis26.Source.shearedK3Atom,
        source.matchedK3AtomCoordinates A j 1,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
  calc
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.linearCombination F2
          (source.physicalK3Atom A hnormal hUsup) w) =
      Finsupp.linearCombination F2
        (fun k => source.simultaneousStaticLiveCoordinateEquiv A
          (source.physicalK3Atom A hnormal hUsup k)) w := by
      simpa [Function.comp_def] using
        Finsupp.apply_linearCombination F2
          (source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap
          (source.physicalK3Atom A hnormal hUsup) w
    _ = Finsupp.linearCombination F2
        (fun k => Finsupp.mapDomain Sum.inr
          (source.shearedK3Atom A k)) w := by
      exact congrArg
        (fun family => Finsupp.linearCombination F2 family w)
        (funext hatom)
    _ = Finsupp.mapDomain Sum.inr
        (Finsupp.linearCombination F2
          (source.shearedK3Atom A) w) := by
      simpa [Function.comp_def, Finsupp.lmapDomain_apply] using
        (Finsupp.apply_linearCombination F2
          (Finsupp.lmapDomain F2 F2 Sum.inr)
          (source.shearedK3Atom A) w).symm

end Grassmann.Pseudorandom
