import Grassmann.Pseudorandom.Basis26.Genuine.PureLeftVanishing

/-!
# The basis-(26) `K1` atoms, uniformly indexed

Part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the coordinates displayed at the start of §7.
The live `K₁` atoms are the basis-(26) vectors at the live coordinates of `M₁` in the §7 split,
the seven cleared `K₁` blocks `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}, p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}`
(cleared: with the `σ(·)` terms removed), indexed by `Eq29.ClearedK1Index`.

`Grassmann.Pseudorandom.Basis26.FirstRow.K1Atoms` and
`Grassmann.Pseudorandom.Basis26.FirstRow.K1PrivateAtoms` treat the `Y` and the `P` halves of
the `K₁` index separately. The selected first-row family
`Basis26.RoutingData.firstSelectedFamily` needs both at once, so this file proves the two facts
the family needs over the whole `K₁` index: membership in `rowspan(M₁)`, and vanishing of the
readout in the final `Γ`/`Γ̄` basis of the pure-left (`u`) coordinates, the basis after §5.5
Step 3.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every basis-(26) live `K₁` atom lies in `rowspan(M₁)`. -/
theorem Basis26.Source.k1Basis_mem_firstRowSpace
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
    (k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
      source.a7ComplementCount source.delta1Count) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rcases k with (((y1 | y2) | y5) | y6) | ((p0 | p0pp) | p1)
  · exact source.k1YBasis_mem_firstRowSpace A hnormal hUsup
      (Sum.inl (Sum.inl (Sum.inl y1)))
  · exact source.k1YBasis_mem_firstRowSpace A hnormal hUsup
      (Sum.inl (Sum.inl (Sum.inr y2)))
  · exact source.k1YBasis_mem_firstRowSpace A hnormal hUsup
      (Sum.inl (Sum.inr y5))
  · exact source.k1YBasis_mem_firstRowSpace A hnormal hUsup (Sum.inr y6)
  · exact source.privateK1Basis_mem_firstRowSpace A hnormal hUsup
      (Sum.inl (Sum.inl p0))
  · exact source.privateK1Basis_mem_firstRowSpace A hnormal hUsup
      (Sum.inl (Sum.inr p0pp))
  · exact source.privateK1Basis_mem_firstRowSpace A hnormal hUsup (Sum.inr p1)

/-- Every basis-(26) live `K₁` atom has zero coordinates in the final `Γ`/`Γ̄` basis of the
pure-left (`u`) coordinates. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_k1Basis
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
    (k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
      source.a7ComplementCount source.delta1Count) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inr (eq29ClearedK1Target
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
            k))) = 0 := by
  rcases k with (((y1 | y2) | y5) | y6) | ((p0 | p0pp) | p1)
  · exact source.finalPureLeftAmbientReadout_k1YBasis A hnormal hUsup
      (Sum.inl (Sum.inl (Sum.inl y1)))
  · exact source.finalPureLeftAmbientReadout_k1YBasis A hnormal hUsup
      (Sum.inl (Sum.inl (Sum.inr y2)))
  · exact source.finalPureLeftAmbientReadout_k1YBasis A hnormal hUsup
      (Sum.inl (Sum.inr y5))
  · exact source.finalPureLeftAmbientReadout_k1YBasis A hnormal hUsup
      (Sum.inr y6)
  · exact source.finalPureLeftAmbientReadout_privateK1Basis A hnormal hUsup
      (Sum.inl (Sum.inl p0))
  · exact source.finalPureLeftAmbientReadout_privateK1Basis A hnormal hUsup
      (Sum.inl (Sum.inr p0pp))
  · exact source.finalPureLeftAmbientReadout_privateK1Basis A hnormal hUsup
      (Sum.inr p1)

end Grassmann.Pseudorandom
