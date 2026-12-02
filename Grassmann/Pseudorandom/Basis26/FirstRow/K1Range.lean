import Grassmann.Pseudorandom.Basis26.FirstRow.K1PrivateAtoms

/-!
# The live coordinates of the `M₁` row space

The first-row part of equation (26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §5.5, as used in §7. The *live* basis-(26)
coordinates are the variables `K_s` on which the restrictions `λ_s` are Fourier-expanded; those
of `M₁` are `K₁ = (p_{Δ₀∪Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆})`, in seven blocks. The live
coordinates of vectors in the row space of `M₁` range over exactly the span of the seven `K₁`
blocks, the range of `eq29ClearedK1Map` (`Basis26.Source.basis26FirstRowLiveMap_range`). The
inclusion `≤` is `basis26FirstRowLiveMap_range_le`; the reverse inclusion uses that every `K₁`
basis vector lies in the row space of `M₁` (`Basis26.Source.k1Basis_mem_firstRowSpace`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Each basis vector of the seven `K₁` blocks lies in the row space of `M₁`. -/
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

/-- Equation (26), first row (§5.5): the range of the live coordinate map on the row space of
`M₁` equals the range of `eq29ClearedK1Map`, the span of the seven `K₁` blocks. -/
theorem Basis26.Source.basis26FirstRowLiveMap_range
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
    LinearMap.range
        (source.basis26FirstRowLiveMap A hnormal hUsup) =
      LinearMap.range
        (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) := by
  apply le_antisymm
  · exact source.basis26FirstRowLiveMap_range_le A hnormal hUsup
  · classical
    rintro _ ⟨w, rfl⟩
    let b := source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
    let lift :
        Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
            source.a7ComplementCount source.delta1Count →
          (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace :=
      fun k => ⟨b (Sum.inr (eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k)),
        source.k1Basis_mem_firstRowSpace A hnormal hUsup k⟩
    have hlift (k :
        Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
          source.a7ComplementCount source.delta1Count) :
        source.basis26FirstRowLiveMap A hnormal hUsup (lift k) =
          Pi.single (eq29ClearedK1Target
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k) 1 := by
      ext c
      simp [lift, b, Basis26.Source.basis26FirstRowLiveMap,
        Basis26.Source.basis26LiveCoordinateMap]
      rw [Pi.single_apply]
      by_cases hc : c = eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k
      · subst c
        simp
      · simp [hc]
    let v := ∑ k, w k • lift k
    refine ⟨v, ?_⟩
    rw [show v = ∑ k, w k • lift k by rfl, map_sum]
    simp_rw [map_smul, hlift]
    ext c
    let target :
        Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
            source.a7ComplementCount source.delta1Count →
          source.simultaneousLiveIndex :=
      eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
    have htarget : Function.Injective target :=
      eq29ClearedK1Target_injective source.sharedA2.n1
        source.sharedA2.n2 source.sharedA2.n3 source.sharedA2.n4
        source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
        source.a7ComplementCount source.delta1Count
    by_cases hc : ∃ k, target k = c
    · obtain ⟨k, rfl⟩ := hc
      calc
        (∑ j, w j • Pi.single (target j) 1) (target k) = w k := by
          simp only [Finset.sum_apply, Pi.smul_apply]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj
            rw [Pi.single_eq_of_ne]
            simp
            exact fun h => hj (htarget h).symm
          · simp
        _ = eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w (target k) := by
          rw [← dualFrequencyAction_eq_linearMap_apply,
            dualFrequencyAction_eq29ClearedK1Map_target]
    · calc
        (∑ k, w k •
          (Pi.single (target k) (1 : F2) : source.simultaneousLiveIndex → F2)) c =
            (0 : F2) := by
          simp only [Finset.sum_apply, Pi.smul_apply]
          apply Finset.sum_eq_zero
          intro k _
          change w k *
            (Pi.single (target k) (1 : F2) : source.simultaneousLiveIndex → F2) c = 0
          rw [Pi.single_eq_of_ne]
          simp
          exact fun h => hc ⟨k, h.symm⟩
        _ = eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w c := by
          rw [← dualFrequencyAction_eq_linearMap_apply,
            dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target]
          exact fun k h => hc ⟨k, h⟩

end Grassmann.Pseudorandom
