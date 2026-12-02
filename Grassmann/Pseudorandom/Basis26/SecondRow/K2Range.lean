import Grassmann.Pseudorandom.Basis26.SecondRow.K2Atoms

/-!
# The range of the second-row live coordinates

The range of the live basis-(26) coordinate map of `rowspan(M₂)` is the range of the embedding
`eq29ClearedK2Map`, i.e. the span of the seven blocks of
`K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`, the variables on which the second factor
`λ₂` is Fourier-expanded in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). (*Live* coordinates are the variables of the
`K_s`; the others are *static*.) This is the description of the `M₂` line of (26) that the
expansion (29) of `λ₂` uses.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Second-row law of equation (26) (§5.5): the range of the live-coordinate map of
`rowspan(M₂)` equals the range of `eq29ClearedK2Map`, i.e. the span of the seven `K₂` blocks. -/
theorem Basis26.Source.basis26SecondRowLiveMap_range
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
        (source.basis26SecondRowLiveMap A hnormal hUsup) =
      LinearMap.range
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) := by
  apply le_antisymm
  · exact source.basis26SecondRowLiveMap_range_le A hnormal hUsup
  · classical
    rintro _ ⟨w, rfl⟩
    let b := source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
    let lift :
        Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
            source.sharedA2.n5 source.a7Rank source.a7ComplementCount
            source.delta1Count →
          (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace :=
      fun k => ⟨b (Sum.inr (eq29ClearedK2Target
        (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
        (phi6 := source.sharedA2.n6) k)),
        source.k2Basis_mem_secondRowSpace A hnormal hUsup k⟩
    have hlift (k :
        Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
          source.sharedA2.n5 source.a7Rank source.a7ComplementCount
          source.delta1Count) :
        source.basis26SecondRowLiveMap A hnormal hUsup (lift k) =
          Pi.single (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) k) 1 := by
      ext c
      simp [lift, b, Basis26.Source.basis26SecondRowLiveMap,
        Basis26.Source.basis26LiveCoordinateMap]
      rw [Pi.single_apply]
      by_cases hc : c = eq29ClearedK2Target
          (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
          (phi6 := source.sharedA2.n6) k
      · subst c
        simp
      · simp [hc]
    let v := ∑ k, w k • lift k
    refine ⟨v, ?_⟩
    rw [show v = ∑ k, w k • lift k by rfl, map_sum]
    simp_rw [map_smul, hlift]
    ext c
    let target :
        Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
            source.sharedA2.n5 source.a7Rank source.a7ComplementCount
            source.delta1Count →
          source.simultaneousLiveIndex :=
      eq29ClearedK2Target
        (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
        (phi6 := source.sharedA2.n6)
    have htarget : Function.Injective target :=
      eq29ClearedK2Target_injective source.sharedA2.n1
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
        _ = eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w (target k) := by
          rw [← dualFrequencyAction_eq_linearMap_apply,
            dualFrequencyAction_eq29ClearedK2Map_target]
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
        _ = eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w c := by
          rw [← dualFrequencyAction_eq_linearMap_apply,
            dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target]
          exact fun k h => hc ⟨k, h⟩

end Grassmann.Pseudorandom
