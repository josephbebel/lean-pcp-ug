import Grassmann.Pseudorandom.Basis26.ThirdRow.Aggregate

/-!
# The third-row coefficient map

The third row of basis (26), `Basis26.Source.thirdRowMap`, is the linear combination of the
`K₃` rows `Basis26.Source.shearedK3Atom`: the rows of the third line of (26) read on the live
coordinates `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` of §7. It equals the cleared (`σ`-free) `K₃` map
`eq29ClearedK3Map` of equation (29) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), stated as `K₃ + correction` with the zero
correction family `Basis26.Source.a4YShearRows`
(`Basis26.Source.thirdRowMap_eq_k3Map_add_a4YShear`). This is the form used for the third
Fourier factor `λ₃`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

set_option linter.unusedVariables false in
/-- The `A₄`-to-`Y` correction rows of the third-row map; every row is zero.

Step 1 of §5.5 absorbs nothing into the `a` pivots (the `σ(y_{Φ₁,Φ₅})` term stays on the `A₄`
row of `M₄` in eq. (19)/(20)), so the `a` family is unchanged and the third row is already the
cleared map of equation (29). This is why the third Fourier factor `λ̂₃(W, Y, Z, B, S, D, X)`
of equation (29) has no `σ(·)` term. -/
noncomputable def Basis26.Source.a4YShearRows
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
      source.simultaneousLiveIndex → F2
  | _ => 0

/-- The third-row map in the simultaneous live coordinates: the frequency combination of the
`K₃` rows `shearedK3Atom`. -/
noncomputable def Basis26.Source.thirdRowMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
        source.a7ComplementCount source.delta1Count → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  frequencyCombination
    (fun k => source.shearedK3Atom A k)

/-- The third-row coefficient identity of equation (29): `thirdRowMap` is the cleared `K₃` map
plus the combination of the correction rows `a4YShearRows` (which are zero). -/
theorem Basis26.Source.thirdRowMap_eq_k3Map_add_a4YShear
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
    source.thirdRowMap A =
      eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count +
        frequencyCombination (source.a4YShearRows A hnormal hUsup) := by
  classical
  have hrow (k : Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
      source.a7ComplementCount source.delta1Count) :
      (source.shearedK3Atom A k :
          source.simultaneousLiveIndex → F2) =
        eq29ClearedK3Rows source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count k +
          source.a4YShearRows A hnormal hUsup k := by
    rcases k with (((j | j) | j) | j) | ((j | j) | j)
    all_goals
      funext live
      simp [Basis26.Source.shearedK3Atom,
        Basis26.Source.a4YShearRows, eq29ClearedK3Rows,
        FinePartition.SevenBlockData.a2ACleanIndex,
        Basis26.Source.matchedK3Index,
        eq29ClearedK3TargetP, eq29ClearedK3TargetQ,
        eq29ClearedK3_PQ0, eq29ClearedK3_PQ0pp,
        eq29ClearedK3_PQ1, Finsupp.single_eq_pi_single]
  apply LinearMap.ext
  intro w
  funext live
  rw [LinearMap.add_apply, Pi.add_apply]
  rw [Basis26.Source.thirdRowMap, eq29ClearedK3Map]
  unfold frequencyCombination
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [congrFun (hrow k) live, Pi.add_apply, smul_add]

end Grassmann.Pseudorandom
