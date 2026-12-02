import Grassmann.Pseudorandom.Basis26.SecondRow.K2Range

/-!
# Second-row `K₂` factorization

In §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), `K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})` are the variables on which
the second factor `λ₂` is Fourier-expanded; the *live* coordinates of basis (26) are the
variables of all the `K_s`, the *static* ones are held fixed. This file shows that the live
coordinates of a vector of `rowspan(M₂)` are determined by its seven `K₂` coordinate families
(`Z1 = z_{Ψ₁}`, `Z3`, `Z5`, `Q0 = q_{Δ₀'}`, `Z0 = z_{Ψ₇a}`, `Q0'' = q_{Δ₀''}`, `Q1 = q_{Δ₁}`):
the live-coordinate map equals the embedding `eq29ClearedK2Map` applied after reading off the
`K₂` coordinates. This is the `M₂` line `M₂x = g, r(2), v, q, w, z` of (26) as used in (29).
The file proves the factorization for the second row space
(`Basis26.Source.basis26SecondRowLiveMap_factorization`) and for the second coefficient map
(`Basis26.NormalForm.secondRowLiveCoordinates_factorization`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `K₂` coordinates of a vector indexed by the simultaneous live coordinates: its values at
the live coordinates `eq29ClearedK2Target k`. -/
noncomputable def Basis26.Source.secondRowK2Readback
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (source.simultaneousLiveIndex → F2) →ₗ[F2]
      (Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
        source.sharedA2.n5 source.a7Rank source.a7ComplementCount
        source.delta1Count → F2) :=
  LinearMap.funLeft F2 F2
    (eq29ClearedK2Target
      (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
      (phi6 := source.sharedA2.n6))

/-- Second-row factorization of equation (26): the live-coordinate map of `rowspan(M₂)` equals
`eq29ClearedK2Map` composed with its `K₂` coordinates. -/
theorem Basis26.Source.basis26SecondRowLiveMap_factorization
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
    source.basis26SecondRowLiveMap A hnormal hUsup =
      (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count).comp
        (source.secondRowK2Readback.comp
          (source.basis26SecondRowLiveMap A hnormal hUsup)) := by
  classical
  apply LinearMap.ext
  intro x
  have hx : source.basis26SecondRowLiveMap A hnormal hUsup x ∈
      LinearMap.range
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) := by
    rw [← source.basis26SecondRowLiveMap_range A hnormal hUsup]
    exact LinearMap.mem_range_self _ x
  obtain ⟨w, hw⟩ := hx
  have hread :
      source.secondRowK2Readback
          (source.basis26SecondRowLiveMap A hnormal hUsup x) = w := by
    ext k
    rw [← hw]
    change eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count w
          (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) k) = w k
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK2Map_target]
  simp only [LinearMap.comp_apply, hread]
  exact hw.symm

/-- The live basis-(26) coordinates of the second coefficient map `data.HN.coeffMap 1`, viewed
as a map into the second rowspace. -/
noncomputable def Basis26.NormalForm.secondRowLiveCoordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin i → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2) :=
  (data.source.basis26SecondRowLiveMap A hnormal data.hUsup).comp
    ((data.HN.coeffMap 1).codRestrict
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace
      (Basis26.secondCoeff_mem_rowSpace A data))

/-- The `K₂` coordinates of the second coefficient map in basis (26). -/
noncomputable def Basis26.NormalForm.secondRowK2Coordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin i → F2) →ₗ[F2]
      (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count → F2) :=
  data.source.secondRowK2Readback.comp (data.secondRowLiveCoordinates hnormal)

/-- Equation (26) for the second coefficient map: its live coordinates equal
`eq29ClearedK2Map` applied to its `K₂` coordinates. -/
theorem Basis26.NormalForm.secondRowLiveCoordinates_factorization
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.secondRowLiveCoordinates hnormal =
      (eq29ClearedK2Map data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count).comp (data.secondRowK2Coordinates hnormal) := by
  apply LinearMap.ext
  intro x
  change data.source.basis26SecondRowLiveMap A hnormal data.hUsup _ = _
  exact LinearMap.congr_fun
    (data.source.basis26SecondRowLiveMap_factorization A hnormal data.hUsup) _

end Grassmann.Pseudorandom
