import Grassmann.Pseudorandom.Basis26.FirstRowSupport.K1Support
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.Basic

/-!
# The basis-(26) live readout of `M₁`'s first row

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A).

The *live* coordinates of `M₁` are its `K₁` variables in the §7 split of (26), on which `λ₁` is
Fourier-expanded; the seven *cleared* `K₁` targets are the live slots of
`p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` (cleared: with the `σ(·)` terms
removed).

`Basis26.NormalForm.m1LiveCoeffMap` and `Basis26.NormalForm.m1K1SourceMap` read the form-(18)
representation of `coeffMap 0` at the live coordinate named by `blockSplitEquiv.symm (Sum.inr ·)`.
When the selected family (the rows of `M₁` chosen for the Lemma 7.2 chart,
`Basis26.RoutingData.firstSelectedFamily`) is the basis-(26) family, those form-(18)
coordinates are not controlled, and the single-row law `m1K1SourceMap = funLeft ρ` need not hold.

This file defines the basis-(26) counterparts:

* `m1GenuineLiveCoeffMap`: the live block of `data.basis26.repr (coeffMap 0 T)`;
* `m1GenuineK1SourceMap`: its restriction to the seven cleared `K1` targets;
* `m1GenuineLiveCoeffMap_eq_K1Map_comp`: the basis-(26) analogue of
  `m1LiveCoeffMap_eq_K1Map_comp`.

Everything is stated at the source counts (`data.source.simultaneousLiveIndex`), so no
relabelling of counts is involved; the mathematical content is the support theorem
`Basis26.Source.basis26FirstRowLiveMap_range_le`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The basis-(26) live readout of the first-row coefficient map: the live coordinates of
`coeffMap 0 T` in basis (26). -/
noncomputable def Basis26.NormalForm.m1GenuineLiveCoeffMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2) :=
  (data.source.basis26LiveCoordinateMap A data.hnormal data.hUsup).comp
    (data.HN.coeffMap 0)

/-- The basis-(26) `K1` source readout of the first-row coefficient
map: the live readout restricted to the seven cleared `K1` target slots. -/
noncomputable def Basis26.NormalForm.m1GenuineK1SourceMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → F2) :=
  (LinearMap.funLeft F2 F2
    (fun k => eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
      (sigma4 := data.source.sharedA2.n4) k)).comp data.m1GenuineLiveCoeffMap

/-- The basis-(26) live readout of `M₁`'s first row factors through the seven cleared `K1`
source blocks, via `eq29ClearedK1Map`. This is the basis-(26) analogue of
`m1LiveCoeffMap_eq_K1Map_comp`, and holds when the selected family is the basis-(26) family. -/
theorem Basis26.NormalForm.m1GenuineLiveCoeffMap_eq_K1Map_comp
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.m1GenuineLiveCoeffMap =
      (eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count).comp data.m1GenuineK1SourceMap := by
  classical
  have hon : ∀ (w : Eq29.ClearedK1Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count → F2)
      (k0 : Eq29.ClearedK1Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count),
      eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count w
          (eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
            (sigma4 := data.source.sharedA2.n4) k0) = w k0 := by
    intro w k0
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK1Map_target]
  have hoff : ∀ (w : Eq29.ClearedK1Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count → F2)
      (c : data.source.simultaneousLiveIndex),
      (∀ k0, eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
        (sigma4 := data.source.sharedA2.n4) k0 ≠ c) →
      eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count w c = 0 := by
    intro w c hc
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
        data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count w c hc]
  refine LinearMap.ext fun T => funext fun c => ?_
  have hmem :
      data.m1GenuineLiveCoeffMap T ∈
        LinearMap.range
          (eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) := by
    refine data.source.basis26FirstRowLiveMap_range_le A data.hnormal
      data.hUsup ?_
    exact ⟨⟨data.HN.coeffMap 0 T,
      Basis26.firstCoeff_mem_rowSpace A data T⟩, rfl⟩
  rw [LinearMap.comp_apply]
  by_cases hc : ∃ k0, eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
      (sigma4 := data.source.sharedA2.n4) k0 = c
  · obtain ⟨k0, rfl⟩ := hc
    rw [hon (data.m1GenuineK1SourceMap T) k0]
    rfl
  · rw [hoff (data.m1GenuineK1SourceMap T) c (fun k0 h => hc ⟨k0, h⟩)]
    exact (mem_range_eq29ClearedK1Map_iff _).mp hmem c (fun k0 h => hc ⟨k0, h⟩)

end Grassmann.Pseudorandom
