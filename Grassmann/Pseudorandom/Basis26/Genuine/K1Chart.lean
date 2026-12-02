import Grassmann.Pseudorandom.Basis26.Genuine.LiveComparison
import Grassmann.Pseudorandom.Basis26.Migrated.MatchedPQ
import Grassmann.Pseudorandom.Basis26.FirstRow.Normalization

/-!
# The basis-(26) `K1` chart of `M₁`'s first row

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A). It is used in the chart argument of Lemma 7.2.

Here the *live* coordinates of `M₁` are its `K₁` variables in the §7 split of (26), the ones on
which `λ₁` is Fourier-expanded; there are seven *cleared* `K₁` blocks (cleared: with the `σ(·)`
terms removed), `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}`. A *readout* reads
chosen coordinates of a vector in a given basis.

`Grassmann.Pseudorandom.Basis26.Genuine.LiveReadout` defines the basis-(26) live readout
`m1GenuineK1SourceMap` and factors the live coefficient map through it. The chart argument also
needs the row side: this readout is the plain `funLeft` reindex along the equation-(26)
rank-tail selector `termOneFirstRowK1SourceRow` (which assigns to each `K₁` slot one of the last
rows of `M₁`), at the source counts, i.e.
`m1GenuineK1SourceMap` is `Basis26.FirstRow.sourceMap data`
(`m1GenuineK1SourceMap_eq_sourceMap`).

This is the basis-(26) analogue of the form-(18) pair
`m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow` and `m1FirstRowK1SourceRow_apply`; it restates
the `Basis26.NormalForm` field `m1FirstRowK1SourceRowDisplay` for the basis-(26) family.

It is proved under the hypothesis `hb : data.form18Basis = data.migratedForm18Basis`, where
`migratedForm18Basis` is basis (26) reindexed by the form-(18) variable names; the record built
in `Grassmann.Pseudorandom.Basis26.Construction` satisfies it. Under this hypothesis the two
charts differ only by the index relabelling `form18ToBasis26Index`, not by the coordinate change
`basis26CoordinateChange`, which compares them under the different hypothesis
`hb : data.form18Basis = NormalForm.ambientBasis …`
(`Grassmann.Pseudorandom.Basis26.Genuine.LiveComparison`).

The three ingredients:

* `Basis26.NormalForm.m1GenuineLiveCoeffMap_migrated_apply`: under this `hb`, the basis-(26) live
  coordinate is the form-(18) coordinate at the transported index;
* `Basis26.NormalForm.liveIndexTransport_clearedK1Target`: the index transport maps the seven
  cleared `K1` targets to each other, along the count relabelling
  `Basis26.firstSelectedK1IndexEquiv`;
* `termOneFirstRowK1TailOffset_firstSelectedK1IndexEquiv`: that relabelling does not move the
  rank-tail offsets, so the `RoutingData` selector and the source-count selector are the same
  `Fin idx.1` row.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The equation-(26) rank-tail offset of a cleared `K1` slot is invariant under
the count relabelling `Basis26.firstSelectedK1IndexEquiv`. -/
theorem termOneFirstRowK1TailOffset_firstSelectedK1IndexEquiv
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1
      targetSigma1 targetSigma2 targetPhi5 targetPhi6 targetPsi7a
      targetD0Right targetDelta1 : ℕ}
    (hsigma1 : sigma1 = targetSigma1) (hsigma2 : sigma2 = targetSigma2)
    (hphi5 : phi5 = targetPhi5) (hphi6 : phi6 = targetPhi6)
    (hpsi7a : psi7a = targetPsi7a) (hd0Right : d0Right = targetD0Right)
    (hdelta1 : delta1 = targetDelta1)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    termOneFirstRowK1TailOffset
        (Basis26.firstSelectedK1IndexEquiv hsigma1 hsigma2 hphi5 hphi6 hpsi7a
          hd0Right hdelta1 k) =
      termOneFirstRowK1TailOffset k := by
  subst hsigma1; subst hsigma2; subst hphi5; subst hphi6; subst hpsi7a
  subst hd0Right; subst hdelta1
  rcases k with (((j | j) | j) | j) | ((j | j) | j) <;> rfl

/-- The basis-(26) live readout is a form-(18) coordinate: under
`hb : form18Basis = migratedForm18Basis`, the basis-(26) live coordinate map at index `k` equals
the form-(18) coordinate at the transported index. The two charts differ by the index
relabelling `form18ToBasis26Index`, with no coordinate change. -/
theorem Basis26.NormalForm.m1GenuineLiveCoeffMap_migrated_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (T : Fin i → F2) (c : data.source.simultaneousLiveIndex) :
    data.m1GenuineLiveCoeffMap T c =
      data.reprCoeffMap 0 T (data.form18ToBasis26Index.symm (Sum.inr c)) := by
  classical
  have hlive :
      data.m1GenuineLiveCoeffMap T c =
        data.basis26.repr (data.HN.coeffMap 0 T) (Sum.inr c) := by
    rw [Basis26.NormalForm.m1GenuineLiveCoeffMap, LinearMap.comp_apply,
      Basis26.Source.basis26LiveCoordinateMap]
    rfl
  have hright :
      data.reprCoeffMap 0 T (data.form18ToBasis26Index.symm (Sum.inr c)) =
        data.basis26.repr (data.HN.coeffMap 0 T) (Sum.inr c) := by
    rw [Basis26.NormalForm.reprCoeffMap, LinearMap.comp_apply,
      LinearEquiv.coe_coe, hb,
      Basis26.NormalForm.migratedForm18Basis_repr_apply,
      Equiv.apply_symm_apply]
  rw [hlive, hright]

/-- The basis-(26) `K1` chart: the basis-(26) `K1` source readout of `M₁`'s first row is the
`funLeft` reindex along the equation-(26) rank-tail selector at the source counts. Equivalently
`data.m1GenuineK1SourceMap = Basis26.FirstRow.sourceMap data`. -/
theorem Basis26.NormalForm.m1GenuineK1SourceMap_eq_funLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    data.m1GenuineK1SourceMap =
      LinearMap.funLeft F2 F2
        (termOneFirstRowK1SourceRow (Basis26.FirstRow.sourceRows_le_rank data)) := by
  classical
  refine LinearMap.ext fun T => funext fun k => ?_
  -- `e.symm k` is the index, at the `data.HN.carriers` counts, of the source-count `K1` slot `k`.
  set e := Basis26.firstSelectedK1IndexEquiv data.countsMatch.sigma1_eq
    data.countsMatch.sigma2_eq data.countsMatch.phi5_eq data.countsMatch.phi6_eq
    data.countsMatch.psi7a_eq data.countsMatch.d0Right_eq
    data.countsMatch.delta1_eq with he
  -- Step 1: the basis-(26) readout at `k` is the form-(18)-named readout at `e.symm k`.
  have htransport :
      data.liveIndexTransport
          (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) (e.symm k)) =
        eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
          (sigma4 := data.source.sharedA2.n4) k := by
    rw [data.liveIndexTransport_clearedK1Target (e.symm k), ← he,
      Equiv.apply_symm_apply]
  have hindex :
      data.form18ToBasis26Index.symm
          (Sum.inr (eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
            (sigma4 := data.source.sharedA2.n4) k)) =
        data.blockSplitEquiv.symm (Sum.inr
          (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) (e.symm k))) := by
    rw [← htransport, ← data.form18ToBasis26Index_symm_inr, Equiv.symm_apply_apply]
  have hgen :
      data.m1GenuineK1SourceMap T k =
        data.m1K1SourceMap T (e.symm k) := by
    rw [Basis26.NormalForm.m1GenuineK1SourceMap, LinearMap.comp_apply,
      LinearMap.funLeft_apply,
      data.m1GenuineLiveCoeffMap_migrated_apply hb T _, hindex,
      data.m1K1SourceMap_apply T (e.symm k)]
  -- Step 2: the form-(18) chart is `funLeft` along the `RoutingData` selector.
  have hrow :
      data.m1K1SourceMap T (e.symm k) = T (data.m1FirstRowK1SourceRow (e.symm k)) := by
    rw [data.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow, LinearMap.funLeft_apply]
  -- Step 3: the two selectors are the same source row.
  have hR :
      data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right + data.HN.carriers.psi7a +
          data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6 =
        data.source.sharedA2.n1 + data.source.sharedA2.n2 +
          data.source.a7ComplementCount + data.source.a7Rank +
          data.source.delta1Count + data.source.sharedA2.n5 +
          data.source.sharedA2.n6 := by
    rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma2_eq,
      data.countsMatch.d0Right_eq, data.countsMatch.psi7a_eq,
      data.countsMatch.delta1_eq, data.countsMatch.phi5_eq,
      data.countsMatch.phi6_eq]
  have hoffset :
      termOneFirstRowK1TailOffset (e.symm k) = termOneFirstRowK1TailOffset k := by
    have := termOneFirstRowK1TailOffset_firstSelectedK1IndexEquiv
      data.countsMatch.sigma1_eq data.countsMatch.sigma2_eq
      data.countsMatch.phi5_eq data.countsMatch.phi6_eq
      data.countsMatch.psi7a_eq data.countsMatch.d0Right_eq
      data.countsMatch.delta1_eq (e.symm k)
    rw [← he, Equiv.apply_symm_apply] at this
    exact this.symm
  have hsel :
      data.m1FirstRowK1SourceRow (e.symm k) =
        termOneFirstRowK1SourceRow (Basis26.FirstRow.sourceRows_le_rank data) k := by
    apply Fin.ext
    rw [data.m1FirstRowK1SourceRow_apply (e.symm k),
      termOneFirstRowK1SourceRow_val, hoffset, hR]
  rw [hgen, hrow, hsel, LinearMap.funLeft_apply]

/-- The basis-(26) `K1` chart, in the form the Lemma 7.2 chart argument uses:
the basis-(26) source readout is `Basis26.FirstRow.sourceMap`. -/
theorem Basis26.NormalForm.m1GenuineK1SourceMap_eq_sourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    data.m1GenuineK1SourceMap = Basis26.FirstRow.sourceMap data :=
  data.m1GenuineK1SourceMap_eq_funLeft hb

end Grassmann.Pseudorandom
