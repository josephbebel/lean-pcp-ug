import Grassmann.Pseudorandom.Basis26.NormalForm

/-!
# The block-respecting ambient index transport

Part of the construction of the basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5. This file builds the index
equivalence that maps basis (26) onto the form-(18) named-variable index of
`Basis26.NormalForm`, so that basis (26) can serve as the ambient coordinate system while the
form-(18) names of the coordinates are kept:

```text
e : data.form18BasisIndex ≃ data.source.simultaneousSplitIndex A
```

It is `data.blockSplitEquiv` followed by a transport of the block counts of the normal form
(`data.HN.carriers.*`, the §5.5 block sizes) to the counts of the basis-(26) source
(`data.source.*`), which `data.countsMatch` supplies. The resulting basis is
`Basis26.NormalForm.migratedForm18Basis`.

## The transport keeps `blockSplitEquiv`

Nothing in `Basis26.NormalForm` ties `form18Basis` to `blockSplitEquiv`, so the transport is
taken as `e := data.blockSplitEquiv.trans data.splitIndexTransport` with `blockSplitEquiv` left
as it is. The routing fields (`m1Routing`, `m1LiveSupport`, `m3LiveSupport`, `sourceP*_isM1`,
`namedAmbientEquiv_eq`) are then unaffected: `Eq29.sourceIsM1`, `Eq29.sourceIsM3` and
`Eq29.liveIsM3` are `Sum.elim` predicates on the index type alone, referring to no basis, and
`namedAmbientEquiv_eq` relates two `Equiv`s.

## The `Gamma`/`GammaBar` split differs between the two systems

Here `Gamma` (`Γ`) indexes the `u` pivots of the family `A₁₂ = {u_i + σ(v,w) | i ∈ Γ}` and
`GammaBar` (`Γ̄`) the remaining `u` variables. §5.5 Step 3 moves part of `Span(A₁₁)`, for
`A₁₁ = {q_j + σ(v,u) | j ∈ Ω₂}`, into `A₁₂`, replacing `Γ` by `Γ ∪ Γ̄₀`. The transport is a
plain count congruence on every named block except this pure-left pair. There the two systems
disagree:

* `data.countsMatch.gamma_eq` sets the normal form's `gamma` to
  `FinePartition.A11.FinalPureLeftBasis.finalGammaCount`, the final `Γ` count after Step 3,
  which is `fourthGamma + absorbedCount`;
* `Basis26.Source.simultaneousStaticIndex` uses `FinePartition.FourthRowRank.fourthGamma` and
  `fourthGammaBar`, the split of (19) before Step 3.

So the two indices are equinumerous only after `Gamma` and `GammaBar` are combined; blockwise
they differ by `absorbedCount = |Γ̄₀|`, the number of `A₁₁` directions absorbed into `A₁₂`. The
rebalancing used here is not an arbitrary cardinality bijection: it is the composite of the
Step-3 index equivalence `FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericIndexEquiv`
with the split `FinePartition.FourthRowRank.fourthGammaSplitEquiv` of the `u` index by the `A₁₂`
pivots of (19), both through the shared pure-left coordinate index
`NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A`.

Consequently the transport respects every named block used by the five `form18Basis.repr`
fields of `Basis26.NormalForm`, and on the pure-left pair it is the paper's Step-3 basis change.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Replace the `Gamma`/`GammaBar` split of a static index `CleanKAmbientStaticIndex` (the
coordinates held fixed in §7) by another split of the same pure-left total, given an equivalence
of the two pure-left pairs.  The two blocks are adjacent in `CleanKAmbientStaticIndex`, so this
is a pair of `Equiv.sumAssoc` moves around `e`. -/
def cleanKAmbientStaticIndexPureLeftCongr
    (g rRows v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar') :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b ≃
      CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma' gammaBar'
        w psi7b :=
  let Z : Type :=
    ((((Fin g ⊕ Fin rRows) ⊕ Fin v) ⊕ TwiceIndex deltaTail) ⊕
      TwiceIndex omega1) ⊕ TwiceIndex omega2
  Equiv.sumCongr
    (Equiv.sumCongr
      ((Equiv.sumAssoc Z (Fin gamma) (Fin gammaBar)).trans
        ((Equiv.sumCongr (Equiv.refl Z) e).trans
          (Equiv.sumAssoc Z (Fin gamma') (Fin gammaBar')).symm))
      (Equiv.refl (Fin w)))
    (Equiv.refl (Fin psi7b))

/-- The pure-left rebalancing. The normal form's final (after Step 3) `Gamma ⊕ GammaBar` pair and
the basis-(26) source's initial `fourthGamma ⊕ fourthGammaBar` pair (the `A₁₂` pivots of (19)
and the rest) are two splits of the same pure-left coordinate index, so they are equivalent even
though the individual counts differ by `absorbedCount`. -/
noncomputable def Basis26.NormalForm.pureLeftIndexTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin data.HN.carriers.gamma ⊕ Fin data.HN.carriers.gammaBar) ≃
      (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) :=
  (Equiv.sumCongr (finCongr data.countsMatch.gamma_eq)
      (finCongr data.countsMatch.gammaBar_eq)).trans
    ((FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericIndexEquiv A
        data.source.finePartition).symm.trans
      (FinePartition.FourthRowRank.fourthGammaSplitEquiv A data.hPairDis))

/-- The static half of the ambient index transport, from the normal form's counts to the source
counts: a count congruence on `g, r, v, ΔTail, Ω₁, Ω₂, w, ψ₇b`, and the Step-3 (`A₁₁`/`A₁₂`)
rebalancing on the pure-left pair. -/
noncomputable def Basis26.NormalForm.staticIndexTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b ≃
      data.source.simultaneousStaticIndex A :=
  (cleanKAmbientStaticIndexPureLeftCongr data.HN.carriers.g
      data.HN.carriers.rRows data.HN.carriers.v data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
      data.HN.carriers.gammaBar
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      data.HN.carriers.w data.HN.carriers.psi7b
      data.pureLeftIndexTransport).trans
    (Equiv.cast (by
      rw [data.countsMatch.g_eq, data.countsMatch.rRows_eq,
        data.countsMatch.v_eq, data.countsMatch.deltaTail_eq,
        data.countsMatch.omega1_eq, data.countsMatch.omega2_eq,
        data.countsMatch.w_eq, data.countsMatch.psi7b_eq]))

/-- The live half of the ambient index transport, from the normal form's counts to the source
counts: a count congruence, since Step 3 does not change the live blocks. -/
noncomputable def Basis26.NormalForm.liveIndexTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 ≃
      data.source.simultaneousLiveIndex :=
  Equiv.cast (by
    rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma2_eq,
      data.countsMatch.sigma3_eq, data.countsMatch.sigma4_eq,
      data.countsMatch.phi5_eq, data.countsMatch.phi6_eq,
      data.countsMatch.psi7a_eq, data.countsMatch.d0Right_eq,
      data.countsMatch.delta1_eq])

/-- The full ambient index transport, from the §7 static/live split index
`CleanKAmbientSplitIndex` at the normal form's counts to the basis-(26) static/live index at the
source counts. -/
noncomputable def Basis26.NormalForm.splitIndexTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 ≃
      data.source.simultaneousSplitIndex A :=
  Equiv.sumCongr data.staticIndexTransport data.liveIndexTransport

/-- The form-(18) named-variable index of `data.form18Basis` transported onto the
basis-(26) static/live index of `data.basis26`, block by block (on the pure-left pair
via the Step-3 rebalancing).  It is built from `data.blockSplitEquiv` without
changing it, so the routing fields of the normal form are unaffected. -/
noncomputable def Basis26.NormalForm.form18ToBasis26Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.form18BasisIndex ≃ data.source.simultaneousSplitIndex A :=
  data.blockSplitEquiv.trans data.splitIndexTransport

/-- The transport sends a `blockSplitEquiv`-named live coordinate to the
corresponding basis-(26) live coordinate.  This is the shape in which every
form-(18)-phrased live statement is read in basis (26). -/
@[simp] theorem Basis26.NormalForm.form18ToBasis26Index_symm_inr
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (c : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    data.form18ToBasis26Index (data.blockSplitEquiv.symm (Sum.inr c)) =
      Sum.inr (data.liveIndexTransport c) := by
  simp [Basis26.NormalForm.form18ToBasis26Index,
    Basis26.NormalForm.splitIndexTransport]

/-- The static counterpart of `form18ToBasis26Index_symm_inr`. -/
@[simp] theorem Basis26.NormalForm.form18ToBasis26Index_symm_inl
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b) :
    data.form18ToBasis26Index (data.blockSplitEquiv.symm (Sum.inl c)) =
      Sum.inl (data.staticIndexTransport c) := by
  simp [Basis26.NormalForm.form18ToBasis26Index,
    Basis26.NormalForm.splitIndexTransport]

/-- Basis (26) carried on the form-(18) named-variable index.  With this basis as
`Basis26.NormalForm.form18Basis` (in place of `NormalForm.ambientBasis`), every
statement phrased through `form18Basis.repr` at a `blockSplitEquiv`-named coordinate
reads a basis-(26) coordinate, while the index types, the routing fields and
`blockSplitEquiv` itself are unchanged. -/
noncomputable def Basis26.NormalForm.migratedForm18Basis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Module.Basis data.form18BasisIndex F2
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  data.basis26.reindex data.form18ToBasis26Index.symm

/-- Reading the transported basis at a named coordinate is reading basis (26) at
the transported coordinate. -/
theorem Basis26.NormalForm.migratedForm18Basis_repr_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (j : data.form18BasisIndex) :
    data.migratedForm18Basis.repr x j =
      data.basis26.repr x (data.form18ToBasis26Index j) := by
  simp [Basis26.NormalForm.migratedForm18Basis]

end Grassmann.Pseudorandom
