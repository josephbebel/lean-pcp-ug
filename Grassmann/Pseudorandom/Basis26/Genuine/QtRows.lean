import Grassmann.Pseudorandom.Basis26.Genuine.PureLeftVanishing
import Grassmann.Pseudorandom.Basis26.Migrated.MatchedPQ
import Grassmann.Pseudorandom.Basis26.SelectedCorrection
import Grassmann.Pseudorandom.Basis26.QuotientRows

/-!
# The basis-(26) private `Qt` source rows

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A).

`Qt` is the block of static coordinates of `M₁` averaged in the bound on `Term₁` (the `t`-block
of Lemma 3.20 in the proof of Lemma 7.2): `r(1)∖r(3)`, `p_{Δ_[2:m]}`, `p_{Ω₁}`, `p_{Ω₂}`, `v` and
the GammaBar batch `u_{Γ̄}`. The *private `P`-static atoms* are the basis-(26) vectors at the
static `p` coordinates `p_{Δ_[2:m]}, p_{Ω₁}, p_{Ω₂}`, and `CoreP` is the axis of the matched `p`
variables of form (18).

The Term-1 argument of Lemma 7.2 needs the non-Gamma block of `M₁`'s selected `Qt` readout to
be invertible. Rows read off in form-(18) coordinates cannot supply this:
`FinePartition.SevenBlockData.a7PHeadCoordinateEquiv` is an isomorphism from the whole `CoreP`
`p`-axis onto the five fine blocks `delta0 ⊕ delta1 ⊕ deltaTail ⊕ omega1 ⊕ omega2`, whereas the
`Qt` family selects only `deltaTail ⊕ omega1 ⊕ omega2`. The block read off form-(18) `p` rows
(`m1QtSourceCoord`) is therefore a proper rectangular submatrix of an invertible matrix, with
the `delta0`/`delta1` part discarded, and is not invertible in general. For the same reason
`data.blockSplitEquiv` cannot help: it is a bijection of index types, built from the index types
`D.delta0`, `D.delta1` of the §5.5 Step-2 basis change and not from its basis `D.pBasis`, so it
cannot encode a change of basis.

So the selected rows are taken to be basis-(26) atoms. This file proves
`Basis26.NormalForm.exists_genuinePrivateQtSourceRow`: under
`hb : data.form18Basis = data.migratedForm18Basis` (`migratedForm18Basis` is basis (26)
reindexed by the form-(18) variable names; the record built in
`Grassmann.Pseudorandom.Basis26.Construction` satisfies `hb`), `M₁`'s physical `Qt` source rows
at the `Δ_[2:m]`/`Ω₁`/`Ω₂` roles are the basis-(26) private `P`-static atoms.

The `K1` half of the selected family consists of basis-(26) atoms as well. The form-(18) `p`
and `y` rows named by `blockSplitEquiv` are not those atoms: the basis-(26) coordinates of a
form-(18) `p` row (through `a7PHeadCoordinateEquiv`) are spread over all five fine blocks, and
the `y` atoms are `yCoordinateBasis` vectors, again a change of basis of the `y` axis. So a
family mixing basis-(26) `Qt` atoms with form-(18) `K1` rows need not satisfy the Kronecker law,
nor even be linearly independent. When the whole non-GammaBar family is a subfamily of one
basis, both follow from `Module.Basis.repr_self_apply` and injectivity of the index assignment.

The other ingredients of the basis-(26) first-row family `Basis26.RoutingData.firstSelectedFamily`
are `Basis26.Source.privatePStaticBasis_mem_firstRowSpace`,
`Basis26.Source.firstKernelStaticBasis_mem_firstRowSpace` and
`Basis26.Source.commonVStaticBasis_mem_firstRowSpace` (row-space membership of the atoms), the
vanishing lemmas of `Grassmann.Pseudorandom.Basis26.Genuine.PureLeftVanishing`, and the
triangular correction `selectedCorrection`, which produces the GammaBar row: that row is a
vector of the pure-left (`u`) coordinates in the final basis after §5.5 Step 3 (the split of
`A₁₁`), which `Basis26.ambientShear` moves off the pure-left axis,
so it is corrected against the selected atoms rather than used as it stands.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

/-- The private `Qt` prefix role that names a private `P`-static slot: the `Δ_[2:m]`, `Ω₁`, `Ω₂`
batches of the selected `Qt` prefix, reindexed from the basis-(26) source counts to the counts
stored in the record. -/
def Basis26.NormalForm.privateStaticQtRole
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKStaticPrivatePQIndex data.source.deltaTailCount
        data.source.omega1Count data.source.omega2Count →
      ((((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
          Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
        Fin data.HN.carriers.v)
  | Sum.inl (Sum.inl j) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Fin.cast data.countsMatch.deltaTail_eq.symm j))))
  | Sum.inl (Sum.inr j) =>
      Sum.inl (Sum.inl (Sum.inr
        (Fin.cast data.countsMatch.omega1_eq.symm j)))
  | Sum.inr j =>
      Sum.inl (Sum.inr (Fin.cast data.countsMatch.omega2_eq.symm j))

/-- The basis-(26) static atom selected by `privateStaticQtRole` is the private
`P`-static atom of the corresponding slot. -/
theorem Basis26.NormalForm.firstSelectedPrivateStaticIndex_privateStaticQtRole
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
      data.source.omega1Count data.source.omega2Count) :
    Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
        data.countsMatch.v_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq
        (data.privateStaticQtRole slot) =
      data.source.privatePStaticIndex A slot := by
  rcases slot with (j | j) | j <;>
    simp [Basis26.NormalForm.privateStaticQtRole,
      Basis26.firstSelectedPrivateStaticIndex,
      Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex]

/-- Under `hb : data.form18Basis = data.migratedForm18Basis`, `M₁`'s first row has, at each
private `P`-static slot, a source row `ρ slot` whose image `coeffMap 0 (Pi.single (ρ slot) 1)` is
the basis-(26) private `P`-static atom of that slot.

The witness is the physical `Qt` source row `m1FirstRowPhysicalQtSourceRow` at the
`Δ_[2:m]`/`Ω₁`/`Ω₂` prefix roles: under `hb` the form-(18) name `m1QtSourceCoord` is sent to the
basis-(26) selected static index (`form18ToBasis26Index_m1QtSourceCoord`).

The statement covers the private `P`-static slots (`DeltaTail`, `Omega1`, `Omega2`), the blocks
where form-(18) rows do not work; the `n2` and `v` slots are covered by the membership lemmas
of `Grassmann.Pseudorandom.Basis26.FirstRow.PrivateStaticAtoms`. -/
theorem Basis26.NormalForm.exists_genuinePrivateQtSourceRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    ∃ ρ : CleanKStaticPrivatePQIndex data.source.deltaTailCount
        data.source.omega1Count data.source.omega2Count → Fin i,
      ∀ slot,
        data.HN.coeffMap 0 (Pi.single (ρ slot) 1) =
          data.source.basis26StaticLiveOriginalAmbientBasis A hnormal
            data.hUsup (Sum.inl (data.source.privatePStaticIndex A slot)) := by
  refine ⟨fun slot => data.m1FirstRowPhysicalQtSourceRow
    (Sum.inl (data.privateStaticQtRole slot)), fun slot => ?_⟩
  -- The `FirstInputQtIndex` `match` is reduced inside a type-ascribed `have`; left in place it
  -- does not reduce (the motive blocks iota reduction) and blocks every rewrite.
  have hrow :
      data.HN.coeffMap 0
          (Pi.single (data.m1FirstRowPhysicalQtSourceRow
            (Sum.inl (data.privateStaticQtRole slot))) 1) =
        data.form18Basis
          (m1QtSourceCoord data.blockSplitEquiv
            (Sum.inl (data.privateStaticQtRole slot))) :=
    data.coeffMap_zero_single_m1FirstRowPhysicalQtSourceRow
      (Sum.inl (data.privateStaticQtRole slot))
  rw [hrow, hb, Basis26.NormalForm.migratedForm18Basis_apply,
    data.form18ToBasis26Index_m1QtSourceCoord,
    data.firstSelectedPrivateStaticIndex_privateStaticQtRole slot]

end Grassmann.Pseudorandom
