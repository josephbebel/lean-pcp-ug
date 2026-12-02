import Grassmann.Pseudorandom.Basis26.Migrated.Support
import Grassmann.Pseudorandom.Basis26.FirstRow.Space
import Grassmann.Pseudorandom.Basis26.Slot.M1Transport
import Grassmann.Pseudorandom.Basis26.Routing.M1Residual

/-!
# Index containment for the first-row display

Part of the construction of basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). A *slot* is one position of the clean-`K`
split index `CleanKAmbientSplitIndex`, the basis-(26) index split into *static* coordinates
(held fixed in §7) and *live* coordinates (the variables of the `K₁ … K₄` expansion, with the
`σ(·)` shifts cleared); an `M₁` slot is one that `M₁` reads in (26), and `M1Block` is the set of
form-(18) indices of the variables of `M₁`. With
`σ := Basis26.Source.simultaneousStaticLiveEquiv` and
`e := Basis26.NormalForm.form18ToBasis26Index`, this file proves the index containment
`σ '' (data.blockTransport M1Block) ⊆ e '' M1Block`, and from it that the basis
`migratedForm18Basis` represents every vector supported on the `M₁` block of the ambient basis
by a vector supported on the `M₁` block
(`Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M1'`).

Since `e = data.blockSplitEquiv ≫ data.splitIndexTransport` and `blockSplitEquiv` is a field of
the normal form rather than a function of `σ`, the containment splits into two statements:

* the renaming statement (`Basis26.NormalForm.m1_semanticTargetsAreM1`, the record field
  `firstRowSemanticTargetsAreM1`): every slot of the equation-(26) first-row display lies in
  `e '' M1Block`;
* the coordinate statement (`Basis26.NormalForm.m1_blockTransport_subset_slots`): the
  coordinate transport `σ ∘ blockTransport` maps `M1Block` into those slots. It is proved from
  the slot predicate, the count transport and the equation-(29) routing table.

The first-row display consists of the static slots `g, r, v, p_Δtail, p_Ω₁, p_Ω₂, u_Γ, u_Γ̄`
and the live slots `p_Δ₀', p_Δ₀'', p_Δ₁, y_Σ₁, y_Σ₂, y_Φ₅, y_Φ₆`.
`Basis26.NormalForm.m1_indexContainment_of` combines the two statements.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The index type of the equation-(26) `M₁` first-row display of a normal form, at the counts
of the normal form's own block sizes (`data.HN.carriers`). Its rows are exactly the `M₁` slots
of the clean-`K` split index. -/
abbrev Basis26.NormalForm.M1RowIndex (data : Basis26.NormalForm A) : Type :=
  FirstInputRowsIndex data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.phi5
    data.HN.carriers.phi6

/-- The clean-`K` slot named by each `M₁` display row. -/
def Basis26.NormalForm.m1CleanKTarget (data : Basis26.NormalForm A)
    (row : data.M1RowIndex) :
    CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 :=
  firstInputRowCleanKTarget data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 row

/-- The set of equation-(26) `M₁` slots of the basis-(26) static/live index: the
`splitIndexTransport`-image of the `M₁` first-row display. -/
def Basis26.NormalForm.m1SourceSlots (data : Basis26.NormalForm A) :
    Set (data.source.simultaneousSplitIndex A) :=
  data.splitIndexTransport '' Set.range data.m1CleanKTarget

/-- The renaming statement: if every `M₁` display row, pulled back by `blockSplitEquiv`, is an
`M₁` source index (`hSem`), then `m1SourceSlots ⊆ e '' M1Block`. -/
theorem Basis26.NormalForm.m1SourceSlots_subset_image
    (data : Basis26.NormalForm A)
    (hSem : ∀ row : data.M1RowIndex,
      Eq29.sourceIsM1 A data.U
        (data.blockSplitEquiv.symm (data.m1CleanKTarget row))) :
    data.m1SourceSlots ⊆ data.form18ToBasis26Index '' data.M1Block := by
  rintro s ⟨c, ⟨row, rfl⟩, rfl⟩
  refine ⟨data.blockSplitEquiv.symm (data.m1CleanKTarget row), hSem row, ?_⟩
  rw [Basis26.NormalForm.form18ToBasis26Index, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- The index containment `σ '' (blockTransport M1Block) ⊆ e '' M1Block` for `M₁`, from the
renaming statement `hSem` and the coordinate statement `hRange`. The hypothesis `hRange`
involves only `σ`, the five-factor block transport and the count transport. -/
theorem Basis26.NormalForm.m1_indexContainment_of
    (data : Basis26.NormalForm A)
    (hSem : ∀ row : data.M1RowIndex,
      Eq29.sourceIsM1 A data.U
        (data.blockSplitEquiv.symm (data.m1CleanKTarget row)))
    (hRange :
      (data.source.simultaneousStaticLiveEquiv A) ''
          data.blockTransport data.M1Block ⊆ data.m1SourceSlots) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M1Block ⊆
      data.form18ToBasis26Index '' data.M1Block :=
  hRange.trans (data.m1SourceSlots_subset_image hSem)

/-- The renaming statement for `M₁`: every `M₁` display row, pulled back by `blockSplitEquiv`, is
an `M₁` source index (`Eq29.sourceIsM1`).

This is the record field `firstRowSemanticTargetsAreM1`, obtained from
`Basis26.RoutingData.firstRowSemanticTargetsAreM1`; the §5.5 construction proves it for the
block renaming that `Basis26.exists_normalForm` installs as `blockSplitEquiv`. -/
theorem Basis26.NormalForm.m1_semanticTargetsAreM1 (data : Basis26.NormalForm A) :
    ∀ row : data.M1RowIndex,
      Eq29.sourceIsM1 A data.U
        (data.blockSplitEquiv.symm (data.m1CleanKTarget row)) :=
  data.firstRowSemanticTargetsAreM1

/-- The `y` family of the Lemma A.2 index lies in the `M₁` part of the `A, Y, Z` index: each of
its four sub-blocks lands in `Y1, Y2, Y5, Y6`, the `y`-half of the `K₁` live block, and never in
the `z₇ = z_{Ψ₇}` tail. The proof is a case split in which each case holds by definition.

(A priori this needs checking, since `CleanKAYZCopiesIndex` gives `Σ₁` three copies `a₁, y₁, z₁`,
not all of which are `K₁` slots.) -/
theorem FinePartition.SevenBlockData.a2YFamily_subset_cleanKAYZIsM1
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    S.a2YFamily A ⊆
      (Set.ofPred <| Sum.elim (· ∈ cleanKAYZIsM1 S.n1 S.n2 S.n3 S.n4 S.n5 S.n6)
        (fun _ : Fin S.n7 => False)) := by
  rintro c ⟨k, rfl⟩
  rcases k with ((k | k) | k) | k <;> trivial

/-- `Eq29.routedResidualIsM1_staticPqAyzSwap_mem` at the source counts of a normal form: a
routed residual source index in `Eq29.routedResidualIsM1` lands in `sourceCleanKIsM1`. It is
used for each `P`-side case of the routing table. -/
theorem Basis26.NormalForm.routedResidualIsM1_mem (data : Basis26.NormalForm A)
    (y : Eq29.RoutedResidualSourceIndex
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
      data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count
      data.source.deltaTailCount data.source.omega1Count
      data.source.omega2Count)
    (hy : y ∈ Eq29.routedResidualIsM1
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
      data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count
      data.source.deltaTailCount data.source.omega1Count
      data.source.omega2Count) :
    Eq29.staticPqAyzSwap
        (CleanKAmbientStaticIndex
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
            0 + 0 + 0)
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount)
        (CleanKPQCopiesIndex data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count)
        (CleanKAYZCopiesIndex data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6)
        (Sum.inl (Eq29.routedResidualAtomEquiv
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count data.source.deltaTailCount
          data.source.omega1Count data.source.omega2Count y)) ∈
      data.sourceCleanKIsM1 :=
  Eq29.routedResidualIsM1_staticPqAyzSwap_mem
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    y hy

/-- The coordinate statement at the source counts: `σ` maps the block transport of `M1Block`
into the intrinsic `M₁` slot set `sourceCleanKIsM1`.

The proof is a case analysis on the index
`((fullA7SimultaneousCoefficientIndex ⊕ Fin firstThreeInt) ⊕ Fin fourwiseInt)`:

* `Sum.inr` (fourwise kernel `g`) → static `g` slot. In `M₁`.
* `Sum.inl (Sum.inr _)` (first-three kernel, the `r` rows) → static `r` slot. In `M₁`.
* core `v` → static `v` slot. In `M₁`.
* the `P` side (`p_{Δ₀}` split, the fine non-`Δ` `p` tail, and the pure-left `u`) is sent by
  `Basis26.Source.simultaneousPRoutingEquiv` into the `P` side of
  `Eq29.RoutedResidualSourceIndex`, which `Eq29.routedResidualAtomEquiv` maps into
  `{P0, P0'', P1}` (live) and `{p_{Δtail}, p_{Ω₁}, p_{Ω₂}, u_Γ, u_Γ̄}` (static). All eight are
  `M₁` slots, so it suffices that the index stays on the `P` side. In particular no case split
  on `Eq29.ResidualSplits.pureLeftGammaSplit` is needed, since `Eq29.routedResidualIsM1` holds
  on the whole `P` copy.
* the `Q` side, the pure-right `w`, the `z₇` block and the `q`-copy `Δ₀` refinement (the Step 2
  change of `p_{Δ₀}` repeated on `q_{Δ₀}`) do not occur, because `q, w, z ∉ M1Block` and every
  factor of the block transport preserves the variable families.
* the `A, Y, Z` case: the `y` family of the Lemma A.2 index lands in `Y1, Y2, Y5, Y6`
  (`FinePartition.SevenBlockData.a2YFamily_subset_cleanKAYZIsM1`). The `a` family lands on
  `A1..A4` and the `z` family on `Z1, Z3, Z5` and `z₇`, none of which is an `M₁` slot; since
  `a, z ∉ M1Block`, they do not occur.

`Basis26.NormalForm.sourceCleanKIsM1_subset_m1SourceSlots` then identifies `sourceCleanKIsM1`
with the display slots. -/
theorem Basis26.NormalForm.m1_blockTransport_subset_sourceSlots
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M1Block ⊆ data.sourceCleanKIsM1 := by
  -- TR18-006 §5.5 Step 1's `p` clause writes `p ↦ p + σ(u)`, and eq. (26) puts
  -- both `p` and `u` in `M₁`, so the `p` transport is the identity on the `M₁`
  -- block.
  have hstepP :
      FinePartition.Step1.step1PBlockTransport (U := data.U) A
          {j | Sum.inl (Sum.inl j) ∈ data.M1Block} ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M1Block} := by
    rw [FinePartition.Step1.step1PBlockTransport_eq_self_of_closed]
    intro _
    rintro _ ⟨u, rfl⟩
    change True
    trivial
  have hstepY :
      FinePartition.Step1.step1YBlockTransport (U := data.U) A
          (FinePartition.Step1.step1PBlockTransport (U := data.U) A
            {j | Sum.inl (Sum.inl j) ∈ data.M1Block}) ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M1Block} := by
    rintro j (hj | ⟨-, p, rfl⟩)
    · exact hstepP hj
    · change True
      trivial
  -- TR18-006 §5.5 Step 1's `z` clause writes `z ↦ z + σ(q)`, but `M₁` carries
  -- no `z` variable (`coreTailFullVariableIsFirstRow` is `False` on the `z`
  -- block), so the `z` transport is the identity on the `M₁` block.
  have hstep :
      FinePartition.Step1.step1ZBlockTransport (U := data.U) A
          (FinePartition.Step1.step1YBlockTransport (U := data.U) A
            (FinePartition.Step1.step1PBlockTransport (U := data.U) A
              {j | Sum.inl (Sum.inl j) ∈ data.M1Block})) ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M1Block} := by
    rintro j (hj | ⟨⟨z, hz⟩, -⟩)
    · exact hstepY hj
    · exact absurd (hstepY hz) (fun h => h)
  rintro s ⟨c, hc, rfl⟩
  rcases c with (((((vv | ((pTail | pl) | (qTail | pr))) | ayz) | q0) |
      (z7 | p0)) | rker) | gker
  · exact trivial -- v
  · rcases pTail with ((d1 | dt) | o1) | o2 <;> exact trivial
  · -- the pure-left `u` case: `Γ` and `Γ̄` are both `M₁` slots, so staying on the `P` side
    -- is enough
    exact data.routedResidualIsM1_mem
      (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr
        (Eq29.ResidualSplits.pureLeftGammaSplit A
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGamma_add_fourthGammaBar A
            data.hPairDis) pl)))))) trivial
  · -- the `q` tail: the whole `q`-copy fine-matched family is empty in the
    -- transported block, because `q ∉ M1Block`
    rcases qTail with ((d1 | dt) | o1) | o2 <;>
      · obtain ⟨x, hx⟩ := hc
        exact (hstep hx).elim
  · exact (hstep hc).elim -- pr
  · -- the `A,Y,Z` case: the `a` and `z` families never enter `M1Block`, so
    -- the block can only meet the `y` family, which lands on `Y1,Y2,Y5,Y6`
    rcases hc with ⟨ha, -⟩ | ⟨-, hY⟩ | ⟨hz, -⟩
    · exact ha.elim fun _ hj => (hstep hj).elim
    · exact data.source.sharedA2.a2YFamily_subset_cleanKAYZIsM1 hY
    · exact hz.elim fun _ hj => (hstep hj).elim
  · -- the `q`-copy `Δ₀` refinement: same emptiness, one level deeper
    obtain ⟨x, hx⟩ := hc
    obtain ⟨y, hy⟩ := hx
    exact (hstep hy).elim
  · -- the `z₇` block: the `y` family of the Lemma A.2 displayed index never touches
    -- the `z₇` tail, so the transported block misses it entirely
    obtain ⟨k, hk⟩ := hc
    rcases hk with ⟨ha, -⟩ | ⟨-, hY⟩ | ⟨hz, -⟩
    · exact ha.elim fun _ hj => (hstep hj).elim
    · exact False.elim (data.source.sharedA2.a2YFamily_subset_cleanKAYZIsM1 hY)
    · exact hz.elim fun _ hj => (hstep hj).elim
  · rcases p0 with rng | cmp <;> exact trivial
  · exact trivial -- r rows
  · exact trivial -- g

/-- The intrinsic `M₁` slot set at the source counts, `sourceCleanKIsM1`, is contained in the
`splitIndexTransport`-image of the equation-(26) first-row display, `data.m1SourceSlots`. -/
theorem Basis26.NormalForm.sourceCleanKIsM1_subset_m1SourceSlots
    (data : Basis26.NormalForm A) :
    data.sourceCleanKIsM1 ⊆ data.m1SourceSlots :=
  data.cleanKSplitIsM1_source_subset_image.trans
    (Set.image_mono
      (cleanKSplitIsM1_subset_range_firstInputRowCleanKTarget
        data.HN.carriers.g data.HN.carriers.rRows data.HN.carriers.v
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma
        data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.psi7b
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1))

/-- The coordinate statement for `M₁`: `σ` maps the block transport of `M1Block` into the
display slots `data.m1SourceSlots`. -/
theorem Basis26.NormalForm.m1_blockTransport_subset_slots
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M1Block ⊆ data.m1SourceSlots :=
  data.m1_blockTransport_subset_sourceSlots.trans
    data.sourceCleanKIsM1_subset_m1SourceSlots

/-- The basis-(26) analogue of `Basis26.firstCoeff_support_subset`, assuming the renaming
statement `hSem` and the coordinate statement `hRange`: if `y` is supported on `M1Block` in the
ambient basis, then its `migratedForm18Basis` representation is supported on `M1Block`. -/
theorem Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M1
    (data : Basis26.NormalForm A)
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        y).support ⊆ data.M1Block)
    (hSem : ∀ row : data.M1RowIndex,
      Eq29.sourceIsM1 A data.U
        (data.blockSplitEquiv.symm (data.m1CleanKTarget row)))
    (hRange :
      (data.source.simultaneousStaticLiveEquiv A) ''
          data.blockTransport data.M1Block ⊆ data.m1SourceSlots) :
    ↑(data.migratedForm18Basis.repr y).support ⊆ data.M1Block :=
  data.migratedForm18Basis_repr_support_subset y data.M1Block hy
    (data.m1_indexContainment_of hSem hRange)

/-- The basis-(26) analogue of `Basis26.firstCoeff_support_subset`: if `y` is supported on
`M1Block` in the ambient basis, then its `migratedForm18Basis` representation is supported on
`M1Block`. The two hypotheses of `migratedForm18Basis_repr_support_subset_M1` are
`m1_semanticTargetsAreM1` and `m1_blockTransport_subset_slots`. -/
theorem Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M1'
    (data : Basis26.NormalForm A)
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        y).support ⊆ data.M1Block) :
    ↑(data.migratedForm18Basis.repr y).support ⊆ data.M1Block :=
  data.migratedForm18Basis_repr_support_subset_M1 y hy
    data.m1_semanticTargetsAreM1 data.m1_blockTransport_subset_slots


end Grassmann.Pseudorandom
