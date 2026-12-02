import Grassmann.Pseudorandom.Basis26.Migrated.Support
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.Basic
import Grassmann.Pseudorandom.Basis26.Slot.M23Transport
import Grassmann.Pseudorandom.Basis26.Routing.M23Residual
import Grassmann.Pseudorandom.Basis26.Slot.M1Containment

/-!
# The `M₂` index containment

The `M₂` counterpart of `Basis26.NormalForm.m1_indexContainment_of`, for the second row block
`M₂x = g, r(2), v, q, w, z` of equation (26) in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). Here `M2Block` is the set of
form-(18) indices of the variables of `M₂`, and a *slot* is a position of the clean-`K` split
index `CleanKAmbientSplitIndex` (the basis-(26) index split into static and live coordinates,
with the `σ(·)` shifts cleared). The containment

```text
σ '' (data.blockTransport data.M2Block)  ⊆  e '' data.M2Block
```

(`Basis26.NormalForm.m2_indexContainment`) splits into

1. the renaming half `Basis26.NormalForm.M2RenamingHalf`, a statement about the record's
   `blockSplitEquiv` that comes from the block renaming `Eq29.AmbientRenaming.eq29AmbientRenaming`;
   it is the record field `m2SemanticSlotsAreM2` (`Basis26.NormalForm.m2_semanticSlotsAreM2`);
2. the coordinate half `Basis26.NormalForm.m2_blockTransport_subset_sourceSlots`, a statement
   about `σ`, the five-factor block transport and the count transport only, proved here.

As a consequence, `migratedForm18Basis` represents every vector supported on `M2Block` in the
ambient basis by a vector supported on `M2Block`
(`Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M2`).

Unlike the `M₁` case there is no row display: the slot predicate `cleanKSplitIsM2` is used
directly. For `M₃` this is necessary, since six of its fifteen equation-(26) row blocks are
`(p+q)` sums and so have no single clean-`K` coordinate per row; `M₂` is treated the same way.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The equation-(26) `M₂` slot set `cleanKSplitIsM2` at the block counts `data.HN.carriers` of
the normal form. -/
abbrev Basis26.NormalForm.carrierCleanKIsM2 (data : Basis26.NormalForm A) :
    Set (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :=
  cleanKSplitIsM2 data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1

/-- The renaming half of the `M₂` containment: every equation-(26) `M₂` slot at the
`data.HN.carriers` counts pulls back through `blockSplitEquiv` to an `M₂` form-(18) source index
(`Eq29.sourceIsM2`). This is the `M₂` analogue of
`Basis26.RoutingData.firstRowSemanticTargetsAreM1`, stated slot by slot rather than row by
row. -/
def Basis26.NormalForm.M2RenamingHalf (data : Basis26.NormalForm A) : Prop :=
  ∀ c ∈ data.carrierCleanKIsM2,
    Eq29.sourceIsM2 A data.U (data.blockSplitEquiv.symm c)

/-- Under the renaming half, the `M₂` slot set at the source counts lies in `e '' M2Block`. -/
theorem Basis26.NormalForm.sourceCleanKIsM2_subset_image
    (data : Basis26.NormalForm A) (hSem : data.M2RenamingHalf) :
    data.sourceCleanKIsM2 ⊆ data.form18ToBasis26Index '' data.M2Block := by
  intro s hs
  obtain ⟨c, hc, rfl⟩ := data.cleanKSplitIsM2_source_subset_image hs
  refine ⟨data.blockSplitEquiv.symm c, hSem c hc, ?_⟩
  rw [Basis26.NormalForm.form18ToBasis26Index, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- The `M₂` index containment `σ '' (blockTransport M2Block) ⊆ e '' M2Block`, from the renaming
half `hSem` and the coordinate half `hRange`. -/
theorem Basis26.NormalForm.m2_indexContainment_of
    (data : Basis26.NormalForm A) (hSem : data.M2RenamingHalf)
    (hRange :
      (data.source.simultaneousStaticLiveEquiv A) ''
          data.blockTransport data.M2Block ⊆ data.sourceCleanKIsM2) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M2Block ⊆
      data.form18ToBasis26Index '' data.M2Block :=
  hRange.trans (data.sourceCleanKIsM2_subset_image hSem)

/-- `Eq29.routedResidualIsM2_staticPqAyzSwap_mem` at the source counts of a normal form: a routed
residual source index in `Eq29.routedResidualIsM2` lands in `sourceCleanKIsM2`. -/
theorem Basis26.NormalForm.routedResidualIsM2_mem (data : Basis26.NormalForm A)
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
    (hy : y ∈ Eq29.routedResidualIsM2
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
      data.sourceCleanKIsM2 :=
  Eq29.routedResidualIsM2_staticPqAyzSwap_mem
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

/-- The `z` family of the Lemma A.2 index lies in the `M₂` part of the `A, Y, Z` index together
with the `z₇` tail: it lands on the copies `Z₁, Z₃, Z₅` and on `z₇`. The proof is a case split in
which each case holds by definition. -/
theorem FinePartition.SevenBlockData.a2ZFamily_subset_cleanKAYZIsM2
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    S.a2ZFamily A ⊆
      (Set.ofPred <| Sum.elim (· ∈ cleanKAYZIsM2 S.n1 S.n2 S.n3 S.n4 S.n5 S.n6)
        (fun _ : Fin S.n7 => True)) := by
  rintro c ⟨k, rfl⟩
  rcases k with ((k | k) | k) | k <;> trivial

/-- The coordinate half for `M₂`: `σ` maps the block transport of `M2Block` into the `M₂` slot set
`sourceCleanKIsM2`.

The proof is the case analysis of the `M₁` case with the `M₂` families, on the index
`((fullA7SimultaneousCoefficientIndex ⊕ Fin firstThreeInt) ⊕ Fin fourwiseInt)`:

* `Sum.inr` (fourwise kernel `g`) and the first-three kernel (`r` rows) → static `g`/`r` slots.
  In `M₂`.
* core `v` → static `v` slot. In `M₂` (`v ∈ M₂`, unlike `M₃`).
* the `Q` side (`q_{Δ₀}` split, the fine non-`Δ` `q` tail and the pure-right `w`) is sent into
  the `Q` side of `Eq29.RoutedResidualSourceIndex`, which `Eq29.routedResidualAtomEquiv` maps
  into `{Q₀, Q₀'', Q₁}` (live) and `{q_{Δtail}, q_{Ω₁}, q_{Ω₂}, w}` (static), all `M₂` slots.
* the `P` side, the pure-left `u` and the `p`-copy `Δ₀` refinement do not occur (`p, u ∉ M₂`).
* the `A, Y, Z` case and the `z₇` case come from the `z` family, which lands on `Z₁, Z₃, Z₅` and
  the `z₇` tail. Since `z₇ = z_{Ψ₇b} ∈ M₂`, the `z₇` case, unlike for `M₁`, does occur and gives
  an `M₂` slot. -/
theorem Basis26.NormalForm.m2_blockTransport_subset_sourceSlots
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M2Block ⊆ data.sourceCleanKIsM2 := by
  -- TR18-006 §5.5 Step 1's `p` clause writes `p ↦ p + σ(u)`, but `M₂` carries
  -- no `p` variable, so the `p` transport is the identity on the `M₂` block.
  have hstepP :
      FinePartition.Step1.step1PBlockTransport (U := data.U) A
          {j | Sum.inl (Sum.inl j) ∈ data.M2Block} ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M2Block} := by
    rw [FinePartition.Step1.step1PBlockTransport_eq_self_of_closed]
    rintro ⟨p, hp⟩
    change False at hp
    exact hp.elim
  have hstepY :
      FinePartition.Step1.step1YBlockTransport (U := data.U) A
          (FinePartition.Step1.step1PBlockTransport (U := data.U) A
            {j | Sum.inl (Sum.inl j) ∈ data.M2Block}) ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M2Block} := by
    rintro j (hj | ⟨⟨y, hy⟩, -⟩)
    · exact hstepP hj
    · exact absurd (hstepP hy) (fun h => h)
  -- TR18-006 §5.5 Step 1's `z` clause writes `z ↦ z + σ(q)`, and `M₂` carries
  -- the whole core `q` family, so the `z` transport stays inside `M₂`.
  have hstep :
      FinePartition.Step1.step1ZBlockTransport (U := data.U) A
          (FinePartition.Step1.step1YBlockTransport (U := data.U) A
            (FinePartition.Step1.step1PBlockTransport (U := data.U) A
              {j | Sum.inl (Sum.inl j) ∈ data.M2Block})) ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M2Block} := by
    rintro j (hj | ⟨-, q, rfl⟩)
    · exact hstepY hj
    · change True
      trivial
  rintro s ⟨c, hc, rfl⟩
  rcases c with (((((vv | ((pTail | pl) | (qTail | pr))) | ayz) | q0) |
      (z7 | p0)) | rker) | gker
  · exact trivial -- v
  · -- the `p` tail: `p ∉ M2Block`, so the `p`-copy fine-matched family is empty
    rcases pTail with ((d1 | dt) | o1) | o2 <;>
      · obtain ⟨x, hx⟩ := hc
        exact (hstep hx).elim
  · exact (hstep hc).elim -- pure-left `u`: `u ∉ M2Block`
  · -- the `q` tail: `q ∈ M2Block`, and the whole `q` copy lands on the static `Q`
    -- halves of `Δtail`, `Ω₁`, `Ω₂`
    rcases qTail with ((d1 | dt) | o1) | o2 <;> exact trivial
  · exact trivial -- pure-right `w`: `w ∈ M2Block`
  · -- the `A,Y,Z` case: `a, y ∉ M2Block`, so the block can only meet the `z`
    -- family, which lands on `Z₁, Z₃, Z₅`
    rcases hc with ⟨ha, -⟩ | ⟨hy, -⟩ | ⟨-, hZ⟩
    · exact ha.elim fun _ hj => (hstep hj).elim
    · exact hy.elim fun _ hj => (hstep hj).elim
    · exact data.source.sharedA2.a2ZFamily_subset_cleanKAYZIsM2 hZ
  · -- the `q`-copy `Δ₀` refinement: `q ∈ M2Block`, so both copies are `M₂` slots
    rcases q0 with a | b <;> exact trivial
  · -- the `z₇` block: it lands on the static `Ψ₇b`/kernel slots, and `z_{Ψ₇b} ∈ M₂`
    rcases z7 with a | b <;> exact trivial
  · -- the `p`-copy `Δ₀` refinement: `p ∉ M2Block`, so the family is empty
    rcases p0 with rng | cmp <;>
      · obtain ⟨x, hx⟩ := hc
        obtain ⟨y, hy⟩ := hx
        exact (hstep hy).elim
  · exact trivial -- r rows
  · exact trivial -- g


/-- The renaming half of the `M₂` containment.

This is the record field `m2SemanticSlotsAreM2`, obtained from
`Basis26.RoutingData.m2SemanticSlotsAreM2`; the §5.5 construction proves it for the block
renaming that `Basis26.exists_normalForm` installs as `blockSplitEquiv`. The underlying theorem
is `Eq29.SecondRowRouting.eq29AmbientRenaming_semanticM2Slots_isM2` (in
`Grassmann.Pseudorandom.Eq29.Routing.SecondRow`), the `M₂` analogue of
`Eq29.FirstRowRouting.eq29AmbientRenaming_semanticFirstRow_isM1`. It uses the exact routing of
the pure-right `w` block and the `z_{Ψ₇b}` block to the static slots `cleanKStaticWIndex` and
`cleanKStaticPsi7bIndex`, and the per-block lemmas
`Eq29.AmbientRenaming.blockRenaming_apply_{Z1,Z3,Z5,Z0,Q0,Q0pp,Q1}` for the live slots. -/
theorem Basis26.NormalForm.m2_semanticSlotsAreM2 (data : Basis26.NormalForm A) :
    data.M2RenamingHalf :=
  data.m2SemanticSlotsAreM2

/-- The `M₂` index containment `σ '' (blockTransport M2Block) ⊆ e '' M2Block`. -/
theorem Basis26.NormalForm.m2_indexContainment (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M2Block ⊆
      data.form18ToBasis26Index '' data.M2Block :=
  data.m2_indexContainment_of data.m2_semanticSlotsAreM2
    data.m2_blockTransport_subset_sourceSlots

/-- The basis-(26) analogue of `Basis26.secondCoeff_support_subset`: if `y` is supported on
`M2Block` in the ambient basis, then its `migratedForm18Basis` representation is supported on
`M2Block`. -/
theorem Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M2
    (data : Basis26.NormalForm A)
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        y).support ⊆ data.M2Block) :
    ↑(data.migratedForm18Basis.repr y).support ⊆ data.M2Block :=
  data.migratedForm18Basis_repr_support_subset y data.M2Block hy
    data.m2_indexContainment

end Grassmann.Pseudorandom
