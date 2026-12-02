import Grassmann.Pseudorandom.Basis26.Migrated.Support
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.Basic
import Grassmann.Pseudorandom.Basis26.Slot.M23Transport
import Grassmann.Pseudorandom.Basis26.Routing.M23Residual
import Grassmann.Pseudorandom.Basis26.Slot.M1Containment

/-!
# The `M₃` index containment

The `M₃` counterpart of `Basis26.NormalForm.m1_indexContainment_of`, for the third row block
`M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w` of equation (26) in Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). Here
`M3Block` is the set of form-(18) indices of the variables of `M₃`, and a *slot* is a position
of the clean-`K` split index `CleanKAmbientSplitIndex` (the basis-(26) index split into static
and live coordinates, with the `σ(·)` shifts cleared). The containment

```text
σ '' (data.blockTransport data.M3Block)  ⊆  e '' data.M3Block
```

(`Basis26.NormalForm.m3_indexContainment`) splits into

1. the renaming half `Basis26.NormalForm.M3RenamingHalf`, a statement about the record's
   `blockSplitEquiv` that comes from the block renaming `Eq29.AmbientRenaming.eq29AmbientRenaming`;
   it is the record field `m3SemanticSlotsAreM3` (`Basis26.NormalForm.m3_semanticSlotsAreM3`);
2. the coordinate half `Basis26.NormalForm.m3_blockTransport_subset_sourceSlots`, a statement
   about `σ`, the five-factor block transport and the count transport only, proved here.

As a consequence, `migratedForm18Basis` represents every vector supported on `M3Block` in the
ambient basis by a vector supported on `M3Block`
(`Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M3`).

Six of the fifteen equation-(26) `M₃` row blocks are `(p+q)` sums, so an `M₃` row has no single
clean-`K` coordinate. Since the containment concerns sets of coordinates and the row `(p+q)_j`
occupies the two coordinates `p_j` and `q_j`, the slot predicate `cleanKSplitIsM3`, which
contains both the `P` and the `Q` copy of every `Δ`/`Ω` block, is used directly and no row
display is needed.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The equation-(26) `M₃` slot set `cleanKSplitIsM3` at the block counts `data.HN.carriers` of
the normal form. -/
abbrev Basis26.NormalForm.carrierCleanKIsM3 (data : Basis26.NormalForm A) :
    Set (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :=
  cleanKSplitIsM3 data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1

/-- The renaming half of the `M₃` containment: every equation-(26) `M₃` slot at the
`data.HN.carriers` counts pulls back through `blockSplitEquiv` to an `M₃` form-(18) source index
(`Eq29.sourceIsM3`). This is the `M₃` analogue of
`Basis26.RoutingData.firstRowSemanticTargetsAreM1`, stated slot by slot rather than row by
row. -/
def Basis26.NormalForm.M3RenamingHalf (data : Basis26.NormalForm A) : Prop :=
  ∀ c ∈ data.carrierCleanKIsM3,
    Eq29.sourceIsM3 A data.U (data.blockSplitEquiv.symm c)

/-- Under the renaming half, the `M₃` slot set at the source counts lies in `e '' M3Block`. -/
theorem Basis26.NormalForm.sourceCleanKIsM3_subset_image
    (data : Basis26.NormalForm A) (hSem : data.M3RenamingHalf) :
    data.sourceCleanKIsM3 ⊆ data.form18ToBasis26Index '' data.M3Block := by
  intro s hs
  obtain ⟨c, hc, rfl⟩ := data.cleanKSplitIsM3_source_subset_image hs
  refine ⟨data.blockSplitEquiv.symm c, hSem c hc, ?_⟩
  rw [Basis26.NormalForm.form18ToBasis26Index, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- The `M₃` index containment `σ '' (blockTransport M3Block) ⊆ e '' M3Block`, from the renaming
half `hSem` and the coordinate half `hRange`. -/
theorem Basis26.NormalForm.m3_indexContainment_of
    (data : Basis26.NormalForm A) (hSem : data.M3RenamingHalf)
    (hRange :
      (data.source.simultaneousStaticLiveEquiv A) ''
          data.blockTransport data.M3Block ⊆ data.sourceCleanKIsM3) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M3Block ⊆
      data.form18ToBasis26Index '' data.M3Block :=
  hRange.trans (data.sourceCleanKIsM3_subset_image hSem)

/-- `Eq29.routedResidualIsM3_staticPqAyzSwap_mem` at the source counts of a normal form: a routed
residual source index in `Eq29.routedResidualIsM3` lands in `sourceCleanKIsM3`. -/
theorem Basis26.NormalForm.routedResidualIsM3_mem (data : Basis26.NormalForm A)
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
    (hy : y ∈ Eq29.routedResidualIsM3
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
      data.sourceCleanKIsM3 :=
  Eq29.routedResidualIsM3_staticPqAyzSwap_mem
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

/-- The `a` family of the Lemma A.2 index lies in the `M₃` part of the `A, Y, Z` index: it lands
on the copies `A₁, A₂, A₃, A₄`, the `a` block of the `M₃` row of equation (26), and never on the
`z₇` tail. -/
theorem FinePartition.SevenBlockData.a2AFamily_subset_cleanKAYZIsM3
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    S.a2AFamily A ⊆
      (Set.ofPred <| Sum.elim (· ∈ cleanKAYZIsM3 S.n1 S.n2 S.n3 S.n4 S.n5 S.n6)
        (fun _ : Fin S.n7 => False)) := by
  rintro c ⟨k, rfl⟩
  rcases k with ((k | k) | k) | k <;> trivial

/-- The coordinate half for `M₃`: `σ` maps the block transport of `M3Block` into the `M₃` slot set
`sourceCleanKIsM3`.

The proof is the case analysis of the `M₁` case with the `M₃` families, on the index
`((fullA7SimultaneousCoefficientIndex ⊕ Fin firstThreeInt) ⊕ Fin fourwiseInt)`:

* `Sum.inr` (fourwise kernel `g`) and the first-three kernel (`r` rows) → static `g`/`r` slots.
  In `M₃`.
* core `v`: does not occur. `M₁` and `M₂` contain `v` but `M₃` does not.
* both the `P` and the `Q` side occur; these are the coordinates of the `(p+q)` sums of
  equation (26). `Eq29.routedResidualAtomEquiv` maps them into `{P₀, Q₀, P₀'', Q₀'', P₁, Q₁}`
  (live) and `{p/q_{Δtail}, p/q_{Ω₁}, p/q_{Ω₂}, u_Γ, u_Γ̄, w}` (static), all `M₃` slots. As for
  `M₁`, the pure-left case needs no case split on `Eq29.ResidualSplits.pureLeftGammaSplit`,
  since `Eq29.routedResidualIsM3` holds on the whole `P` copy.
* the `A, Y, Z` case comes from the `a` family, which lands on `A₁, A₂, A₃, A₄`; the `y` and `z`
  families do not occur (`y, z ∉ M₃`).
* the `z₇` case does not occur, as for `M₁`: the `a` family never meets the `z₇` tail and
  `z ∉ M3Block`. -/
theorem Basis26.NormalForm.m3_blockTransport_subset_sourceSlots
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M3Block ⊆ data.sourceCleanKIsM3 := by
  -- TR18-006 §5.5 Step 1's `p` clause writes `p ↦ p + σ(u)`, and eq. (26) puts
  -- both `p` and `u` in `M₃`, so the `p` transport is the identity on the `M₃`
  -- block.
  have hstepP :
      FinePartition.Step1.step1PBlockTransport (U := data.U) A
          {j | Sum.inl (Sum.inl j) ∈ data.M3Block} ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M3Block} := by
    rw [FinePartition.Step1.step1PBlockTransport_eq_self_of_closed]
    intro _
    rintro _ ⟨u, rfl⟩
    change True
    trivial
  have hstepY :
      FinePartition.Step1.step1YBlockTransport (U := data.U) A
          (FinePartition.Step1.step1PBlockTransport (U := data.U) A
            {j | Sum.inl (Sum.inl j) ∈ data.M3Block}) ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M3Block} := by
    rintro j (hj | ⟨⟨y, hy⟩, -⟩)
    · exact hstepP hj
    · exact absurd (hstepP hy) (fun h => h)
  -- TR18-006 §5.5 Step 1's `z` clause writes `z ↦ z + σ(q)`, but `M₃` carries
  -- no `z` variable, so the `z` transport is the identity on the `M₃` block.
  have hstep :
      FinePartition.Step1.step1ZBlockTransport (U := data.U) A
          (FinePartition.Step1.step1YBlockTransport (U := data.U) A
            (FinePartition.Step1.step1PBlockTransport (U := data.U) A
              {j | Sum.inl (Sum.inl j) ∈ data.M3Block})) ⊆
        {j | Sum.inl (Sum.inl j) ∈ data.M3Block} := by
    rintro j (hj | ⟨⟨z, hz⟩, -⟩)
    · exact hstepY hj
    · exact absurd (hstepY hz) (fun h => h)
  rintro s ⟨c, hc, rfl⟩
  rcases c with (((((vv | ((pTail | pl) | (qTail | pr))) | ayz) | q0) |
      (z7 | p0)) | rker) | gker
  · exact (hstep hc).elim -- core `v`: `v ∉ M3Block` (eq. (26) has no `v` in `M₃`)
  · -- the `p` tail: `p ∈ M3Block`
    rcases pTail with ((d1 | dt) | o1) | o2 <;> exact trivial
  · -- the pure-left `u` case: `Γ` and `Γ̄` are both `M₃` slots, so staying on the `P` side
    -- is enough
    exact data.routedResidualIsM3_mem
      (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr
        (Eq29.ResidualSplits.pureLeftGammaSplit A
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGamma_add_fourthGammaBar A
            data.hPairDis) pl)))))) trivial
  · -- the `q` tail: `q ∈ M3Block` (the `(p+q)` sum touches both copies)
    rcases qTail with ((d1 | dt) | o1) | o2 <;> exact trivial
  · exact trivial -- pure-right `w`: `w ∈ M3Block`
  · -- the `A,Y,Z` case: `y, z ∉ M3Block`, so the block can only meet the `a`
    -- family, which lands on `A₁, A₂, A₃, A₄`
    rcases hc with ⟨-, hA⟩ | ⟨hy, -⟩ | ⟨hz, -⟩
    · exact data.source.sharedA2.a2AFamily_subset_cleanKAYZIsM3 hA
    · exact hy.elim fun _ hj => (hstep hj).elim
    · exact hz.elim fun _ hj => (hstep hj).elim
  · -- the `q`-copy `Δ₀` refinement: `q ∈ M3Block`
    rcases q0 with a | b <;> exact trivial
  · -- the `z₇` block: the `a` family of the Lemma A.2 displayed index never touches the
    -- `z₇` tail, and `y, z ∉ M3Block`, so the transported block misses it
    obtain ⟨k, hk⟩ := hc
    rcases hk with ⟨-, hA⟩ | ⟨hy, -⟩ | ⟨hz, -⟩
    · exact False.elim (data.source.sharedA2.a2AFamily_subset_cleanKAYZIsM3 hA)
    · exact hy.elim fun _ hj => (hstep hj).elim
    · exact hz.elim fun _ hj => (hstep hj).elim
  · -- the `p`-copy `Δ₀` refinement: `p ∈ M3Block`
    rcases p0 with rng | cmp <;> exact trivial
  · exact trivial -- r rows
  · exact trivial -- g


/-- The renaming half of the `M₃` containment.

This is the record field `m3SemanticSlotsAreM3`, obtained from
`Basis26.RoutingData.m3SemanticSlotsAreM3` and proved by
`Eq29.ThirdRowRouting.eq29AmbientRenaming_semanticM3Slots_isM3` (in
`Grassmann.Pseudorandom.Eq29.Routing.ThirdRow`) for the block renaming that
`Basis26.exists_normalForm` installs as `blockSplitEquiv`. It is the positive direction (slots of
the block come from `M₃` sources), whereas the record field `m3LiveSupport` constrains slots
outside the block.

The `P` and `Q` copies of each `Δ`/`Ω` block, which together carry the `(p+q)` rows, come from
the mixed-left and mixed-right variables respectively, and both are `M₃` form-(18) variables
(`{a, p, q, u, w}`). -/
theorem Basis26.NormalForm.m3_semanticSlotsAreM3 (data : Basis26.NormalForm A) :
    data.M3RenamingHalf :=
  data.m3SemanticSlotsAreM3

/-- The `M₃` index containment `σ '' (blockTransport M3Block) ⊆ e '' M3Block`. -/
theorem Basis26.NormalForm.m3_indexContainment (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticLiveEquiv A) ''
        data.blockTransport data.M3Block ⊆
      data.form18ToBasis26Index '' data.M3Block :=
  data.m3_indexContainment_of data.m3_semanticSlotsAreM3
    data.m3_blockTransport_subset_sourceSlots

/-- The basis-(26) analogue of `Basis26.thirdCoeff_support_subset`: if `y` is supported on
`M3Block` in the ambient basis, then its `migratedForm18Basis` representation is supported on
`M3Block`. -/
theorem Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M3
    (data : Basis26.NormalForm A)
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        y).support ⊆ data.M3Block) :
    ↑(data.migratedForm18Basis.repr y).support ⊆ data.M3Block :=
  data.migratedForm18Basis_repr_support_subset y data.M3Block hy
    data.m3_indexContainment

end Grassmann.Pseudorandom
