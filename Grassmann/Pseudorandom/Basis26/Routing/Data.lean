import Grassmann.Pseudorandom.Eq29.Renaming.LiveEquivalences
import Grassmann.Pseudorandom.Eq29.FirstRow.Routing
import Grassmann.Pseudorandom.Eq29.Routing.StaticPQWiring
import Grassmann.Pseudorandom.Eq29.Routing.ThirdRow
import Grassmann.Pseudorandom.Basis26.Routing.Source

/-!
# Equation (29) routing data

The record `Basis26.RoutingData`: the eq. (26) block counts, the ambient block renaming
`blockRenaming`, the block-preserving row displays, and the routing and support facts
about the renaming, as produced by the §5.5 construction `Basis26.routingData` (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*). The renaming sends each
form-(18) variable family to its block of basis (26), split into static coordinates and the
live `K₁ … K₄` coordinates that are Fourier-expanded in §7; it is the change of variables
behind the Fourier expansion (29). A row display identifies the `i` rows of `M_s` with the row
blocks of line `s` of (26).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u


/-- For each of the three live `P`/`Q` pairs `(P₀, Q₀)`, `(P₀'', Q₀'')`, `(P₁, Q₁)` (on
`Δ₀'`, `Δ₀''` and `Δ₁`, read by `K₃` as `p + q`), the two copies of each coordinate pull back
under `blockRenaming` to the `p` and `q` form-(18) variables of one matched index. -/
def Basis26.RoutingData.matchedPQRoutes
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    {g r v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (blockRenaming :
      Eq29.AmbientSourceIndex A U ≃
        CleanKAmbientSplitIndex g r v deltaTail omega1 omega2 gamma gammaBar w
          psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
    Prop :=
  (∀ j : Fin psi7a,
    ∃ mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A,
      blockRenaming.symm
          (Sum.inr (Sum.inr (cleanKPQ_P0Index
            (d0Right := d0Right) (delta1 := delta1) j))) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi)) ∧
      blockRenaming.symm
          (Sum.inr (Sum.inr (cleanKPQ_Q0Index
            (d0Right := d0Right) (delta1 := delta1) j))) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))) ∧
  (∀ j : Fin d0Right,
    ∃ mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A,
      blockRenaming.symm
          (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex
            (psi7a := psi7a) (delta1 := delta1) j))) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi)) ∧
      blockRenaming.symm
          (Sum.inr (Sum.inr (cleanKPQ_Q0ppIndex
            (psi7a := psi7a) (delta1 := delta1) j))) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))) ∧
  (∀ j : Fin delta1,
    ∃ mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A,
      blockRenaming.symm
          (Sum.inr (Sum.inr (cleanKPQ_P1Index
            (psi7a := psi7a) (d0Right := d0Right) j))) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi)) ∧
      blockRenaming.symm
          (Sum.inr (Sum.inr (cleanKPQ_Q1Index
            (psi7a := psi7a) (d0Right := d0Right) j))) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)))

/-- For each private static slot (`Δ_[2:m]`, `Ω₁` or `Ω₂`), the `P` and `Q` static copies pull
back under `blockRenaming` to the `p` and `q` form-(18) variables of one matched index; used by
the equation-(30) shear. -/
def Basis26.RoutingData.matchedStaticPQRoutes
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    {g r v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (blockRenaming :
      Eq29.AmbientSourceIndex A U ≃
        CleanKAmbientSplitIndex g r v deltaTail omega1 omega2 gamma gammaBar w
          psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
    Prop :=
  ∀ slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2,
    ∃ mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A,
      blockRenaming.symm
          (Sum.inl (cleanKStaticPrivatePIndex g r v deltaTail omega1 omega2
            gamma gammaBar w psi7b slot)) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi)) ∧
      blockRenaming.symm
          (Sum.inl (cleanKStaticPrivateQIndex g r v deltaTail omega1 omega2
            gamma gammaBar w psi7b slot)) =
        Sum.inl
          (Sum.inl (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))

/--
**§5.5 eq. (29) routing data.**

Bundles the eq. (26) block counts, the A₇ identity `psi7a = d0Left`, the ambient
block renaming, the block-preserving row displays, and the routing and support facts about
the renaming into a single named record.  Using a named record rather than a bare
`Nonempty (… × … × …)` existential keeps the specific routed `blockRenaming` available by
name, instead of hidden behind `Classical.choice`.

`Basis26.routingData` is the construction; later files use the record and its named
fields directly.
-/
structure Basis26.RoutingData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hi : 0 < i)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) where
  /-- The eq. (26) block counts, all drawn from one shared geometric source. -/
  g : ℕ
  v : ℕ
  d0Left : ℕ
  d0Right : ℕ
  delta1 : ℕ
  deltaTail : ℕ
  omega1 : ℕ
  omega2 : ℕ
  gamma : ℕ
  gammaBar : ℕ
  w : ℕ
  sigma1 : ℕ
  sigma2 : ℕ
  sigma3 : ℕ
  sigma4 : ℕ
  phi5 : ℕ
  phi6 : ℕ
  psi7a : ℕ
  psi7b : ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  /-- The exact Lemma 7.5 role-block rank bound at these geometric counts. -/
  termTwoRankBlocks_le :
    FinePartition.FourthRowRank.termTwoRankBlockCount n1 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ≤ i
  /-- The Step 2 identity `|Ψ₇a| = |Δ₀'|`. -/
  hpsi : psi7a = d0Left
  /-- The block-respecting ambient renaming of the form-(18)
  quotient/intersection index into the eq. (26) carrier `CleanKAmbientSplitIndex`. -/
  blockRenaming :
    (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
      CleanKAmbientSplitIndex g (n0 + n1 + n2 + n3) v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1)
  /-- The exact pure-left index split used by this record's concrete ambient
  renaming.  This is retained together with `blockRenaming_apply_pureLeft` so
  selected-row proofs can distinguish the physical pure-left axis
  from every other static or live source. -/
  pureLeftIndexEquiv :
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ≃
      Fin gamma ⊕ Fin gammaBar
  /-- The concrete ambient renaming sends each raw pure-left source to the
  corresponding named `Γ`/`Γ̄` static slot. -/
  blockRenaming_apply_pureLeft :
    ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      blockRenaming
          (Sum.inl (Sum.inl
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
              A U pl))) =
        match pureLeftIndexEquiv pl with
        | Sum.inl gammaIndex =>
            Sum.inl (cleanKStaticGammaIndex g (n0 + n1 + n2 + n3) v
              deltaTail omega1 omega2 gamma gammaBar w psi7b gammaIndex)
        | Sum.inr gammaBarIndex =>
            Sum.inl (cleanKStaticGammaBarIndex g (n0 + n1 + n2 + n3) v
              deltaTail omega1 omega2 gamma gammaBar w psi7b gammaBarIndex)
  /-- The block-preserving `M₃` third-input row display at the same counts. -/
  thirdRowEquiv :
    Fin i ≃
      ThirdInputRowsIndex g (n0 + n1 + n3) sigma1 sigma2 sigma3 sigma4
        d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
  /-- The block-preserving `M₂` second-input row display at the same counts. -/
  secondRowEquiv :
    Fin i ≃
      SecondInputRowsIndex g (n0 + n2 + n3) v d0Left d0Right delta1
        deltaTail omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b
  /-- The block-preserving `M₁` first-input row display at the same counts.  The
  `r1` row-budget is written as `n0 + n1 + n2 + n3` (= the removed-row split middle
  term `finrank firstThreeInt`, since `n1 = n2 = n3 = 0` at the constructed counts and
  `n0 = finrank firstThreeInt`), matching `NormalForm.Blocks.rRows` so the
  carrier-level projection `hfirst` reads at `HN.carriers.rRows`.  Covers `phi6`,
  which appears in neither the third nor the second row display. -/
  firstRowEquiv :
    Fin i ≃
      FirstInputRowsIndex g (n0 + n1 + n2 + n3) v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar sigma1 sigma2 phi5 phi6
  /-- Every coordinate in the complete equation-(26) first-row display pulls
  back through this record's concrete routed ambient renaming to an
  `M₁` source.  This is proved by the §5.5 construction and retained here
  so that the basis-(26) construction need not unfold the residual equivalence. -/
  firstRowSemanticTargetsAreM1 :
    ∀ row : FirstInputRowsIndex g (n0 + n1 + n2 + n3) v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar sigma1 sigma2 phi5 phi6,
      Eq29.sourceIsM1 A U
        (blockRenaming.symm
          (hpsi.symm ▸
            firstInputRowCleanKTarget g (n0 + n1 + n2 + n3) v d0Left d0Right
              delta1 deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
              sigma3 sigma4 phi5 phi6 row))
  /-- **Every eq.-(26) `M₂` slot of this record's clean-`K` carrier pulls back
  through `blockRenaming` to an `M₂` form-(18) source.**

  The `M₂` sibling of `firstRowSemanticTargetsAreM1`, stated slot-wise rather
  than row-wise (for `M₂`/`M₃` the intrinsic slot
  predicate is the enumeration, so no second-row display is needed).  Filled at
  the construction site from
  `Eq29.SecondRowRouting.eq29AmbientRenaming_semanticM2Slots_isM2` for the same
  concrete routed `blockRenaming`, so, like `m1Routing`, it survives
  `Classical.choice`. -/
  m2SemanticSlotsAreM2 :
    ∀ c ∈ cleanKSplitIsM2 g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2 gamma
        gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1,
      Eq29.sourceIsM2 A U (blockRenaming.symm c)
  /-- **Every eq.-(26) `M₃` slot of this record's clean-`K` carrier pulls back
  through `blockRenaming` to an `M₃` form-(18) source.**

  The `M₃` sibling of the two facts above.  Note this is the opposite sign to
  `m3LiveSupport`, which constrains slots off the block; this one is the
  positive block classification the `M₃` index containment needs. -/
  m3SemanticSlotsAreM3 :
    ∀ c ∈ cleanKSplitIsM3 g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2 gamma
        gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1,
      Eq29.sourceIsM3 A U (blockRenaming.symm c)
  /-- Source injections for the `M₁` block-renaming routing bundle (the seven live
  `P`/`Y` source variables of the ambient index). -/
  sourceP0 : Fin psi7a → Eq29.AmbientSourceIndex A U
  sourceP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U
  sourceP1 : Fin delta1 → Eq29.AmbientSourceIndex A U
  sourceY1 : Fin sigma1 → Eq29.AmbientSourceIndex A U
  sourceY2 : Fin sigma2 → Eq29.AmbientSourceIndex A U
  sourceY5 : Fin phi5 → Eq29.AmbientSourceIndex A U
  sourceY6 : Fin phi6 → Eq29.AmbientSourceIndex A U
  /-- Each of the seven live `P`/`Y` sources is an `M₁` (first-row) variable of the
  form-(18) ambient index (`{v, p, u, y}`).  These are proved by the construction
  (each source is `Sum.inl (Sum.inl (namedBlockEquiv.symm …))` sitting on a mixed-left
  `p` or `y`-tail summand), from
  `Eq29.AmbientRenaming.ambientSourceIsM1_of_mixedLeft`/`_of_yblock`.  They are the
  row-side source-is-`M₁` facts the §5.5 first-row projection reads (via
  `m1K1SourceCoord_mem_firstRowSpace`) to place each `K₁` source coordinate inside
  `M₁`'s rowspace. -/
  sourceP0_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP0 i)
  sourceP0pp_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP0pp i)
  sourceP1_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP1 i)
  sourceY1_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY1 i)
  sourceY2_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY2 i)
  sourceY5_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY5 i)
  sourceY6_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY6 i)
  /-- The `M₁` block-renaming routing witness for the chosen `blockRenaming`: each
  live `P`/`Y` source block routes to its designated live copy slot in the eq. (29)
  carrier.  Because this is a field of the record (filled at the construction site
  from `Eq29.AmbientRenaming.eq29AmbientRenaming_m1Routing` for the same concrete routed
  `blockRenaming`), it survives `Classical.choice`: any inhabitant carries its own
  routing proof for its own `blockRenaming`. -/
  m1Routing :
    FirstRowBlockRouting g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2 gamma
      gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
      blockRenaming sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5 sourceY6
  /-- **`M₁` live-coordinate support for `blockRenaming` (the converse of `m1Routing`).**
  Every live coordinate `Sum.inr live` whose `blockRenaming`-preimage is an `M₁`
  source lands on one of the seven `K₁` target slots `eq29ClearedK1Target k`.
  Filled at the construction site from
  `Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_live_is_K1` for the same concrete
  routed `blockRenaming`, so, like `m1Routing`, it survives `Classical.choice`.
  This is the row-side coordinate-support fact the §5.5 `M₁` live projection reads to
  conclude that `reprCoeffMapFun 0`'s live projection vanishes off the `K₁` image. -/
  m1LiveSupport :
    ∀ (live :
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1),
      Eq29.sourceIsM1 A U (blockRenaming.symm (Sum.inr live)) →
      ∃ k,
        eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k = live
  /-- **`M₃` live-coordinate support for `blockRenaming`.**
  Every live coordinate `Sum.inr live` whose `blockRenaming`-preimage is an `M₃`
  source lands in the residual-layer `M₃` live support (`A₁/A₂/A₃/A₄` and the
  `P/Q` copy slots).  This is the third-row support fact needed by the §7 D1
  sum-level geometry, stated at the residual layer to avoid importing the §7 K₃
  target names here. -/
  m3LiveSupport :
    ∀ (live :
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1),
      Eq29.sourceIsM3 A U (blockRenaming.symm (Sum.inr live)) →
      Eq29.liveIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 live
  /-- The routed mixed-copy preimages for the three K₃ `P/Q` copy pairs. -/
  m3MatchedPQCopyRoutes :
    Basis26.RoutingData.matchedPQRoutes A U blockRenaming
  /-- The matched `P/Q` routes for the static `Δtail/Ω₁/Ω₂` copies. -/
  m3MatchedStaticPQCopyRoutes :
    Basis26.RoutingData.matchedStaticPQRoutes A U blockRenaming
  /-- The exact alignment of this record's numeric carrier with the shared
  Lemma A.2/A.3 source `Basis26.source`. -/
  countsMatch :
    Basis26.CountsMatch (Basis26.source A hPairDis) g (n0 + n1 + n2 + n3)
      v gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b
      d0Right delta1 deltaTail omega1 omega2
  /-- **The paper's `r(4)\r(2)` count is zero.**  The whole removed-row carrier of the
  three-matrix normal form is `finrank (generatedFactorFirstThreeIntersection A)`, the
  block of rows present in `M₁`, `M₂` *and* `M₃`, so in the paper's four-way
  triple-block split `r = r₁₂₃ ⊔ r₁₂₄ ⊔ r₁₃₄ ⊔ r₂₃₄` this construction realizes the
  entire budget as the `n0` block and leaves `n1 = n2 = n3 = 0`.  Consequently
  `r(4)\r(2)` (`Blocks.r24 = n1`) is empty and `r(2) = r`.

  `Basis26.routingData` builds the record with `n1 := 0`, so this holds by `rfl`.  It
  is recorded as a field because `routingData` is defined through `Nonempty.some`,
  which makes the numerals opaque in later uses even though the construction fixes
  them. -/
  hn1 : n1 = 0
  /-- **The paper's `r(1)\r(3)` count is zero.**  Sibling of `hn1`:
  `Blocks.r13 = n2 = 0`, so `r(3) = r` and the Lemma-7.2 exponent
  `FourWiseGeneral.termOneDim` is already the paper's *hoisted* `d₁`
  (`termOneDim 0 …`).  Holds by `rfl` at `routingData`. -/
  hn2 : n2 = 0
  /-- **The third triple-block is empty too.**  Recorded
  with `hn1`/`hn2` so that `Blocks.r3 = n0 + n1 + n3` and
  `Blocks.r2 = n0 + n2 + n3` both reduce to `Blocks.rRows`, i.e. the third and
  second row displays run at the full removed-row budget. -/
  hn3 : n3 = 0

end

end Grassmann.Pseudorandom
