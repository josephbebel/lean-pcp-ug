import Grassmann.Pseudorandom.Basis26.Private.DeltaTailReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.TailReadout

/-!
# Private `Ω` readouts in basis (26)

This file belongs to the construction of basis (26) (the final coordinates of §7, eq. (26)) in
the proof of Theorem 1.8 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), Section 5.5 and Appendix A. The static coordinates of
basis (26) (those held fixed in the Fourier expansion of §7) contain a `P` and a `Q` copy of each
of the Lemma A.3 blocks `Δ_[2:m] = Δ₂ ∪ … ∪ Δ_m`, `Ω₁` and `Ω₂` of the matched `p`/`q` index.
These are *private* coordinates: only one factor of `Term₁` or `Term₂` in (30) reads each of
them. The module `Grassmann.Pseudorandom.Basis26.Private.DeltaTailReadout` identifies the two
private `Δ_[2:m]` coordinates with the matching Lemma A.3 tail coefficients of the projections
onto the matched ("core") `p` and `q` blocks. This file proves the same identification for the
`Ω₁` and `Ω₂` blocks.

The `M₄` readout of the private static block `Qt`
(`Grassmann.Pseudorandom.Basis26.FourthRowQt.StaticReadout`) needs the `Ω` rows, and `M₄`
selects the `P` copies of `Ω₁`/`Ω₂` (the selection is mixed: `Δ_[2:m]` contributes its `Q`
copy, `Ω₁`/`Ω₂` their `P` copies; see `Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedIndices`).
So only the `P` side is treated here.

The coordinate changes named below are those of §5.5: the Lemma A.2 change (the seven blocks
`A₁ … A₇`); the two A₇ changes of Step 2, which split `A₇` into `A₇a` and `A₇b` and change the
`p_{Δ₀}` basis accordingly, simultaneously on `q_{Δ₀}`
(`FinePartition.SevenBlockData.a7MatchedCoordinateEquiv`,
`FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv`); and the A₁₁ shear, the
ambient map of Step 3, which splits `A₁₁`.

The three coordinate lemmas used in the `Δ`-tail proof
(`FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP`,
`…a7MatchedCoordinateEquiv_apply_nonDeltaP`,
`…fullA2FineMatchedCoordinateEquiv_apply_pCoordinate`) are stated at a general
`j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H`, so the `Ω` proofs are the same
with a different fine index.

The file also defines the slot-generic readout `Basis26.Source.simultaneousStaticReadout` and
its quotient and fourth-source versions, and proves the transport lemmas once for every static
index; the main results are `Basis26.Source.fourthSourceStaticReadout_pOmega1` and
`Basis26.Source.fourthSourceStaticReadout_pOmega2`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The relabeling of the `Ω₁` block by `Fin source.omega1Count`.

This is the relabeling `Basis26.Source.nonDeltaCountEquiv` uses internally; it
is named here so that the routing equations below can be stated (and proved by
`rfl`, using definitional proof irrelevance for the cardinality side goal). -/
def Basis26.Source.omega1IndexEquiv
    (source : Basis26.Source A hPairDis) :
    source.finePartition.omega1 ≃ Fin source.omega1Count :=
  Fintype.equivFinOfCardEq (by
    simp [Basis26.Source.omega1Count, Nat.card_eq_fintype_card])

/-- The relabeling of the `Ω₂` block by `Fin source.omega2Count`. -/
def Basis26.Source.omega2IndexEquiv
    (source : Basis26.Source A hPairDis) :
    source.finePartition.omega2 ≃ Fin source.omega2Count :=
  Fintype.equivFinOfCardEq (by
    simp [Basis26.Source.omega2Count, Nat.card_eq_fintype_card])

/-- The non-`Δ₀` routing sends the `Ω₁` block to its count block. -/
theorem Basis26.Source.nonDeltaCountEquiv_apply_omega1_eq
    (source : Basis26.Source A hPairDis) (o : source.finePartition.omega1) :
    source.nonDeltaCountEquiv (Sum.inl (Sum.inr o)) =
      Sum.inl (Sum.inr (source.omega1IndexEquiv o)) := by
  unfold Basis26.Source.nonDeltaCountEquiv Basis26.Source.omega1IndexEquiv
  rfl

/-- The non-`Δ₀` routing sends the `Ω₂` block to its count block. -/
theorem Basis26.Source.nonDeltaCountEquiv_apply_omega2_eq
    (source : Basis26.Source A hPairDis) (o : source.finePartition.omega2) :
    source.nonDeltaCountEquiv (Sum.inr o) =
      Sum.inr (source.omega2IndexEquiv o) := by
  unfold Basis26.Source.nonDeltaCountEquiv Basis26.Source.omega2IndexEquiv
  rfl

end

/-- The `P` copy of a private static `Δ`/`Ω` coordinate, read after the Lemma A.2
change and both A₇ changes and before the A₁₁ shear.

This is `Basis26.Source.privateDeltaReadout` with the slot type widened from
`Fin deltaTailCount ⊕ Fin deltaTailCount` (the two `Δ`-tail copies) to the full private
static index type, and with the `P` copy selected. On the `Δ` tail the two agree
definitionally: `privateDeltaReadout A hnormal hUsup (Sum.inl delta)` is
`privateStaticPReadout A hnormal hUsup (Sum.inl (Sum.inl delta))`. -/
noncomputable def Basis26.Source.privateStaticPReadout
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
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) →ₗ[F2] F2 :=
  (Finsupp.lapply (Sum.inl (source.privatePStaticIndex A slot))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- A private `Ω₁` `P`-readout is the matching core-`P` terminal coefficient.

Analogue of `Basis26.Source.privateDeltaReadout_pDeltaTail`. The only change is the fine
index, `Sum.inl (Sum.inr o)` instead of `Sum.inl (Sum.inl (Sum.inr j))`, which lands on
`FinePartition.tailOmegaPIndex H (Sum.inr (Sum.inl o))` instead of
`tailOmegaPIndex H (Sum.inl j)`. -/
theorem Basis26.Source.privateStaticPReadout_pOmega1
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (o : source.finePartition.omega1) :
    source.privateStaticPReadout A hnormal hUsup
        (Sum.inl (Sum.inr (source.omega1IndexEquiv o))) x =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U x)
        (FinePartition.tailOmegaPIndex source.finePartition
          (Sum.inr (Sum.inl o))) := by
  let slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count :=
    Sum.inl (Sum.inr (source.omega1IndexEquiv o))
  have hhead :
      source.privateStaticHeadIndex A slot =
        Sum.inr (Sum.inl (Sum.inr o)) := by
    unfold Basis26.Source.privateStaticHeadIndex
      Basis26.Source.privateStaticFineIndex slot
    change Sum.inr
        (source.nonDeltaCountEquiv.symm
          (Sum.inl (Sum.inr (source.omega1IndexEquiv o)))) =
      Sum.inr (Sum.inl (Sum.inr o))
    congr 1
    rw [← source.nonDeltaCountEquiv_apply_omega1_eq o]
    exact source.nonDeltaCountEquiv.symm_apply_apply _
  have hroute := source.privateStaticPHead_route A slot
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (source.privatePStaticIndex A slot)) =
        Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousPHeadTargetIndex
            source.finePartition (source.privateStaticHeadIndex A slot))) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    exact hroute.symm
  unfold Basis26.Source.privateStaticPReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rw [hinverse]
  rw [hhead]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x)))
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
          (Sum.inr (Sum.inl (Sum.inr o))))) = _
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  let fine :
      FinePartition.A7.CoefficientShear.FineNonDeltaIndex
        source.finePartition :=
    Sum.inl (Sum.inr o)
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv
        A hnormal hUsup source.finePartition x))
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Sum.inl (Sum.inl fine)))))) = _
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_nonDeltaP]
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedIndex
        source.finePartition :=
    Sum.inl (Sum.inr o)
  change
    (source.sharedA2.fullA2FineMatchedCoordinateEquiv
      A hnormal hUsup source.finePartition x)
      (source.sharedA2.fullA2FineMatchedPIndex
        source.finePartition matched) = _
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
  rfl

/-- A private `Ω₂` `P`-readout is the matching core-`P` terminal coefficient. -/
theorem Basis26.Source.privateStaticPReadout_pOmega2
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (o : source.finePartition.omega2) :
    source.privateStaticPReadout A hnormal hUsup
        (Sum.inr (source.omega2IndexEquiv o)) x =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U x)
        (FinePartition.tailOmegaPIndex source.finePartition
          (Sum.inr (Sum.inr o))) := by
  let slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count :=
    Sum.inr (source.omega2IndexEquiv o)
  have hhead :
      source.privateStaticHeadIndex A slot =
        Sum.inr (Sum.inr o) := by
    unfold Basis26.Source.privateStaticHeadIndex
      Basis26.Source.privateStaticFineIndex slot
    change Sum.inr
        (source.nonDeltaCountEquiv.symm
          (Sum.inr (source.omega2IndexEquiv o))) =
      Sum.inr (Sum.inr o)
    congr 1
    rw [← source.nonDeltaCountEquiv_apply_omega2_eq o]
    exact source.nonDeltaCountEquiv.symm_apply_apply _
  have hroute := source.privateStaticPHead_route A slot
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inl (source.privatePStaticIndex A slot)) =
        Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousPHeadTargetIndex
            source.finePartition (source.privateStaticHeadIndex A slot))) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    exact hroute.symm
  unfold Basis26.Source.privateStaticPReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rw [hinverse]
  rw [hhead]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv
          A hnormal hUsup source.finePartition x)))
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
          (Sum.inr (Sum.inr o)))) = _
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  let fine :
      FinePartition.A7.CoefficientShear.FineNonDeltaIndex
        source.finePartition :=
    Sum.inr o
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv
        A hnormal hUsup source.finePartition x))
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Sum.inl (Sum.inl fine)))))) = _
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_nonDeltaP]
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedIndex
        source.finePartition :=
    Sum.inr o
  change
    (source.sharedA2.fullA2FineMatchedCoordinateEquiv
      A hnormal hUsup source.finePartition x)
      (source.sharedA2.fullA2FineMatchedPIndex
        source.finePartition matched) = _
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
  rfl

/-! ### The slot-generic readout

`Basis26.Source.privateDeltaReadout` and `Basis26.Source.a7PsiCoordinate` are the same
composite map, differing only in the `Finsupp.lapply` index, and so is `privateStaticPReadout`
above. Naming that composite once lets the two transport lemmas proved slot by slot for the
`Δ` tail (`privateDeltaReadout_ambientShear`, `ambientPrivateDeltaReadout_embedded`) be
proved once for every static index; their proofs never inspect the slot.
-/

/-- Any simultaneous static coordinate, read after the Lemma A.2 change and both A₇
changes and before the A₁₁ shear.

`Basis26.Source.privateDeltaReadout A hnormal hUsup slot` is this at
`source.privateDeltaStaticIndex A slot`, and
`Basis26.Source.privateStaticPReadout A hnormal hUsup slot` is this at
`source.privatePStaticIndex A slot`, both definitionally. -/
noncomputable def Basis26.Source.simultaneousStaticReadout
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
    (source : Basis26.Source A hPairDis)
    (static : source.simultaneousStaticIndex A) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) →ₗ[F2] F2 :=
  (Finsupp.lapply (Sum.inl static)).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- The `P`-copy private readout is the generic static readout at the `P`
static index. -/
theorem Basis26.Source.privateStaticPReadout_eq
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
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.privateStaticPReadout A hnormal hUsup slot =
      source.simultaneousStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A slot) :=
  rfl

/-- The private `Δ` readout is the generic static readout at the private
`Δ` static index. -/
theorem Basis26.Source.privateDeltaReadout_eq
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
    (source : Basis26.Source A hPairDis)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot =
      source.simultaneousStaticReadout A hnormal hUsup
        (source.privateDeltaStaticIndex A slot) :=
  rfl

/-- The A₁₁ ambient shear preserves every static readout.

Slot-generic form of `Basis26.Source.privateDeltaReadout_ambientShear`: the Step-3 ambient map
is the identity (Step 3 of Section 5.5 of the paper changes only the `u` basis and re-partitions
the `A₁₁` rows). -/
theorem Basis26.Source.simultaneousStaticReadout_ambientShear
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (static : source.simultaneousStaticIndex A) :
    source.simultaneousStaticReadout A hnormal hUsup static
        (FinePartition.A11.AmbientShear.fineA11AmbientShear
          A source.finePartition x) =
      source.simultaneousStaticReadout A hnormal hUsup static x := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]

/-- Embedding the full-variable coordinates into the original ambient space and applying the
complete coordinate change gives the readout sheared by the Step-1 `y` and `z` shears and the A₁₁
shear, for every static index.

Slot-generic form of `Basis26.Source.ambientPrivateDeltaReadout_embedded`. -/
theorem Basis26.Source.ambientStaticReadout_embedded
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (static : source.simultaneousStaticIndex A) :
    source.ambientStaticReadout A hnormal hUsup static
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) x) =
      source.simultaneousStaticReadout A hnormal hUsup static
        (FinePartition.A11.AmbientShear.fineA11AmbientShear
          A source.finePartition
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                source.finePartition)
              (FinePartition.Step1.step1AmbientShear A source.finePartition
                x)))) := by
  let sheared :=
    FinePartition.A11.AmbientShear.fineA11AmbientShear
      A source.finePartition
      (FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
          source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition x)))
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition sheared
  have horiginal :
      source.sharedA2.fullBasis26OriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) x) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y := by
    induction x using Finsupp.induction with
    | zero => simp [y, sheared]
    | single_add j a x hj ha ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply]
        rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
          LinearEquiv.trans_apply]
        simp [y, sheared]
  have hrefine :
      source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
          A source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) y) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition y) := by
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j a y hj ha ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  unfold Basis26.Source.ambientStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lapply_apply]
  rw [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply, horiginal, hrefine]
  unfold Basis26.Source.simultaneousStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
  rw [Finsupp.embDomain_eq_mapDomain]

/-! ### From the coefficient level to the ambient level for `Ω`

The lemmas below mirror, in order, the `Δ`-tail lemmas
`Basis26.Source.firstKernelAtom_privateDelta_eq_zero` /
`fourwiseKernelAtom_privateDelta_eq_zero` (in `Grassmann.Pseudorandom.Basis26.DeltaCoordinates`),
`Basis26.Source.ambientPrivateDeltaReadout_ignoresKernelBlocks`
(in `Grassmann.Pseudorandom.Basis26.Private.DeltaReadout`),
`Basis26.Source.thirdQuotientPrivateDeltaReadout_eq_embedded`
(in `Grassmann.Pseudorandom.Eq30.FourthSource.StaticFrequency`) and
`Basis26.Source.fourthSourcePrivateDeltaReadout_qDeltaTail`
(in `Grassmann.Pseudorandom.Eq30.FourthSource.TailReadout`).

Here the two quotient-kernel blocks are the bases of the four-wise intersection of
the row spaces and of the intersection of the first three (the rows `g` and `r` of
§5.1). Two differences from the `Δ` development:

* the kernel-atom lemmas are proved once for every private static `P` slot rather than slot by
  slot, and
* the two middle layers (`thirdQuotientStaticReadout`, `fourthSourceStaticReadout`) are stated
  at a general `static : source.simultaneousStaticIndex A`, so that the `Δ` copies are
  definitionally instances of them.
-/

/-- No private static `P` copy receives a first-three quotient-kernel atom.

Slot-generic form of `Basis26.Source.firstKernelAtom_privateDelta_eq_zero`; the
`Δ`-tail case is the `Sum.inl (Sum.inl ·)` branch. -/
theorem Basis26.Source.firstKernelAtom_privateStaticP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  rcases slot with (delta | omega) | omega
  · simp [staticKernel, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex]
  · simp [staticKernel, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticOmega1PIndex]
  · simp [staticKernel, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticOmega2PIndex]

/-- No private static `P` copy receives a fourwise quotient-kernel atom. -/
theorem Basis26.Source.fourwiseKernelAtom_privateStaticP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  rcases slot with (delta | omega) | omega
  · simp [staticKernel, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex]
  · simp [staticKernel, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticOmega1PIndex]
  · simp [staticKernel, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticOmega2PIndex]

/-- The two quotient-kernel blocks do not affect any private static `P`
readout.

Slot-generic mirror of
`Basis26.Source.ambientPrivateDeltaReadout_ignoresKernelBlocks`. -/
theorem Basis26.Source.ambientPrivateStaticPReadout_ignoresKernelBlocks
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
    (source : Basis26.Source A hPairDis)
    (coords :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.ambientStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A slot) coords =
      source.ambientStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A slot)
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) :=
  source.ambientStaticReadout_ignoresKernelBlocks
    A hnormal hUsup (source.privatePStaticIndex A slot)
    (fun firstKernel a =>
      source.firstKernelAtom_privateStaticP_eq_zero A firstKernel a slot)
    (fun fourwiseKernel a =>
      source.fourwiseKernelAtom_privateStaticP_eq_zero A fourwiseKernel a slot)
    coords

/-- Any simultaneous static coordinate, read after restricting to the twice-quotiented ambient
space.

Slot-generic form of `Basis26.Source.thirdQuotientPrivateDeltaReadout`. -/
noncomputable def Basis26.Source.thirdQuotientStaticReadout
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
    (source : Basis26.Source A hPairDis)
    (static : source.simultaneousStaticIndex A) :
    NormalForm.BlockCount.FirstThreeQuotientAmbient A →ₗ[F2] F2 :=
  (source.ambientStaticReadout A hnormal hUsup static).comp
    ((Finsupp.lmapDomain F2 F2
      (Function.Embedding.inl.trans Function.Embedding.inl)).comp
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.toLinearMap)

/-- A quotient static readout is the ambient readout of its embedded
full-variable coordinates.

Slot-generic form of
`Basis26.Source.thirdQuotientPrivateDeltaReadout_eq_embedded`. -/
theorem Basis26.Source.thirdQuotientStaticReadout_eq_embedded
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
    (source : Basis26.Source A hPairDis)
    (static : source.simultaneousStaticIndex A)
    (y : NormalForm.BlockCount.FirstThreeQuotientAmbient A) :
    source.thirdQuotientStaticReadout A hnormal hUsup static y =
      source.ambientStaticReadout A hnormal hUsup static
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr y)) := by
  unfold Basis26.Source.thirdQuotientStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.embDomain_eq_mapDomain]

/-- Any simultaneous static coordinate, read from a complete fourth coefficient source.

Slot-generic form of `Basis26.Source.fourthSourcePrivateDeltaReadout`. -/
noncomputable def Basis26.Source.fourthSourceStaticReadout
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
    (source : Basis26.Source A hPairDis)
    (static : source.simultaneousStaticIndex A) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2) →ₗ[F2] F2 :=
  (source.thirdQuotientStaticReadout A hnormal hUsup static).comp
    ((Basis26.TripleQuotientRowSpace A 3).subtype.comp
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm.toLinearMap.comp
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm.toLinearMap))

/-- The fourth-row source private `Ω₁` `P`-readout is the matching core-`P` terminal basis
coefficient after the common Step-1 `Y`-pivot change of coordinates.

Analogue of `Basis26.Source.fourthSourcePrivateDeltaReadout_qDeltaTail`. -/
theorem Basis26.Source.fourthSourceStaticReadout_pOmega1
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
    (source : Basis26.Source A hPairDis)
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (o : source.finePartition.omega1) :
    let coefficient :=
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f
    let step1Coefficient :=
      FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition) coefficient.1
    source.fourthSourceStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A
          (Sum.inl (Sum.inr (source.omega1IndexEquiv o)))) f =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U step1Coefficient)
        (FinePartition.tailOmegaPIndex source.finePartition
          (Sum.inr (Sum.inl o))) := by
  dsimp
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  unfold Basis26.Source.fourthSourceStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change source.thirdQuotientStaticReadout A hnormal hUsup
      (source.privatePStaticIndex A
        (Sum.inl (Sum.inr (source.omega1IndexEquiv o))))
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm coefficient).1 = _
  rw [Basis26.Source.thirdQuotientStaticReadout_eq_embedded]
  rw [Basis26.FourthRow.tripleQuotientEquivCoefficient_repr]
  rw [source.ambientStaticReadout_embedded A hnormal hUsup]
  rw [source.simultaneousStaticReadout_ambientShear A hnormal hUsup]
  refine Eq.trans (source.privateStaticPReadout_pOmega1 A hnormal hUsup
    (FinePartition.Step1.step1ZAmbientShear A U
      (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
        source.finePartition)
      (FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition)
        (FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1))) o) ?_
  rw [Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1ZAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1AmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1AmbientShear]

/-- The fourth-row source private `Ω₂` `P`-readout is the matching core-`P` terminal basis
coefficient after the common Step-1 `Y`-pivot change of coordinates. -/
theorem Basis26.Source.fourthSourceStaticReadout_pOmega2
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
    (source : Basis26.Source A hPairDis)
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (o : source.finePartition.omega2) :
    let coefficient :=
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f
    let step1Coefficient :=
      FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition) coefficient.1
    source.fourthSourceStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A
          (Sum.inr (source.omega2IndexEquiv o))) f =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U step1Coefficient)
        (FinePartition.tailOmegaPIndex source.finePartition
          (Sum.inr (Sum.inr o))) := by
  dsimp
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  unfold Basis26.Source.fourthSourceStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change source.thirdQuotientStaticReadout A hnormal hUsup
      (source.privatePStaticIndex A (Sum.inr (source.omega2IndexEquiv o)))
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm coefficient).1 = _
  rw [Basis26.Source.thirdQuotientStaticReadout_eq_embedded]
  rw [Basis26.FourthRow.tripleQuotientEquivCoefficient_repr]
  rw [source.ambientStaticReadout_embedded A hnormal hUsup]
  rw [source.simultaneousStaticReadout_ambientShear A hnormal hUsup]
  refine Eq.trans (source.privateStaticPReadout_pOmega2 A hnormal hUsup
    (FinePartition.Step1.step1ZAmbientShear A U
      (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
        source.finePartition)
      (FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition)
        (FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1))) o) ?_
  rw [Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1ZAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1AmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1AmbientShear]

end Grassmann.Pseudorandom
