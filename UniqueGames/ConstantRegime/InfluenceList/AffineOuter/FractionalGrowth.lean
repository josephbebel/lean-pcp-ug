import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.RaoGrowth
import UniqueGames.ConstantRegime.InfluenceList.Projection.MosselFractionalCompiler

/-!
# Source-level completion for the fractional projection-Mossel route

This file packages the ordinary-soundness fractional projection-Mossel route at
the source level.  The old growth completion uses rectangular list budgets.
The fractional route instead compiles from the direct product-overlap threshold
`kappa` and asks the PCP front end for the single scalar budget

`(((deg * leftCoordCard * M) * (B * M) * s) / kappa) <= nu`.

The genuinely external remaining input is this scalar feasibility theorem for
the concrete PCP front end; everything after that is internal packaging.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open Filter
open scoped BigOperators
open scoped Topology

noncomputable section

universe w

namespace SuccRightProjectionSourceOuterDataCore

variable {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
variable {Source : Type w} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {φ : Source}

/--
Common-padded product-overlap witness selected from quantitative growth bounds.
This keeps the fractional compiler on the direct `kappa` threshold rather than
passing through the older no-common/list threshold.
-/
def quantitativeMosselProductOverlapWitness
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (Hgrowth :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapGrowthBounds
        (projectionBlockCommonSquarePadUniformAtomLower q D.G.leftCoordCard params.ρ)
        (projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ)
        params.r) :
    Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapWitness
      q D.G.leftCoordCard params.ρ params.r (params.η / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  exact
    Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapWitness_of_uniformAtomMixtureCorrelation
      (Hgrowth.quantitative.witness (div_pos params.hη hq_pos))

/--
Compile one core outer datum from an explicit common-padded product-overlap
witness using the fractional soundness theorem.
-/
def compileFromCommonPaddedProductOverlapWitnessFractional
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (W :
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapWitness
        q D.G.leftCoordCard params.ρ params.r (params.η / (q : ℝ)))
    (hscalar :
      (((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
            ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
          ((D.B : ℝ) *
            ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
          D.s) / W.kappa ≤ params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  letI : Nonempty D.G.U := D.hU
  letI : NeZero D.deg := D.hdeg
  have hbranches :=
    D.G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedProductOverlapWitness_fractional
      (q := q) (ρ := params.ρ) (r := params.r) (η := params.η)
      (ν := params.ν) (epsOut := params.epsOut) (s := D.s) (B := D.B)
      params.hρ0 params.hρ1 W D.rightDegree params.hepsOut hscalar htau
  let out :
      LongCodeCompressedUGGapOutput (IsYes φ) ε δ :=
    (D.G.toSuccRightProjectionOuter).nativeFoldedProjectionUGGapOutput_of_halfSlack
      (q := q) (ρ := params.ρ) (ε := ε) (δ := δ) (p := IsYes φ)
      hε ⟨params.hρ0, le_of_lt params.hρ1⟩
      (by
        intro hyes
        rcases hbranches.1 (D.completeness hyes) with ⟨ℓ, hℓ⟩
        refine ⟨ℓ, ?_⟩
        exact (by linarith [params.hcompleteSlack] : 1 - ε / 2 ≤
          1 - params.epsOut - longCodeDictatorCompletenessLoss q params.ρ).trans hℓ)
      (by
        intro hno ℓ
        exact (hbranches.2 (D.soundness hno) ℓ).trans params.htarget)
  refine
    { output := out
      sizeBounds := ?_
      labelCardBound := ?_ }
  · exact
      (D.G.toSuccRightProjectionOuter).nativeFoldedProjectionUGGapOutput_of_halfSlack_sizeBounds
        (q := q) (ρ := params.ρ) (ε := ε) (δ := δ) (p := IsYes φ)
        hε ⟨params.hρ0, le_of_lt params.hρ1⟩
        (by
          intro hyes
          rcases hbranches.1 (D.completeness hyes) with ⟨ℓ, hℓ⟩
          refine ⟨ℓ, ?_⟩
          exact (by linarith [params.hcompleteSlack] : 1 - ε / 2 ≤
            1 - params.epsOut - longCodeDictatorCompletenessLoss q params.ρ).trans hℓ)
        (by
          intro hno ℓ
          exact (hbranches.2 (D.soundness hno) ℓ).trans params.htarget)
        D.vertexBudget D.labelBudget D.edgeBudget
  · dsimp [out, ProjectionOuter.nativeFoldedProjectionUGGapOutput_of_halfSlack]
    exact le_rfl

/--
The exact fractional scalar budget selected by quantitative Mossel/MIST growth
for one source-core datum.
-/
def mosselMISTGrowthFractionalSoundBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hcorr :
      projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
        params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) : Prop :=
  let Hgrowth :=
    projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
      q D.G.leftCoordCard params.hρ1 hcorr hr0 hr1
  let W := D.quantitativeMosselProductOverlapWitness Hgrowth
  (((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
        ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
      ((D.B : ℝ) *
        ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
      D.s) / W.kappa ≤ params.ν

/--
Per-instance fractional growth-side obligations after the actual quantitative
MIST theorem supplies the common-padded product-overlap witness.
-/
structure MosselMISTFractionalGrowthBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ) where
  corrBound :
    projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
      params.r
  r_pos : 0 < params.r
  r_lt_one : params.r < 1
  soundBudget :
    D.mosselMISTGrowthFractionalSoundBudget corrBound r_pos r_lt_one
  tau_le_one : qaryGaussianBenchmark q params.r + params.η ≤ 1

/--
Compile one source-core datum from the bundled fractional growth budget.
-/
def compileFromMosselMISTFractionalGrowthBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (budget : D.MosselMISTFractionalGrowthBudget) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  let Hgrowth :=
    projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
      q D.G.leftCoordCard params.hρ1
      budget.corrBound budget.r_pos budget.r_lt_one
  let W := D.quantitativeMosselProductOverlapWitness Hgrowth
  exact
    D.compileFromCommonPaddedProductOverlapWitnessFractional hε W
      (by
        simpa [mosselMISTGrowthFractionalSoundBudget, Hgrowth, W]
          using budget.soundBudget)
      budget.tau_le_one

/--
Choose a feasible source-core index from convergence of the exact fractional
product-overlap budget.  Once the concrete PCP front end supplies a sequence
whose fractional budget tends to zero, one instance supplies the bundled
`MosselMISTFractionalGrowthBudget`.
-/
theorem exists_mosselMISTFractionalGrowthBudget_of_fractional_budget_tendsto_zero
    (Dseq :
      ℕ →
        SuccRightProjectionSourceOuterDataCore.{w}
          (qOuter := qOuter) (q := q)
          IsYes ordinarySize params φ)
    (hcorr :
      ∀ k : ℕ,
        projectionBlockMixtureCorrelationBound (Dseq k).G.leftCoordCard params.ρ ≤
          params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1)
    (hlim :
      Tendsto
        (fun k : ℕ =>
          let D := Dseq k
          let Hgrowth :=
            projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
              q D.G.leftCoordCard params.hρ1 (hcorr k) hr0 hr1
          let W := D.quantitativeMosselProductOverlapWitness Hgrowth
          (((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
            ((D.B : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
            D.s) / W.kappa)
        atTop (nhds (0 : ℝ)))
    (hν : 0 < params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    ∃ k : ℕ, (Dseq k).MosselMISTFractionalGrowthBudget := by
  have hev_lt :
      ∀ᶠ k : ℕ in atTop,
        (let D := Dseq k
         let Hgrowth :=
          projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
            q D.G.leftCoordCard params.hρ1 (hcorr k) hr0 hr1
         let W := D.quantitativeMosselProductOverlapWitness Hgrowth
         (((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
            ((D.B : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
            D.s) / W.kappa) < params.ν :=
    hlim.eventually_lt_const hν
  have hev_le :
      ∀ᶠ k : ℕ in atTop,
        (let D := Dseq k
         let Hgrowth :=
          projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
            q D.G.leftCoordCard params.hρ1 (hcorr k) hr0 hr1
         let W := D.quantitativeMosselProductOverlapWitness Hgrowth
         (((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
            ((D.B : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
            D.s) / W.kappa) ≤ params.ν := by
    filter_upwards [hev_lt] with k hk
    exact le_of_lt hk
  rcases eventually_atTop.mp hev_le with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  refine
    { corrBound := hcorr K
      r_pos := hr0
      r_lt_one := hr1
      soundBudget := ?_
      tau_le_one := htau }
  simpa [mosselMISTGrowthFractionalSoundBudget]
    using hK K le_rfl

end SuccRightProjectionSourceOuterDataCore

/--
Concrete fractional-feasible projection PCP front end, already equipped with
the actual Mossel/MIST product-overlap growth data needed by the
successor-right folded long-code compiler.

For each positive final `(ε, δ)` and source instance, the fields provide the
finite affine-projection outer data, ordinary completeness/soundness, native
folded size bounds, and the exact fractional scalar budget

`(((deg * leftCoordCard * M) * (B * M) * s) / kappa) <= nu`.
-/
structure ConcreteFractionalFeasibleProjectionPCP
    {qOuter : ℕ} [NeZero qOuter]
    (Source : Type w) (IsYes : Source → Prop) where
  size : ℝ → ℝ → Source → ℕ
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  outerData :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q hε hδ)
        IsYes (size ε δ) (scalars hε hδ) φ
  growthBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      (outerData hε hδ φ).MosselMISTFractionalGrowthBudget

namespace ConcreteFractionalFeasibleProjectionPCP

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/-- The compiled output for one source instance in the fractional growth route. -/
def compiledOutput
    (H : ConcreteFractionalFeasibleProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) :
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    SuccRightProjectionCompiledOutput
      (H.q hε hδ) (H.size ε δ φ) (IsYes φ) ε δ := by
  let : NeZero (H.q hε hδ) := H.hq0 hε hδ
  exact (H.outerData hε hδ φ).compileFromMosselMISTFractionalGrowthBudget hε
    (H.growthBudget hε hδ φ)

/-- Fixed-alphabet output family from the fractional growth source interface. -/
def outputFamily
    (H : ConcreteFractionalFeasibleProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (H.size ε δ) ε δ := by
  let q := H.q hε hδ
  letI : NeZero q := H.hq0 hε hδ
  let compiled :
      ∀ φ : Source,
        SuccRightProjectionCompiledOutput q (H.size ε δ φ) (IsYes φ) ε δ := by
    intro φ
    exact H.compiledOutput hε hδ φ
  let output : ∀ φ : Source, LongCodeCompressedUGGapOutput (IsYes φ) ε δ := by
    intro φ
    exact (compiled φ).output
  let family : LongCodeCompressedUGGapOutputFamily IsYes (H.size ε δ) ε δ :=
    { output := output
      sizeBounds := by
        intro φ
        dsimp [output]
        exact (compiled φ).sizeBounds }
  exact
    { family := family
      labelBound := q
      labelCardBound := by
        intro φ
        dsimp [output]
        have hcard : Fintype.card (LongCodeValue q) = q := by
          simp [q, LongCodeValue, ZMod.card]
        exact (compiled φ).labelCardBound.trans (le_of_eq hcard) }

/--
Fractional quantitative growth source data gives the final fixed-alphabet
Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : ConcreteFractionalFeasibleProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := H.size
  output := by
    intro ε δ hε hδ
    exact H.outputFamily hε hδ

end ConcreteFractionalFeasibleProjectionPCP

/--
Sequence version of `ConcreteFractionalFeasibleProjectionPCP`.  For each final
`(ε, δ)` and source instance, the front end may provide a sequence of
projection PCP candidates.  If the exact fractional Mossel budget for that
sequence tends to zero, then one index can be chosen to obtain the concrete
fractional-feasible projection PCP above.
-/
structure ConcreteFractionalFeasibleProjectionPCPSequence
    {qOuter : ℕ} [NeZero qOuter]
    (Source : Type w) (IsYes : Source → Prop) where
  size : ℝ → ℝ → Source → ℕ
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  ν_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      0 < (scalars hε hδ).ν
  r_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      0 < (scalars hε hδ).r
  r_lt_one :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      (scalars hε hδ).r < 1
  tau_le_one :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      qaryGaussianBenchmark (q hε hδ) (scalars hε hδ).r +
          (scalars hε hδ).η ≤ 1
  outerDataSeq :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      ℕ →
        SuccRightProjectionSourceOuterDataCore.{w}
          (qOuter := qOuter) (q := q hε hδ)
          IsYes (size ε δ) (scalars hε hδ) φ
  corrBound :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) (k : ℕ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      projectionBlockMixtureCorrelationBound
          ((outerDataSeq hε hδ φ) k).G.leftCoordCard
          (scalars hε hδ).ρ
        ≤ (scalars hε hδ).r
  fractionalBudget_tendsto_zero :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      Tendsto
        (fun k : ℕ =>
          let params := scalars hε hδ
          let D := (outerDataSeq hε hδ φ) k
          let Hgrowth :=
            projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
              (q hε hδ) D.G.leftCoordCard params.hρ1
              (corrBound hε hδ φ k) (r_pos hε hδ) (r_lt_one hε hδ)
          let W := D.quantitativeMosselProductOverlapWitness Hgrowth
          (((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget (q hε hδ) W.Lblock) *
            ((D.B : ℝ) *
              ProjectionOuter.commonPaddedAnswerBlockBudget (q hε hδ) W.Lblock) *
            D.s) / W.kappa)
        atTop (nhds (0 : ℝ))

namespace ConcreteFractionalFeasibleProjectionPCPSequence

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/-- A feasible index selected from the fractional budget convergence theorem. -/
def chosenIndex
    (H : ConcreteFractionalFeasibleProjectionPCPSequence.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) : ℕ := by
  letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
  exact Classical.choose
    (SuccRightProjectionSourceOuterDataCore.exists_mosselMISTFractionalGrowthBudget_of_fractional_budget_tendsto_zero
      (q := H.q hε hδ)
      (params := H.scalars hε hδ)
      (H.outerDataSeq hε hδ φ)
      (H.corrBound hε hδ φ)
      (H.r_pos hε hδ) (H.r_lt_one hε hδ)
      (by
        simpa using H.fractionalBudget_tendsto_zero hε hδ φ)
      (H.ν_pos hε hδ) (H.tau_le_one hε hδ))

/-- The selected index carries the bundled fractional Mossel growth budget. -/
theorem chosenBudget
    (H : ConcreteFractionalFeasibleProjectionPCPSequence.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) :
    let : NeZero (H.q hε hδ) := H.hq0 hε hδ
    ((H.outerDataSeq hε hδ φ) (H.chosenIndex hε hδ φ)).MosselMISTFractionalGrowthBudget := by
  let : NeZero (H.q hε hδ) := H.hq0 hε hδ
  unfold chosenIndex
  exact Classical.choose_spec
    (SuccRightProjectionSourceOuterDataCore.exists_mosselMISTFractionalGrowthBudget_of_fractional_budget_tendsto_zero
      (q := H.q hε hδ)
      (params := H.scalars hε hδ)
      (H.outerDataSeq hε hδ φ)
      (H.corrBound hε hδ φ)
      (H.r_pos hε hδ) (H.r_lt_one hε hδ)
      (by
        simpa using H.fractionalBudget_tendsto_zero hε hδ φ)
      (H.ν_pos hε hδ) (H.tau_le_one hε hδ))

/--
A sequence front end whose exact fractional budget tends to zero yields the
concrete fractional-feasible projection PCP endpoint.
-/
def toConcreteFractionalFeasibleProjectionPCP
    (H : ConcreteFractionalFeasibleProjectionPCPSequence.{w}
      (qOuter := qOuter) Source IsYes) :
    ConcreteFractionalFeasibleProjectionPCP
      (qOuter := qOuter) Source IsYes where
  size := H.size
  q := H.q
  hq0 := H.hq0
  scalars := H.scalars
  outerData := by
    intro ε δ hε hδ φ
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    exact (H.outerDataSeq hε hδ φ) (H.chosenIndex hε hδ φ)
  growthBudget := by
    intro ε δ hε hδ φ
    let : NeZero (H.q hε hδ) := H.hq0 hε hδ
    exact H.chosenBudget hε hδ φ

/--
The sequence form of the concrete fractional-feasible PCP theorem implies the
final fixed-alphabet Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : ConcreteFractionalFeasibleProjectionPCPSequence.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  H.toConcreteFractionalFeasibleProjectionPCP.toSourceFixedAlphabetUGCTheorem

end ConcreteFractionalFeasibleProjectionPCPSequence

namespace PCPMax3LIN

namespace SourceUniformBoundedOccurrenceMax3LINPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
The concrete Rao fractional scalar budget for one source instance.  This is
the isolated PCP-front-end feasibility obligation for the ordinary-soundness
fractional projection-Mossel route.
-/
def raoMosselMISTFractionalSoundBudget
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes)
    {q : ℕ} [NeZero q]
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (hepsOut : 0 < params.epsOut)
    (s : ℝ) (hs : 0 < s) (φ : Source)
    (hcorr :
      projectionBlockMixtureCorrelationBound
          (H.toBoundedOccurrenceMax3LINHardness.raoAffineProjectionOuter
            params.epsOut s hepsOut hs φ).leftCoordCard params.ρ
        ≤ params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) : Prop :=
  let HB := H.toBoundedOccurrenceMax3LINHardness
  let G := HB.raoAffineProjectionOuter params.epsOut s hepsOut hs φ
  let Hgrowth :=
    projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
      q G.leftCoordCard params.hρ1 hcorr hr0 hr1
  let hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  let W :=
    Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapWitness_of_uniformAtomMixtureCorrelation
      (Hgrowth.quantitative.witness (div_pos params.hη hq_pos))
  (((BoundedOccurrenceMax3LINHardness.raoOuterDegree s hs : ℝ) *
        (G.leftCoordCard : ℝ) *
        ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
      ((HB.raoOuterRightDegreeBound params.epsOut s hepsOut hs : ℝ) *
        ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock) *
      s) / W.kappa ≤ params.ν

/--
Concrete scalar-growth completion data for the source-uniform bounded
occurrence Max-3LIN/Rao front end using the fractional product-overlap route.
-/
structure FractionalMosselMISTGrowthCompletion
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes) where
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  epsOut_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      0 < (scalars hε hδ).epsOut
  s : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℝ
  s_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      0 < s hε hδ
  corrBound :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      let params := scalars hε hδ
      let hepsOut := epsOut_pos hε hδ
      let hs := s_pos hε hδ
      projectionBlockMixtureCorrelationBound
          (H.toBoundedOccurrenceMax3LINHardness.raoAffineProjectionOuter
            params.epsOut (s hε hδ) hepsOut hs φ).leftCoordCard params.ρ
        ≤ params.r
  r_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      0 < (scalars hε hδ).r
  r_lt_one :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      (scalars hε hδ).r < 1
  tau_le_one :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      qaryGaussianBenchmark (q hε hδ) (scalars hε hδ).r +
          (scalars hε hδ).η ≤ 1
  soundBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      let params := scalars hε hδ
      let hepsOut := epsOut_pos hε hδ
      let hs := s_pos hε hδ
      let hcorr := corrBound hε hδ φ
      H.raoMosselMISTFractionalSoundBudget params hepsOut (s hε hδ) hs φ
        hcorr (r_pos hε hδ) (r_lt_one hε hδ)

namespace FractionalMosselMISTGrowthCompletion

variable
  {H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
    Source IsYes}

/-- The source-size function induced by the concrete Rao quantitative envelope. -/
def size (C : FractionalMosselMISTGrowthCompletion H) (ε δ : ℝ) (φ : Source) : ℕ :=
  if hε : 0 < ε then
    if hδ : 0 < δ then
      letI : NeZero (C.q hε hδ) := C.hq0 hε hδ
      let params := C.scalars hε hδ
      H.raoMosselMISTCoreSize params (C.epsOut_pos hε hδ)
        (C.s hε hδ) (C.s_pos hε hδ) φ
    else 0
  else 0

/--
The Rao/Max-3LIN fractional growth completion is a concrete
fractional-feasible projection PCP front end in the sense of
`ConcreteFractionalFeasibleProjectionPCP`.
-/
def toConcreteFractionalFeasibleProjectionPCP
    (C : FractionalMosselMISTGrowthCompletion H) :
    ConcreteFractionalFeasibleProjectionPCP
      (qOuter := 2) Source IsYes where
  size := C.size
  q := C.q
  hq0 := C.hq0
  scalars := C.scalars
  outerData := by
    intro ε δ hε hδ φ
    let : NeZero (C.q hε hδ) := C.hq0 hε hδ
    let params := C.scalars hε hδ
    let hepsOut := C.epsOut_pos hε hδ
    let s := C.s hε hδ
    let hs := C.s_pos hε hδ
    let hcorr := C.corrBound hε hδ φ
    have hsizeφ :
        H.raoMosselMISTCoreSize params hepsOut s hs φ ≤ C.size ε δ φ := by
      dsimp [size]
      rw [dite_eq_left hε, dite_eq_left hδ]
    exact
      H.raoMosselMISTCoreData params hepsOut s hs φ (C.size ε δ) hsizeφ
        hcorr (C.r_pos hε hδ) (C.r_lt_one hε hδ)
  growthBudget := by
    intro ε δ hε hδ φ
    let : NeZero (C.q hε hδ) := C.hq0 hε hδ
    let params := C.scalars hε hδ
    let hepsOut := C.epsOut_pos hε hδ
    let s := C.s hε hδ
    let hs := C.s_pos hε hδ
    let hcorr := C.corrBound hε hδ φ
    have hsizeφ :
        H.raoMosselMISTCoreSize params hepsOut s hs φ ≤ C.size ε δ φ := by
      dsimp [size]
      rw [dite_eq_left hε, dite_eq_left hδ]
    let D :=
      H.raoMosselMISTCoreData params hepsOut s hs φ (C.size ε δ) hsizeφ
        hcorr (C.r_pos hε hδ) (C.r_lt_one hε hδ)
    refine
      { corrBound := hcorr
        r_pos := C.r_pos hε hδ
        r_lt_one := C.r_lt_one hε hδ
        soundBudget := ?_
        tau_le_one := C.tau_le_one hε hδ }
    simpa [D, raoMosselMISTFractionalSoundBudget,
      SuccRightProjectionSourceOuterDataCore.mosselMISTGrowthFractionalSoundBudget,
      SuccRightProjectionSourceOuterDataCore.quantitativeMosselProductOverlapWitness,
      raoMosselMISTCoreData, hsizeφ]
      using C.soundBudget hε hδ φ

/--
For fixed positive verifier targets, the concrete Rao fractional growth
completion constructs the final compressed Unique Games output family.
-/
def outputFamily
    (C : FractionalMosselMISTGrowthCompletion H)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (C.size ε δ) ε δ := by
  let q := C.q hε hδ
  letI : NeZero q := C.hq0 hε hδ
  let params := C.scalars hε hδ
  let hepsOut := C.epsOut_pos hε hδ
  let s := C.s hε hδ
  let hs := C.s_pos hε hδ
  let ordinarySize : Source → ℕ := fun φ =>
    H.raoMosselMISTCoreSize params hepsOut s hs φ
  have hsize : C.size ε δ = ordinarySize := by
    funext φ
    dsimp [size, ordinarySize]
    rw [dite_eq_left hε, dite_eq_left hδ]
  let compiled :
      ∀ φ : Source,
        SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
    intro φ
    let hcorr := C.corrBound hε hδ φ
    have hsizeφ :
        H.raoMosselMISTCoreSize params hepsOut s hs φ ≤ ordinarySize φ := le_rfl
    let D :=
      H.raoMosselMISTCoreData params hepsOut s hs φ ordinarySize hsizeφ
        hcorr (C.r_pos hε hδ) (C.r_lt_one hε hδ)
    have budget : D.MosselMISTFractionalGrowthBudget := by
      refine
        { corrBound := hcorr
          r_pos := C.r_pos hε hδ
          r_lt_one := C.r_lt_one hε hδ
          soundBudget := ?_
          tau_le_one := C.tau_le_one hε hδ }
      simpa [D, raoMosselMISTFractionalSoundBudget,
        SuccRightProjectionSourceOuterDataCore.mosselMISTGrowthFractionalSoundBudget,
        SuccRightProjectionSourceOuterDataCore.quantitativeMosselProductOverlapWitness,
        raoMosselMISTCoreData, ordinarySize, hsizeφ]
        using C.soundBudget hε hδ φ
    exact D.compileFromMosselMISTFractionalGrowthBudget hε budget
  let output : ∀ φ : Source, LongCodeCompressedUGGapOutput (IsYes φ) ε δ := by
    intro φ
    exact (compiled φ).output
  let family : LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ :=
    { output := output
      sizeBounds := by
        intro φ
        dsimp [output]
        exact (compiled φ).sizeBounds }
  have hfamily :
      LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize ε δ := by
    exact
      { family := family
        labelBound := q
        labelCardBound := by
          intro φ
          dsimp [output]
          have hcard : Fintype.card (LongCodeValue q) = q := by
            simp [q, LongCodeValue, ZMod.card]
          exact (compiled φ).labelCardBound.trans (le_of_eq hcard) }
  rw [hsize]
  exact hfamily

/--
Concrete bounded-occurrence Max-3LIN/Rao fractional growth completion gives the
final fixed-alphabet Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (C : FractionalMosselMISTGrowthCompletion H) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  { size := C.size
    output := by
      intro ε δ hε hδ
      exact C.outputFamily hε hδ }

end FractionalMosselMISTGrowthCompletion

end SourceUniformBoundedOccurrenceMax3LINPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
