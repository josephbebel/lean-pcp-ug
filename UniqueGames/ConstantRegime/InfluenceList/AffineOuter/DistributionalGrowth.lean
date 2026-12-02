import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.FractionalGrowth
import UniqueGames.ConstantRegime.InfluenceList.Projection.DistributionalSoundness

/-!
# Source-level completion from distributional/fractional projection soundness

This file implements the corrected front-end route after the ordinary-soundness
Rao scalar path was isolated as the wrong final abstraction.  The ordinary
route pays a structural budget product; a DHK-style front end should instead
supply the compatible weighted edge-mass bound directly.  The structures below
package exactly that input and compile it to the fixed-alphabet Unique Games
output.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

universe w

namespace SuccRightProjectionSourceOuterDataCore

variable {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
variable {Source : Type w} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {φ : Source}

/--
Direct distributional/fractional soundness budget at the actual
Mossel/MIST-selected product-overlap witness.
-/
def mosselMISTGrowthDistributionalSoundBudget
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
  letI : Nonempty D.G.U := D.hU
  letI : NeZero D.deg := D.hdeg
  (D.G.toSuccRightProjectionOuter).WeightedFractionalSound
    ((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
      ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock)
    ((D.B : ℝ) * ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock)
    (W.kappa * params.ν)

/--
Per-instance obligations for the distributional front-end route.
-/
structure MosselMISTDistributionalGrowthBudget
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
    D.mosselMISTGrowthDistributionalSoundBudget corrBound r_pos r_lt_one
  tau_le_one : qaryGaussianBenchmark q params.r + params.η ≤ 1

/--
Compile one source-core datum from the bundled distributional growth budget.
-/
def compileFromMosselMISTDistributionalGrowthBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (budget : D.MosselMISTDistributionalGrowthBudget) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  let Hgrowth :=
    projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
      q D.G.leftCoordCard params.hρ1
      budget.corrBound budget.r_pos budget.r_lt_one
  let W := D.quantitativeMosselProductOverlapWitness Hgrowth
  letI : Nonempty D.G.U := D.hU
  letI : NeZero D.deg := D.hdeg
  have hfrac :
      (D.G.toSuccRightProjectionOuter).WeightedFractionalSound
        ((D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
          ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock)
        ((D.B : ℝ) * ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock)
        (W.kappa * params.ν) := by
    simpa [mosselMISTGrowthDistributionalSoundBudget, Hgrowth, W]
      using budget.soundBudget
  have hbranches :=
    D.G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedProductOverlapWitness_weightedFractionalSound
      (q := q) (ρ := params.ρ) (r := params.r) (η := params.η)
      (ν := params.ν) (epsOut := params.epsOut) (ξ := W.kappa * params.ν)
      (B := D.B)
      params.hρ0 params.hρ1 W D.rightDegree params.hepsOut
      hfrac le_rfl budget.tau_le_one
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
        exact (hbranches.2 ℓ).trans params.htarget)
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
          exact (hbranches.2 ℓ).trans params.htarget)
        D.vertexBudget D.labelBudget D.edgeBudget
  · dsimp [out, ProjectionOuter.nativeFoldedProjectionUGGapOutput_of_halfSlack]
    exact le_rfl

end SuccRightProjectionSourceOuterDataCore

/--
Concrete distributionally sound projection PCP front end.  This is the
source-level version of the direct DHK-style fractional soundness route.
-/
structure ConcreteDistributionalProjectionPCP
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
      (outerData hε hδ φ).MosselMISTDistributionalGrowthBudget

namespace ConcreteDistributionalProjectionPCP

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/-- The compiled output for one source instance in the distributional route. -/
def compiledOutput
    (H : ConcreteDistributionalProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) :
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    SuccRightProjectionCompiledOutput
      (H.q hε hδ) (H.size ε δ φ) (IsYes φ) ε δ := by
  letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
  exact (H.outerData hε hδ φ).compileFromMosselMISTDistributionalGrowthBudget hε
    (H.growthBudget hε hδ φ)

/-- Fixed-alphabet output family from the distributional source interface. -/
def outputFamily
    (H : ConcreteDistributionalProjectionPCP.{w}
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
Distributionally sound projection PCP data gives the final fixed-alphabet
Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : ConcreteDistributionalProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := H.size
  output := by
    intro ε δ hε hδ
    exact H.outputFamily hε hδ

end ConcreteDistributionalProjectionPCP

end

end UniqueGames.ConstantRegime
