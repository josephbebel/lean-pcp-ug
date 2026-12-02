import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SuccRightSource
import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.RaoCompilerWitness
import UniqueGames.ConstantRegime.InfluenceList.Projection.ScalarFeasibility
import Invariance.Mossel.Relaxed.AllPrefix

/-!
# Source-level successor-right compilation from quantitative growth witnesses

`AffineProjectionOuterSuccRightSource` compiles from the existential
`Lblock, Θ` selected by the old analytic API.  The quantitative Rao feasibility
route needs to compile from the explicit witness controlled by
`UniformProductOverlapGrowthBounds`.  This file supplies that compile path and
the canonical quantitative envelope attached to one source-core datum.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open Filter
open scoped BigOperators
open scoped Topology

noncomputable section

universe w

/--
The actual quantitative Mossel/MIST theorem supplies the product-overlap
growth bounds needed by the common-padded projection block route.

The atom lower bound is the concrete uniform common-padded atom bound, and the
correlation parameter is the concrete mixture-correlation bound for projection
fibers.
-/
def projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
    (q D : ℕ) [NeZero q] {ρ r : ℝ}
    (hρ1 : ρ < 1)
    (hcorr : projectionBlockMixtureCorrelationBound D ρ ≤ r)
    (hr0 : 0 < r) (hr1 : r < 1) :
    CompleteFiniteOrthonormalEnsemble.UniformProductOverlapGrowthBounds
      (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
      (projectionBlockMixtureCorrelationBound D ρ)
      r :=
  CompleteFiniteOrthonormalEnsemble.UniformProductOverlapGrowthBounds.of_quantitativeAllLowMIST
    (CompleteFiniteOrthonormalEnsemble.QuantitativeAllLowMISTBound.of_mosselGlobal
      (FiniteProbabilityMass.projectionBlockCommonSquarePadUniformAtomLower_pos
        (q := q) (D := D) (ρ := ρ) hρ1)
      (FiniteProbabilityMass.projectionBlockCommonSquarePadUniformAtomLower_le_half
        q D ρ)
      (FiniteProbabilityMass.projectionBlockMixtureCorrelationBound_nonneg D ρ)
      hcorr hr1)
    hcorr hr0 hr1

namespace SuccRightProjectionSourceOuterDataCore

variable {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
variable {Source : Type w} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {φ : Source}

/--
Compile one core outer datum from an explicit edge-local compiler witness.

This is the source-level version needed by quantitative feasibility: the list
budgets are checked against the witness's actual `Lblock` and `Theta`, not
against an unrelated existential choice.
-/
def compileFromCommonPaddedWitness
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (W :
      letI : Nonempty D.G.U := D.hU
      letI : NeZero D.deg := D.hdeg
      (D.G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness
        q params.ρ params.r params.η params.ν)
    (NU NV : ℕ)
    (hleft :
      (D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock / W.Theta) ≤
        (NU : ℝ))
    (hright :
      (D.B : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock / W.Theta) ≤
        (NV : ℝ))
    (hsound : (NU : ℝ) * (NV : ℝ) * D.s ≤ params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  letI : Nonempty D.G.U := D.hU
  letI : NeZero D.deg := D.hdeg
  have hbranches :=
    D.G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedWitness
      (q := q) (ρ := params.ρ) (r := params.r) (η := params.η)
      (ν := params.ν) (epsOut := params.epsOut) (s := D.s) (B := D.B)
      params.hρ0 params.hρ1 W D.rightDegree params.hepsOut
      hleft hright hsound htau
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
The quantitative Rao-envelope view of one source-core datum.  It reuses the
core datum's exact degree, right-degree bound, and size bounds.
-/
def quantitativeEnvelope
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ) :
    RaoAffineOuterQuantitativeEnvelope (q := q) D.G where
  hU := D.hU
  hdeg := D.hdeg
  D := D.deg
  C := D.G.leftCoordCard
  B := D.B
  V := ordinarySize φ
  E := ordinarySize φ
  degree_eq := rfl
  rightDegree := D.rightDegree
  leftCoordCard_eq := rfl
  vertexBound := D.vertexBudget
  edgeBound := D.edgeBudget

/--
Quantitative compiler input for one core datum from a growth-bounded
product-overlap theorem.
-/
def quantitativeMosselCompilerInput
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (Hgrowth :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapGrowthBounds
        (projectionBlockCommonSquarePadUniformAtomLower q D.G.leftCoordCard params.ρ)
        (projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ)
        params.r) :
    (D.quantitativeEnvelope).QuantitativeMosselCompilerInput where
  ρ := params.ρ
  r := params.r
  η := params.η
  ν := params.ν
  epsOut := params.epsOut
  s := D.s
  hρ0 := params.hρ0
  hρ1 := params.hρ1
  hη := params.hη
  Hgrowth := Hgrowth
  hepsOut := params.hepsOut

/--
Quantitative compiler input for one core datum using the actual
Mossel/MIST-derived projection-block growth theorem.
-/
def quantitativeMosselCompilerInputOfMosselMIST
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hcorr :
      projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
        params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) :
    (D.quantitativeEnvelope).QuantitativeMosselCompilerInput :=
  D.quantitativeMosselCompilerInput
    (projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
      q D.G.leftCoordCard params.hρ1 hcorr hr0 hr1)

/-- Ceiling list sizes selected from the actual Mossel/MIST growth theorem. -/
def mosselMISTGrowthListBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hcorr :
      projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
        params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) :=
  let Env := D.quantitativeEnvelope
  let I := D.quantitativeMosselCompilerInputOfMosselMIST hcorr hr0 hr1
  Env.growthMosselListBudget I

/--
Scalar ordinary-to-list budget for the ceiling sizes selected by the actual
Mossel/MIST growth theorem.
-/
def mosselMISTGrowthSoundBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hcorr :
      projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
        params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) : Prop :=
  let budget := D.mosselMISTGrowthListBudget hcorr hr0 hr1
  (budget.NU : ℝ) * (budget.NV : ℝ) * D.s ≤ params.ν

/--
Per-instance growth-side obligations after the actual quantitative MIST theorem
has supplied the compiler witness.  This is the small scalar contract that the
Rao/PCP front end still has to prove.
-/
structure MosselMISTGrowthBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ) where
  corrBound :
    projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
      params.r
  r_pos : 0 < params.r
  r_lt_one : params.r < 1
  soundBudget : D.mosselMISTGrowthSoundBudget corrBound r_pos r_lt_one
  tau_le_one : qaryGaussianBenchmark q params.r + params.η ≤ 1

/--
Compile one source-core datum using the quantitative growth-envelope list
budget.  The remaining scalar obligation is exactly the ordinary-to-list
soundness budget for the ceiling sizes produced by the growth envelope.
-/
def compileFromGrowthMosselListBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (Hgrowth :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapGrowthBounds
        (projectionBlockCommonSquarePadUniformAtomLower q D.G.leftCoordCard params.ρ)
        (projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ)
        params.r)
    (hsound :
      let Env := D.quantitativeEnvelope
      let I := D.quantitativeMosselCompilerInput Hgrowth
      let budget := Env.growthMosselListBudget I
      (budget.NU : ℝ) * (budget.NV : ℝ) * D.s ≤ params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  let Env := D.quantitativeEnvelope
  let I := D.quantitativeMosselCompilerInput Hgrowth
  let budget := Env.growthMosselListBudget I
  exact D.compileFromCommonPaddedWitness hε
    (Env.growthMosselCompilerWitness I)
    budget.NU budget.NV
    budget.leftBudgetCompiler
    budget.rightBudgetCompiler
    (by simpa [Env, I, budget] using hsound)
    htau

/--
Compile one source-core datum using the actual Mossel/MIST quantitative growth
theorem for common-padded projection blocks.  After this point the only
front-end obligation is the scalar Rao/list-size budget for the explicitly
selected growth-envelope ceilings.
-/
def compileFromMosselMISTGrowthListBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (hcorr :
      projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
        params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1)
    (hsound : D.mosselMISTGrowthSoundBudget hcorr hr0 hr1)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  exact
    D.compileFromGrowthMosselListBudget hε
      (projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
        q D.G.leftCoordCard params.hρ1 hcorr hr0 hr1)
      (by
        simp [mosselMISTGrowthSoundBudget, mosselMISTGrowthListBudget,
          quantitativeMosselCompilerInputOfMosselMIST] at hsound
        exact hsound)
      htau

/-- Compile one source-core datum from the bundled actual-MIST growth budget. -/
def compileFromMosselMISTGrowthBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (budget : D.MosselMISTGrowthBudget) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ :=
  D.compileFromMosselMISTGrowthListBudget hε
    budget.corrBound budget.r_pos budget.r_lt_one
    budget.soundBudget budget.tau_le_one

/--
Choose a feasible repetition/source-core index from convergence of the real
growth-envelope budget.  This is the sequence form of the remaining scalar
Rao feasibility step: once the explicit real envelopes tend to zero after
multiplication by ordinary soundness, one index supplies the bundled
`MosselMISTGrowthBudget`.
-/
theorem exists_mosselMISTGrowthBudget_of_real_envelope_tendsto_zero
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
    (hs_nonneg : ∀ k : ℕ, 0 ≤ (Dseq k).s)
    (hlim :
      Tendsto
        (fun k : ℕ =>
          let D := Dseq k
          let Env := D.quantitativeEnvelope
          let I := D.quantitativeMosselCompilerInputOfMosselMIST
            (hcorr k) hr0 hr1
          (Env.growthMosselLeftRealBudget I + 1) *
            (Env.growthMosselRightRealBudget I + 1) * D.s)
        atTop (nhds (0 : ℝ)))
    (hν : 0 < params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    ∃ k : ℕ, (Dseq k).MosselMISTGrowthBudget := by
  let X : ℕ → ℝ := fun k =>
    let D := Dseq k
    let Env := D.quantitativeEnvelope
    let I := D.quantitativeMosselCompilerInputOfMosselMIST (hcorr k) hr0 hr1
    Env.growthMosselLeftRealBudget I
  let Y : ℕ → ℝ := fun k =>
    let D := Dseq k
    let Env := D.quantitativeEnvelope
    let I := D.quantitativeMosselCompilerInputOfMosselMIST (hcorr k) hr0 hr1
    Env.growthMosselRightRealBudget I
  let sseq : ℕ → ℝ := fun k => (Dseq k).s
  have hX : ∀ k : ℕ, 0 ≤ X k := by
    intro k
    let D := Dseq k
    let Env := D.quantitativeEnvelope
    let I := D.quantitativeMosselCompilerInputOfMosselMIST (hcorr k) hr0 hr1
    have htheta : 0 ≤ Env.growthMosselThetaLower I :=
      (Env.growthMosselThetaLower_pos I).le
    have hblock : 0 ≤ Env.growthMosselBlockBudgetUpper I := by
      unfold RaoAffineOuterQuantitativeEnvelope.growthMosselBlockBudgetUpper
        ProjectionOuter.commonPaddedAnswerBlockBudget
      positivity
    dsimp [X, D, Env, I]
    unfold RaoAffineOuterQuantitativeEnvelope.growthMosselLeftRealBudget
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (div_nonneg hblock htheta)
  have hY : ∀ k : ℕ, 0 ≤ Y k := by
    intro k
    let D := Dseq k
    let Env := D.quantitativeEnvelope
    let I := D.quantitativeMosselCompilerInputOfMosselMIST (hcorr k) hr0 hr1
    have htheta : 0 ≤ Env.growthMosselThetaLower I :=
      (Env.growthMosselThetaLower_pos I).le
    have hblock : 0 ≤ Env.growthMosselBlockBudgetUpper I := by
      unfold RaoAffineOuterQuantitativeEnvelope.growthMosselBlockBudgetUpper
        ProjectionOuter.commonPaddedAnswerBlockBudget
      positivity
    dsimp [Y, D, Env, I]
    unfold RaoAffineOuterQuantitativeEnvelope.growthMosselRightRealBudget
    exact mul_nonneg (by positivity) (div_nonneg hblock htheta)
  have hs : ∀ k : ℕ, 0 ≤ sseq k := by
    intro k
    exact hs_nonneg k
  have hlim' :
      Tendsto (fun k : ℕ => (X k + 1) * (Y k + 1) * sseq k)
        atTop (nhds (0 : ℝ)) := by
    simpa [X, Y, sseq] using hlim
  rcases
      exists_scalarCeilListSoundnessBudget_le_of_real_envelope_tendsto_zero
        (X := X) (Y := Y) (s := sseq) hX hY hs hlim' hν with
    ⟨k, hk⟩
  refine ⟨k, ?_⟩
  refine
    { corrBound := hcorr k
      r_pos := hr0
      r_lt_one := hr1
      soundBudget := ?_
      tau_le_one := htau }
  change scalarCeilListSoundnessBudget X Y sseq k ≤ params.ν
  exact hk

end SuccRightProjectionSourceOuterDataCore

/--
Parameter-robust source family for the actual-MIST quantitative growth route.
Compared with `SourceMosselReadyProjectionPCP`, this interface no longer asks
for an existential product-overlap theorem or chosen `Lblock, Theta` list
budget: those are constructed from the quantitative MIST theorem in this file.
-/
structure SuccRightProjectionMosselMISTGrowthParametricSourceFamily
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
      (outerData hε hδ φ).MosselMISTGrowthBudget

namespace SuccRightProjectionMosselMISTGrowthParametricSourceFamily

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/-- The compiled output for one source instance in the actual-MIST growth route. -/
def compiledOutput
    (H : SuccRightProjectionMosselMISTGrowthParametricSourceFamily.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) :
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    SuccRightProjectionCompiledOutput
      (H.q hε hδ) (H.size ε δ φ) (IsYes φ) ε δ := by
  letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
  exact (H.outerData hε hδ φ).compileFromMosselMISTGrowthBudget hε
    (H.growthBudget hε hδ φ)

/-- Fixed-alphabet output family from the actual-MIST growth source interface. -/
def outputFamily
    (H : SuccRightProjectionMosselMISTGrowthParametricSourceFamily.{w}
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
Actual-MIST quantitative growth source data gives the final fixed-alphabet
Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : SuccRightProjectionMosselMISTGrowthParametricSourceFamily.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := H.size
  output := by
    intro ε δ hε hδ
    exact H.outputFamily hε hδ

end SuccRightProjectionMosselMISTGrowthParametricSourceFamily

end

end UniqueGames.ConstantRegime
