import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SuccRightOutput
import UniqueGames.ConstantRegime.Reductions.FixedAlphabetUGC

/-!
# Source-level packaging for the successor-right projection route

This file records the parameter-robust external interface for the
successor-right projection route.  The alphabet `q` is a normal parameter
rather than a projected field; this keeps the final source theorem from
exposing expensive dependent types around every use of the selected scalar
parameters.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

universe u v w

/-- Source-independent scalar parameters selected for one final `(ε, δ)` target. -/
structure SuccRightProjectionSelectedScalars
    (q : ℕ) [NeZero q] (ε δ : ℝ) where
  ρ : ℝ
  r : ℝ
  η : ℝ
  ν : ℝ
  epsOut : ℝ
  hρ0 : 0 ≤ ρ
  hρ1 : ρ < 1
  hη : 0 < η
  hepsOut : 0 ≤ epsOut
  hcompleteSlack : epsOut + longCodeDictatorCompletenessLoss q ρ ≤ ε / 2
  htarget :
    (qaryGaussianBenchmark q r + η) +
        (1 - (qaryGaussianBenchmark q r + η)) * ν ≤ δ

/--
Finite list sizes and soundness budget for the selected analytic
`Lblock, Θ` of one affine projection outer.
-/
structure SuccRightProjectionListBudget
    {qOuter deg q : ℕ} [NeZero qOuter] [NeZero q]
    (G : AffineProjectionOuter qOuter deg)
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (B Lblock : ℕ) (Θ s : ℝ) where
  NU : ℕ
  NV : ℕ
  leftBudget :
    (deg : ℝ) * (G.leftCoordCard : ℝ) *
        (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
      (NU : ℝ)
  rightBudget :
    (B : ℝ) *
        (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
      (NV : ℝ)
  soundBudget : (NU : ℝ) * (NV : ℝ) * s ≤ params.ν
  tau_le_one : qaryGaussianBenchmark q params.r + params.η ≤ 1

namespace SuccRightProjectionListBudget

variable {qOuter deg q : ℕ} [NeZero qOuter] [NeZero q]
variable {G : AffineProjectionOuter qOuter deg}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {B Lblock : ℕ} {Θ s : ℝ}

/--
The ordinary-to-rectangular-list selector argument at the concrete
successor-right list budget selected for the source compiler.
-/
theorem affineListSound
    (budget : SuccRightProjectionListBudget G params B Lblock Θ s)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
        G.value labU labV ≤ s) :
    G.ListSound budget.NU budget.NV params.ν :=
  AffineProjectionOuter.ListSound.of_ordinarySound
    (G := G) budget.NU budget.NV hSound budget.soundBudget

/--
The same rectangular list-soundness transfer after passing to the
successor-right projection outer used by the inner verifier.
-/
theorem succRightListSound
    [Nonempty G.U] [NeZero deg]
    (budget : SuccRightProjectionListBudget G params B Lblock Θ s)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
        G.value labU labV ≤ s) :
    (G.toSuccRightProjectionOuter).ListSound budget.NU budget.NV params.ν :=
  G.toSuccRightProjectionOuter_listSound_of_affineOrdinarySound
    budget.NU budget.NV hSound budget.soundBudget

end SuccRightProjectionListBudget

/-- A compiled native projection output with source-size and fixed-alphabet bounds. -/
structure SuccRightProjectionCompiledOutput
    (q : ℕ) [NeZero q] (sizeBound : ℕ) (p : Prop) (ε δ : ℝ) where
  output : LongCodeCompressedUGGapOutput p ε δ
  sizeBounds : LongCodeCompressedUGGapOutputSizeBounds output sizeBound
  labelCardBound :
    letI : Fintype output.Label := output.fintypeLabel
    Fintype.card output.Label ≤ Fintype.card (LongCodeValue q)

/--
Core external PCP data for a single source instance, without a precompiled
Unique Games output.  This is the non-circular surface for the source-level
compiler: the external layer supplies the affine projection outer, analytic
input, ordinary soundness, and final size budgets; the internal
successor-right compiler constructs the output later, after its actual
`Lblock` and `Θ` have been selected.
-/
structure SuccRightProjectionSourceOuterDataCore
    {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
    {Source : Type w} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ)
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (φ : Source) where
  deg : ℕ
  hdeg : NeZero deg
  G : AffineProjectionOuter.{0, 0} qOuter deg
  hU : Nonempty G.U
  B : ℕ
  s : ℝ
  Hprod :
    CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
      (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard params.ρ)
      (projectionBlockMixtureCorrelationBound G.leftCoordCard params.ρ)
      params.r
  rightDegree : G.RightDegreeBound B
  completeness :
    IsYes φ →
      ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - params.epsOut ≤ G.value labU labV
  soundness :
    ¬ IsYes φ →
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
        G.value labU labV ≤ s
  vertexBudget :
    letI : Nonempty G.U := hU
    letI : NeZero deg := hdeg
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedVertex q) ≤
      ordinarySize φ
  edgeBudget :
    letI : Nonempty G.U := hU
    letI : NeZero deg := hdeg
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedEdge q) ≤
      ordinarySize φ
  labelBudget : Fintype.card (LongCodeValue q) ≤ ordinarySize φ

namespace SuccRightProjectionSourceOuterDataCore

variable {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
variable {Source : Type w} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {φ : Source}

/--
Compile one core outer datum after the successor-right analytic theorem has
chosen `Lblock` and `Θ`.

The returned package exposes the actual `Lblock` and `Θ`; supplying the
corresponding finite list budget then produces the compiled native projection
Unique Games output with source-size and fixed-alphabet bounds.
-/
def compilePackage
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    Σ Lblock : ℕ, Σ Θ : ℝ, Σ' (_hΘ : 0 < Θ),
      SuccRightProjectionListBudget D.G params D.B Lblock Θ D.s →
        SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
  letI : Nonempty D.G.U := D.hU
  letI : NeZero D.deg := D.hdeg
  let hpack :=
    D.G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture
      (q := q) (ρ := params.ρ) (r := params.r) (η := params.η)
      (ν := params.ν) (epsOut := params.epsOut) (s := D.s) (B := D.B)
      params.hρ0 params.hρ1 params.hη D.Hprod D.rightDegree params.hepsOut
  let Lblock : ℕ := Classical.choose hpack
  let hpackΘ := Classical.choose_spec hpack
  let Θ : ℝ := Classical.choose hpackΘ
  let hpackMain := Classical.choose_spec hpackΘ
  have hΘ : 0 < Θ := hpackMain.1
  have hmain :
      ∀ {NU NV : ℕ},
        (D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NU : ℝ) →
        (D.B : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NV : ℝ) →
        (NU : ℝ) * (NV : ℝ) * D.s ≤ params.ν →
        qaryGaussianBenchmark q params.r + params.η ≤ 1 →
          ((∃ labU : D.G.LeftLabeling, ∃ labV : D.G.RightLabeling,
              1 - params.epsOut ≤ D.G.value labU labV) →
            ∃ ℓ : (D.G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              1 - params.epsOut - longCodeDictatorCompletenessLoss q params.ρ
                ≤ ((D.G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨params.hρ0, le_of_lt params.hρ1⟩).val ℓ) ∧
          ((∀ labU : D.G.LeftLabeling, ∀ labV : D.G.RightLabeling,
              D.G.value labU labV ≤ D.s) →
            ∀ ℓ : (D.G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              ((D.G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨params.hρ0, le_of_lt params.hρ1⟩).val ℓ
                ≤
              (qaryGaussianBenchmark q params.r + params.η) +
                (1 - (qaryGaussianBenchmark q params.r + params.η)) * params.ν) :=
    hpackMain.2
  refine ⟨Lblock, Θ, hΘ, ?_⟩
  intro budget
  have hbranches :=
    hmain budget.leftBudget budget.rightBudget budget.soundBudget budget.tau_le_one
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

/-- The block length selected by the successor-right analytic compiler. -/
def chosenLblock
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) : ℕ :=
  (D.compilePackage hε).1

/-- The threshold selected by the successor-right analytic compiler. -/
def chosenTheta
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) : ℝ :=
  (D.compilePackage hε).2.1

/-- Positivity of the selected successor-right analytic threshold. -/
theorem chosenTheta_pos
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    0 < D.chosenTheta hε :=
  (D.compilePackage hε).2.2.1

/--
The list-budget type for the actual analytic `Lblock, Θ` selected by the
successor-right compiler.
-/
def ChosenListBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) : Type _ :=
  SuccRightProjectionListBudget D.G params D.B
    (D.chosenLblock hε) (D.chosenTheta hε) D.s

/-- Compile from the list budget at the actual selected analytic parameters. -/
def compileFromChosenBudget
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    D.ChosenListBudget hε →
      SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ :=
  (D.compilePackage hε).2.2.2

/--
Compile from explicit rectangular list sizes at the actual analytic parameters
chosen by the successor-right compiler.
-/
def compileFromChosenListSizes
    (D :
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε)
    (NU NV : ℕ)
    (hleft :
      (D.deg : ℝ) * (D.G.leftCoordCard : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q (D.chosenLblock hε) /
            D.chosenTheta hε) ≤
        (NU : ℝ))
    (hright :
      (D.B : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q (D.chosenLblock hε) /
            D.chosenTheta hε) ≤
        (NV : ℝ))
    (hsound : (NU : ℝ) * (NV : ℝ) * D.s ≤ params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ :=
  D.compileFromChosenBudget hε
    { NU := NU
      NV := NV
      leftBudget := hleft
      rightBudget := hright
      soundBudget := hsound
      tau_le_one := htau }

end SuccRightProjectionSourceOuterDataCore

/--
External PCP data for a single source instance after the source-independent
scalar parameters and final alphabet have been fixed.

This legacy name is now non-circular: it stores core affine-projection data and
the list budget at the actual analytic parameters selected by the internal
compiler, not a precompiled Unique Games output.
-/
structure SuccRightProjectionSourceOuterData
    {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
    {Source : Type w} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ)
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (φ : Source) where
  coreData :
    SuccRightProjectionSourceOuterDataCore.{w}
      (qOuter := qOuter) (q := q)
      IsYes ordinarySize params φ
  listBudget :
    ∀ hε : 0 < ε, coreData.ChosenListBudget hε

/-- Parameter-robust external family consumed by the successor-right route. -/
structure SuccRightProjectionParametricSourceFamily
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
      SuccRightProjectionSourceOuterData.{w}
        (qOuter := qOuter) (q := q hε hδ)
        IsYes (size ε δ) (scalars hε hδ) φ

namespace SuccRightProjectionSourceOuterData

variable {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
variable {Source : Type w} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {φ : Source}

/-- The compiled output for one scheduled source instance. -/
def compiledOutput
    (D :
      SuccRightProjectionSourceOuterData.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ :=
  D.coreData.compileFromChosenBudget hε (D.listBudget hε)

/-- The native compressed Unique Game output for one scheduled source instance. -/
def output
    (D :
      SuccRightProjectionSourceOuterData.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    LongCodeCompressedUGGapOutput (IsYes φ) ε δ :=
  (D.compiledOutput hε).output

/-- Size bounds for the output built from one scheduled source instance. -/
theorem output_sizeBounds
    (D :
      SuccRightProjectionSourceOuterData.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    LongCodeCompressedUGGapOutputSizeBounds (D.output hε) (ordinarySize φ) :=
  (D.compiledOutput hε).sizeBounds

/-- Fixed-alphabet bound for the output built from one scheduled source instance. -/
theorem output_labelCardBound
    (D :
      SuccRightProjectionSourceOuterData.{w}
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params φ)
    (hε : 0 < ε) :
    let out := D.output hε
    letI : Fintype out.Label := out.fintypeLabel
    Fintype.card out.Label ≤ Fintype.card (LongCodeValue q) :=
  (D.compiledOutput hε).labelCardBound

end SuccRightProjectionSourceOuterData

namespace SuccRightProjectionParametricSourceFamily

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/-- Fixed-alphabet output family for one positive `(ε,δ)` target. -/
def outputFamily
    (H : SuccRightProjectionParametricSourceFamily.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (H.size ε δ) ε δ := by
  let q := H.q hε hδ
  letI : NeZero q := H.hq0 hε hδ
  let compiled :
      ∀ φ : Source,
        SuccRightProjectionCompiledOutput q (H.size ε δ φ) (IsYes φ) ε δ := by
    intro φ
    exact (H.outerData hε hδ φ).compiledOutput hε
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
Final fixed-alphabet source theorem from a parameter-robust successor-right
projection external family.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : SuccRightProjectionParametricSourceFamily.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := H.size
  output := by
    intro ε δ hε hδ
    exact H.outputFamily hε hδ

end SuccRightProjectionParametricSourceFamily

/--
Parameter-robust successor-right source family using the non-circular core
outer data.  This is the preferred source-facing interface: the external layer
supplies only the affine projection data and the list budget for the actual
compiler-selected analytic parameters, and the compiled Unique Games output is
constructed internally.
-/
structure SuccRightProjectionCoreParametricSourceFamily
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
  listBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      (outerData hε hδ φ).ChosenListBudget hε

namespace SuccRightProjectionCoreParametricSourceFamily

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/-- The compiled output for one source instance, constructed from core data. -/
def compiledOutput
    (H : SuccRightProjectionCoreParametricSourceFamily.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source) :
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    SuccRightProjectionCompiledOutput
      (H.q hε hδ) (H.size ε δ φ) (IsYes φ) ε δ := by
  letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
  exact (H.outerData hε hδ φ).compileFromChosenBudget hε
    (H.listBudget hε hδ φ)

/--
Fixed-alphabet output family from the non-circular parametric core interface.
-/
def outputFamily
    (H : SuccRightProjectionCoreParametricSourceFamily.{w}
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
Final fixed-alphabet source theorem from a parameter-robust successor-right
projection family with non-circular core data.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : SuccRightProjectionCoreParametricSourceFamily.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := H.size
  output := by
    intro ε δ hε hδ
    exact H.outputFamily hε hδ

end SuccRightProjectionCoreParametricSourceFamily

/--
Mossel-ready projection PCP/source family.

For each final positive `(ε, δ)` target and source instance, the certificate
supplies the affine projection outer data consumed by the successor-right
projection compiler, together with a list budget only for the actual
`Lblock, Θ` selected by that compiler.  Deriving such a certificate from a
standard PCP with quantitative repetition is deliberately left to the external
front end.
-/
structure SourceMosselReadyProjectionPCP
    {qOuter : ℕ} [NeZero qOuter]
    (Source : Type w) (IsYes : Source → Prop) where
  size : ℝ → ℝ → Source → ℕ
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  coreData :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSourceOuterDataCore.{w}
        (qOuter := qOuter) (q := q hε hδ)
        IsYes (size ε δ) (scalars hε hδ) φ
  listBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      (coreData hε hδ φ).ChosenListBudget hε

namespace SourceMosselReadyProjectionPCP

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/--
Forget the Mossel-ready name into the generic non-circular successor-right
parametric source family.
-/
def toCoreParametricSourceFamily
    (H : SourceMosselReadyProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes) :
    SuccRightProjectionCoreParametricSourceFamily
      (qOuter := qOuter) Source IsYes where
  size := H.size
  q := H.q
  hq0 := H.hq0
  scalars := H.scalars
  outerData := H.coreData
  listBudget := H.listBudget

/--
For fixed verifier targets, compile the Mossel-ready projection PCP certificate
into a fixed-alphabet compressed Unique Games output family.
-/
def outputFamily
    (H : SourceMosselReadyProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (H.size ε δ) ε δ :=
  H.toCoreParametricSourceFamily.outputFamily hε hδ

/--
Mossel-ready bounded-degree projection Label Cover PCP data gives the final
fixed-alphabet Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : SourceMosselReadyProjectionPCP.{w}
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := H.size
  output := by
    intro ε δ hε hδ
    exact H.outputFamily hε hδ

end SourceMosselReadyProjectionPCP

/--
Instance-level quantitative data for using an affine projection outer reduction
family in the successor-right projection compiler.

The ordinary soundness parameter `s` is chosen before the outer instance is
formed, but the selected value is part of this quantitative certificate.  The
remaining fields are exactly the additional non-gap data that the inner
Mossel/successor-right route needs after that choice: nonempty/positive-degree
instances, product-overlap input, right-degree and size bounds.
-/
structure SuccRightProjectionQuantitativeOuterInstanceData
    {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
    {Source : Type w} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ)
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (F : AffineProjectionOuterGapReductionFamily.{0, 0, w} qOuter Source IsYes)
    (φ : Source) where
  s : ℝ
  hs : 0 < s
  hepsOut : 0 < params.epsOut
  hU : Nonempty (F.outer params.epsOut s hepsOut hs φ).U
  hdeg : NeZero (F.reduce params.epsOut s hepsOut hs φ).1
  B : ℕ
  Hprod :
    CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
      (projectionBlockCommonSquarePadUniformAtomLower q
        (F.outer params.epsOut s hepsOut hs φ).leftCoordCard params.ρ)
      (projectionBlockMixtureCorrelationBound
        (F.outer params.epsOut s hepsOut hs φ).leftCoordCard params.ρ)
      params.r
  rightDegree : (F.outer params.epsOut s hepsOut hs φ).RightDegreeBound B
  vertexBudget :
    letI : Nonempty (F.outer params.epsOut s hepsOut hs φ).U := hU
    letI : NeZero (F.reduce params.epsOut s hepsOut hs φ).1 := hdeg
    Fintype.card
      (((F.outer params.epsOut s hepsOut hs φ).toSuccRightProjectionOuter).NativeFoldedVertex q) ≤
        ordinarySize φ
  edgeBudget :
    letI : Nonempty (F.outer params.epsOut s hepsOut hs φ).U := hU
    letI : NeZero (F.reduce params.epsOut s hepsOut hs φ).1 := hdeg
    Fintype.card
      (((F.outer params.epsOut s hepsOut hs φ).toSuccRightProjectionOuter).NativeFoldedEdge q) ≤
        ordinarySize φ
  labelBudget : Fintype.card (LongCodeValue q) ≤ ordinarySize φ

namespace SuccRightProjectionQuantitativeOuterInstanceData

variable {qOuter q : ℕ} [NeZero qOuter] [NeZero q]
variable {Source : Type w} {IsYes : Source → Prop} {ordinarySize : Source → ℕ}
variable {ε δ : ℝ} {params : SuccRightProjectionSelectedScalars q ε δ}
variable {F : AffineProjectionOuterGapReductionFamily.{0, 0, w} qOuter Source IsYes}
variable {φ : Source}

/--
Turn quantitative affine-outer data into the non-circular core data consumed by
the successor-right source compiler.  Completeness and ordinary soundness are
not duplicated in the certificate: they are inherited from the affine outer
gap-reduction family at the selected soundness value.
-/
def toCoreData
    (D :
      SuccRightProjectionQuantitativeOuterInstanceData
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params F φ) :
    SuccRightProjectionSourceOuterDataCore
      (qOuter := qOuter) (q := q)
      IsYes ordinarySize params φ where
  deg := (F.reduce params.epsOut D.s D.hepsOut D.hs φ).1
  hdeg := D.hdeg
  G := F.outer params.epsOut D.s D.hepsOut D.hs φ
  hU := D.hU
  B := D.B
  s := D.s
  Hprod := D.Hprod
  rightDegree := D.rightDegree
  completeness := by
    intro hyes
    exact F.completeness params.epsOut D.s D.hepsOut D.hs φ hyes
  soundness := by
    intro hno
    exact F.soundness params.epsOut D.s D.hepsOut D.hs φ hno
  vertexBudget := D.vertexBudget
  edgeBudget := D.edgeBudget
  labelBudget := D.labelBudget

/--
Compile a quantitative affine-outer instance directly from explicit list sizes
for the compiler-selected `Lblock, Θ`.
-/
def compileFromChosenListSizes
    (D :
      SuccRightProjectionQuantitativeOuterInstanceData
        (qOuter := qOuter) (q := q)
        IsYes ordinarySize params F φ)
    (hε : 0 < ε)
    (NU NV : ℕ)
    (hleft :
      ((D.toCoreData).deg : ℝ) * ((D.toCoreData).G.leftCoordCard : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q ((D.toCoreData).chosenLblock hε) /
            (D.toCoreData).chosenTheta hε) ≤
        (NU : ℝ))
    (hright :
      ((D.toCoreData).B : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q ((D.toCoreData).chosenLblock hε) /
            (D.toCoreData).chosenTheta hε) ≤
        (NV : ℝ))
    (hsound : (NU : ℝ) * (NV : ℝ) * (D.toCoreData).s ≤ params.ν)
    (htau : qaryGaussianBenchmark q params.r + params.η ≤ 1) :
    SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ :=
  (D.toCoreData).compileFromChosenListSizes hε NU NV hleft hright hsound htau

end SuccRightProjectionQuantitativeOuterInstanceData

/--
Quantitative bounded-degree projection Label Cover front end for the
successor-right/Mossel compiler.

This is the `standard PCP + quantitative growth/feasibility` boundary stated
in terms of the existing affine projection outer gap-reduction family.  The
family supplies the ordinary YES/NO gap for any selected `s`; this certificate
supplies the feasible selection of `s`, the associated quantitative bounds,
and the actual list budget for the compiler-selected `Lblock, Θ`.
-/
structure SourceQuantitativeProjectionLabelCoverPCP
    {qOuter : ℕ} [NeZero qOuter]
    (Source : Type w) (IsYes : Source → Prop) where
  size : ℝ → ℝ → Source → ℕ
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  outerFamily : AffineProjectionOuterGapReductionFamily.{0, 0, w} qOuter Source IsYes
  instanceData :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionQuantitativeOuterInstanceData
        (qOuter := qOuter) (q := q hε hδ)
        IsYes (size ε δ) (scalars hε hδ) outerFamily φ
  listBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      ((instanceData hε hδ φ).toCoreData).ChosenListBudget hε

namespace SourceQuantitativeProjectionLabelCoverPCP

variable {qOuter : ℕ} [NeZero qOuter]
variable {Source : Type w} {IsYes : Source → Prop}

/--
The quantitative projection Label Cover front end produces a Mossel-ready
projection PCP certificate by deriving the core outer data from the affine
outer family.
-/
def toMosselReadyProjectionPCP
    (H : SourceQuantitativeProjectionLabelCoverPCP
      (qOuter := qOuter) Source IsYes) :
    SourceMosselReadyProjectionPCP
      (qOuter := qOuter) Source IsYes where
  size := H.size
  q := H.q
  hq0 := H.hq0
  scalars := H.scalars
  coreData := by
    intro ε δ hε hδ φ
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    exact (H.instanceData hε hδ φ).toCoreData
  listBudget := by
    intro ε δ hε hδ φ
    letI : NeZero (H.q hε hδ) := H.hq0 hε hδ
    exact H.listBudget hε hδ φ

/--
Quantitative bounded-degree projection Label Cover PCP data gives the final
fixed-alphabet Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (H : SourceQuantitativeProjectionLabelCoverPCP
      (qOuter := qOuter) Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  H.toMosselReadyProjectionPCP.toSourceFixedAlphabetUGCTheorem

end SourceQuantitativeProjectionLabelCoverPCP

namespace PCPMax3LIN

/--
Quantitative Mossel-ready completion data for the existing source-uniform
bounded-occurrence MAX-3LIN PCP front door after the Rao affine-projection
outer construction.

The standard PCP certificate supplies the affine projection outer family via
`toAffineProjectionOuterGapReductionFamilyRao`.  This completion records the
remaining quantitative data needed by the successor-right route: scalar
selection, feasible ordinary soundness/list budgets, product-overlap input,
and final source-size bounds.
-/
structure SourceUniformBoundedOccurrenceMax3LINMosselReadyProjectionCompletion
    {Source : Type w} {IsYes : Source → Prop}
    (H :
      SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
        Source IsYes) where
  size : ℝ → ℝ → Source → ℕ
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  instanceData :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionQuantitativeOuterInstanceData
        (qOuter := 2) (q := q hε hδ)
        IsYes (size ε δ) (scalars hε hδ)
        H.toAffineProjectionOuterGapReductionFamilyRao φ
  listBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      ((instanceData hε hδ φ).toCoreData).ChosenListBudget hε

namespace SourceUniformBoundedOccurrenceMax3LINMosselReadyProjectionCompletion

variable {Source : Type w} {IsYes : Source → Prop}
variable
  {H :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes}

/--
The quantitative completion upgrades the existing MAX-3LIN/Rao front door to
the projection Label Cover certificate consumed by the successor-right route.
-/
def toQuantitativeProjectionLabelCoverPCP
    (C : SourceUniformBoundedOccurrenceMax3LINMosselReadyProjectionCompletion H) :
    SourceQuantitativeProjectionLabelCoverPCP
      (qOuter := 2) Source IsYes where
  size := C.size
  q := C.q
  hq0 := C.hq0
  scalars := C.scalars
  outerFamily := H.toAffineProjectionOuterGapReductionFamilyRao
  instanceData := C.instanceData
  listBudget := C.listBudget

/--
Source-uniform bounded-occurrence MAX-3LIN PCP, Rao outer construction, and
the quantitative Mossel-ready completion imply the fixed-alphabet UGC output.
-/
def toSourceFixedAlphabetUGCTheorem
    (C : SourceUniformBoundedOccurrenceMax3LINMosselReadyProjectionCompletion H) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  C.toQuantitativeProjectionLabelCoverPCP.toSourceFixedAlphabetUGCTheorem

end SourceUniformBoundedOccurrenceMax3LINMosselReadyProjectionCompletion

/--
Quantitative Mossel-ready completion data for the starting edge-unique PCP
certificate with bounded Håstad sample multiplicities, after its bundled
Håstad/MAX-3LIN and Rao affine-projection outer construction.
-/
structure SourceEdgeUniqueGameMosselReadyProjectionCompletion
    {Source : Type w} {IsYes : Source → Prop}
    (H :
      SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{0, w}
        Source IsYes) where
  size : ℝ → ℝ → Source → ℕ
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  instanceData :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionQuantitativeOuterInstanceData
        (qOuter := 2) (q := q hε hδ)
        IsYes (size ε δ) (scalars hε hδ)
        H.toAffineProjectionOuterGapReductionFamilyRao φ
  listBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      ((instanceData hε hδ φ).toCoreData).ChosenListBudget hε

namespace SourceEdgeUniqueGameMosselReadyProjectionCompletion

variable {Source : Type w} {IsYes : Source → Prop}
variable
  {H :
    SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{0, w}
      Source IsYes}

/--
The quantitative completion upgrades the starting PCP certificate directly to
the projection Label Cover certificate consumed by the successor-right route.
-/
def toQuantitativeProjectionLabelCoverPCP
    (C : SourceEdgeUniqueGameMosselReadyProjectionCompletion H) :
    SourceQuantitativeProjectionLabelCoverPCP
      (qOuter := 2) Source IsYes where
  size := C.size
  q := C.q
  hq0 := C.hq0
  scalars := C.scalars
  outerFamily := H.toAffineProjectionOuterGapReductionFamilyRao
  instanceData := C.instanceData
  listBudget := C.listBudget

/--
Starting edge-unique PCP data, its bounded-multiplicity Håstad/MAX-3LIN route,
the Rao affine-projection outer construction, and the quantitative
Mossel-ready completion imply the fixed-alphabet UGC output.
-/
def toSourceFixedAlphabetUGCTheorem
    (C : SourceEdgeUniqueGameMosselReadyProjectionCompletion H) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  C.toQuantitativeProjectionLabelCoverPCP.toSourceFixedAlphabetUGCTheorem

end SourceEdgeUniqueGameMosselReadyProjectionCompletion

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
