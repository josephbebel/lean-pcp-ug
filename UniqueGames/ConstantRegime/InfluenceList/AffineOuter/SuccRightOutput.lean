import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SuccRight
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.FixedAlphabetFrontier

/-!
# Compressed-output packaging for successor-right projection UGs

The edge-local mixture endpoint produces YES/NO bounds for the native folded
projection Unique Game attached to an affine projection outer.  This file
packages those bounds into the generic `LongCodeCompressedUGGapOutput`
interface used by the source-level UGC statements.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

section

variable {RL RR D : ℕ} [NeZero RL] [NeZero RR] (G : ProjectionOuter RL RR D)

/--
Strictness bridge from native projection-UG bounds to the generic compressed
UG output interface.
-/
def _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUGGapOutput_of_halfSlack
    {q : ℕ} [NeZero q] {ρ ε δ : ℝ} {p : Prop}
    (hε : 0 < ε) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hcomplete :
      p →
        ∃ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
          1 - ε / 2 ≤ (G.nativeFoldedProjectionUG (q := q) hρ).val ℓ)
    (hsound :
      ¬ p →
        ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
          (G.nativeFoldedProjectionUG (q := q) hρ).val ℓ ≤ δ) :
    LongCodeCompressedUGGapOutput p ε δ where
  V := G.NativeFoldedVertex q
  Label := LongCodeValue q
  E := G.NativeFoldedEdge q
  fintypeV := by infer_instance
  fintypeLabel := by infer_instance
  fintypeE := by infer_instance
  game := G.nativeFoldedProjectionUG (q := q) hρ
  completeness := by
    intro hp
    rcases hcomplete hp with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    exact (by linarith : 1 - ε < 1 - ε / 2).trans_le hℓ
  soundness := hsound

/-- Size bounds for the native projection compressed output. -/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUGGapOutput_of_halfSlack_sizeBounds
    {q : ℕ} [NeZero q] {ρ ε δ : ℝ} {p : Prop}
    (hε : 0 < ε) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hcomplete :
      p →
        ∃ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
          1 - ε / 2 ≤ (G.nativeFoldedProjectionUG (q := q) hρ).val ℓ)
    (hsound :
      ¬ p →
        ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
          (G.nativeFoldedProjectionUG (q := q) hρ).val ℓ ≤ δ)
    {B : ℕ}
    (hV : Fintype.card (G.NativeFoldedVertex q) ≤ B)
    (hLabel : Fintype.card (LongCodeValue q) ≤ B)
    (hE : Fintype.card (G.NativeFoldedEdge q) ≤ B) :
    LongCodeCompressedUGGapOutputSizeBounds
      (G.nativeFoldedProjectionUGGapOutput_of_halfSlack
        (q := q) (ρ := ρ) (ε := ε) (δ := δ) (p := p)
        hε hρ hcomplete hsound) B := by
  constructor
  · exact hV
  · exact hLabel
  · exact hE

end

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/--
Compressed-output form of the successor-right edge-local mixture compiler for
a fixed affine projection outer.

This definition keeps the finite list-size obligations explicit.  This is the
surface a parameter-robust external PCP layer must satisfy after the analytic
degree `Lblock` and threshold `Θ` have been selected.
-/
def toSuccRightProjectionOuter_nativeUGGapOutputPackage_of_uniformProductOverlap_mixture
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut s ε δ : ℝ} {B : ℕ} {p : Prop}
    (hε : 0 < ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r)
    (hright : G.RightDegreeBound B)
    (hepsOut : 0 ≤ epsOut)
    (hcompleteSlack :
      epsOut + longCodeDictatorCompletenessLoss q ρ ≤ ε / 2)
    (htarget :
      (qaryGaussianBenchmark q r + η) +
          (1 - (qaryGaussianBenchmark q r + η)) * ν ≤ δ)
    (hOuterComplete :
      p →
        ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - epsOut ≤ G.value labU labV)
    (hOrdinarySound :
      ¬ p →
        ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
          G.value labU labV ≤ s) :
    Σ Lblock : ℕ, Σ Θ : ℝ, Σ' (_hΘ : 0 < Θ),
      ∀ {NU NV : ℕ},
        (deg : ℝ) * (G.leftCoordCard : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NU : ℝ) →
        (B : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NV : ℝ) →
        (NU : ℝ) * (NV : ℝ) * s ≤ ν →
        qaryGaussianBenchmark q r + η ≤ 1 →
          LongCodeCompressedUGGapOutput p ε δ := by
  let hpack :=
    G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture
        (q := q) (ρ := ρ) (r := r) (η := η) (ν := ν)
        (epsOut := epsOut) (s := s) (B := B)
        hρ0 hρ1 hη Hprod hright hepsOut
  let Lblock : ℕ := Classical.choose hpack
  let hpackΘ := Classical.choose_spec hpack
  let Θ : ℝ := Classical.choose hpackΘ
  let hpackMain := Classical.choose_spec hpackΘ
  have hΘ : 0 < Θ := hpackMain.1
  have hmain :
      ∀ {NU NV : ℕ},
        (deg : ℝ) * (G.leftCoordCard : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NU : ℝ) →
        (B : ℝ) *
            (ProjectionOuter.commonPaddedAnswerBlockBudget q Lblock / Θ) ≤
          (NV : ℝ) →
        (NU : ℝ) * (NV : ℝ) * s ≤ ν →
        qaryGaussianBenchmark q r + η ≤ 1 →
          ((∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
              1 - epsOut ≤ G.value labU labV) →
            ∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
          ((∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
              G.value labU labV ≤ s) →
            ∀ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
              ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
                  (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
                ≤
              (qaryGaussianBenchmark q r + η) +
                (1 - (qaryGaussianBenchmark q r + η)) * ν) :=
    hpackMain.2
  refine ⟨Lblock, Θ, hΘ, ?_⟩
  intro NU NV hNU hNV hbudget hτ_le_one
  have hbranches := hmain hNU hNV hbudget hτ_le_one
  exact
    (G.toSuccRightProjectionOuter).nativeFoldedProjectionUGGapOutput_of_halfSlack
      (q := q) (ρ := ρ) (ε := ε) (δ := δ) (p := p)
      hε ⟨hρ0, le_of_lt hρ1⟩
      (by
        intro hp
        rcases hbranches.1 (hOuterComplete hp) with ⟨ℓ, hℓ⟩
        refine ⟨ℓ, ?_⟩
        exact (by linarith : 1 - ε / 2 ≤
          1 - epsOut - longCodeDictatorCompletenessLoss q ρ).trans hℓ)
      (by
        intro hnp ℓ
        exact (hbranches.2 (hOrdinarySound hnp) ℓ).trans htarget)

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
