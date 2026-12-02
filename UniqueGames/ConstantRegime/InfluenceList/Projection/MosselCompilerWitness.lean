import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SuccRight
import Invariance.Mossel.LongCode.PaddedProjection.QuantitativeOverlap

/-!
# Explicit witnesses for the projection Mossel compiler

The older public surface for the edge-local projection/Mossel compiler returned
`∃ Lblock, ∃ Θ, ...`.  This file exposes the same construction as a bundled
witness with the intermediate product-overlap threshold `κ` and the exact
formula

`Θ = productOverlapNoCommonThreshold Lblock κ`.

This does not by itself prove asymptotic growth bounds for `Lblock` or `Θ`;
those require a quantitative version of the analytic product-overlap theorem.
It does make the remaining quantitative target precise.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

section
open UniqueGames.ProjectionOuter

variable {RL N D : ℕ} (G : ProjectionOuter RL (N + 1) D)

/--
Explicit edge-local compiler witnesses for the common-padded projection route.

The fields expose the witnesses hidden by the existential compiler theorem:
`Lblock`, the product-overlap threshold `κ`, and the no-common block threshold
`Θ` with its defining formula.
-/
structure _root_.UniqueGames.ProjectionOuter.CommonPaddedEdgeLocalCompilerWitness
    (q : ℕ) [NeZero q] (ρ r η ν : ℝ) where
  Lblock : ℕ
  kappa : ℝ
  kappa_pos : 0 < kappa
  Theta : ℝ
  theta_eq :
    Theta =
      CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold
        Lblock kappa
  theta_pos : 0 < Theta
  theta_mul_le_kappa : 2 * (Lblock : ℝ) * Theta ≤ kappa
  sound :
    ∀ {ΔL ΔR NU NV : ℕ},
      G.EdgeDegreeBounds ΔL ΔR →
      G.ListSound NU NV ν →
      (ΔL : ℝ) * (D : ℝ) *
          (commonPaddedAnswerBlockBudget q Lblock / Theta) ≤ (NU : ℝ) →
      (ΔR : ℝ) *
          (commonPaddedAnswerBlockBudget q Lblock / Theta) ≤ (NV : ℝ) →
      qaryGaussianBenchmark q r + η ≤ 1 →
      ∀ F : G.FoldedProofFamily q,
        G.foldedProjectionInnerValue (q := q) ρ F
          ≤
        (qaryGaussianBenchmark q r + η) +
          (1 - (qaryGaussianBenchmark q r + η)) * ν

/--
Build explicit edge-local compiler witnesses from a fixed-error common-padded
product-overlap witness.
-/
def _root_.UniqueGames.ProjectionOuter.commonPaddedEdgeLocalCompilerWitnessOfProductOverlapWitness
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapWitness
        q D ρ r (η / (q : ℝ))) :
    G.CommonPaddedEdgeLocalCompilerWitness q ρ r η ν := by
  classical
  let Lblock : ℕ := W.Lblock
  let κ : ℝ := W.kappa
  have hκ_pos : 0 < κ := W.kappa_pos
  have Hbound :
      ∀ {RL' N' : ℕ} (hρ0' : 0 ≤ ρ) (hρ1' : ρ < 1)
        (π : Fin RL' → Fin (N' + 1))
        (hmult :
          ∀ j : Fin (N' + 1), Fintype.card (Invariance.Mossel.ProjectionFiber π j) ≤ D)
        (f :
          NonemptyTensorPowerType
            (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedLeft q D) N' → ℝ)
        (g :
          NonemptyTensorPowerType
            (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedRight q D) N' → ℝ),
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g →
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedBlockProductOverlap
            hρ0' hρ1' π hmult Lblock f g ≤ κ →
        Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedPairAvg
            hρ0' hρ1' π hmult f g
          ≤
        stabThrMax₂ r
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedLeftAvg
            hρ0' hρ1' π hmult f)
          (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedRightAvg
            hρ0' hρ1' π hmult g) + η / (q : ℝ) :=
    W.bound
  let Θ : ℝ :=
    CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold Lblock κ
  have hΘ_pos : 0 < Θ :=
    CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold_pos hκ_pos
  have hΘ_nonneg : 0 ≤ Θ := le_of_lt hΘ_pos
  have hΘκ :
      2 * (Lblock : ℝ) * Θ ≤ κ := by
    simpa [Θ] using
      CompleteFiniteOrthonormalEnsemble.two_degree_mul_productOverlapNoCommonThreshold_le
        (L := Lblock) hκ_pos
  refine
    { Lblock := Lblock
      kappa := κ
      kappa_pos := hκ_pos
      Theta := Θ
      theta_eq := rfl
      theta_pos := hΘ_pos
      theta_mul_le_kappa := hΘκ
      sound := ?_ }
  intro ΔL ΔR NU NV Hdeg hListSound hNU hNV hτ_le_one F
  let S : G.EdgeLocalBlockScores :=
    G.foldedCommonPaddedBlockScores hρ0 hρ1 Lblock F
  let τ : ℝ := qaryGaussianBenchmark q r + η
  let acc : G.E → ℝ := fun e =>
    longCodeProjectionPartitionCrossAcceptanceLR
      (q := q) (RL := RL) (RR := N + 1) ρ (G.proj e)
      (longCodeFiberPartition (q := q) (R := RL) (F.leftTable (G.source e)))
      (longCodeFiberPartition (q := q) (R := N + 1) (F.rightTable (G.target e)))
  have Hbudget :
      G.EdgeLocalBlockScoreBudget S
        (commonPaddedAnswerBlockBudget q Lblock)
        (commonPaddedAnswerBlockBudget q Lblock) := by
    simpa [S] using
      G.foldedCommonPaddedBlockScores_budget hρ0 hρ1 Lblock F
  have hlocal :
      ∀ e : G.E, G.EdgeLocalBlockNoCommon S Θ e → acc e ≤ τ := by
    intro e hnoCommon
    simpa [acc, τ, S] using
      G.foldedProjectionEdgeAcceptance_le_of_commonPaddedBlockNoCommon
        (q := q) (ρ := ρ) (r := r) (ε := η) (κ := κ)
        (Θ := Θ) (Lblock := Lblock)
        hρ0 hρ1 Hbound hΘ_nonneg hΘκ F e hnoCommon
  have hone : ∀ e : G.E, acc e ≤ 1 := by
    intro e
    exact longCodeProjectionPartitionCrossAcceptanceLR_le_one
      (q := q) (RL := RL) (RR := N + 1)
      ⟨hρ0, le_of_lt hρ1⟩ (G.proj e)
      (longCodeFiberPartition_nonneg (q := q) (R := RL)
        (F.leftTable (G.source e)))
      (longCodeFiberPartition_nonneg (q := q) (R := N + 1)
        (F.rightTable (G.target e)))
      (longCodeFiberPartition_sumsToOne (q := q) (R := RL)
        (F.leftTable (G.source e)))
      (longCodeFiberPartition_sumsToOne (q := q) (R := N + 1)
        (F.rightTable (G.target e)))
  change Probability.avg acc ≤ τ + (1 - τ) * ν
  exact G.edgeLocalBlockListSoundness
    (S := S) (Θ := Θ) (σ := τ) (ν := ν)
    (BL := commonPaddedAnswerBlockBudget q Lblock)
    (BR := commonPaddedAnswerBlockBudget q Lblock)
    (ΔL := ΔL) (ΔR := ΔR) (NU := NU) (NV := NV)
    (acc := acc)
    hΘ_pos hτ_le_one Hdeg Hbudget hNU hNV hListSound hlocal hone

/--
Build explicit edge-local compiler witnesses from the common-padded
product-overlap contract.
-/
def _root_.UniqueGames.ProjectionOuter.commonPaddedEdgeLocalCompilerWitness
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hcommon :
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapUpperBound
        q D ρ r) :
    G.CommonPaddedEdgeLocalCompilerWitness q ρ r η ν := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hη_div_q : 0 < η / (q : ℝ) := div_pos hη hq_pos
  exact G.commonPaddedEdgeLocalCompilerWitnessOfProductOverlapWitness hρ0 hρ1
    (Hcommon.witness hη_div_q)

/--
The explicit witness package recovers the older existential compiler surface.
-/
theorem _root_.UniqueGames.ProjectionOuter.exists_foldedProjectionInnerValue_le_of_commonPaddedCompilerWitness
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (W : G.CommonPaddedEdgeLocalCompilerWitness q ρ r η ν) :
    ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {ΔL ΔR NU NV : ℕ},
        G.EdgeDegreeBounds ΔL ΔR →
        G.ListSound NU NV ν →
        (ΔL : ℝ) * (D : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NU : ℝ) →
        (ΔR : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NV : ℝ) →
        qaryGaussianBenchmark q r + η ≤ 1 →
        ∀ F : G.FoldedProofFamily q,
          G.foldedProjectionInnerValue (q := q) ρ F
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν :=
  ⟨W.Lblock, W.Theta, W.theta_pos, W.sound⟩

/--
Explicit folded compiler witnesses from the mixture-correlation
product-overlap witness.
-/
def _root_.UniqueGames.ProjectionOuter.edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapWitness
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMixtureCorrelationBound D ρ)
        r (η / (q : ℝ))) :
    G.CommonPaddedEdgeLocalCompilerWitness q ρ r η ν :=
  G.commonPaddedEdgeLocalCompilerWitnessOfProductOverlapWitness hρ0 hρ1
    (Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapWitness_of_uniformAtomMixtureCorrelation
      W)

/--
Explicit folded compiler witnesses from the mixture-correlation
product-overlap analytic input.
-/
def _root_.UniqueGames.ProjectionOuter.edgeLocalCompilerWitnessOfUniformProductOverlapMixture
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMixtureCorrelationBound D ρ)
        r) :
    G.CommonPaddedEdgeLocalCompilerWitness q ρ r η ν := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hη_div_q : 0 < η / (q : ℝ) := div_pos hη hq_pos
  exact G.edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness hρ0 hρ1
    (Hprod.witness hη_div_q)

variable [NeZero RL]

/--
Explicit native-UG soundness obtained from the folded witness.  This keeps the
same exposed `Lblock`, `κ`, and `Θ`.
-/
theorem _root_.UniqueGames.ProjectionOuter.nativeFoldedProjectionUG_value_le_of_commonPaddedCompilerWitness
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W : G.CommonPaddedEdgeLocalCompilerWitness q ρ r η ν)
    {ΔL ΔR NU NV : ℕ}
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (hListSound : G.ListSound NU NV ν)
    (hNU :
      (ΔL : ℝ) * (D : ℝ) *
          (commonPaddedAnswerBlockBudget q W.Lblock / W.Theta) ≤ (NU : ℝ))
    (hNV :
      (ΔR : ℝ) *
          (commonPaddedAnswerBlockBudget q W.Lblock / W.Theta) ≤ (NV : ℝ))
    (hτ_le_one : qaryGaussianBenchmark q r + η ≤ 1)
    (ℓ : G.NativeFoldedVertex q → LongCodeValue q) :
    (G.nativeFoldedProjectionUG
        (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
      ≤
    (qaryGaussianBenchmark q r + η) +
      (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  let F := G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
  calc
    (G.nativeFoldedProjectionUG
        (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
        =
      G.foldedProjectionInnerValue (q := q) ρ F := by
        exact G.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
          (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩ ℓ
    _ ≤
      (qaryGaussianBenchmark q r + η) +
        (1 - (qaryGaussianBenchmark q r + η)) * ν :=
        W.sound Hdeg hListSound hNU hNV hτ_le_one F

end

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/--
Explicit successor-right compiler witness for an affine projection outer.

This version consumes a fixed-error product-overlap witness directly.
-/
def toSuccRightProjectionOuter_edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapWitness
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r (η / (q : ℝ))) :
    (G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness q ρ r η ν :=
  (G.toSuccRightProjectionOuter).edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness
    hρ0 hρ1 W

/--
Explicit successor-right compiler witness for an affine projection outer.

This is the witness-producing version of
`toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture`:
the returned object exposes `Lblock`, `κ`, and `Θ`.
-/
def toSuccRightProjectionOuter_edgeLocalCompilerWitnessOfUniformProductOverlapMixture
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r) :
    (G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness q ρ r η ν :=
  (G.toSuccRightProjectionOuter).edgeLocalCompilerWitnessOfUniformProductOverlapMixture
    hρ0 hρ1 hη Hprod

/--
Compiler-shaped fixed-outer gap theorem using an explicit edge-local compiler
witness.  The list budgets use the exposed `W.Lblock` and `W.Theta`.
-/
theorem toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedWitness
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut s : ℝ} {B : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      (G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness
        q ρ r η ν)
    (hright : G.RightDegreeBound B)
    (hepsOut : 0 ≤ epsOut) :
    ∀ {NU NV : ℕ},
      (deg : ℝ) * (G.leftCoordCard : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock / W.Theta) ≤
        (NU : ℝ) →
      (B : ℝ) *
          (ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock / W.Theta) ≤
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
              (1 - (qaryGaussianBenchmark q r + η)) * ν) := by
  intro NU NV hNU hNV hbudget hτ_le_one
  constructor
  · intro hOuterComplete
    exact G.toSuccRightProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := epsOut)
      ⟨hρ0, le_of_lt hρ1⟩ hepsOut hOuterComplete
  · intro hOrdinarySound ℓ
    exact (G.toSuccRightProjectionOuter).nativeFoldedProjectionUG_value_le_of_commonPaddedCompilerWitness
      hρ0 hρ1 W
      (G.toSuccRightProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
        (deg := deg) hright)
      (G.toSuccRightProjectionOuter_listSound_of_affineOrdinarySound
        NU NV hOrdinarySound hbudget)
      hNU hNV hτ_le_one ℓ

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
