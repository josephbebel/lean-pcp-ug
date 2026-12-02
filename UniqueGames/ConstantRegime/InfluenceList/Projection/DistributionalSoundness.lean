import UniqueGames.ConstantRegime.InfluenceList.Projection.MosselFractionalCompiler

/-!
# Distributional/fractional projection soundness

This file defines the direct weighted fractional-soundness premise consumed by
the Mossel compiler for finite projection Label Cover. Ordinary soundness gives
the bound `ZU * ZV * s`, paying both vertex-mass budgets. In the Rao/tensor-repetition
setting, those budgets can grow faster than ordinary soundness decays. A direct
compatible weighted edge-mass bound is therefore the DHK-style distributional
input used here; its scalar bound does not acquire that budget-product loss.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

section
open UniqueGames.ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/--
Direct weighted fractional soundness for a projection outer.

For every nonnegative vertex-weight assignment with left and right mass
budgets `ZU` and `ZV`, the compatible weighted edge mass is at most `ξ`.
This is the projection-Label-Cover abstraction of the DHK distributional
soundness input needed by the final Mossel compiler.
-/
def _root_.UniqueGames.ProjectionOuter.WeightedFractionalSound (ZU ZV ξ : ℝ) : Prop :=
  ∀ (wU : G.U → Fin RL → ℝ) (wV : G.V → Fin RR → ℝ),
    (∀ u i, 0 ≤ wU u i) →
    (∀ v j, 0 ≤ wV v j) →
    (∀ u, (∑ i : Fin RL, wU u i) ≤ ZU) →
    (∀ v, (∑ j : Fin RR, wV v j) ≤ ZV) →
    G.weightedFracVal wU wV ≤ ξ

/--
Ordinary soundness implies weighted fractional soundness, but only with the
budget product loss.  This records the fallback route and makes the contrast
with the direct distributional route explicit.
-/
theorem _root_.UniqueGames.ProjectionOuter.weightedFractionalSound_of_ordinarySound
    {s ZU ZV : ℝ} (defaultU : Fin RL) (defaultV : Fin RR)
    (hsound : G.OrdinarySound s)
    (hZU_nonneg : 0 ≤ ZU) (hZV_nonneg : 0 ≤ ZV) :
    G.WeightedFractionalSound ZU ZV (ZU * ZV * s) := by
  intro wU wV hwU_nonneg hwV_nonneg hwU_sum hwV_sum
  exact G.weightedFracVal_le_of_ordinarySound_nonneg
    defaultU defaultV hsound hZU_nonneg hZV_nonneg
    hwU_nonneg hwV_nonneg hwU_sum hwV_sum

/--
Distributional/fractional soundness controls the averaged edge-local product
overlap directly, without introducing an ordinary-soundness scalar `s`.
-/
theorem _root_.UniqueGames.ProjectionOuter.avg_edgeLocalProductOverlap_le_of_weightedFractionalSound
    {ξ BL BR : ℝ} {ΔU ΔV : ℕ}
    {A B : G.E → Fin RR → ℝ}
    (hfrac :
      G.WeightedFractionalSound
        ((ΔU : ℝ) * (D : ℝ) * BL) ((ΔV : ℝ) * BR) ξ)
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBL_nonneg : 0 ≤ BL) (hBR_nonneg : 0 ≤ BR)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV) :
    Probability.avg (fun e : G.E => G.edgeLocalProductOverlap A B e) ≤ ξ := by
  classical
  let wU : G.U → Fin RL → ℝ := G.edgeLocalLeftWeights A
  let wV : G.V → Fin RR → ℝ := G.edgeLocalRightWeights B
  have hwU_nonneg : ∀ u i, 0 ≤ wU u i := by
    intro u i
    unfold wU edgeLocalLeftWeights
    exact Finset.sum_nonneg fun e _he => hA_nonneg e (G.proj e i)
  have hwV_nonneg : ∀ v j, 0 ≤ wV v j := by
    intro v j
    unfold wV edgeLocalRightWeights
    exact Finset.sum_nonneg fun e _he => hB_nonneg e j
  have hwU_budget :
      ∀ u, (∑ i : Fin RL, wU u i) ≤ (ΔU : ℝ) * (D : ℝ) * BL := by
    intro u
    exact G.edgeLocalLeftWeights_budget hA_nonneg hA_budget hBL_nonneg hSourceDegree u
  have hwV_budget :
      ∀ v, (∑ j : Fin RR, wV v j) ≤ (ΔV : ℝ) * BR := by
    intro v
    exact G.edgeLocalRightWeights_budget hB_budget hBR_nonneg hTargetDegree v
  have hproduct_avg :
      Probability.avg (fun e : G.E => G.edgeLocalProductOverlap A B e)
        ≤ G.weightedFracVal wU wV := by
    unfold weightedFracVal Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun e _he =>
        G.edgeLocalProductOverlap_le_weightedFracEdge hA_nonneg hB_nonneg hA_empty e)
      (by positivity)
  exact le_trans hproduct_avg
    (hfrac wU wV hwU_nonneg hwV_nonneg hwU_budget hwV_budget)

/--
Distributional/fractional projection inner-soundness endpoint.  If the front
end directly bounds the compatible fractional mass by `ξ`, then the inner
value pays only `ξ / κ`, not the ordinary-soundness budget product.
-/
theorem _root_.UniqueGames.ProjectionOuter.projectionInnerValue_le_of_weightedFractionalSound
    {ξ BL BR σ κ : ℝ} {ΔU ΔV : ℕ}
    {A B : G.E → Fin RR → ℝ} {Acc : G.E → ℝ}
    (hfrac :
      G.WeightedFractionalSound
        ((ΔU : ℝ) * (D : ℝ) * BL) ((ΔV : ℝ) * BR) ξ)
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBL_nonneg : 0 ≤ BL) (hBR_nonneg : 0 ≤ BR)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV)
    (hAcc_le_one : ∀ e, Acc e ≤ 1)
    (hσ_le_one : σ ≤ 1)
    (hκ : 0 < κ)
    (hlocal :
      ∀ e, G.edgeLocalProductOverlap A B e ≤ κ → Acc e ≤ σ) :
    Probability.avg Acc ≤ σ + (1 - σ) * (ξ / κ) := by
  let prodOverlap : G.E → ℝ := fun e => G.edgeLocalProductOverlap A B e
  have hprod_nonneg : ∀ e, 0 ≤ prodOverlap e := by
    intro e
    unfold prodOverlap edgeLocalProductOverlap
    exact Finset.sum_nonneg fun j _hj => mul_nonneg (hA_nonneg e j) (hB_nonneg e j)
  have hlocal_prod :
      ∀ e, prodOverlap e ≤ κ → Acc e ≤ σ := by
    intro e he
    exact hlocal e he
  have hsoft :
      Probability.avg Acc ≤ σ + (1 - σ) * (Probability.avg prodOverlap / κ) :=
    avg_le_sigma_add_productAvg_div_of_localThreshold
      hAcc_le_one hprod_nonneg hσ_le_one hκ hlocal_prod
  have hproduct : Probability.avg prodOverlap ≤ ξ := by
    exact G.avg_edgeLocalProductOverlap_le_of_weightedFractionalSound
      hfrac hA_nonneg hB_nonneg hA_empty hA_budget hB_budget
      hBL_nonneg hBR_nonneg hSourceDegree hTargetDegree
  have hscaled :
      (1 - σ) * (Probability.avg prodOverlap / κ) ≤ (1 - σ) * (ξ / κ) := by
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hproduct (le_of_lt hκ))
      (sub_nonneg.mpr hσ_le_one)
  nlinarith

/--
Compiler-ready distributional/fractional endpoint.  Asking the front end for
`ξ ≤ κ * ν` yields the same final slack `ν` used by the inner Mossel theorem.
-/
theorem _root_.UniqueGames.ProjectionOuter.projectionInnerValue_le_of_weightedFractionalSound_budget
    {ξ ν BL BR σ κ : ℝ} {ΔU ΔV : ℕ}
    {A B : G.E → Fin RR → ℝ} {Acc : G.E → ℝ}
    (hfrac :
      G.WeightedFractionalSound
        ((ΔU : ℝ) * (D : ℝ) * BL) ((ΔV : ℝ) * BR) ξ)
    (hξ : ξ ≤ κ * ν)
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBL_nonneg : 0 ≤ BL) (hBR_nonneg : 0 ≤ BR)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV)
    (hAcc_le_one : ∀ e, Acc e ≤ 1)
    (hσ_le_one : σ ≤ 1)
    (hκ : 0 < κ)
    (hlocal :
      ∀ e, G.edgeLocalProductOverlap A B e ≤ κ → Acc e ≤ σ) :
    Probability.avg Acc ≤ σ + (1 - σ) * ν := by
  have hmain :
      Probability.avg Acc ≤ σ + (1 - σ) * (ξ / κ) := by
    exact G.projectionInnerValue_le_of_weightedFractionalSound
      hfrac hA_nonneg hB_nonneg hA_empty hA_budget hB_budget
      hBL_nonneg hBR_nonneg hSourceDegree hTargetDegree
      hAcc_le_one hσ_le_one hκ hlocal
  have hξdiv : ξ / κ ≤ ν := by
    have hξ' : ξ ≤ ν * κ := by nlinarith
    exact (div_le_iff₀ hκ).2 hξ'
  have hscaled : (1 - σ) * (ξ / κ) ≤ (1 - σ) * ν :=
    mul_le_mul_of_nonneg_left hξdiv (sub_nonneg.mpr hσ_le_one)
  nlinarith

end

section
open UniqueGames.ProjectionOuter

variable {RL N D : ℕ} (G : ProjectionOuter RL (N + 1) D)

/--
Folded projection soundness from the common-padded product-overlap theorem and
direct distributional/fractional soundness of the projection outer.  This is
the compiler-facing replacement for the ordinary-soundness scalar condition
that would otherwise have to beat the degree/fiber/list-budget product.
-/
theorem _root_.UniqueGames.ProjectionOuter.foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_weightedFractionalSound
    {q : ℕ} [NeZero q] {ρ r η ξ ν : ℝ} {Lblock : ℕ} {κ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Hbound :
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
            hρ0' hρ1' π hmult g) + η / (q : ℝ))
    {ΔL ΔR : ℕ}
    (Hdeg : G.EdgeDegreeBounds ΔL ΔR)
    (hfrac :
      G.WeightedFractionalSound
        ((ΔL : ℝ) * (D : ℝ) * commonPaddedAnswerBlockBudget q Lblock)
        ((ΔR : ℝ) * commonPaddedAnswerBlockBudget q Lblock) ξ)
    (hξ : ξ ≤ κ * ν)
    (hτ_le_one : qaryGaussianBenchmark q r + η ≤ 1)
    (hκ : 0 < κ)
    (F : G.FoldedProofFamily q) :
    G.foldedProjectionInnerValue (q := q) ρ F
      ≤
    (qaryGaussianBenchmark q r + η) +
      (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  classical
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
      ∀ e : G.E, G.edgeLocalProductOverlap S.left S.right e ≤ κ → acc e ≤ τ := by
    intro e hprod
    simpa [acc, τ, S] using
      G.foldedProjectionEdgeAcceptance_le_of_commonPaddedBlockProductOverlap
        (q := q) (ρ := ρ) (r := r) (ε := η) (κ := κ)
        (Lblock := Lblock) hρ0 hρ1 Hbound F e hprod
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
  exact G.projectionInnerValue_le_of_weightedFractionalSound_budget
    (ξ := ξ)
    (BL := commonPaddedAnswerBlockBudget q Lblock)
    (BR := commonPaddedAnswerBlockBudget q Lblock)
    (σ := τ) (κ := κ) (ν := ν)
    (ΔU := ΔL) (ΔV := ΔR)
    hfrac hξ
    Hbudget.left_nonneg Hbudget.right_nonneg
    (by
      intro e j
      simpa [projectionFiber] using Hbudget.left_empty e j)
    Hbudget.left_sum_le Hbudget.right_sum_le
    Hbudget.left_budget_nonneg Hbudget.right_budget_nonneg
    (G.sourceEdges_card_le_of_edgeDegreeBounds Hdeg)
    (G.targetEdges_card_le_of_edgeDegreeBounds Hdeg)
    hone hτ_le_one hκ hlocal

end

namespace AffineProjectionOuter

variable {qOuter deg : ℕ} [NeZero qOuter] (G : AffineProjectionOuter qOuter deg)

/--
Compiler-shaped fixed-outer theorem for the successor-right affine projection
outer using direct distributional/fractional projection soundness.

The NO branch no longer assumes ordinary soundness.  Instead it consumes the
weighted fractional soundness bound supplied by the front-end PCP theorem.
-/
theorem toSuccRightProjectionOuter_nativeUG_gapCompiler_of_commonPaddedProductOverlapWitness_weightedFractionalSound
    [Nonempty G.U] [NeZero deg]
    {q : ℕ} [NeZero q] {ρ r η ν epsOut ξ : ℝ} {B : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.CommonPaddedProductOverlapWitness
        q G.leftCoordCard ρ r (η / (q : ℝ)))
    (hright : G.RightDegreeBound B)
    (hepsOut : 0 ≤ epsOut)
    (hfrac :
      (G.toSuccRightProjectionOuter).WeightedFractionalSound
        ((deg : ℝ) * (G.leftCoordCard : ℝ) *
          ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock)
        ((B : ℝ) * ProjectionOuter.commonPaddedAnswerBlockBudget q W.Lblock)
        ξ)
    (hξ : ξ ≤ W.kappa * ν)
    (hτ_le_one : qaryGaussianBenchmark q r + η ≤ 1) :
      ((∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
          1 - epsOut ≤ G.value labU labV) →
        ∃ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
          1 - epsOut - longCodeDictatorCompletenessLoss q ρ
            ≤ ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
              (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ) ∧
      (∀ ℓ : (G.toSuccRightProjectionOuter).NativeFoldedVertex q → LongCodeValue q,
          ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
              (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν) := by
  constructor
  · intro hOuterComplete
    exact G.toSuccRightProjectionOuter_nativeUG_completeness_of_affineCompleteness
      (q := q) (ρ := ρ) (epsOut := epsOut)
      ⟨hρ0, le_of_lt hρ1⟩ hepsOut hOuterComplete
  · intro ℓ
    let projOuter := G.toSuccRightProjectionOuter
    let F := projOuter.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
    have hfolded :
        projOuter.foldedProjectionInnerValue (q := q) ρ F
          ≤
        (qaryGaussianBenchmark q r + η) +
          (1 - (qaryGaussianBenchmark q r + η)) * ν := by
      exact projOuter.foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_weightedFractionalSound
        (q := q) (ρ := ρ) (r := r) (η := η)
        (ξ := ξ) (ν := ν) (Lblock := W.Lblock) (κ := W.kappa)
        hρ0 hρ1 W.bound
        (G.toSuccRightProjectionOuter_edgeDegreeBounds_of_rightDegreeBound
          (deg := deg) hright)
        hfrac hξ hτ_le_one W.kappa_pos F
    calc
      ((G.toSuccRightProjectionOuter).nativeFoldedProjectionUG
          (q := q) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
          =
        projOuter.foldedProjectionInnerValue (q := q) ρ F := by
          dsimp [projOuter, F]
          exact G.toSuccRightProjectionOuter.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
            (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩ ℓ
      _ ≤
        (qaryGaussianBenchmark q r + η) +
          (1 - (qaryGaussianBenchmark q r + η)) * ν := hfolded

end AffineProjectionOuter

end

end UniqueGames.ConstantRegime
