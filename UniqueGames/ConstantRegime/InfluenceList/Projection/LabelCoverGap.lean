import UniqueGames.InfluenceList.Projection.LabelCoverProduct

/-!
# YES/NO gap packaging for bipartite projection Label Cover

This is the bipartite projection analogue of the permutation-outer gap layer:
compatible left/right dictators give the noisy dictator completeness, while the
projection product-overlap theorem and outer list soundness give the folded
NO-case bound.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section
open UniqueGames.ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/--
Honest compatible dictators have bipartite projection-sampler value at least
the noisy dictator value times the projection-outer satisfied-edge fraction.
-/
theorem _root_.UniqueGames.ProjectionOuter.dictator_foldedProjectionInnerValue_ge
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (labU : G.U → Fin RL) (labV : G.V → Fin RR) :
    longCodeDictatorCompleteness q ρ * G.value labU labV
      ≤
    G.foldedProjectionInnerValue (q := q) ρ
      (G.dictatorProofFamily (q := q) labU labV) := by
  classical
  let c : ℝ := longCodeDictatorCompleteness q ρ
  let I : G.E → ℝ := fun e => if G.edgeSatisfied labU labV e then 1 else 0
  have hpoint : ∀ e : G.E,
      c * I e ≤
        longCodeProjectionPartitionCrossAcceptanceLR (q := q) (RL := RL) (RR := RR)
          ρ (G.proj e)
          ((G.dictatorProofFamily (q := q) labU labV).toVertexPartitionFamily.leftTable
            (G.source e))
          ((G.dictatorProofFamily (q := q) labU labV).toVertexPartitionFamily.rightTable
            (G.target e)) := by
    intro e
    by_cases hsat : G.edgeSatisfied labU labV e
    · rw [show I e = 1 by simp [I, hsat]]
      simp [c, longCodeDictatorCompleteness,
        G.dictator_edge_projectionCrossAcceptance_eq_of_satisfied
          (q := q) ρ labU labV hsat]
    · have hnonneg :
          0 ≤ longCodeProjectionPartitionCrossAcceptanceLR
            (q := q) (RL := RL) (RR := RR) ρ (G.proj e)
            ((G.dictatorProofFamily (q := q) labU labV).toVertexPartitionFamily.leftTable
              (G.source e))
            ((G.dictatorProofFamily (q := q) labU labV).toVertexPartitionFamily.rightTable
              (G.target e)) := by
        exact longCodeProjectionPartitionCrossAcceptanceLR_nonneg
          (q := q) (RL := RL) (RR := RR) hρ (G.proj e)
          (longCodeFiberPartition_nonneg (q := q) (R := RL)
            (longCodeDictator (q := q) (R := RL) (labU (G.source e))))
          (longCodeFiberPartition_nonneg (q := q) (R := RR)
            (longCodeDictator (q := q) (R := RR) (labV (G.target e))))
      rw [show I e = 0 by simp [I, hsat]]
      simpa using hnonneg
  have havg :
      Probability.avg (fun e : G.E => c * I e)
        ≤
      G.foldedProjectionInnerValue (q := q) ρ
        (G.dictatorProofFamily (q := q) labU labV) := by
    unfold foldedProjectionInnerValue projectionInnerValue
    exact influenceListAvg_le_avg_of_mono hpoint
  have hlin :
      Probability.avg (fun e : G.E => c * I e) = c * G.value labU labV := by
    unfold value
    simpa [I] using influenceListAvg_const_add_mul (α := G.E) (0 : ℝ) c I
  simpa [c, mul_comm] using hlin ▸ havg

/--
Completeness in additive-loss form:
`YES ≥ 1 - epsOut - (1-rho)(1-1/q)`.
-/
theorem _root_.UniqueGames.ProjectionOuter.dictator_foldedProjectionInnerValue_ge_one_sub_losses
    {q : ℕ} [NeZero q] {ρ epsOut : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (heps : 0 ≤ epsOut)
    (labU : G.U → Fin RL) (labV : G.V → Fin RR)
    (houter : 1 - epsOut ≤ G.value labU labV) :
    1 - epsOut - longCodeDictatorCompletenessLoss q ρ
      ≤
    G.foldedProjectionInnerValue (q := q) ρ
      (G.dictatorProofFamily (q := q) labU labV) := by
  let c := longCodeDictatorCompleteness q ρ
  have hc_le_one : c ≤ 1 := by
    exact longCodeDictatorCompleteness_le_one q hρ
  have htarget :
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ c * (1 - epsOut) := by
    have hloss :
        longCodeDictatorCompletenessLoss q ρ = 1 - c := by
      simpa [c] using longCodeDictatorCompletenessLoss_eq_one_sub q ρ
    have hprod : 0 ≤ epsOut * (1 - c) :=
      mul_nonneg heps (sub_nonneg.mpr hc_le_one)
    rw [hloss]
    nlinarith
  have hdict :=
    G.dictator_foldedProjectionInnerValue_ge
      (q := q) hρ labU labV
  have hmul :
      c * (1 - epsOut) ≤ c * G.value labU labV :=
    mul_le_mul_of_nonneg_left houter
      (longCodeDictatorCompleteness_nonneg q hρ)
  exact le_trans htarget (le_trans hmul (by simpa [c] using hdict))

/--
Final bipartite projection folded YES/NO bounds conditional on the local
projection product-overlap theorem and outer list soundness.
-/
theorem _root_.UniqueGames.ProjectionOuter.projectionGapBounds_of_productInfluence_listSound
    {q : ℕ} [NeZero q]
    {ρ σ Λ θ τ ν epsOut : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBoundLR q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmarkLR q Ldeg D σ Λ θ ≤ τ)
    (hListSound : G.ListSound N N ν)
    (hOuterComplete :
      ∃ labU : G.U → Fin RL, ∃ labV : G.V → Fin RR,
        1 - epsOut ≤ G.value labU labV)
    (hepsOut : 0 ≤ epsOut)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    (∃ F : G.FoldedProofFamily q,
        1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ G.foldedProjectionInnerValue (q := q) ρ F) ∧
      (∀ F : G.FoldedProofFamily q,
        G.foldedProjectionInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν) := by
  rcases hOuterComplete with ⟨labU, labV, houter⟩
  constructor
  · refine ⟨G.dictatorProofFamily (q := q) labU labV, ?_⟩
    exact G.dictator_foldedProjectionInnerValue_ge_one_sub_losses
      (q := q) hρ hepsOut labU labV houter
  · intro F
    exact G.foldedProjectionInnerValue_le_of_productInfluence_listSound
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (τ := τ) (ν := ν) (Ldeg := Ldeg) (N := N)
      hprod hρ hθ hΛ_nonneg hτ hListSound F hN hτ_le_one

end

end

end UniqueGames.ConstantRegime
