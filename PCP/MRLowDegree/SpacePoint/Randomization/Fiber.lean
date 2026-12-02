import PCP.MRLowDegree.SpacePoint.Randomization.Choice

/-!
# Fiberwise comparison lemmas for sampled SpacePoint randomization

This file develops the local pieces of the Appendix-B conditional-fiber
comparison.  The global finite averaging is in
`PCP.MRLowDegree.SpacePoint.Randomization.Choice`; here we prove the chart-value form needed
to compare a selected sampled chart against every query in the same sampled
subspace fiber.
-/

namespace PCP.MRLowDegree
section
open DHK


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable [Fintype Fˣ]
variable {m d0 : ℕ}

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {Sample Fiber Choice : Type*}

/-- Fiber masses are monotone under implication on the specified fiber. -/
theorem fiberEventMass_mono_on_fiber
    [Fintype Sample] [DecidableEq Fiber]
    (key : Sample → Fiber) (E E' : Sample → Prop) (fiber : Fiber)
    (h : ∀ sample : Sample, key sample = fiber → E sample → E' sample) :
    fiberEventMass key E fiber ≤ fiberEventMass key E' fiber := by
  classical
  unfold fiberEventMass
  apply Finset.sum_le_sum
  intro sample _hsample
  by_cases hkey : key sample = fiber
  · by_cases hE : E sample
    · have hE' : E' sample := h sample hkey hE
      simp [hkey, hE, hE']
    · by_cases hE' : E' sample <;> simp [hkey, hE, hE']
  · simp [hkey]

/-- A number below every score is below the finite average of the scores. -/
theorem le_avg_of_forall_le
    [Fintype Choice] [Nonempty Choice]
    (score : Choice → ℝ) {x : ℝ} (hscore : ∀ choice : Choice, x ≤ score choice) :
    x ≤ Probability.avg score := by
  classical
  unfold Probability.avg
  have hsum : ∑ _choice : Choice, x ≤ ∑ choice : Choice, score choice := by
    exact Finset.sum_le_sum fun choice _hchoice => hscore choice
  have hcard_pos : 0 < (Fintype.card Choice : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Choice)
  calc
    x = (∑ _choice : Choice, x) / (Fintype.card Choice : ℝ) := by
          have hcard : (Fintype.card Choice : ℝ) ≠ 0 := ne_of_gt hcard_pos
          simp [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ (∑ choice : Choice, score choice) / (Fintype.card Choice : ℝ) := by
          exact div_le_div_of_nonneg_right hsum hcard_pos.le

variable {Sample Fiber Choice : Type*}

section SpacePoint

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype Fˣ] in
/--
If a finite sampled choice selects a chart over the subspace of an independent
nonzero sample, and that selected chart's semantic value at the sampled query
equals `B`, then the induced deterministic SpacePoint oracle accepts the
sample.

This is the transported-chart form of the same-chart implication; the selected chart need
not be the chart that represents the sample.
-/
theorem deterministicSpacePointNonzeroAccepts_of_sampled_choice_value_eq
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (choice : SampledSpacePointChartChoice (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hind : spacePointIndependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂)
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m)
      (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
        (K := K) (F := F) (m := m) R hind))
    (hchoice :
      choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
          (K := K) (F := F) (m := m) R hind) = chart)
    (hvalue :
      MvPolynomial.eval
          ((SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m)
            (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)
            chart).coords
            ⟨manifoldQuery (K := K) (F := F)
                (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
              manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
                (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩)
          (A chart.1.1) =
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)) :
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B
      (deterministicSpacePointOracleOfSampledChoice
        (K := K) (F := F) (m := m) (d0 := d0) A choice) R := by
  classical
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
  right
  unfold deterministicSpacePointOracleOfSampledChoice
    DeterministicSpacePointOracle.ofChartPolynomialChoice
    sampledChoicePayload
  simp only
  rw [dite_eq_left (spacePointSubspaceOfNonzeroSample_mem_sampledIndependentSupport
    (K := K) (F := F) (m := m) R hind)]
  dsimp
  change
    ({ chart :=
          SampledIndependentSpacePointChartFiber.toChart
            (K := K) (F := F) (m := m)
            (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)
            (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind))
       poly :=
          A (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
            (K := K) (F := F) (m := m) R hind)).1.1
       degree_le :=
          A.degree_le
            (choice (sampledIndependentSpacePointSubspaceOfNonzeroOracleSample
              (K := K) (F := F) (m := m) R hind)).1.1 } :
        SpacePointChartPolynomial K F m d0
          (spacePointSubspaceOfSample (K := K) (F := F) (m := m)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))).value
      ⟨manifoldQuery (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
        manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩ =
    B (manifoldQuery (K := K) (F := F)
      (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))
  rw [hchoice]
  unfold SpacePointChartPolynomial.value IndependentSpacePointChart.valueFromPolynomial
  exact hvalue

omit [Fintype Fˣ] in
/--
If a nonzero sample lies over a sampled subspace that is not in the
independent sampled support, then its SpacePoint representation is dependent.
-/
theorem spacePointDependent_of_sampledSubspace_not_mem_independentSupport
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hkey :
      sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R = S)
    (hS :
      S.1 ∉ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ := by
  intro hind
  have hmem_key :
      (sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R).1 ∈
        sampledIndependentSpacePointSubspaceSupport
          (K := K) (F := F) (m := m) := by
    rw [mem_sampledIndependentSpacePointSubspaceSupport_iff]
    exact ⟨manifoldNonzeroView (K := K) (F := F) (m := m) R, by
      refine ⟨?_, ?_⟩
      · simpa [manifoldNonzeroView_eq] using hind
      · rfl⟩
  have hmem_S :
      S.1 ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m) := by
    simpa [hkey] using hmem_key
  exact hS hmem_S

omit [Fintype Fˣ] in
/--
Every deterministic SpacePoint oracle accepts samples in a non-independent
sampled-support fiber, because the paper SpacePoint tester accepts dependent
triples automatically.
-/
theorem deterministicSpacePointNonzeroAccepts_of_sampledSubspace_not_mem_independentSupport
    (B : ManifoldAmbient F m → F)
    (A0 : DeterministicSpacePointOracle K F m d0)
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (R : ManifoldLDTNonzeroSample K F m)
    (hkey :
      sampledSpacePointSubspaceOfNonzeroSample
        (K := K) (F := F) (m := m) R = S)
    (hS :
      S.1 ∉ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A0 R := by
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
  left
  exact spacePointDependent_of_sampledSubspace_not_mem_independentSupport
    (K := K) (F := F) (m := m) S R hkey hS

/--
The Appendix-B fiber comparison is automatic on sampled subspaces outside the
independent support: deterministic SpacePoint acceptance is pointwise true on
the entire fiber, while the representation-dependent event is a subevent of
the same outside-list condition.
-/
theorem sampled_fiberwise_chartChoice_domination_of_not_mem_independentSupport
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (hS :
      S.1 ∉ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    fiberEventMass
        (sampledSpacePointSubspaceOfNonzeroSample
          (K := K) (F := F) (m := m))
        (fun R : ManifoldLDTNonzeroSample K F m =>
          manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R ∧
            manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R)
        S ≤
      Probability.avg (fun choice : SampledSpacePointChartChoice
          (K := K) (F := F) (m := m) =>
        fiberEventMass
          (sampledSpacePointSubspaceOfNonzeroSample
            (K := K) (F := F) (m := m))
          (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts
                (K := K) (F := F) (m := m) B
                (deterministicSpacePointOracleOfSampledChoice
                  (K := K) (F := F) (m := m) (d0 := d0) A choice) R ∧
              manifoldNonzeroOutsideList (K := K) (F := F) (m := m)
                B candidates R)
          S) := by
  apply le_avg_of_forall_le
  intro choice
  apply fiberEventMass_mono_on_fiber
  intro R hkey hfig
  exact ⟨
    deterministicSpacePointNonzeroAccepts_of_sampledSubspace_not_mem_independentSupport
      (K := K) (F := F) (m := m) (d0 := d0) B
      (deterministicSpacePointOracleOfSampledChoice
        (K := K) (F := F) (m := m) (d0 := d0) A choice)
      S R hkey hS,
    hfig.2⟩

end SpacePoint

end

end
end PCP.MRLowDegree
