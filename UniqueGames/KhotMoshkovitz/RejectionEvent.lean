import UniqueGames.KhotMoshkovitz.Constraint.Test

/-!
# Rejection probabilities as probabilities of the rejection event

All three tests of Khot–Moshkovitz, *Candidate Hard Unique Game*, §§4–5 reject *iff
`f(x) ≠ f(y)`*, but their rejection probabilities are defined here by the stability formula
`(1 − E[f(x)f(y)])/2`. For a `±1`-valued `f` the two agree, and this file proves it:
`reject_eq_measureReal_ne` is the elementary identity, and it is then specialised to

* the §4 low boundary test (`lowBoundaryRejectProb_eq_measureReal`),
* the §5 general low boundary test on a subset `K` (`generalLowBoundaryRejectProb_eq_measureReal`),
* the §5 constraint test (`constraintRejectProb_eq_measureReal`),

each for a real-code encoding.  The last section restates Lemmas 4.1 and 5.2 and the
constraint-test estimate as bounds on the probability of the event `{f(x) ≠ f(y)}`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz
open Gaussian

noncomputable section

variable {n : ℕ}

/-- The interval function takes the values `±1`. -/
theorem interval_eq_one_or_neg_one (z : ℝ) : interval z = 1 ∨ interval z = -1 := by
  unfold interval
  by_cases h : Even ⌊z⌋ <;> simp [h]

theorem realCode_eq_one_or_neg_one (σ x : Fin n → ℝ) :
    realCode σ x = 1 ∨ realCode σ x = -1 := interval_eq_one_or_neg_one _

theorem measurable_realCode (σ : Fin n → ℝ) : Measurable (realCode σ) :=
  measurable_interval.comp (measurable_linearForm σ)

/-- The stability form of a rejection probability is the probability of the rejection event,
for `±1`-valued queries. -/
theorem reject_eq_measureReal_ne {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g h : Ω → ℝ} (hgm : Measurable g) (hhm : Measurable h)
    (hg : ∀ ω, g ω = 1 ∨ g ω = -1) (hh : ∀ ω, h ω = 1 ∨ h ω = -1) :
    (1 - ∫ ω, g ω * h ω ∂μ) / 2 = μ.real {ω | g ω ≠ h ω} := by
  classical
  have hset : MeasurableSet {ω | g ω ≠ h ω} := (measurableSet_eq_fun hgm hhm).compl
  have hbdd : ∀ ω, |g ω * h ω| ≤ 1 := by
    intro ω
    rcases hg ω with h1 | h1 <;> rcases hh ω with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hint : Integrable (fun ω => g ω * h ω) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hgm.mul hhm).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    exact hbdd ω
  have hpt : ∀ ω, (1 - g ω * h ω) / 2
      = Set.indicator {ω | g ω ≠ h ω} (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hd : g ω = h ω
    · rw [Set.indicator_of_notMem (by simpa using hd)]
      rw [hd]
      rcases hh ω with h2 | h2 <;> rw [h2] <;> norm_num
    · rw [Set.indicator_of_mem (by simpa using hd)]
      rcases hg ω with h1 | h1 <;> rcases hh ω with h2 | h2
      · exact absurd (h1.trans h2.symm) hd
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact absurd (h1.trans h2.symm) hd
  calc (1 - ∫ ω, g ω * h ω ∂μ) / 2 = ∫ ω, (1 - g ω * h ω) / 2 ∂μ := by
        rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hint]
        simp
    _ = ∫ ω, Set.indicator {ω | g ω ≠ h ω} (fun _ => (1 : ℝ)) ω ∂μ := by
        simp_rw [hpt]
    _ = μ.real {ω | g ω ≠ h ω} := by
        rw [integral_indicator_const _ hset, smul_eq_mul, mul_one]

/-- The §4 low boundary test: the defined rejection probability is the measure of the event
`{f(x) ≠ f(y)}` under the `(1−α)`-correlated Gaussian coupling. -/
theorem lowBoundaryRejectProb_eq_measureReal (n : ℕ) (α : ℝ) (σ : Fin n → ℝ) :
    lowBoundaryRejectProb n α (realCode σ)
      = (coupledPi n (1 - α)).real
          {xy : Fin n → ℝ × ℝ |
            realCode σ (fun i => (xy i).1) ≠ realCode σ (fun i => (xy i).2)} := by
  have hm1 : Measurable (fun xy : Fin n → ℝ × ℝ => realCode σ (fun i => (xy i).1)) :=
    (measurable_realCode σ).comp (Measurable.of_eval
      (fun i => measurable_fst.comp (measurable_pi_apply i)))
  have hm2 : Measurable (fun xy : Fin n → ℝ × ℝ => realCode σ (fun i => (xy i).2)) :=
    (measurable_realCode σ).comp (Measurable.of_eval
      (fun i => measurable_snd.comp (measurable_pi_apply i)))
  unfold lowBoundaryRejectProb correlatedRejectProb gaussianNoiseStability
  exact reject_eq_measureReal_ne _ hm1 hm2 (fun xy => realCode_eq_one_or_neg_one σ _)
    (fun xy => realCode_eq_one_or_neg_one σ _)

/-- The §5 general low boundary test on `K`: the defined rejection probability is the measure
of the event `{f(x) ≠ f(y)}`. -/
theorem generalLowBoundaryRejectProb_eq_measureReal (n : ℕ) (K : Finset (Fin n)) (α : ℝ)
    (σ : Fin n → ℝ) :
    generalLowBoundaryRejectProb n K α (realCode σ)
      = ((stdGaussianPi n).prod (stdGaussianPi n)).real
          {xw : (Fin n → ℝ) × (Fin n → ℝ) |
            realCode σ xw.1 ≠ realCode σ (subsetPerturb K α xw.1 xw.2)} := by
  have hpert : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      subsetPerturb K α xw.1 xw.2) := by
    refine Measurable.of_eval (fun i => ?_)
    have h1 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => xw.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => xw.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    unfold subsetPerturb
    by_cases hi : i ∈ K
    · simp only [ite_eq_left hi]
      exact (h1.const_mul (1 - α)).add (h2.const_mul (noiseCoeff α))
    · simp only [ite_eq_right hi]
      exact h1
  have hm1 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => realCode σ xw.1) :=
    (measurable_realCode σ).comp measurable_fst
  have hm2 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      realCode σ (subsetPerturb K α xw.1 xw.2)) := (measurable_realCode σ).comp hpert
  unfold generalLowBoundaryRejectProb
  exact reject_eq_measureReal_ne _ hm1 hm2 (fun xw => realCode_eq_one_or_neg_one σ _)
    (fun xw => realCode_eq_one_or_neg_one σ _)

/-- The §5 constraint test: the defined rejection probability is the measure of the event
`{f(x) ≠ f(y)}`. -/
theorem constraintRejectProb_eq_measureReal (n : ℕ) (v : Fin n → ℝ) (β : ℝ) (σ : Fin n → ℝ) :
    constraintRejectProb n v β (realCode σ)
      = ((stdGaussianPi n).prod (stdGaussianPi n)).real
          {xw : (Fin n → ℝ) × (Fin n → ℝ) |
            realCode σ xw.1 ≠ realCode σ (constraintPerturb v β xw.1 xw.2)} := by
  have hpert : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      constraintPerturb v β xw.1 xw.2) := by
    refine Measurable.of_eval (fun i => ?_)
    have h1 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => xw.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hP : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ j, v j * xw.1 j) :=
      measurable_fstLinear v
    have hV : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => ∑ j, v j * xw.2 j) :=
      measurable_sndLinear v
    unfold constraintPerturb
    exact h1.add (((hP.const_mul (-(β ^ 2 / 2))).add
      (hV.const_mul (noiseCoeff (β ^ 2 / 2)))).mul measurable_const)
  have hm1 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) => realCode σ xw.1) :=
    (measurable_realCode σ).comp measurable_fst
  have hm2 : Measurable (fun xw : (Fin n → ℝ) × (Fin n → ℝ) =>
      realCode σ (constraintPerturb v β xw.1 xw.2)) := (measurable_realCode σ).comp hpert
  unfold constraintRejectProb
  exact reject_eq_measureReal_ne _ hm1 hm2 (fun xw => realCode_eq_one_or_neg_one σ _)
    (fun xw => realCode_eq_one_or_neg_one σ _)

/-! ## The main bounds, restated for the rejection event -/

/-- Lemma 4.1, event form: the real code disagrees on the two queries of the low boundary test
with probability `O(√(αn))`. -/
theorem lemma_4_1_event :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : Fin n → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        ∀ α : ℝ, 0 < α →
          (coupledPi n (1 - α)).real
              {xy : Fin n → ℝ × ℝ |
                realCode σ (fun i => (xy i).1) ≠ realCode σ (fun i => (xy i).2)}
            ≤ C * Real.sqrt (α * n) := by
  obtain ⟨C, hC, hbound⟩ := lemma_4_1
  refine ⟨C, hC, fun n σ hσ α hα0 => ?_⟩
  rw [← lowBoundaryRejectProb_eq_measureReal n α σ]
  exact hbound n σ hσ α hα0

/-- Lemma 5.2, event form: the real code disagrees on the two queries of the general low
boundary test on `K` with probability `O(√(α|K|))`. -/
theorem lemma_5_2_event :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : Fin n → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        ∀ (K : Finset (Fin n)) (α : ℝ), 0 < α →
          ((stdGaussianPi n).prod (stdGaussianPi n)).real
              {xw : (Fin n → ℝ) × (Fin n → ℝ) |
                realCode σ xw.1 ≠ realCode σ (subsetPerturb K α xw.1 xw.2)}
            ≤ C * Real.sqrt (α * K.card) := by
  obtain ⟨C, hC, hbound⟩ := lemma_5_2
  refine ⟨C, hC, fun n σ hσ K α hα0 => ?_⟩
  rw [← generalLowBoundaryRejectProb_eq_measureReal n K α σ]
  exact hbound n σ hσ K α hα0

/-- `constraintRejectProb_realCode_le` in event form: for a unit vector `v` and
`0 < β ≤ |⟨σ, v⟩|`, the real code disagrees on the two queries of the constraint test with
probability at most `15 β |⟨σ, v⟩|`. -/
theorem constraintRejectProb_realCode_le_event (n : ℕ) (v σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hv : ((linearFormVar v : NNReal) : ℝ) = 1)
    {β : ℝ} (hβ0 : 0 < β) (hβm : β ≤ |∑ l, σ l * v l|) :
    ((stdGaussianPi n).prod (stdGaussianPi n)).real
        {xw : (Fin n → ℝ) × (Fin n → ℝ) |
          realCode σ xw.1 ≠ realCode σ (constraintPerturb v β xw.1 xw.2)}
      ≤ 15 * β * |∑ l, σ l * v l| := by
  rw [← constraintRejectProb_eq_measureReal n v β σ]
  exact constraintRejectProb_realCode_le n v σ hσ hv hβ0 hβm

end

end UniqueGames.KhotMoshkovitz
