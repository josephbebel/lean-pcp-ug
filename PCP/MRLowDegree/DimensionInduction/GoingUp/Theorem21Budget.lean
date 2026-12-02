import PCP.MRLowDegree.DimensionInduction.GoingUp.ListDecoding
import PCP.MRLowDegree.Section5.NonzeroLineBudget

/-!
# The sampler term of the going-up step under the field-size bound

`exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler` (module
`PCP.MRLowDegree.DimensionInduction.GoingUp.ListDecoding`) states the list-decoding step of
Section 8 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
with an abstract sampler variance parameter `H`. For the subfield-direction sampler `H = |K|`.
This file bounds the resulting sampler term `1 / (|K| ε²)` by `2δ / ε²` whenever `δ` is at least
the lower bound `mrTheorem21DeltaLowerBound` (the field-size hypothesis of Theorems 1 and 2),
and restates the list-decoding step with that bound.
-/

namespace PCP.MRLowDegree
section
open Probability

noncomputable section

variable {K F Core Point Hyper Candidate : Type*}
variable [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

omit [Field F] [Algebra K F] in
/--
If `0 < m`, `0 < ε` and `mrTheorem21DeltaLowerBound K F m d ≤ δ`, then
`1 / (|K| ε²) ≤ 2δ / ε²`.
-/
theorem subfieldLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
    {m d : ℕ} {ε δ : ℝ}
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hε_pos : 0 < ε) :
    1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
      2 * δ / ε ^ (2 : ℕ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hε2_pos : 0 < ε ^ (2 : ℕ) := by
    positivity
  have hε2_ne : ε ^ (2 : ℕ) ≠ 0 := ne_of_gt hε2_pos
  have hbase :
      1 / (Fintype.card K : ℝ) ≤ δ :=
    inv_card_base_le_delta_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d) hm hδ_bound
  have hδ_nonneg : 0 ≤ δ := by
    have hleft : 0 ≤ 1 / (Fintype.card K : ℝ) := by
      positivity
    exact hleft.trans hbase
  have hbase_two :
      1 / (Fintype.card K : ℝ) ≤ 2 * δ := by
    nlinarith
  have hrewrite :
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) =
        (1 / (Fintype.card K : ℝ)) / ε ^ (2 : ℕ) := by
    field_simp [hcard_ne, hε2_ne]
  rw [hrewrite]
  exact div_le_div_of_nonneg_right hbase_two hε2_pos.le

omit [Field F] [Algebra K F] in
/--
The list-decoding step of MR Section 8 with variance bound `1 / |K|` and the sampler condition
stated as `(4 / δPair) · (2δ / ε²) < γ² − (δPair + βGeom + ζ)`, for `δ` at least
`mrTheorem21DeltaLowerBound K F m d`: some listed candidate `c` has `τ ≤ global c`.
-/
theorem exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrTheorem21Budget
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper] [DecidableEq Candidate]
    (success : Core → Hyper → Point → Prop)
    (E : Hyper → Hyper → Prop)
    (pairExplains : Candidate → Hyper → Prop)
    {δPair : ℝ}
    (cert : HyperplanePairListCertificate E pairExplains δPair)
    (density : Candidate → (Core × Point) × (Hyper × Hyper) → ℝ)
    (global : Candidate → ℝ)
    (BadGeom BadPoly : (Core × Point) × (Hyper × Hyper) → Prop)
    {m d : ℕ} (hm : 0 < m)
    {level τ ε γ βGeom ζ δ : ℝ}
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hε_pos : 0 < ε) (hδPair_pos : 0 < δPair)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (Hyper × Hyper)),
        pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
          level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (2 * δ / ε ^ (2 : ℕ)) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hvar :
      ∀ c : Candidate, c ∈ cert.candidates →
        Probability.avg (fun sample : (Core × Point) × (Hyper × Hyper) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤
            1 / (Fintype.card K : ℝ)) :
    ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  have hH_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hrawBudget :
      (4 / δPair) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) := by
    have hbudget_le :=
      subfieldLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := K) (F := F) (m := m) (d := d) hm hδ_bound hε_pos
    have hfactor_nonneg : 0 ≤ 4 / δPair := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hBudget
  exact exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler
    (Core := Core) (Point := Point) (Hyper := Hyper) (Candidate := Candidate)
    success E pairExplains cert density global BadGeom BadPoly
    (level := level) (τ := τ) (ε := ε) (γ := γ)
    (βGeom := βGeom) (ζ := ζ) (H := (Fintype.card K : ℝ))
    hε_pos hδPair_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hrawBudget hvar

end

end
end PCP.MRLowDegree
