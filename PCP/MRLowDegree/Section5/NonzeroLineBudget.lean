import PCP.MRLowDegree.Section5.NonzeroJensenConsolidation
import PCP.MRLowDegree.Section5.NonzeroLineSampler
import PCP.MRLowDegree.Theorem21.Parameters

/-!
# Nonzero subfield-line sampler bounds under the Theorem 21 parameters

The line sampler of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, uses nonzero subfield directions.  Conditioning on a nonzero direction
(`PCP.MRLowDegree.Section5.NonzeroLineSampler`) adds `1 / |K|` to the deviation bound.  This
file shows that, for `m > 0`, this loss and the Chebyshev term `1 / (|K| ε²)` are together at
most `2δ / ε²` whenever `δ` is at least the Theorem 21 lower bound
`mrTheorem21DeltaLowerBound K F m d = m (8 (1/|K|)^{1/8} + 4 (m d / |F|)^{1/4})` and
`0 < ε ≤ 1`.  The list-decoding consequences are then stated with the single sampler error term
`2δ / ε²`.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {K F Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Field F] [Fintype F] [DecidableEq F] [Algebra K F]

omit [DecidableEq K] [Field F] [DecidableEq F] [Algebra K F] in
/--
The conditioning loss `1 / |K|` is at most `δ` when `m > 0` and `δ` is at least the
Theorem 21 lower bound `mrTheorem21DeltaLowerBound K F m d`.
-/
theorem inv_card_base_le_delta_of_mrTheorem21DeltaLowerBound_le
    {m d : ℕ} {δ : ℝ}
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    1 / (Fintype.card K : ℝ) ≤ δ := by
  have hcard_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    have hge : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
    rw [div_le_iff₀ hcard_pos]
    nlinarith
  have hx_le_sqrt :
      1 / (Fintype.card K : ℝ) ≤
        Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    rw [Real.le_sqrt hx_nonneg hx_nonneg]
    nlinarith [hx_le_one, hx_nonneg]
  have hsqrt_le_eight :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (1 / (Fintype.card K : ℝ)) :=
      Real.sqrt_nonneg _
    nlinarith
  exact hx_le_sqrt.trans
    (hsqrt_le_eight.trans
      ((eight_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBound
        (K := K) (F := F) (m := m) (d := d) hm).trans hδ_bound))

omit [DecidableEq K] [Field F] [DecidableEq F] [Algebra K F] in
/--
For `m > 0`, `0 < ε ≤ 1` and `δ ≥ mrTheorem21DeltaLowerBound K F m d`, the nonzero-line
sampler error `1 / (|K| ε²) + 1 / |K|` is at most `2δ / ε²`.
-/
theorem subfieldNonzeroLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
    {m d : ℕ} {ε δ : ℝ}
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) :
    1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card K : ℝ) ≤
      2 * δ / ε ^ (2 : ℕ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hε2_pos : 0 < ε ^ (2 : ℕ) := by
    positivity
  have hε2_ne : ε ^ (2 : ℕ) ≠ 0 := ne_of_gt hε2_pos
  have hε2_le_one : ε ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hε_pos.le, hε_le_one]
  have hbase :
      1 / (Fintype.card K : ℝ) ≤ δ :=
    inv_card_base_le_delta_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d) hm hδ_bound
  have hδ_nonneg : 0 ≤ δ := by
    have hleft : 0 ≤ 1 / (Fintype.card K : ℝ) := by
      positivity
    exact hleft.trans hbase
  have hfirst :
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
        δ / ε ^ (2 : ℕ) := by
    have hrewrite :
        1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) =
          (1 / (Fintype.card K : ℝ)) / ε ^ (2 : ℕ) := by
      field_simp [hcard_ne, hε2_ne]
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hbase hε2_pos.le
  have hδ_le_div : δ ≤ δ / ε ^ (2 : ℕ) := by
    rw [le_div_iff₀ hε2_pos]
    nlinarith
  have hsecond :
      1 / (Fintype.card K : ℝ) ≤ δ / ε ^ (2 : ℕ) :=
    hbase.trans hδ_le_div
  calc
    1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card K : ℝ)
        ≤ δ / ε ^ (2 : ℕ) + δ / ε ^ (2 : ℕ) := add_le_add hfirst hsecond
    _ = 2 * δ / ε ^ (2 : ℕ) := by ring

/--
List decoding with nonzero-direction subfield lines under the Theorem 21 parameters.  Let
`m > 0`, `0 < ε ≤ 1`, `ε ≤ level - τ`, `δ ≥ mrTheorem21DeltaLowerBound K F m d`, and let `Good`
be a list of at most `4 / δList` candidates such that with probability at least `γ` some
candidate has line density at least `level` on a random nonzero-direction line.  If
`(4 / δList) · (2δ / ε²) < γ`, then some candidate `c ∈ Good` has `Pr[A c] ≥ τ`.
-/
theorem exists_heavy_candidate_of_subfieldNonzeroLineSampler_mrTheorem21Budget
    {m d : ℕ} (hm : 0 < m) (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    {level τ ε γ δ δList : ℝ}
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hδList_pos : 0 < δList)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δList)
    (hMass :
      γ ≤ eventProb (fun sample : SubfieldNonzeroLineSample K F m =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample =>
            level ≤ subfieldNonzeroLineEventDensity (K := K) (F := F) (A c) sample)
          sample))
    (hBudget : (4 / δList) * (2 * δ / ε ^ (2 : ℕ)) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  have hraw_budget :
      (4 / δList) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card K : ℝ)) < γ := by
    have hbudget_le :=
      subfieldNonzeroLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := K) (F := F) (m := m) (d := d) hm hδ_bound hε_pos hε_le_one
    have hfactor_nonneg : 0 ≤ 4 / δList := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hBudget
  exact exists_heavy_candidate_of_subfieldNonzeroLineSampler_baseZeroLoss
    (K := K) (F := F) (m := m) hm Good A
    hε_pos hε_le hCard hMass hraw_budget

variable {Outer Line : Type*}
variable [Fintype Outer] [Fintype Line] [Nonempty Line]

omit [DecidableEq K] in
/--
The same statement for Jensen-lifted outer samplers (`FlattenedSubfieldLineSampler`): with
the hypotheses of `exists_heavy_candidate_of_subfieldNonzeroLineSampler_mrTheorem21Budget`, but
with the subspace densities of the outer samplers in place of line densities, some candidate
`c ∈ Good` has `Pr[A c] ≥ τ`.
-/
theorem exists_heavy_candidate_of_flattenedSubfieldJensenSampler_mrTheorem21Budget
    [DecidableEq Candidate]
    {m d : ℕ} (hm : 0 < m) (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    (sampler :
      ∀ c : Candidate, FlattenedSubfieldLineSampler K F Outer Line (A c))
    {level τ ε γ δ δList : ℝ}
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hδList_pos : 0 < δList)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δList)
    (hMass :
      γ ≤ eventProb (fun s : Outer =>
        ListSoundness.goodIndexedEvent Good
          (fun c s => level ≤ (sampler c).subspaceDensity s) s))
    (hBudget : (4 / δList) * (2 * δ / ε ^ (2 : ℕ)) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  have hraw_budget :
      (4 / δList) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card K : ℝ)) < γ := by
    have hbudget_le :=
      subfieldNonzeroLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := K) (F := F) (m := m) (d := d) hm hδ_bound hε_pos hε_le_one
    have hfactor_nonneg : 0 ≤ 4 / δList := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hBudget
  exact exists_heavy_candidate_of_flattenedSubfieldJensenSampler_nonzeroLineBudget
    (K := K) (F := F) (Outer := Outer) (Line := Line) (m := m)
    hm Good A sampler hε_pos hε_le hCard hMass hδList_pos hraw_budget

end

end
end PCP.MRLowDegree
