import Probability.Events.ProductConditioning
import PCP.MRLowDegree.Section5.LineEventVariance
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Nonzero subfield-line sampler

The line sampler of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, uses nonzero directions, while the Fourier variance theorem is stated over
all directions in `K^m`, including zero.  This file transfers the line-density deviation bound
and the list-decoding consequence to the nonzero-direction subtype, at the cost of the
zero-direction mass `1 / |K^m|`, or `1 / |K|` when `m > 0`.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {K F Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Field F] [Fintype F] [DecidableEq F] [Algebra K F]

/-- Samples for the subfield line sampler conditioned on a nonzero direction. -/
abbrev SubfieldNonzeroLineSample (K F : Type*) [Zero K] (m : ℕ) :=
  {sample : (Fin m → K) × (Fin m → F) // sample.1 ≠ 0}

/-- Event density on a subfield line, sampled with a nonzero direction. -/
def subfieldNonzeroLineEventDensity {m : ℕ}
    (A : (Fin m → F) → Prop) (sample : SubfieldNonzeroLineSample K F m) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F) A sample.1

/--
Deviation bound for the nonzero-direction sampler: for `ε > 0`, the line density deviates from
`Pr[A]` by at least `ε` with probability at most `Pr[A] / (|K| ε²) + 1 / |K^m|`.
-/
theorem subfieldNonzeroLineEventDensity_deviation_le_eventProb_div_card_mul_add_zero
    {m : ℕ} (A : (Fin m → F) → Prop) {ε : ℝ} (hε_pos : 0 < ε) :
    eventProb
        (fun sample : SubfieldNonzeroLineSample K F m =>
          ε ≤ |subfieldNonzeroLineEventDensity (K := K) (F := F) A sample -
            eventProb A|) ≤
      eventProb A / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card (Fin m → K) : ℝ) := by
  change
    eventProb
        (fun sample : SubfieldNonzeroLineSample K F m =>
          ε ≤ |subfieldLineEventDensity (K := K) (F := F) A sample.1 -
            eventProb A|) ≤
      eventProb A / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card (Fin m → K) : ℝ)
  have hcond :=
    eventProb_nonzero_subtype_event_le_prod_event_add_inv_card
      (A := Fin m → K) (B := Fin m → F)
      (E := fun sample : (Fin m → K) × (Fin m → F) =>
        ε ≤ |subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A|)
  have hfull :=
    subfieldLineEventDensity_deviation_le_eventProb_div_card_mul
      (K := K) (F := F) A hε_pos
  linarith

/--
Normalized nonzero-direction deviation bound, using `Pr[A] ≤ 1`: the deviation probability is
at most `1 / (|K| ε²) + 1 / |K^m|`.
-/
theorem subfieldNonzeroLineEventDensity_deviation_le_inv_card_mul_add_zero
    {m : ℕ} (A : (Fin m → F) → Prop) {ε : ℝ} (hε_pos : 0 < ε) :
    eventProb
        (fun sample : SubfieldNonzeroLineSample K F m =>
          ε ≤ |subfieldNonzeroLineEventDensity (K := K) (F := F) A sample -
            eventProb A|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card (Fin m → K) : ℝ) := by
  have h :=
    subfieldNonzeroLineEventDensity_deviation_le_eventProb_div_card_mul_add_zero
      (K := K) (F := F) A hε_pos
  have hden_nonneg : 0 ≤ (Fintype.card K : ℝ) * ε ^ (2 : ℕ) := by
    positivity
  have hmain :
      eventProb A / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
        1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) :=
    div_le_div_of_nonneg_right (eventProb_le_one A) hden_nonneg
  linarith

omit [DecidableEq K] in
/-- The zero-direction mass `1 / |K^m|` is at most `1 / |K|` when `m > 0`. -/
theorem inv_card_directionSpace_le_inv_card_base {m : ℕ} (hm : 0 < m) :
    1 / (Fintype.card (Fin m → K) : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard_ge_one_nat : 1 ≤ Fintype.card K := by
    exact Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K)
  have hcard_le_nat : Fintype.card K ≤ Fintype.card (Fin m → K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact le_self_pow hcard_ge_one_nat hm.ne'
  have hcard_le :
      (Fintype.card K : ℝ) ≤ (Fintype.card (Fin m → K) : ℝ) := by
    exact_mod_cast hcard_le_nat
  exact one_div_le_one_div_of_le hcard_pos hcard_le

/--
Nonzero-direction deviation bound for `m > 0` with the conditioning loss `1 / |K^m|` replaced by
`1 / |K|`.
-/
theorem subfieldNonzeroLineEventDensity_deviation_le_inv_card_mul_add_inv_card_base
    {m : ℕ} (hm : 0 < m) (A : (Fin m → F) → Prop) {ε : ℝ} (hε_pos : 0 < ε) :
    eventProb
        (fun sample : SubfieldNonzeroLineSample K F m =>
          ε ≤ |subfieldNonzeroLineEventDensity (K := K) (F := F) A sample -
            eventProb A|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card K : ℝ) := by
  have h :=
    subfieldNonzeroLineEventDensity_deviation_le_inv_card_mul_add_zero
      (K := K) (F := F) A hε_pos
  have hzero := inv_card_directionSpace_le_inv_card_base (K := K) hm
  linarith

/--
List decoding with nonzero-direction subfield lines.  If `0 < ε ≤ level - τ`, `Good` has at
most `4 / δ` candidates, with probability at least `γ` some candidate has line density at
least `level`, and `(4 / δ) · (1 / (|K| ε²) + 1 / |K^m|) < γ`, then some candidate `c ∈ Good`
has `Pr[A c] ≥ τ`.
-/
theorem exists_heavy_candidate_of_subfieldNonzeroLineSampler
    {m : ℕ} (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    {level τ ε γ δ : ℝ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun sample : SubfieldNonzeroLineSample K F m =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample =>
            level ≤ subfieldNonzeroLineEventDensity (K := K) (F := F) (A c) sample)
          sample))
    (hBudget :
      (4 / δ) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card (Fin m → K) : ℝ)) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  classical
  let η : ℝ :=
    1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
      1 / (Fintype.card (Fin m → K) : ℝ)
  have hη_nonneg : 0 ≤ η := by
    dsimp [η]
    positivity
  refine exists_heavy_candidate_of_list_size_bound
    (Ω := SubfieldNonzeroLineSample K F m) (ι := Candidate)
    Good
    (fun c sample =>
      level ≤ subfieldNonzeroLineEventDensity (K := K) (F := F) (A c) sample)
    (fun c => τ ≤ eventProb (A c))
    (η := η) (γ := γ) (L := 4 / δ)
    hη_nonneg hCard hMass ?_ ?_
  · exact hBudget
  · intro c _hc hnotHeavy
    have hlevel :=
      eventProb_levelSet_le_deviation_of_global_lt
        (Ω := SubfieldNonzeroLineSample K F m)
        (density := subfieldNonzeroLineEventDensity (K := K) (F := F) (A c))
        (global := eventProb (A c)) (level := level) (τ := τ) (ε := ε)
        hε_le (lt_of_not_ge hnotHeavy)
    exact hlevel.trans
      (subfieldNonzeroLineEventDensity_deviation_le_inv_card_mul_add_zero
        (K := K) (F := F) (A c) hε_pos)

/--
The list-decoding statement `exists_heavy_candidate_of_subfieldNonzeroLineSampler` for `m > 0`,
with `1 / |K|` in place of `1 / |K^m|` in the hypothesis on `γ`.
-/
theorem exists_heavy_candidate_of_subfieldNonzeroLineSampler_baseZeroLoss
    {m : ℕ} (hm : 0 < m) (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    {level τ ε γ δ : ℝ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun sample : SubfieldNonzeroLineSample K F m =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample =>
            level ≤ subfieldNonzeroLineEventDensity (K := K) (F := F) (A c) sample)
          sample))
    (hBudget :
      (4 / δ) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card K : ℝ)) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  classical
  let η : ℝ :=
    1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
      1 / (Fintype.card K : ℝ)
  have hη_nonneg : 0 ≤ η := by
    dsimp [η]
    positivity
  refine exists_heavy_candidate_of_list_size_bound
    (Ω := SubfieldNonzeroLineSample K F m) (ι := Candidate)
    Good
    (fun c sample =>
      level ≤ subfieldNonzeroLineEventDensity (K := K) (F := F) (A c) sample)
    (fun c => τ ≤ eventProb (A c))
    (η := η) (γ := γ) (L := 4 / δ)
    hη_nonneg hCard hMass ?_ ?_
  · exact hBudget
  · intro c _hc hnotHeavy
    have hlevel :=
      eventProb_levelSet_le_deviation_of_global_lt
        (Ω := SubfieldNonzeroLineSample K F m)
        (density := subfieldNonzeroLineEventDensity (K := K) (F := F) (A c))
        (global := eventProb (A c)) (level := level) (τ := τ) (ε := ε)
        hε_le (lt_of_not_ge hnotHeavy)
    exact hlevel.trans
      (subfieldNonzeroLineEventDensity_deviation_le_inv_card_mul_add_inv_card_base
        (K := K) (F := F) hm (A c) hε_pos)

end

end
end PCP.MRLowDegree
