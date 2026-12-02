import Mathlib.Analysis.Real.Sqrt
import Codes.ListDecoding.LocalDecoding

/-!
# Finite code list decoding

This file states the Plotkin-type list-size bound and the local-decoding guarantee for a code
whose distinct codewords agree on at most a `μ` fraction of coordinates: Proposition 5.4 of
Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*, which is also Claim 2.3 of
Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via modular
composition*. The candidate list is the set `Agreement.tauAdmissibleSet` of codewords agreeing
with the received word on at least a `δ` fraction of coordinates, and
`CodeListDecodingConclusion` records both bounds.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace Agreement
open Probability

variable {Message Index Symbol : Type*}
variable [Fintype Message] [Fintype Index]

/-- The side condition `2 √μ ≤ δ` implies `μ ≤ δ² / 4`. -/
theorem mu_le_delta_sq_div_four_of_two_sqrt_le
    {δ μ : ℝ} (hμ_nonneg : 0 ≤ μ) (hδ : 2 * Real.sqrt μ ≤ δ) :
    μ ≤ δ ^ (2 : ℕ) / 4 := by
  have hleft_nonneg : 0 ≤ 2 * Real.sqrt μ := by
    positivity
  have hδ_nonneg : 0 ≤ δ := hleft_nonneg.trans hδ
  have hsquare : (2 * Real.sqrt μ) ^ (2 : ℕ) ≤ δ ^ (2 : ℕ) := by
    exact (sq_le_sq₀ hleft_nonneg hδ_nonneg).2 hδ
  rw [mul_pow, Real.sq_sqrt hμ_nonneg] at hsquare
  nlinarith

/--
Moshkovitz–Raz Proposition 5.4 (DHK Claim 2.3), list-size part.

For a code whose distinct codewords agree on at most a `μ` fraction of
coordinates, every received word has at most `2 / δ` codewords agreeing on a
`δ` fraction of coordinates, provided `0 < δ ≤ 1` and `0 ≤ μ ≤ δ² / 4`.
-/
theorem codeListDecoding_card_le_two_div_delta
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hμ_nonneg : 0 ≤ μ) (hμ_small : μ ≤ δ ^ (2 : ℕ) / 4)
    (hdist : CodeAgreementAtMost E μ) :
    ((tauAdmissibleSet E w δ).card : ℝ) ≤ 2 / δ := by
  have hIE :
      TauAdmissibleHalfInclusionExclusionBound E w δ μ :=
    tauAdmissibleHalfInclusionExclusionBound_of_codeAgreementAtMost
      E w δ μ hdist
  exact
    tauAdmissibleSet_card_le_two_div_tau_of_half_inclusionExclusion
      E w δ μ hδ_pos hδ_le_one hμ_nonneg hμ_small hIE

/--
Moshkovitz–Raz Proposition 5.4, list-size part, under the paper's condition `δ ≥ 2 √μ`: at most
`2 / δ` codewords agree with the received word on a `δ` fraction of coordinates.
-/
theorem codeListDecoding_card_le_two_div_delta_of_two_sqrt
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hμ_nonneg : 0 ≤ μ) (hδ_sqrt : 2 * Real.sqrt μ ≤ δ)
    (hdist : CodeAgreementAtMost E μ) :
    ((tauAdmissibleSet E w δ).card : ℝ) ≤ 2 / δ := by
  exact
    codeListDecoding_card_le_two_div_delta E w hδ_pos hδ_le_one
      hμ_nonneg (mu_le_delta_sq_div_four_of_two_sqrt_le hμ_nonneg hδ_sqrt)
      hdist

/--
Local-decoding guarantee under the same hypotheses: for every codeword `E y`, the probability
over coordinates `j` that the received word agrees with `E y` at `j` but `y` is not the unique
admissible codeword agreeing there is at most `δ + 4 μ / δ²`.
-/
theorem codeListDecoding_decodeFailure_prob_le
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (y : Message)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hμ_nonneg : 0 ≤ μ) (hμ_small : μ ≤ δ ^ (2 : ℕ) / 4)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w δ y j)
      ≤ δ + 4 * μ / δ ^ (2 : ℕ) := by
  exact
    decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_paper
      E w δ μ y hδ_pos hδ_le_one hμ_nonneg hμ_small hdist

/--
The local-decoding failure bound `δ + 4 μ / δ²` under the Moshkovitz–Raz side condition
`δ ≥ 2 √μ`.
-/
theorem codeListDecoding_decodeFailure_prob_le_of_two_sqrt
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (y : Message)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hμ_nonneg : 0 ≤ μ) (hδ_sqrt : 2 * Real.sqrt μ ≤ δ)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w δ y j)
      ≤ δ + 4 * μ / δ ^ (2 : ℕ) := by
  exact
    codeListDecoding_decodeFailure_prob_le E w y hδ_pos hδ_le_one
      hμ_nonneg (mu_le_delta_sq_div_four_of_two_sqrt_le hμ_nonneg hδ_sqrt)
      hdist

/--
The list-decoding conclusion for a code `E`, a received word `w` and parameters `δ, μ`: the
admissible list (codewords agreeing with `w` on at least a `δ` fraction of coordinates) has at
most `2 / δ` elements, and every codeword has local-decoding failure probability at most
`δ + 4 μ / δ²`. This is the form used in the DHK and Moshkovitz–Raz compositions.
-/
structure CodeListDecodingConclusion
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (δ μ : ℝ) where
  card_bound : ((tauAdmissibleSet E w δ).card : ℝ) ≤ 2 / δ
  decodeFailure_bound :
    ∀ y : Message,
      eventProb (fun j : Index => DecodeFailureAgainst E w δ y j)
        ≤ δ + 4 * μ / δ ^ (2 : ℕ)

/--
`CodeListDecodingConclusion` holds when `0 < δ ≤ 1`, `0 ≤ μ ≤ δ² / 4` and distinct codewords
agree on at most a `μ` fraction of coordinates.
-/
theorem codeListDecodingConclusion
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hμ_nonneg : 0 ≤ μ) (hμ_small : μ ≤ δ ^ (2 : ℕ) / 4)
    (hdist : CodeAgreementAtMost E μ) :
    CodeListDecodingConclusion E w δ μ where
  card_bound :=
    codeListDecoding_card_le_two_div_delta
      E w hδ_pos hδ_le_one hμ_nonneg hμ_small hdist
  decodeFailure_bound := by
    intro y
    exact
      codeListDecoding_decodeFailure_prob_le
        E w y hδ_pos hδ_le_one hμ_nonneg hμ_small hdist

/--
`CodeListDecodingConclusion` under the Moshkovitz–Raz side condition `δ ≥ 2 √μ`.
-/
theorem codeListDecodingConclusion_of_two_sqrt
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hμ_nonneg : 0 ≤ μ) (hδ_sqrt : 2 * Real.sqrt μ ≤ δ)
    (hdist : CodeAgreementAtMost E μ) :
    CodeListDecodingConclusion E w δ μ :=
  codeListDecodingConclusion E w hδ_pos hδ_le_one hμ_nonneg
    (mu_le_delta_sq_div_four_of_two_sqrt_le hμ_nonneg hδ_sqrt) hdist

/--
With the parameter choice `δ³ = 4 μ` of Moshkovitz–Raz and DHK (and `0 < δ ≤ 1`), the
local-decoding failure probability is at most `2δ`.
-/
theorem codeListDecoding_decodeFailure_prob_le_two_delta_of_cube
    (E : Message → Index → Symbol) (w : Index → Symbol)
    {δ μ : ℝ} (y : Message)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hcube : δ ^ (3 : ℕ) = 4 * μ)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w δ y j)
      ≤ 2 * δ := by
  exact
    decodeFailure_prob_le_two_mul_tau_of_tau_cube
      E w δ μ y hδ_pos hδ_le_one hcube hdist

end Agreement

end

end Codes
