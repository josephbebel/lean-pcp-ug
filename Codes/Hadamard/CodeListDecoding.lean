import Codes.ListDecoding.Code
import Codes.Hadamard.Basic

/-!
# Hadamard instances of finite code list decoding

This file applies the list-size and local-decoding bounds of `Codes.ListDecoding.Code`
(Proposition 5.4 of Moshkovitz–Raz, *Two query PCP with sub-constant error*) to the Hadamard
and quadratic Hadamard codes over a finite field `K`, whose distinct codewords agree on a
`1 / |K|` fraction of queries. These codes are used in
Section 6.2 of Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries
via modular composition*.
-/

namespace Codes

noncomputable section

namespace Hadamard
open Probability

variable {ι K : Type*}

/--
List decoding of the Hadamard code over `K`: if `0 < δ ≤ 1` and `2 √(1 / |K|) ≤ δ`, then
`CodeListDecodingConclusion` holds for every received word.
-/
theorem hadamard_codeListDecodingConclusion_of_two_sqrt
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (w : (ι → K) → K) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hδ_sqrt : 2 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ δ) :
    Agreement.CodeListDecodingConclusion
      (fun a : ι → K => fun α : ι → K => hadamard a α)
      w δ (1 / (Fintype.card K : ℝ)) :=
  Agreement.codeListDecodingConclusion_of_two_sqrt
    (fun a : ι → K => fun α : ι → K => hadamard a α)
    w hδ_pos hδ_le_one (by positivity) hδ_sqrt hadamard_codeAgreementAtMost

/--
List decoding of the quadratic Hadamard code over `K`: if `0 < δ ≤ 1` and `2 √(1 / |K|) ≤ δ`,
then `CodeListDecodingConclusion` holds for every received word.
-/
theorem quadraticHadamard_codeListDecodingConclusion_of_two_sqrt
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (w : (QuadraticIndex ι → K) → K) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hδ_sqrt : 2 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ δ) :
    Agreement.CodeListDecodingConclusion
      (fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
      w δ (1 / (Fintype.card K : ℝ)) :=
  Agreement.codeListDecodingConclusion_of_two_sqrt
    (fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
    w hδ_pos hδ_le_one (by positivity) hδ_sqrt quadraticHadamard_codeAgreementAtMost

/--
Local-decoding failure bound for the quadratic Hadamard code with the parameter choice
`δ³ = 4 / |K|` and `0 < δ ≤ 1`: the failure probability against any codeword is at most `2δ`.
-/
theorem quadraticHadamard_decodeFailure_prob_le_two_delta_of_cube
    [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    (w : (QuadraticIndex ι → K) → K) {δ : ℝ} (y : ι → K)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hcube : δ ^ (3 : ℕ) = 4 * (1 / (Fintype.card K : ℝ))) :
    eventProb
        (fun α : QuadraticIndex ι → K =>
          Agreement.DecodeFailureAgainst
            (fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
            w δ y α)
      ≤ 2 * δ :=
  Agreement.codeListDecoding_decodeFailure_prob_le_two_delta_of_cube
    (fun a : ι → K => fun α : QuadraticIndex ι → K => quadraticHadamard a α)
    w y hδ_pos hδ_le_one hcube quadraticHadamard_codeAgreementAtMost

end Hadamard

end

end Codes
