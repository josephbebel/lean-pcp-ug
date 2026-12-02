import Codes.Hadamard.Basic
import Codes.ListDecoding.DecoderCertificate

/-!
# External ingredients of the DHK Hadamard decoder

This file states, as certificate structures, two external lemmas used in Section 6 of
Dinur–Harsha–Kindler (DHK), "Polynomially low error PCPs with polyloglog n queries via modular
composition":

* `InitialVerifierCertificate`: Lemma 6.8 (initial verifier), which samples a quadratic
  polynomial that vanishes on valid proofs and vanishes with probability at most `2 / |F|`
  otherwise;
* `ParametricHadamardLinearityListCertificate`: a parametric form of Lemma 6.11 (subspace
  versus point linearity testing, list-decoding soundness), which produces a finite candidate
  list with an outside-list soundness bound. It specializes to the common
  `Codes.ExternalIngredients.ListDecoderCertificate`, which also describes the low-degree test
  (Lemma 6.7).

The file also proves the identity relating a quadratic polynomial to the quadratic-Hadamard
query used in the Hadamard decoder, and the list-decoding bound on the event that the decoder
accepts without a unique good match (`botEvent_bound`, `botEvent_bound_of_budget`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace ExternalIngredients
open Probability Codes

variable {Coord K Rand Instance Proof Candidate Symbol : Type*}

/-- A quadratic polynomial over the coordinate set `Coord`, given by its constant, linear and
quadratic coefficients. -/
structure QuadraticPolynomialData (Coord K : Type*) where
  constant : K
  linear : Coord → K
  quadratic : Coord × Coord → K

namespace QuadraticPolynomialData

variable [Fintype Coord] [Semiring K]

/-- The value of the quadratic polynomial `P` at `x`. -/
def eval (P : QuadraticPolynomialData Coord K) (x : Coord → K) : K :=
  Hadamard.quadraticPolynomialEval P.constant P.linear P.quadratic x

/-- The `z` query sent to a quadratic-Hadamard prover for this polynomial. -/
def qhQuery (P : QuadraticPolynomialData Coord K) :
    Hadamard.QuadraticIndex Coord → K :=
  Hadamard.quadraticPolynomialQuery P.linear P.quadratic

/--
Evaluating the quadratic-Hadamard encoding of `x` at the query `P.qhQuery` and adding the
constant coefficient gives `P.eval x`. This links Lemma 6.8 of DHK to the Hadamard decoder.
-/
theorem qhQuery_identity (P : QuadraticPolynomialData Coord K) (x : Coord → K) :
    P.constant + Hadamard.quadraticHadamard x P.qhQuery = P.eval x := by
  exact Hadamard.quadraticHadamard_polynomialQuery P.constant P.linear P.quadratic x

end QuadraticPolynomialData

/--
DHK Lemma 6.8 (initial verifier), as a certificate structure.

For each instance, the verifier samples a quadratic polynomial `poly inst R` in the proof
vector. Every sampled polynomial vanishes on the vector of a valid proof; for an invalid proof
it vanishes with probability at most `2 / |K|`.
-/
structure InitialVerifierCertificate
    (Coord K Rand Instance Proof : Type*)
    [Fintype Coord] [Fintype Rand] [Fintype K] [Semiring K] where
  poly : Instance → Rand → QuadraticPolynomialData Coord K
  validProof : Instance → Proof → Prop
  proofVector : Proof → Coord → K
  completeness : ∀ {inst : Instance} {π : Proof},
    validProof inst π → ∀ R : Rand, (poly inst R).eval (proofVector π) = 0
  soundness : ∀ {inst : Instance} {π : Proof},
    ¬ validProof inst π →
      eventProb (fun R : Rand => (poly inst R).eval (proofVector π) = 0) ≤
        2 / (Fintype.card K : ℝ)

namespace InitialVerifierCertificate

variable [Fintype Coord] [Fintype Rand] [Fintype K] [Semiring K]

variable (V : InitialVerifierCertificate Coord K Rand Instance Proof)

/--
Completeness of the initial verifier in the query form of the Hadamard decoder's check
`A_S(z) + α₀ = 0`.
-/
theorem completeness_qhQuery {inst : Instance} {π : Proof}
    (hvalid : V.validProof inst π) (R : Rand) :
    (V.poly inst R).constant +
        Hadamard.quadraticHadamard (V.proofVector π) (V.poly inst R).qhQuery = 0 := by
  rw [QuadraticPolynomialData.qhQuery_identity]
  exact V.completeness hvalid R

/--
Soundness of the initial verifier in the query form of the Hadamard decoder's check
`A_S(z) + α₀ = 0`.
-/
theorem soundness_qhQuery {inst : Instance} {π : Proof}
    (hinvalid : ¬ V.validProof inst π) :
    eventProb
        (fun R : Rand =>
          (V.poly inst R).constant +
              Hadamard.quadraticHadamard (V.proofVector π) (V.poly inst R).qhQuery = 0)
      ≤ 2 / (Fintype.card K : ℝ) := by
  have hevent :
      (fun R : Rand =>
          (V.poly inst R).constant +
              Hadamard.quadraticHadamard (V.proofVector π) (V.poly inst R).qhQuery = 0) =
        (fun R : Rand => (V.poly inst R).eval (V.proofVector π) = 0) := by
    funext R
    rw [QuadraticPolynomialData.qhQuery_identity]
  rw [hevent]
  exact V.soundness hinvalid

end InitialVerifierCertificate

/--
Parametric form of DHK Lemma 6.11 (Hadamard linearity testing with list-decoding soundness).

For some `delta > 0` and `constant ≥ 0`, there is a candidate list of size at most
`constant / delta³` such that the test accepts while the observed value misses every candidate
with probability at most `constant * delta`.

The paper states the lemma for the special choice `δ = 2 / |F|^(1/6)` with `L ≤ 2 / δ³`, but its
proof of Hadamard distributional soundness also pays a non-unique-match term of size
`binom L 2 / |F|`, which need not be small for that choice. The parametric statement lets the
soundness proof choose, for example, `δ = |F|^(-1/8)`.
-/
structure ParametricHadamardLinearityListCertificate
    (Rand Candidate Symbol : Type*) [Fintype Rand] [Fintype Candidate] where
  delta : ℝ
  constant : ℝ
  accepts : Rand → Prop
  observed : Rand → Symbol
  candidateValue : Candidate → Rand → Symbol
  delta_pos : 0 < delta
  constant_nonneg : 0 ≤ constant
  outsideListBound :
    eventProb (fun R : Rand =>
      accepts R ∧ ListSoundness.missesAll observed candidateValue R) ≤ constant * delta
  card_bound : (Fintype.card Candidate : ℝ) ≤ constant / delta ^ 3

namespace ParametricHadamardLinearityListCertificate
open Codes.ExternalIngredients

variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

variable (C : ParametricHadamardLinearityListCertificate Rand Candidate Symbol)

/--
The common finite-list certificate with list error `constant * delta` and list-size bound
`constant / delta³`.
-/
def toListDecoderCertificate : ListDecoderCertificate Rand Candidate Symbol where
  accepts := C.accepts
  observed := C.observed
  candidateValue := C.candidateValue
  listError := C.constant * C.delta
  listSizeBudget := C.constant / C.delta ^ 3
  outsideListBound := C.outsideListBound
  card_bound := C.card_bound

/--
Parametric form of the estimate in the proof of DHK Lemma 6.10 for the event that the decoder
accepts and has no unique good match: if every candidate outside `Good` is accepted and matched
with probability at most `δBad`, and any two distinct good candidates agree with probability at
most `μ`, then the probability that the test accepts and the observed value misses `Good`, or
that the observed value matches two distinct good candidates, is at most
`constant * delta + |Goodᶜ| · δBad + |Good.offDiag| · μ`.
-/
theorem botEvent_bound (Good : Finset Candidate) {δBad μ : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ) :
    eventProb (fun R : Rand =>
        (C.accepts R ∧
          ListSoundness.missesGood Good C.observed C.candidateValue R) ∨
            ListSoundness.multipleGoodMatch Good C.observed C.candidateValue R)
      ≤ C.constant * C.delta +
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
          (Good.offDiag.card : ℝ) * μ := by
  exact ListSoundness.accepting_missesGood_or_multipleGoodMatch_prob_le
    C.accepts Good C.observed C.candidateValue C.outsideListBound hBad hAgree

/--
The bound of `botEvent_bound` with the list sizes replaced by an upper bound `L`: if there are at
most `L` bad candidates and at most `L²` ordered pairs of distinct good candidates, the
probability is at most `constant * delta + L · δBad + L² · μ`.

For the Hadamard decoder, `δBad = 4 / |F|` comes from DHK Lemma 6.12 and `μ = 1 / |F|` from the
distance of the Hadamard code. Since the statement is parametric in `δ`, one may choose
`δ = |F|^(-1/8)` rather than the paper's `2 / |F|^(1/6)`.
-/
theorem botEvent_bound_of_budget (Good : Finset Candidate) {δBad μ L : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hμ_nonneg : 0 ≤ μ) :
    eventProb (fun R : Rand =>
        (C.accepts R ∧
          ListSoundness.missesGood Good C.observed C.candidateValue R) ∨
            ListSoundness.multipleGoodMatch Good C.observed C.candidateValue R)
      ≤ C.constant * C.delta + L * δBad + L ^ 2 * μ := by
  have hmain := C.botEvent_bound Good hBad hAgree
  have hbad :
      (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad ≤ L * δBad :=
    mul_le_mul_of_nonneg_right hBadCard hδBad_nonneg
  have hpair : (Good.offDiag.card : ℝ) * μ ≤ L ^ 2 * μ :=
    mul_le_mul_of_nonneg_right hPairCard hμ_nonneg
  nlinarith

end ParametricHadamardLinearityListCertificate

end ExternalIngredients

end

end PCP.DHK
