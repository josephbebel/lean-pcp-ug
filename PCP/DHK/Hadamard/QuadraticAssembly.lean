import PCP.DHK.Hadamard.DistributionalSoundness

/-!
# Distributional-soundness union bound for quadratic-Hadamard candidates

The union bound of DHK Lemma 6.10 (Dinur–Harsha–Kindler, distributional soundness of the Hadamard
decoder) when the candidates are quadratic-Hadamard codewords of distinct messages. The
non-unique-match term is then bounded by `1 / |K|` per ordered pair, by the distance of the
quadratic-Hadamard code (`quadraticHadamard_agreement_eventProb`).
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard Probability Codes

open scoped BigOperators

noncomputable section

variable {ι K Candidate : Type*}
variable [Fintype ι] [DecidableEq ι]
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Candidate] [DecidableEq Candidate]

/--
The union bound of `hadamardError_bound` for candidates that are quadratic-Hadamard encodings of
pairwise distinct messages on the good sublist: the pair-collision term is
`#(ordered good pairs) / |K|`.
-/
theorem quadraticHadamardError_bound
    (C : ExternalIngredients.ParametricHadamardLinearityListCertificate
      (QuadraticIndex ι → K) Candidate K)
    (message : Candidate → ι → K)
    (Good : Finset Candidate) (LocalBad : Candidate → (QuadraticIndex ι → K) → Prop)
    {δBad δLocal : ℝ}
    (hValue : ∀ i α, C.candidateValue i α = quadraticHadamard (message i) α)
    (hMessage_ne : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      message i ≠ message j)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb
          (fun α : QuadraticIndex ι → K =>
            C.accepts α ∧ C.observed α = C.candidateValue i α) ≤
        δBad)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb (fun α : QuadraticIndex ι → K =>
        C.bottomCandidateEvent Good α ∨
          ListSoundness.goodIndexedEvent Good LocalBad α)
      ≤ C.constant * C.delta +
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
          (Good.offDiag.card : ℝ) * (1 / (Fintype.card K : ℝ)) +
            (Good.card : ℝ) * δLocal := by
  refine C.hadamardError_bound Good LocalBad hBad ?_ hLocal
  intro i j hi hj hij
  have hdist := quadraticHadamard_agreement_eventProb
    (ι := ι) (K := K) (a := message i) (b := message j)
    (hMessage_ne i j hi hj hij)
  have hevent :
      (fun α : QuadraticIndex ι → K => C.candidateValue i α = C.candidateValue j α) =
        (fun α : QuadraticIndex ι → K =>
          quadraticHadamard (message i) α = quadraticHadamard (message j) α) := by
    funext α
    rw [hValue i α, hValue j α]
  rw [hevent]
  exact le_of_eq hdist

/--
The same bound with a common size bound `L` (and `L²` for ordered good pairs):

`C δ + L δBad + L² / |K| + L δLocal`.
-/
theorem quadraticHadamardError_bound_of_budget
    (C : ExternalIngredients.ParametricHadamardLinearityListCertificate
      (QuadraticIndex ι → K) Candidate K)
    (message : Candidate → ι → K)
    (Good : Finset Candidate) (LocalBad : Candidate → (QuadraticIndex ι → K) → Prop)
    {δBad δLocal L : ℝ}
    (hValue : ∀ i α, C.candidateValue i α = quadraticHadamard (message i) α)
    (hMessage_ne : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      message i ≠ message j)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb
          (fun α : QuadraticIndex ι → K =>
            C.accepts α ∧ C.observed α = C.candidateValue i α) ≤
        δBad)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun α : QuadraticIndex ι → K =>
        C.bottomCandidateEvent Good α ∨
          ListSoundness.goodIndexedEvent Good LocalBad α)
      ≤ C.constant * C.delta + L * δBad +
        L ^ 2 * (1 / (Fintype.card K : ℝ)) + L * δLocal := by
  refine C.hadamardError_bound_of_budget Good LocalBad hBad ?_ hLocal
    hBadCard hGoodCard hPairCard hδBad_nonneg ?_ hδLocal_nonneg
  · intro i j hi hj hij
    have hdist := quadraticHadamard_agreement_eventProb
      (ι := ι) (K := K) (a := message i) (b := message j)
      (hMessage_ne i j hi hj hij)
    have hevent :
        (fun α : QuadraticIndex ι → K => C.candidateValue i α = C.candidateValue j α) =
          (fun α : QuadraticIndex ι → K =>
            quadraticHadamard (message i) α = quadraticHadamard (message j) α) := by
      funext α
      rw [hValue i α, hValue j α]
    rw [hevent]
    exact le_of_eq hdist
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)

end

end Hadamard
end PCP.DHK
