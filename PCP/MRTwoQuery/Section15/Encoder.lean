import Codes.Hadamard.Basic
import Codes.ReedMuller.Distance
import PCP.MRTwoQuery.Section15.CodeDistance
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Reed-Muller ◇ Hadamard encoders (§15)

The Reed-Muller and Hadamard codes of `Codes.ReedMuller` and `Codes.Hadamard`, in the
encode/evaluate/relative-distance form used by the "RM ◇ Had" domain construction of
§15 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error".

The three relative-distance facts are the `𝕃`-Hadamard exact agreement `1/|𝕃|`
(`Codes.Hadamard.hadamard_agreement_eventProb`), the Reed-Muller agreement bound `d/|𝔽|`
(`Codes.ReedMuller.distance_eventProb_le`, Schwartz-Zippel), and the bound
`α + 1/|𝕃|` for the concatenation (`concatCode_agreement_le`).

These bounds are what the `innerCodeRelativeDistance` field of a `Section18Geometry` records.
The per-slot value identity of `Section18ReadBridge` is a separate statement about the
codewords themselves and is not proved here.
-/

namespace PCP.MRTwoQuery
section

noncomputable section



namespace RMHadEncoder

open Probability

variable {ι : Type*} {n d : ℕ}

/-- The `𝕃`-Hadamard encoder: the message `a : ι → K` is sent to the codeword
`α ↦ ∑ i, α i * a i` (`Codes.Hadamard.hadamard a α`). -/
def hadEncode {K : Type*} [Fintype ι] [Semiring K] (a : ι → K) : (ι → K) → K :=
  fun α => Codes.Hadamard.hadamard a α

/-- **𝕃-Hadamard exact agreement** (relative distance `1 - 1/|𝕃|`): two distinct
Hadamard messages agree on exactly a `1/|K|` fraction of coordinates
(`Codes.Hadamard.hadamard_agreement_eventProb`). -/
theorem hadEncode_agreement_eventProb {K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] {a b : ι → K} (hab : a ≠ b) :
    eventProb (fun α : ι → K => hadEncode a α = hadEncode b α) =
      1 / (Fintype.card K : ℝ) := by
  exact Codes.Hadamard.hadamard_agreement_eventProb hab

/-- The `𝕃`-Hadamard encoder satisfies the `≤ 1/|K|` agreement bound, the form
`rmHad_concat_agreement_le` uses for its `β`. -/
theorem hadEncode_agreement_le {K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] {a b : ι → K} (hab : a ≠ b) :
    eventProb (fun α : ι → K => hadEncode a α = hadEncode b α) ≤
      1 / (Fintype.card K : ℝ) :=
  le_of_eq (hadEncode_agreement_eventProb hab)

/-- The Reed-Muller encoder: a multivariate polynomial `P : 𝔽[X₁…Xₙ]` is encoded as its
evaluation table `x ↦ P(x)` over `𝔽^n` (the base layer of RM ◇ Had). -/
def rmEncode {K : Type*} [CommSemiring K] (P : MvPolynomial (Fin n) K) :
    (Fin n → K) → K :=
  fun x => MvPolynomial.eval x P

/-- **Reed-Muller agreement bound** (relative distance `1 - d/|𝔽|`): two distinct
polynomials of total degree `≤ d` agree on at most a `d/|K|` fraction of evaluation points
(`Codes.ReedMuller.distance_eventProb_le`, Schwartz-Zippel). -/
theorem rmEncode_agreement_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {P Q : MvPolynomial (Fin n) K} (hne : P ≠ Q)
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d) :
    eventProb (fun x : Fin n → K => rmEncode (n := n) P x = rmEncode (n := n) Q x) ≤
      (d : ℝ) / (Fintype.card K : ℝ) := by
  exact Codes.ReedMuller.distance_eventProb_le hne hPdeg hQdeg

/-- **RM ◇ Had concatenated agreement bound.**  If two base functions `f1, f2 : 𝔽^n → 𝕃^τ`
agree on at most an `α` fraction of base points, then after composing with the
`𝕃`-Hadamard inner encoder they agree on at most an `α + 1/|𝕃|` fraction of positions
`(p, y) ∈ 𝔽^n × 𝕃^τ`.  This is `concatCode_agreement_le` with `β = 1/|𝕃|`; taking
`α = d'/|𝔽|` gives the bound `d'/|𝔽| + 1/|𝕃|`. -/
theorem rmHad_concat_agreement_le {F L : Type*}
    [Fintype L] [DecidableEq L] [Field L] [Fintype F] [DecidableEq F] [Field F]
    {τ : ℕ}
    (f1 f2 : (Fin n → F) → (Fin τ → L)) {α : ℝ}
    (hbase : eventProb (fun p : (Fin n → F) => f1 p = f2 p) ≤ α) :
    eventProb (fun pq : ((Fin n → F) × (Fin τ → L)) =>
        hadEncode (f1 pq.1) pq.2 = hadEncode (f2 pq.1) pq.2)
      ≤ α + 1 / (Fintype.card L : ℝ) := by
  refine concatCode_agreement_le f1 f2 (fun a y => hadEncode a y) ?_ hbase ?_
  · positivity
  · intro a b hab
    exact hadEncode_agreement_le hab

end RMHadEncoder

end

end
end PCP.MRTwoQuery
