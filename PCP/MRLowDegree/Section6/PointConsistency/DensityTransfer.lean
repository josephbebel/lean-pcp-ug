import Probability.Average.Basic
import Codes.ListDecoding.LocalDecoding
import PCP.LDT.OracleCover

/-!
# Point-consistency density transfer

In the point-consistency form of the list-decoding consolidation of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, the density of a candidate `Q` on a
subspace `s` is its agreement rate with the point oracle, `Pr_{x∈s}[Q(x) = B(x)]`, and the
consistency of `s` is `Pr_{x∈s}[A(s)(x) = B(x)]`. This file defines these rates
(`pointSetAgreementRate`) and proves that on a subspace explained by `Q` (where `Q` equals `A(s)`
at every point of `s`) the two coincide (`pointSetAgreementRate_eq_of_explained`).

Consequently the list-decoding coverage gives a cover mass of at least
`Pr[level ≤ consistency] − δ` (`pointConsistency_cover_ge`), which is the input to Lemma 6.3.
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Codes Probability

variable {F : Type*} [Field F] [DecidableEq F]

/-- The agreement rate of a value assignment `q` with the point oracle `b` over a
finite point set `P` — the fraction of points of `P` where `q` and `b` agree.
Instantiated with `P` = the points of a subspace `s`, this is `density_Q(s)` (when
`q = Q` restricted to `s`) and `consistencyRate(s)` (when `q = A(s)`). -/
noncomputable def pointSetAgreementRate {P : Type*} [Fintype P] (q b : P → F) : ℝ :=
  Probability.avg (fun p : P => Agreement.propIndicator (q p = b p))

omit [Field F] [DecidableEq F] in
/-- On a point set where `q` matches the subspace-oracle values `a` at every point, the agreement
rate of `q` with the point oracle `b` equals the consistency rate `pointSetAgreementRate a b`. -/
theorem pointSetAgreementRate_eq_of_explained {P : Type*} [Fintype P]
    (q a b : P → F) (hexpl : ∀ p : P, q p = a p) :
    pointSetAgreementRate q b = pointSetAgreementRate a b := by
  unfold pointSetAgreementRate
  apply Probability.avg_eq_of_const
  intro p
  rw [hexpl p]

omit [Field F] [DecidableEq F] in
/-- If `q` matches `a` at every point and `level ≤ pointSetAgreementRate a b`, then
`level ≤ pointSetAgreementRate q b`. -/
theorem level_le_pointSetAgreementRate_of_explained {P : Type*} [Fintype P]
    (q a b : P → F) {level : ℝ}
    (hexpl : ∀ p : P, q p = a p)
    (hcons : level ≤ pointSetAgreementRate a b) :
    level ≤ pointSetAgreementRate q b := by
  rw [pointSetAgreementRate_eq_of_explained q a b hexpl]
  exact hcons

/-- Point-consistency cover mass. Over a subspace sample `Ω`, with candidate densities `dens`,
consistency rate `consRate` and explanation predicate `subExpl`, suppose that on every explained
subspace the density of the explaining candidate equals the consistency rate (`htransfer`, proved
for agreement rates by `pointSetAgreementRate_eq_of_explained`). Then from the list-decoding
coverage `1 − δ ≤ Pr[consRate < level ∨ ∃ i ∈ Good, subExpl i]`, the probability that some
`i ∈ Good` has `level ≤ dens i ω` is at least `Pr[level ≤ consRate] − δ`.

This cover mass is the input to `exists_heavy_candidate_of_mr_sampler_budget` (Lemma 6.3). -/
theorem pointConsistency_cover_ge {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (Good : Finset ι) (dens : ι → Ω → ℝ) (consRate : Ω → ℝ) (level : ℝ)
    (subExpl : ι → Ω → Prop) {δ : ℝ}
    (htransfer : ∀ ω i, i ∈ Good → subExpl i ω → dens i ω = consRate ω)
    (hcover : 1 - δ ≤ eventProb (fun ω : Ω =>
      ¬ (level ≤ consRate ω) ∨ ∃ i ∈ Good, subExpl i ω)) :
    eventProb (fun ω : Ω => level ≤ consRate ω) - δ ≤
      eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
  refine cover_ge_consistency_sub Good dens level (fun ω => level ≤ consRate ω)
    subExpl ?_ hcover
  intro ω i hiGood hcons hexpl
  rw [htransfer ω i hiGood hexpl]
  exact hcons

end
end PCP.MRLowDegree
