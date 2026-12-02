import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer

/-!
# Point-consistency cover mass for subspace samples

This file instantiates `pointConsistency_cover_ge` for a sample space `Ω` of subspaces with finite
point sets `Pts ω`. Each sampled subspace `ω` carries the point-oracle values `bval ω` (the word
`B` on the points of `ω`), the subspace-oracle values `aval ω` (the answer `A(ω)`), and, for each
list-decoding candidate `i`, the values `qval i ω` of the candidate polynomial. Then

* the density of candidate `i` is `pointSetAgreementRate (qval i ω) (bval ω)`;
* the point consistency is `pointSetAgreementRate (aval ω) (bval ω) = Pr_{p∈ω}[A(ω)(p) = B(p)]`;
* `Q_i` explains `ω` when `qval i ω p = aval ω p` for every point `p` of `ω`.

On an explained subspace the density equals the point consistency
(`pointSetAgreementRate_eq_of_explained`), so the density-transfer hypothesis of
`pointConsistency_cover_ge` holds by construction.
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Probability Codes

variable {F : Type*} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- Point-consistency cover mass for subspace samples. Over a subspace sample `Ω` with finite
point sets `Pts ω`, candidate values `qval`, subspace-oracle values `aval` and point-oracle values
`bval`, assume the list-decoding coverage

  `1 − δ ≤ Pr_ω[consistency < level ∨ ∃ i ∈ Good, Q_i ≡ A(ω) on ω]`,

where the consistency is `pointSetAgreementRate (aval ω) (bval ω)`. Then the probability that
some `i ∈ Good` has density `pointSetAgreementRate (qval i ω) (bval ω) ≥ level` is at least
`Pr_ω[level ≤ consistency] − δ`. -/
theorem pointConsistency_cover_ge_concrete
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    {Pts : Ω → Type*} [∀ ω, Fintype (Pts ω)]
    (Good : Finset ι)
    (qval : ι → (ω : Ω) → Pts ω → F)
    (aval : (ω : Ω) → Pts ω → F)
    (bval : (ω : Ω) → Pts ω → F)
    (level : ℝ) {δ : ℝ}
    (hcover : 1 - δ ≤ eventProb (fun ω : Ω =>
      ¬ (level ≤ pointSetAgreementRate (aval ω) (bval ω)) ∨
        ∃ i ∈ Good, ∀ p : Pts ω, qval i ω p = aval ω p)) :
    eventProb (fun ω : Ω => level ≤ pointSetAgreementRate (aval ω) (bval ω)) - δ ≤
      eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good
          (fun i ω => level ≤ pointSetAgreementRate (qval i ω) (bval ω)) ω) := by
  refine pointConsistency_cover_ge Good
    (fun i ω => pointSetAgreementRate (qval i ω) (bval ω))
    (fun ω => pointSetAgreementRate (aval ω) (bval ω)) level
    (fun i ω => ∀ p : Pts ω, qval i ω p = aval ω p) ?_ hcover
  intro ω i _hiGood hexpl
  exact pointSetAgreementRate_eq_of_explained (qval i ω) (aval ω) (bval ω) hexpl

end
end PCP.MRLowDegree
