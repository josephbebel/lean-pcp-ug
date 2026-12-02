import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer
import PCP.MRLowDegree.Section6.PointConsistency.MassThreshold
import Probability.Events.Bounds
import Probability.Events.Product

/-!
# Agreement rates on product samples

Two facts about `pointSetAgreementRate`, used in the point-consistency argument for
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*: it is at most `1`
(`pointSetAgreementRate_le_one`), and for a uniform sample `(ω, p)` from a product `Ω × P` the
probability that `a ω p = b ω p` is the average over `ω` of `pointSetAgreementRate (a ω) (b ω)`
(`eventProb_prod_eq_avg_pointSetAgreementRate`). Combined with the reverse Markov bound
`div_le_eventProb_of_avg_ge`, they give
`div_le_eventProb_level_le_pointSetAgreementRate_of_prodMass`: if the agreement probability over
`Ω × P` is at least `μ` and `level < 1`, then
`Pr_ω[level ≤ pointSetAgreementRate (a ω) (b ω)] ≥ (μ − level)/(1 − level)`.
-/

namespace PCP.MRLowDegree
section

open Probability

variable {F : Type*} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- The point-set agreement rate is at most `1`: it is the fraction of points of `P` on which
`q` and `b` agree. -/
theorem pointSetAgreementRate_le_one {P : Type*} [Fintype P] (q b : P → F) :
    pointSetAgreementRate q b ≤ 1 := by
  change eventProb (fun p : P => q p = b p) ≤ 1
  exact eventProb_le_one _

omit [Field F] [DecidableEq F] in
/-- The probability that `a ω p = b ω p` for `(ω, p)` uniform on `Ω × P` equals the average over
`ω` of `pointSetAgreementRate (a ω) (b ω)`. -/
theorem eventProb_prod_eq_avg_pointSetAgreementRate
    {Ω P : Type*} [Fintype Ω] [Fintype P] (a b : Ω → P → F) :
    eventProb (fun s : Ω × P => a s.1 s.2 = b s.1 s.2)
      = Probability.avg (fun ω : Ω => pointSetAgreementRate (a ω) (b ω)) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  rfl

omit [Field F] [DecidableEq F] in
/-- If the probability that `a ω p = b ω p` for `(ω, p)` uniform on `Ω × P` is at least `μ`, and
`level < 1`, then the probability over `ω` that `level ≤ pointSetAgreementRate (a ω) (b ω)` is at
least `(μ − level)/(1 − level)`. This is the form of the hypothesis `hConsMass` of
`subspaceLDT_pointConsistency_consolidation`. -/
theorem div_le_eventProb_level_le_pointSetAgreementRate_of_prodMass
    {Ω P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype P] (a b : Ω → P → F)
    {level μ : ℝ} (hlevel : level < 1)
    (hμ : μ ≤ eventProb (fun s : Ω × P => a s.1 s.2 = b s.1 s.2)) :
    (μ - level) / (1 - level) ≤
      eventProb (fun ω : Ω => level ≤ pointSetAgreementRate (a ω) (b ω)) := by
  apply div_le_eventProb_of_avg_ge
    (fun ω : Ω => pointSetAgreementRate (a ω) (b ω)) hlevel
  · intro ω
    exact pointSetAgreementRate_le_one (a ω) (b ω)
  · rw [← eventProb_prod_eq_avg_pointSetAgreementRate]
    exact hμ

end
end PCP.MRLowDegree
