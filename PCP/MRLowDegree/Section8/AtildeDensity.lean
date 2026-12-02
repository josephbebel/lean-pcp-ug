import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer
import PCP.MRLowDegree.Sampling.HittingRateUnbiased

/-!
# Point density of the distributional oracle Ã (Moshkovitz–Raz §8.2)

The distributional oracle `Ã` of Moshkovitz–Raz Lemma 8.2 assigns to each codimension-2 flat
`a` the restriction `Qᵢ|a` of an explaining candidate. Because
`(Qᵢ ≡ A)(s₁)` means `Qᵢ` agrees with the oracle `A` at *every* point of `s₁`, and
`a = s₁ ∩ s₂ ⊆ s₁`, the assigned candidate agrees with `A` on all of `a`,
so its point-agreement rate on `a` is `1` (`Ã(a)(x) = A(x)` whenever `Ã(a)` is not the null
answer), in particular `≥ level`.

This file proves that fact for `pointSetAgreementRate`: full pointwise agreement forces rate
`1`. It is the density hypothesis `hcert` of the cover step (`cover_ge_consistency_sub`,
`distributionalOracle_cover_ge`): an explained and consistent flat carries a candidate of full
density. The agreement indicator is constantly `1`, and the average of the constant `1` is `1`
(`avg_const`).
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes

variable {F : Type*} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- Full agreement gives density one. If `q` and `b` agree at every point of a
nonempty finite point set, the point-agreement rate `pointSetAgreementRate q b` is
`1`. This is the case of the distributional oracle (Moshkovitz–Raz §8.2) where `Ã(a)` is not
null, so that `Ã(a)(x) = A(x)` on all of `a`. -/
theorem pointSetAgreementRate_eq_one_of_forall_eq {P : Type*} [Fintype P] [Nonempty P]
    (q b : P → F) (h : ∀ p : P, q p = b p) :
    pointSetAgreementRate q b = 1 := by
  unfold pointSetAgreementRate
  have hconst :
      (fun p : P => Agreement.propIndicator (q p = b p)) = fun _ : P => (1 : ℝ) := by
    funext p
    unfold Agreement.propIndicator
    rw [ite_eq_left (h p)]
  rw [hconst]
  exact avg_const 1

omit [Field F] [DecidableEq F] in
/-- Full pointwise agreement on a nonempty finite point set gives point-agreement rate
`≥ level` for any `level ≤ 1`. This is the hypothesis `hcert` that the §8.2 / §6.2 cover step
(`cover_ge_consistency_sub`) needs for an explained flat, where the assigned candidate `Qᵢ`
equals the oracle on all of `a`. -/
theorem level_le_pointSetAgreementRate_of_forall_eq {P : Type*} [Fintype P] [Nonempty P]
    (q b : P → F) {level : ℝ} (hlevel : level ≤ 1) (h : ∀ p : P, q p = b p) :
    level ≤ pointSetAgreementRate q b := by
  rw [pointSetAgreementRate_eq_one_of_forall_eq q b h]
  exact hlevel

end
end PCP.MRLowDegree
