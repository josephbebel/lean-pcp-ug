import Invariance.Mossel.LongCode.Projection.SamplerMass

/-!
# Folded fibers are balanced under the projection-sampler marginals

For folded long-code tables `F` on `[q]^RL` and `G` on `[q]^RR`, every answer fiber has mass `1/q`
under both marginals of the projection sampler. The left marginal case is
`projectionLRJointMass_marginalLeft_avg_longCodeFiber_eq_inv` (in
`Invariance.Mossel.LongCode.Projection.SamplerMass`); the right marginal is uniform, so that case
is the usual balance of folded long-code fibers.
-/

namespace Invariance.Mossel

open UniqueGames

noncomputable section

namespace FiniteProbabilityMass

/--
Right-marginal expectation of a folded fiber under the projection sampler is
`1/q`.

This is the right-endpoint counterpart of
`projectionLRJointMass_marginalLeft_avg_longCodeFiber_eq_inv`.
-/
theorem projectionLRJointMass_marginalRight_avg_longCodeFiber_eq_inv
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    {G : LongCodeFunc q RR} (hG : LongCodeFolded G)
    (a : LongCodeValue q) :
    (marginalRight
      (projectionLRJointMass q RL RR ρ hρ π)).avg (longCodeFiber G a)
      =
    1 / q := by
  rw [projectionLRJointMass_marginalRight_avg_eq_longCodeMean]
  exact avg_longCodeFiber_eq_inv hG a

/--
Both projection-sampler marginals give every folded answer fiber mass `1/q`.
-/
theorem projectionLRJointMass_marginal_avgs_longCodeFiber_eq_inv
    {q RL RR : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (π : Fin RL → Fin RR)
    {F : LongCodeFunc q RL} {G : LongCodeFunc q RR}
    (hF : LongCodeFolded F) (hG : LongCodeFolded G)
    (a : LongCodeValue q) :
    (marginalLeft
      (projectionLRJointMass q RL RR ρ hρ π)).avg (longCodeFiber F a)
        = 1 / q ∧
    (marginalRight
      (projectionLRJointMass q RL RR ρ hρ π)).avg (longCodeFiber G a)
        = 1 / q := by
  exact ⟨
    projectionLRJointMass_marginalLeft_avg_longCodeFiber_eq_inv
      (q := q) (RL := RL) (RR := RR) hρ π hF a,
    projectionLRJointMass_marginalRight_avg_longCodeFiber_eq_inv
      (q := q) (RL := RL) (RR := RR) hρ π hG a⟩

end FiniteProbabilityMass

end

end Invariance.Mossel
