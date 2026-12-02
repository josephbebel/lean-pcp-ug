import PCP.Dinur.SelfLoop.Marginal

/-!
# The self-looped powered UNSAT and the rejection bound

This module defines the self-looped powered constraint UNSAT and proves the rejection
bound `Pr[N > 0] ≤ UNSAT(Gᵗ)` from the proof of Dinur's Lemma 6.1 on the self-looped
sample space. Dinur's definition of `Gᵗ` (§1.2) joins `u, v` by `k` parallel edges when
there are `k` walks of length `t` from `u` to `v`; here the multiplicity is generalized to
the real binomial-mixture weight `lazyWalkWeight`.

## Relation to the paper

The paper's `Gᵗ` is the power of the self-looped graph: its edges are the length-`t` walks
on the self-looped `G`, with parallel multiplicity the number of such walks. The
self-looped `t`-walks form `selfLoopWalkSpace` (Eq (9)–(10)), and each is weighted by
`lazyWalkWeight w = (1/|V|)·(1/d)^t·move^k`, where `k` is the number of non-loop steps of
`w`. Since these weights are real numbers rather than integer multiplicities, the UNSAT here
is real-weighted; the `Multiset`-based `ConstraintGraph.UNSAT` describes the loopless power.

* `selfLoopWeightedUnsatFracOn σ`: the weighted fraction of self-looped edge mass whose
  endpoints' opinions `(σ u, σ v)` are rejected by the powered relation `walkEdgeRel`
  (this rejecting predicate is `selfLoopWalkRejects`).
* `selfLoopUNSAT`: the `inf'` of `selfLoopWeightedUnsatFracOn` over all assignments.
* `prob_lazyNcount_pos_le_selfLoopUNSAT`: the rejection bound. The normalized self-looped
  mass of `{lazyNcount > 0}` is at most `selfLoopUNSAT`, via
  `selfLoop_walkRejects_of_Ncount_pos`.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The total self-looped edge-mass `Z_tot` -/

/-- **The total self-looped edge mass** `Z_tot = ∑_w lazyWalkWeight w`, the normalizer of
the self-looped walk measure (the weighted analogue of the number of walks). -/
noncomputable def selfLoopMassTotal (P : PoweringData V S) (t : ℕ) : ℝ :=
  ∑ w ∈ P.selfLoopWalkSpace t, P.lazyWalkWeight t w

omit [Fintype S] [DecidableEq S] in
/-- `selfLoopMassTotal ≥ 0` (a sum of nonnegative weights). -/
theorem selfLoopMassTotal_nonneg (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d) :
    0 ≤ P.selfLoopMassTotal t := by
  unfold selfLoopMassTotal
  exact Finset.sum_nonneg fun w _ => P.lazyWalkWeight_nonneg t hd w

/-! ## The weighted self-looped UNSAT -/

/-- **The weighted self-looped unsat fraction** of an assignment `σ`: the fraction of
self-looped edge mass whose endpoint opinions `(σ u, σ v)` are rejected by the powered
relation `walkEdgeRel t u v`. The rejecting predicate `(σ w.u, σ w.v) ∉ walkEdgeRel t w.u w.v`
is `selfLoopWalkRejects`. -/
noncomputable def selfLoopWeightedUnsatFracOn (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V (P.BallAlphabet t)) : ℝ :=
  (∑ w ∈ P.selfLoopWalkSpace t,
      if (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v then P.lazyWalkWeight t w else 0)
    / P.selfLoopMassTotal t

/-- `selfLoopWeightedUnsatFracOn ≥ 0` (nonnegative rejecting mass over nonnegative total). -/
theorem selfLoopWeightedUnsatFracOn_nonneg (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d)
    (σ : Assignment V (P.BallAlphabet t)) :
    0 ≤ P.selfLoopWeightedUnsatFracOn t σ := by
  unfold selfLoopWeightedUnsatFracOn
  apply div_nonneg _ (P.selfLoopMassTotal_nonneg t hd)
  refine Finset.sum_nonneg fun w _ => ?_
  split
  · exact P.lazyWalkWeight_nonneg t hd w
  · exact le_refl 0

/-- **The self-looped powered UNSAT** `UNSAT(Gᵗ)`: the minimum weighted self-looped unsat
fraction over all assignments `σ : V → BallAlphabet t`, an `inf'` over the nonempty finite
assignment space. -/
noncomputable def selfLoopUNSAT [Nonempty S] (P : PoweringData V S) (t : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (P.selfLoopWeightedUnsatFracOn t)

/-- `selfLoopUNSAT ≤ selfLoopWeightedUnsatFracOn σ` for every assignment `σ` (the `inf'`
lower-bounds each value; the analogue of `UNSAT_le`). -/
theorem selfLoopUNSAT_le [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V (P.BallAlphabet t)) :
    P.selfLoopUNSAT t ≤ P.selfLoopWeightedUnsatFracOn t σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

/-! ## The rejection bound (weighted analogue of `prob_Ncount_pos_le_unsatFracOn`) -/

/-- **The rejecting edge-mass equals the weighted unsat numerator.**  The sum over `w` of
the `if reject then weight else 0` is the sum over the rejecting subset of `lazyWalkWeight`. -/
theorem selfLoop_rejectMass_eq_filter (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V (P.BallAlphabet t)) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        if (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v then P.lazyWalkWeight t w else 0)
      = ∑ w ∈ (P.selfLoopWalkSpace t).filter
          (fun w => (σ w.u, σ w.v) ∉ P.walkEdgeRel t w.u w.v), P.lazyWalkWeight t w := by
  rw [Finset.sum_filter]

/-- **Rejection bound** (proof of Dinur's Lemma 6.1, `Pr[N > 0] ≤ UNSAT_σ(Gᵗ)`; the
weighted analogue of `prob_Ncount_pos_le_unsatFracOn` in `PCP.Dinur.Powering.WalkMeasure`).
The normalized
self-looped mass of `{lazyNcount > 0}` is at most `selfLoopWeightedUnsatFracOn sigmaTilde`:
the `{N>0}`-set is a subset of the `sigmaTilde`-rejecting set
(`selfLoop_walkRejects_of_Ncount_pos`), so the nonnegatively weighted mass is monotone, and
dividing by `Z_tot > 0` preserves the order. -/
theorem prob_lazyNcount_pos_le_selfLoopWeightedUnsat [Nonempty S] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcount t sigmaTilde w),
        P.lazyWalkWeight t w) / P.selfLoopMassTotal t
      ≤ P.selfLoopWeightedUnsatFracOn t sigmaTilde := by
  unfold selfLoopWeightedUnsatFracOn
  rw [P.selfLoop_rejectMass_eq_filter t sigmaTilde]
  -- the `{N>0}`-filtered set is a subset of the `sigmaTilde`-rejecting filtered set.
  have hsub : (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcount t sigmaTilde w) ⊆
      (P.selfLoopWalkSpace t).filter
        (fun w => (sigmaTilde w.u, sigmaTilde w.v) ∉ P.walkEdgeRel t w.u w.v) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, P.selfLoop_walkRejects_of_Ncount_pos t sigmaTilde w hw.2⟩
  have hnum :
      (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcount t sigmaTilde w),
          P.lazyWalkWeight t w)
        ≤ ∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => (sigmaTilde w.u, sigmaTilde w.v) ∉ P.walkEdgeRel t w.u w.v),
          P.lazyWalkWeight t w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun w _ _ => P.lazyWalkWeight_nonneg t hd w)
  gcongr

/-- **Rejection bound against `selfLoopUNSAT`.** When `sigmaTilde` attains the self-looped
UNSAT minimum (`hmin`), the normalized self-looped mass of `{lazyNcount > 0}` is at most
`selfLoopUNSAT(Gᵗ)`. The analogue of `prob_Ncount_pos_le_UNSAT_power`: combine
`prob_lazyNcount_pos_le_selfLoopWeightedUnsat` with `hmin`. -/
theorem prob_lazyNcount_pos_le_selfLoopUNSAT [Nonempty S] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcount t sigmaTilde w),
        P.lazyWalkWeight t w) / P.selfLoopMassTotal t
      ≤ P.selfLoopUNSAT t := by
  rw [← hmin]
  exact P.prob_lazyNcount_pos_le_selfLoopWeightedUnsat hd t sigmaTilde hZtot

end PoweringData

end
end PCP.Dinur
