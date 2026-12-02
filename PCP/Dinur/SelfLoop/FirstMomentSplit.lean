import PCP.Dinur.SelfLoop.FirstMoment

/-!
# The edge-indexed form of the lazy first moment

This module writes the lazy first moment `lazy_expectN` (for the self-looped walk of §6 of
I. Dinur, *The PCP theorem by gap amplification*) as a single weighted sum `∑ w · N` over
the edge-indexed sample space `middleWindow t × V × V`.

## Main definitions and results

* `lazyEdgeWeight P t σ̃ (i,m,m')`: the binomial-mixture weight of the edge `(m,m')` at
  middle-window position `i`,
  `(#WL1(m,m') · selfLoopPrefixVertexMatchSeated i m · selfLoopSuffixVertexMatchSeated i m')
  / |walkSpace t|`.  This is the reading multiplicity over marked self-loops of Dinur's
  Eq. (9)–(10).  Its total mass need not be `1`; `MomentAssembly.amplification_envelope`
  needs only nonnegative weights.
* `lazyEdgeN P t σ̃ (i,m,m') := ZiKernel m m'`: the `{0,1}`-valued indicator that the edge
  rejects.
* `lazyEdgeWeight_nonneg`, `lazyEdgeN_nonneg`: the two nonnegativity facts.
* `lazy_expectN_eq_edgeIndexed_sum`: the first-moment identity
  `∑_{(i,m,m') ∈ mw ×ˢ univ ×ˢ univ} lazyEdgeWeight · lazyEdgeN = lazy_expectN`.

## Limits of the edge-indexed space

The edge-indexed space gives the first moment only.  Since `lazyEdgeN = ZiKernel` is
`{0,1}`-valued, `ZiKernel² = ZiKernel` and

  `∑ w · N² = ∑ w · N = lazy_expectN`,

which is not `lazy_expectNcountSq`, the pairwise second moment
`(∑_i E_lazy[Zᵢ]) + ∑_{i≠j} E_lazy[ZᵢZⱼ]` (`lazy_expectZcountSq_diag`).  A random variable
on single edges cannot reproduce it: the second moment needs the hit count of a walk,
`N (walk) = #{i : walk hits at i}`, on a space of whole self-looped `t`-walks, so that
`N² = ∑_{i,j} 1_{hit i}·1_{hit j}` expands into pairs.  Likewise the bound
`∑_{N>0} w ≤ UNSAT` does not follow for this weighting from
`WalkMeasure.prob_Ncount_pos_le_UNSAT_power`, which concerns the uniform loopless measure on
`walkSpace`.  Both are proved on the self-looped walk space `selfLoopWalkSpace`
(`PCP.Dinur.SelfLoop.WalkSpace`, `PCP.Dinur.SelfLoop.Marginal`,
`PCP.Dinur.SelfLoop.Amplification`).
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- **The edge-indexed binomial-mixture weight.**  The multiplicity of the edge `(m, m')` at
middle-window position `i`: the number of length-1 walks `#WL1(m,m')` times the seated
self-loop prefix/suffix reading counts (the binomial mixture of Dinur's Eq. (9)–(10)),
divided by the loopless walk-space size `|walkSpace t| = |V|·dᵗ`.  The weights are
nonnegative but need not sum to `1`. -/
noncomputable def lazyEdgeWeight [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (x : ℕ × V × V) : ℝ :=
  (((P.toGraph.finsetWalkLength 1 x.2.1 x.2.2).card : ℝ) *
      P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb x.1 x.2.1 *
      P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb x.1 x.2.2) /
    ((P.walkSpace t).card : ℝ)

/-- **The edge-indexed hit indicator.**  The indicator `ZiKernel m m' ∈ {0,1}` (cast to `ℝ`)
that the edge `(m, m')` rejects.  This is the per-index `Nᵢ`, not the per-walk hit count
`N`. -/
noncomputable def lazyEdgeN [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (x : ℕ × V × V) : ℝ :=
  (P.ZiKernel t sigmaTilde x.2.1 x.2.2 : ℝ)

/-- The edge-indexed weight is nonnegative: `#WL1 ≥ 0`, the seated self-loop reading counts
are `≥ 0` (`selfLoopReadCountSeated_nonneg`, since `0 ≤ lazyMoveProb ≤ 1`), and
`|walkSpace t| ≥ 0`. -/
theorem lazyEdgeWeight_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (x : ℕ × V × V) :
    0 ≤ P.lazyEdgeWeight t sigmaTilde x := by
  unfold lazyEdgeWeight selfLoopPrefixVertexMatchSeated selfLoopSuffixVertexMatchSeated
  have hp0 : 0 ≤ P.lazyMoveProb := P.lazyMoveProb_nonneg hd
  have hp1 : P.lazyMoveProb ≤ 1 := P.lazyMoveProb_le_one hd
  have hpref : 0 ≤ P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (x.1 - 1) x.2.1
      (P.selfLoopPopular t sigmaTilde P.lazyMoveProb (x.1 - 1) x.2.1) :=
    P.selfLoopReadCountSeated_nonneg t sigmaTilde hp0 hp1 hd _ _ _
  have hsuf : 0 ≤ P.selfLoopReadCountSeated t sigmaTilde P.lazyMoveProb (t - x.1) x.2.2
      (P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - x.1) x.2.2) :=
    P.selfLoopReadCountSeated_nonneg t sigmaTilde hp0 hp1 hd _ _ _
  positivity

/-- The edge-indexed hit indicator is nonnegative. -/
theorem lazyEdgeN_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (x : ℕ × V × V) :
    0 ≤ P.lazyEdgeN t sigmaTilde x := by
  unfold lazyEdgeN
  positivity

/-- **One `lazy_expectNi` as an edge sum of `weight · N`.**  The summand
`#WL1·ZiKernel·prefix·suffix / |walkSpace t|` of `lazy_expectNi` equals
`lazyEdgeWeight · lazyEdgeN = (#WL1·prefix·suffix / |walkSpace t|) · ZiKernel`. -/
theorem lazy_expectNi_eq_edge_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    P.lazy_expectNi t sigmaTilde i =
      ∑ m : V, ∑ m' : V,
        P.lazyEdgeWeight t sigmaTilde (i, m, m') * P.lazyEdgeN t sigmaTilde (i, m, m') := by
  unfold lazy_expectNi lazyEdgeWeight lazyEdgeN
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m' _ => ?_
  ring

/-- **The lazy first moment as an edge-indexed sum.**  The lazy first moment `lazy_expectN`
equals the weighted sum `∑ w · N` over the edge-indexed sample space `mw ×ˢ univ ×ˢ univ`,
with `w = lazyEdgeWeight` (the Eq. (9)–(10) binomial-mixture multiplicity) and
`N = lazyEdgeN` (the indicator that the edge rejects):

  `∑_{(i,m,m') ∈ mw ×ˢ univ ×ˢ univ} lazyEdgeWeight (i,m,m') · lazyEdgeN (i,m,m')
    = lazy_expectN`.

The proof splits the triple sum with `Finset.sum_product'` and applies
`lazy_expectNi_eq_edge_sum` for each `i`. -/
theorem lazy_expectN_eq_edgeIndexed_sum [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ x ∈ (middleWindow t) ×ˢ
        ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)),
        P.lazyEdgeWeight t sigmaTilde x * P.lazyEdgeN t sigmaTilde x) =
      P.lazy_expectN t sigmaTilde := by
  rw [Finset.sum_product]
  unfold lazy_expectN
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.lazy_expectNi_eq_edge_sum t sigmaTilde i, Finset.sum_product]

end PoweringData

end
end PCP.Dinur
