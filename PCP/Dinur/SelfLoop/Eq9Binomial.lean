import PCP.Dinur.Amplification.FirstMomentFactorization
import PCP.Dinur.Amplification.BinomialConcentration
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The self-loop binomial lower bound (Dinur Eq. 9) on the prefix/suffix marginals

This module concerns the first-moment estimate of §6 of I. Dinur, *The PCP theorem by gap
amplification*. `FirstMomentFactorization.expectNi_ge_of_selfLoop` proves the per-index first
moment `c0²·ρ ≤ E[Nᵢ]` from two per-vertex lower bounds (Dinur's Eq. 9–10):

* `hpref m`  : `c0 · d^{i-1} ≤ prefixVertexMatch t σ̃ i m`,
* `hsuf  m'` : `c0 · d^{t-i} ≤ suffixVertexMatch t σ̃ i m'`.

This module proves these two bounds from a binomial ratio hypothesis `hbridge`. In the
loopless walk model there is no such ratio in general: the probability that a length-`(i-1)`
walk ending at `m` reads `m` at the popular value `σ(m)` need not be comparable to the
corresponding probability at length `ballRadius t`. Dinur's walks use self-loops: each step stays put with
probability `1/d`, so the number of real moves in a length-`k` walk is
`Binomial(k, 1 - 1/d)`-distributed, and Lemma 6.4 (`Binomial.lemma_6_4`) compares the
resulting reading distributions at two nearby lengths.

## Walk counts and reading counts

* `prefixVertexMatch_eq_reversed`: walk reversal (a length-preserving bijection) turns the
  prefix marginal `∑_u #WL(i-1)(u,m)·[…]`, a count over walks ending at `m`, into a count
  over length-`(i-1)` walks starting at `m`.
* `mem_ballFinset_of_walk_le_radius`: a length-`k` walk `u → m` with `k ≤ ballRadius t`
  puts `m ∈ ballFinset t u`.
* `prefixMatchKernel_eq_readMatch_of_mem`: inside the ball, the kernel is the
  reading-match indicator `readMatch`.
* `prefixReadingCount` / `prefixVertexMatch_eq_readingCount`: for middle indices the
  reading count `∑_u #WL(i-1)(m,u)·[opinionAt u m = σ(m)]`, which drops the ball factor,
  equals `prefixVertexMatch m`.

## The Eq. 9 bound and the binomial ratio

* `pow_le_card_mul_readCount_popular`: the popular value maximises the reading count
  (Eq. 5), so `d^{ballRadius t} ≤ |Σ| · readCount (ballRadius t) m σ(m)`.
* `eq9_prefix_bound_of_bridge` / `eq9_suffix_bound_of_bridge`: the per-vertex Eq. 9 bounds
  `(τ/|Σ|) · d^{i-1} ≤ prefixVertexMatch m` (resp. `t-i`, `suffixVertexMatch m'`), i.e.
  `c0 = τ/|Σ|`, assuming the ratio bound `hbridge`
  `τ · readProb (ballRadius t) ≤ readProb (i-1)` (with the `dᵏ` denominators cleared).
* `Binomial.bridge_ratio_of_mixture`: that ratio bound for binomial mixtures. If the
  reading probabilities at both lengths are mixtures `∑_{j ∈ W} binomPMF k p j · q j` over a
  common concentration window `W`, Lemma 6.4's pointwise weight ratio
  (`lemma_6_4_pointwise`) gives the ratio for the mixtures (`windowed_mixture_ratio`).

The reading counts `readCount k m a` here are counted over the loopless graph `toGraph`, and
for them the ratio bound can fail: if `toGraph` is bipartite, walks of odd and even
length end on opposite sides, so reading counts at lengths of different parity need not be
comparable. The mixture form holds for the walk with `d` self-loops per vertex. The Eq. 9
lemmas therefore take the ratio bound as the hypothesis `hbridge`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The reversal identity for the prefix marginal -/

omit [Fintype S] [DecidableEq S] in
/-- **Reversal of the prefix marginal numerator.**  For any per-start weight
`g : V → ℝ`, the prefix-walk-count-weighted sum over walk *endpoints*
`∑_u #WL(k)(u,m) · g u` equals the same sum over walk *starts*
`∑_u #WL(k)(m,u) · g u`, because walk reversal is a length-preserving bijection
between length-`k` walks `u → m` and length-`k` walks `m → u`
(`card_finsetWalkLength_reverse`). -/
theorem prefix_sum_eq_reversed (P : PoweringData V S) (k : ℕ) (m : V) (g : V → ℝ) :
    (∑ u : V, ((P.toGraph.finsetWalkLength k u m).card : ℝ) * g u)
      = ∑ u : V, ((P.toGraph.finsetWalkLength k m u).card : ℝ) * g u := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [card_finsetWalkLength_reverse P.toGraph k u m]

/-- **The prefix marginal as a reversed reading count.**  Using reversal, the
per-vertex prefix marginal at `m` rewrites as a sum over length-`(i-1)` walks
*from* `m` (counted by their endpoint `u`), weighted by the start's opinion-match
indicator `prefixMatchKernel u m`:

  `prefixVertexMatch m = ∑_u #WL(i-1)(m,u) · prefixMatchKernel u m`.

This is the form Dinur's Eq-9 binomial argument operates on: a uniform
length-`(i-1)` walk from `m` lands at `u`, and we ask whether `u` reads `m` at the
popular value (and contains `m` in its ball). -/
theorem prefixVertexMatch_eq_reversed [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m : V) :
    P.prefixVertexMatch t sigmaTilde i m =
      ∑ u : V, ((P.toGraph.finsetWalkLength (i - 1) m u).card : ℝ) *
        (P.prefixMatchKernel t sigmaTilde u m : ℝ) := by
  unfold prefixVertexMatch
  exact P.prefix_sum_eq_reversed (i - 1) m
    (fun u => (P.prefixMatchKernel t sigmaTilde u m : ℝ))

/-! ## Ball-membership of the start vertex (the ball factor of `prefixMatchKernel`)

`prefixMatchKernel u m = 1` requires both `opinionAt σ̃ u m = σ(m)` and
`m ∈ ballFinset t u`.  For a length-`(i-1)` walk between `u` and `m` with
`i - 1 ≤ ballRadius t`, the second conjunct is automatic: `m` is reached from `u`
by a walk of length `≤ ballRadius t`. -/

omit [Fintype S] [DecidableEq S] in
/-- A walk `e : u → m` of length `≤ ballRadius t` puts `m ∈ ballFinset t u`. -/
theorem mem_ballFinset_of_walk_le_radius (P : PoweringData V S) (t : ℕ)
    {u m : V} (e : P.toGraph.Walk u m) (he : e.length ≤ ballRadius t) :
    m ∈ P.ballFinset t u := by
  rw [mem_ballFinset]
  refine ⟨e, ?_⟩
  rw [SimpleGraph.mem_finsetWalkLengthLT_iff]
  exact Nat.lt_succ_of_le he

omit [Fintype S] [DecidableEq S] in
/-- A walk `e : m → u` of length `≤ ballRadius t` puts `m ∈ ballFinset t u`: reverse `e` to
a walk `u → m` of the same length. -/
theorem mem_ballFinset_of_walk_le_radius' (P : PoweringData V S) (t : ℕ)
    {u m : V} (e : P.toGraph.Walk m u) (he : e.length ≤ ballRadius t) :
    m ∈ P.ballFinset t u := by
  refine P.mem_ballFinset_of_walk_le_radius t e.reverse ?_
  rwa [SimpleGraph.Walk.length_reverse]

/-! ## The reading-match indicator and reading count -/

/-- The **start-reading-match indicator** `readMatch σ̃ σ u m`: `1` if `u` reads `m` at
the popular value `σ(m)`, ignoring the ball factor.  This is `prefixMatchKernel` without its
ball conjunct; it agrees with `prefixMatchKernel` when `m ∈ ballFinset t u`, which holds
for walks of length at most `ballRadius t`. -/
noncomputable def readMatch [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (u m : V) : ℕ :=
  if P.opinionAt t sigmaTilde u m = P.popularOpinion t sigmaTilde m then 1 else 0

/-- When `m ∈ ballFinset t u`, `prefixMatchKernel u m = readMatch u m`. -/
theorem prefixMatchKernel_eq_readMatch_of_mem [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) {u m : V}
    (hmem : m ∈ P.ballFinset t u) :
    P.prefixMatchKernel t sigmaTilde u m = P.readMatch t sigmaTilde u m := by
  unfold prefixMatchKernel readMatch
  simp only []
  by_cases hop : P.opinionAt t sigmaTilde u m = P.popularOpinion t sigmaTilde m
  · rw [ite_eq_left ⟨hop, hmem⟩, ite_eq_left hop]
  · rw [ite_eq_right (fun h => hop h.1), ite_eq_right hop]

/-- The **reversed reading count** `prefixReadingCount i m`: the number of
length-`(i-1)` walks from `m` whose endpoint `u` reads `m` at the popular value `σ(m)`.
It is the reversed prefix marginal without the ball factor; for middle indices
(`i - 1 ≤ ballRadius t`) the two are equal (`prefixVertexMatch_eq_readingCount`). -/
noncomputable def prefixReadingCount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m : V) : ℝ :=
  ∑ u : V, ((P.toGraph.finsetWalkLength (i - 1) m u).card : ℝ) *
    (P.readMatch t sigmaTilde u m : ℝ)

/-- **Reading count = reversed prefix marginal (for middle indices).**  When
`i - 1 ≤ ballRadius t`, every length-`(i-1)` walk from `m` to `u` puts
`m ∈ ballFinset t u` (`mem_ballFinset_of_walk_le_radius'`), so the ball factor of
`prefixMatchKernel` always holds and

  `prefixVertexMatch m = prefixReadingCount m`.

The proof combines the reversal identity with this ball membership. -/
theorem prefixVertexMatch_eq_readingCount [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m : V)
    (hir : i - 1 ≤ ballRadius t) :
    P.prefixVertexMatch t sigmaTilde i m =
      P.prefixReadingCount t sigmaTilde i m := by
  rw [P.prefixVertexMatch_eq_reversed t sigmaTilde i m]
  unfold prefixReadingCount
  refine Finset.sum_congr rfl fun u _ => ?_
  -- If there are no walks the term is 0 on both sides; otherwise one walk shows ball
  -- membership, and the kernel equals `readMatch`.
  by_cases hne : (P.toGraph.finsetWalkLength (i - 1) m u).Nonempty
  · obtain ⟨e, he⟩ := hne
    rw [SimpleGraph.mem_finsetWalkLength_iff] at he
    have hmem : m ∈ P.ballFinset t u :=
      P.mem_ballFinset_of_walk_le_radius' t e (by rw [he]; exact hir)
    rw [P.prefixMatchKernel_eq_readMatch_of_mem t sigmaTilde hmem]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    simp

/-! ## The suffix reading count -/

omit [Fintype S] [DecidableEq S] in
/-- A length-`(t-i)` walk `e : m' → w` with `t - i ≤ ballRadius t` puts
`m' ∈ ballFinset t w` (reverse it). -/
theorem suffix_mem_ballFinset (P : PoweringData V S) (t : ℕ)
    {m' w : V} (e : P.toGraph.Walk m' w) (he : e.length ≤ ballRadius t) :
    m' ∈ P.ballFinset t w :=
  P.mem_ballFinset_of_walk_le_radius' t e he

/-- The **suffix reading-match indicator**: `1` iff the endpoint `w` reads `m'` at
the popular value `σ(m')`, ignoring the ball factor. -/
noncomputable def suffixReadMatch [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w m' : V) : ℕ :=
  if P.opinionAt t sigmaTilde w m' = P.popularOpinion t sigmaTilde m' then 1 else 0

/-- `suffixMatchKernel` is `suffixReadMatch` gated by ball membership. -/
theorem suffixMatchKernel_eq_readMatch_of_mem [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) {w m' : V}
    (hmem : m' ∈ P.ballFinset t w) :
    P.suffixMatchKernel t sigmaTilde w m' = P.suffixReadMatch t sigmaTilde w m' := by
  unfold suffixMatchKernel suffixReadMatch
  simp only []
  by_cases hop : P.opinionAt t sigmaTilde w m' = P.popularOpinion t sigmaTilde m'
  · rw [ite_eq_left ⟨hop, hmem⟩, ite_eq_left hop]
  · rw [ite_eq_right (fun h => hop h.1), ite_eq_right hop]

/-- The **suffix reading count** `suffixReadingCount i m'`: the number of
length-`(t-i)` walks from `m'` (counted by endpoint `w`) whose endpoint `w` reads
`m'` at the popular value `σ(m')`. -/
noncomputable def suffixReadingCount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m' : V) : ℝ :=
  ∑ w : V, ((P.toGraph.finsetWalkLength (t - i) m' w).card : ℝ) *
    (P.suffixReadMatch t sigmaTilde w m' : ℝ)

/-- **Suffix reading count = suffix marginal (for middle indices).**  When
`t - i ≤ ballRadius t`, every length-`(t-i)` walk `m' → w` puts
`m' ∈ ballFinset t w`, so the ball factor is automatic and `suffixVertexMatch`
equals the suffix reading count. -/
theorem suffixVertexMatch_eq_readingCount [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m' : V)
    (hir : t - i ≤ ballRadius t) :
    P.suffixVertexMatch t sigmaTilde i m' =
      P.suffixReadingCount t sigmaTilde i m' := by
  unfold suffixVertexMatch suffixReadingCount
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hne : (P.toGraph.finsetWalkLength (t - i) m' w).Nonempty
  · obtain ⟨e, he⟩ := hne
    rw [SimpleGraph.mem_finsetWalkLength_iff] at he
    have hmem : m' ∈ P.ballFinset t w :=
      P.suffix_mem_ballFinset t e (by rw [he]; exact hir)
    rw [P.suffixMatchKernel_eq_readMatch_of_mem t sigmaTilde hmem]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    simp

/-! ## The reading count: total and maximum

`readCount k m a` is the number of length-`k` walks from `m` whose endpoint reads
`m` at the symbol `a`.  Two facts:

* **Total** `∑_a readCount k m a = dᵏ` (each walk reads `m` at exactly one symbol).
* **Maximum** `readCount (ballRadius t) m σ(m) ≥ d^{ballRadius t} / |Σ|`: the
  popular value `σ(m)` maximises `readCount (ballRadius t) m ·`, which is
  `popularCount`, and the `|Σ|` counts sum to `d^{ballRadius t}`.

The Eq. 9 bound combines these with the binomial ratio between length `i-1` and length
`ballRadius t`. -/

/-- The **reading count** `readCount k m a`: the number of length-`k` walks from
`m` (counted by endpoint `u`) whose endpoint `u` reads `m` at the symbol `a`. -/
noncomputable def readCount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) (a : S) : ℕ :=
  ∑ u : V, ((P.toGraph.finsetWalkLength k m u).filter
    (fun _ => P.opinionAt t sigmaTilde u m = a)).card

/-- **Ball-restricted reading count** (Dinur Def. 6.1: the opinion `~σ(u)_m` is defined
only when `m` lies in the `⌈t/2⌉`-ball of `u`).  As `readCount`, but the endpoint `u` counts
only when `m ∈ ballFinset t u`.  Outside the ball `opinionAt u m = Classical.arbitrary`
(see `PoweringData.opinionAt`), so the ball condition is part of the reading; it matches the
two `ballFinset` conjuncts of `hitByEdgeSL` (`PCP.Dinur.SelfLoop.WalkSpace`), where too the
reader is the walk endpoint `u` and the read vertex is the walk start `m`. -/
noncomputable def readCountSeated [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) (a : S) : ℕ :=
  ∑ u : V, ((P.toGraph.finsetWalkLength k m u).filter
    (fun _ => m ∈ P.ballFinset t u ∧ P.opinionAt t sigmaTilde u m = a)).card

omit [Fintype S] in
/-- **For `k ≤ ballRadius t` the ball restriction is vacuous:** `readCountSeated = readCount`.
Every length-`k` walk `m → u` with `k ≤ ballRadius t` puts `m ∈ ballFinset t u`
(`mem_ballFinset_of_walk_le_radius'`). -/
theorem readCountSeated_eq_readCount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) (a : S)
    (hk : k ≤ ballRadius t) :
    P.readCountSeated t sigmaTilde k m a = P.readCount t sigmaTilde k m a := by
  unfold readCountSeated readCount
  refine Finset.sum_congr rfl fun u _ => ?_
  refine congrArg Finset.card (Finset.filter_congr fun e he => ?_)
  rw [SimpleGraph.mem_finsetWalkLength_iff] at he
  have hmem : m ∈ P.ballFinset t u :=
    P.mem_ballFinset_of_walk_le_radius' t e (by rw [he]; exact hk)
  simp only [hmem, true_and]

omit [Fintype S] in
/-- `readCount (ballRadius t) m a` is exactly Dinur's `popularCount t σ̃ m a` (the
length-`ballRadius t` reading count of `m`). -/
theorem readCount_ballRadius_eq_popularCount [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (m : V) (a : S) :
    P.readCount t sigmaTilde (ballRadius t) m a = P.popularCount t sigmaTilde m a := by
  rfl

/-- **Total reading count `= dᵏ`.**  Each length-`k` walk from `m` reads `m` at
exactly one symbol, so partitioning the walks by the read value recovers
`∑_u #WL(k)(m,u) = dᵏ`. -/
theorem sum_readCount_eq_pow [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) :
    ∑ a : S, P.readCount t sigmaTilde k m a = P.d ^ k := by
  unfold readCount
  rw [Finset.sum_comm]
  rw [← P.sum_card_finsetWalkLength_eq_pow k m]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- ∑_a #(filter (read = a) WL) = #WL, since the read value partitions the walks.
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun w => P.opinionAt t sigmaTilde u m) (t := (Finset.univ : Finset S))
    (fun _ _ => Finset.mem_univ _)]

/-- **Argmax lower bound at `ballRadius t`.**  The popular value `σ(m)` maximises
`readCount (ballRadius t) m ·`, so its count is at least the average
`d^{ballRadius t} / |Σ|`:

  `d^{ballRadius t} ≤ |Σ| · readCount (ballRadius t) m σ(m)`.

Proof: `σ(m)` dominates every symbol's count (`popularCount_le_popularOpinion`),
and the `|Σ|` counts sum to `d^{ballRadius t}` (`sum_readCount_eq_pow`), so the max
is at least the average. -/
theorem pow_le_card_mul_readCount_popular [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (m : V) :
    P.d ^ (ballRadius t) ≤
      Fintype.card S *
        P.readCount t sigmaTilde (ballRadius t) m
          (P.popularOpinion t sigmaTilde m) := by
  set σm := P.popularOpinion t sigmaTilde m with hσm
  -- each `readCount a ≤ readCount σm` (the popular value dominates)
  have hdom : ∀ a : S, P.readCount t sigmaTilde (ballRadius t) m a ≤
      P.readCount t sigmaTilde (ballRadius t) m σm := by
    intro a
    rw [P.readCount_ballRadius_eq_popularCount t sigmaTilde m a,
      P.readCount_ballRadius_eq_popularCount t sigmaTilde m σm]
    exact P.popularCount_le_popularOpinion t sigmaTilde m a
  calc P.d ^ (ballRadius t)
      = ∑ a : S, P.readCount t sigmaTilde (ballRadius t) m a :=
        (P.sum_readCount_eq_pow t sigmaTilde (ballRadius t) m).symm
    _ ≤ ∑ _a : S, P.readCount t sigmaTilde (ballRadius t) m σm :=
        Finset.sum_le_sum fun a _ => hdom a
    _ = Fintype.card S * P.readCount t sigmaTilde (ballRadius t) m σm := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **The prefix reading count is a single reading count at length `i-1`.**
`prefixReadingCount i m = readCount (i-1) m σ(m)` (cast to `ℝ`): summing
`#WL(i-1)(m,u)·[read = σ(m)]` over `u` is the same as counting the `(i-1)`-walks
whose endpoint reads `m` at `σ(m)`. -/
theorem prefixReadingCount_eq_readCount [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m : V) :
    P.prefixReadingCount t sigmaTilde i m =
      (P.readCount t sigmaTilde (i - 1) m (P.popularOpinion t sigmaTilde m) : ℝ) := by
  unfold prefixReadingCount readCount readMatch
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  -- `#WL · [read = σ(m)] = #(filter (read = σ(m)) WL)`
  by_cases hop : P.opinionAt t sigmaTilde u m = P.popularOpinion t sigmaTilde m
  · rw [ite_eq_left hop, mul_one]
    congr 1
    rw [Finset.filter_true_of_mem (fun _ _ => hop)]
  · rw [ite_eq_right hop, mul_zero]
    rw [Finset.filter_false_of_mem (fun _ _ => hop), Finset.card_empty, Nat.cast_zero]

/-! ## The self-loop binomial ratio and the Eq. 9 lower bound

In Dinur's self-loop walk model (§6), a step of a length-`k` walk stays at its current
vertex with probability `1/d` and moves with probability `p = 1 - 1/d`, so the number of
moves is `Binomial(k, p)`-distributed.  The reading probability
`readProb k m a := readCount k m a / dᵏ` is then a mixture
`∑_j binomPMF k p j · q_j(a)` of the `j`-move reading probabilities `q_j(a)`.  Dinur's
Lemma 6.4 (`Binomial.lemma_6_4`) compares the binomial weights at the lengths `k₁ = i-1` and
`k₂ = ballRadius t` within a factor `τ` on the concentration window `|j - p·k| ≤ c·√k`,
which transfers to the reading probabilities:

  `readProb (i-1) m a ≥ τ · readProb (ballRadius t) m a`,

or, clearing the `dᵏ` denominators,

  `d^{ballRadius t} · readCount (i-1) m a ≥ τ · d^{i-1} · readCount (ballRadius t) m a`.

The mixture decomposition is a property of the walk on the graph with `d` self-loops per
vertex, not of the loopless `SimpleGraph` `toGraph` of `PoweringData` over which `readCount`
is defined.  So this ratio is the hypothesis `hbridge` of `eq9_prefix_bound_of_bridge`, and
the rest of the Eq. 9 argument (the maximum bound and arithmetic) is proved below. -/

/-- **Reading probability** `readProb k m a := readCount k m a / dᵏ`. -/
noncomputable def readProb [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) (a : S) : ℝ :=
  (P.readCount t sigmaTilde k m a : ℝ) / (P.d : ℝ) ^ k

/-- **Ball-restricted reading probability** `readProbSeated k m a := readCountSeated k m a / dᵏ`
(the reading of Dinur Def. 6.1), with the same normaliser `dᵏ` as `readProb`. -/
noncomputable def readProbSeated [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) (a : S) : ℝ :=
  (P.readCountSeated t sigmaTilde k m a : ℝ) / (P.d : ℝ) ^ k

omit [Fintype S] in
/-- The seated reading probability is nonnegative (a count over a positive power). -/
theorem readProbSeated_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (k : ℕ) (m : V)
    (a : S) :
    0 ≤ P.readProbSeated t sigmaTilde k m a := by
  unfold readProbSeated
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  positivity

omit [Fintype S] in
/-- The ball restriction is vacuous on `readProb` for `k ≤ ballRadius t`, by
`readCountSeated_eq_readCount`. -/
theorem readProbSeated_eq_readProb [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) (m : V) (a : S)
    (hk : k ≤ ballRadius t) :
    P.readProbSeated t sigmaTilde k m a = P.readProb t sigmaTilde k m a := by
  unfold readProbSeated readProb
  rw [P.readCountSeated_eq_readCount t sigmaTilde k m a hk]

/-- **The Eq. 9 prefix bound from the binomial ratio.**  Assume `i - 1 ≤ ballRadius t`,
`0 ≤ τ`, and the ratio bound `hbridge`: after normalising by `dᵏ`, the length-`(i-1)` reading
count of `m` at the popular value `σ(m)` is at least `τ` times the length-`ballRadius t`
count.  With the maximum bound `pow_le_card_mul_readCount_popular`
(`readCount (ballRadius t) m σ(m) ≥ d^{ballRadius t}/|Σ|`) and
`prefixVertexMatch = prefixReadingCount = readCount (i-1) m σ(m)`, this gives the per-vertex
Eq. 9 lower bound

  `(τ/|Σ|) · d^{i-1} ≤ prefixVertexMatch t σ̃ i m`,

with Dinur's constant `c0 = τ/|Σ|`. -/
theorem eq9_prefix_bound_of_bridge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m : V) (hd : 0 < P.d)
    (hir : i - 1 ≤ ballRadius t) {τ : ℝ} (hτ : 0 ≤ τ)
    (hbridge :
      (P.d : ℝ) ^ (ballRadius t) *
          (P.readCount t sigmaTilde (i - 1) m (P.popularOpinion t sigmaTilde m) : ℝ)
        ≥ τ * (P.d : ℝ) ^ (i - 1) *
          (P.readCount t sigmaTilde (ballRadius t) m
            (P.popularOpinion t sigmaTilde m) : ℝ)) :
    (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1) ≤
      P.prefixVertexMatch t sigmaTilde i m := by
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hdpowR : (0 : ℝ) < (P.d : ℝ) ^ (ballRadius t) := pow_pos hdR _
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  -- The prefix marginal is the length-`(i-1)` reading count at `σ(m)`.
  rw [P.prefixVertexMatch_eq_readingCount t sigmaTilde i m hir,
    P.prefixReadingCount_eq_readCount t sigmaTilde i m]
  set R1 := (P.readCount t sigmaTilde (i - 1) m (P.popularOpinion t sigmaTilde m) : ℝ)
    with hR1
  set R2 := (P.readCount t sigmaTilde (ballRadius t) m
      (P.popularOpinion t sigmaTilde m) : ℝ) with hR2
  -- Maximum bound: `d^{ballRadius t} ≤ |Σ| · R2`.
  have hargmax : (P.d : ℝ) ^ (ballRadius t) ≤ (Fintype.card S : ℝ) * R2 := by
    have := P.pow_le_card_mul_readCount_popular t sigmaTilde m
    rw [hR2]; exact_mod_cast this
  -- From `hbridge` and the maximum bound: `(τ/|Σ|)·d^{i-1} ≤ R1`.
  have hR2nn : 0 ≤ R2 := by rw [hR2]; positivity
  rw [ge_iff_le] at hbridge
  rw [div_mul_eq_mul_div, div_le_iff₀ hcardS]
  -- `τ·d^{i-1}·d^R ≤ τ·d^{i-1}·|Σ|·R2 ≤ |Σ|·d^R·R1`, then cancel `d^R`.
  have hchain : τ * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (ballRadius t)
      ≤ (Fintype.card S : ℝ) * ((P.d : ℝ) ^ (ballRadius t) * R1) := by
    calc τ * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (ballRadius t)
        ≤ τ * (P.d : ℝ) ^ (i - 1) * ((Fintype.card S : ℝ) * R2) := by
          apply mul_le_mul_of_nonneg_left hargmax
          exact mul_nonneg hτ (by positivity)
      _ = (Fintype.card S : ℝ) * (τ * (P.d : ℝ) ^ (i - 1) * R2) := by ring
      _ ≤ (Fintype.card S : ℝ) * ((P.d : ℝ) ^ (ballRadius t) * R1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hcardS)
          rw [mul_assoc] at hbridge ⊢; exact hbridge
  have hfinal : τ * (P.d : ℝ) ^ (i - 1) ≤ R1 * (Fintype.card S : ℝ) := by
    have h := hchain
    rw [show (Fintype.card S : ℝ) * ((P.d : ℝ) ^ (ballRadius t) * R1)
        = (P.d : ℝ) ^ (ballRadius t) * (R1 * (Fintype.card S : ℝ)) by ring] at h
    exact le_of_mul_le_mul_left (by linarith [h]) hdpowR
  exact hfinal

/-! ### The suffix Eq. 9 bound

The suffix reading count is already a count of walks from `m'`, so no reversal is needed:
`suffixReadingCount i m' = readCount (t-i) m' σ(m')`. -/

/-- `suffixReadingCount i m' = readCount (t-i) m' σ(m')` (cast to `ℝ`), proved as in the
prefix case from `#WL·[read=σ(m')] = #(filter (read=σ(m')) WL)`. -/
theorem suffixReadingCount_eq_readCount [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m' : V) :
    P.suffixReadingCount t sigmaTilde i m' =
      (P.readCount t sigmaTilde (t - i) m' (P.popularOpinion t sigmaTilde m') : ℝ) := by
  unfold suffixReadingCount readCount suffixReadMatch
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hop : P.opinionAt t sigmaTilde w m' = P.popularOpinion t sigmaTilde m'
  · rw [ite_eq_left hop, mul_one]
    congr 1
    rw [Finset.filter_true_of_mem (fun _ _ => hop)]
  · rw [ite_eq_right hop, mul_zero]
    rw [Finset.filter_false_of_mem (fun _ _ => hop), Finset.card_empty, Nat.cast_zero]

/-- **The Eq. 9 suffix bound from the binomial ratio.**  The analogue of
`eq9_prefix_bound_of_bridge` with length `t-i` in place of `i-1`: if `t - i ≤ ballRadius t`,
`0 ≤ τ` and the ratio bound `hbridge` holds at length `t-i`, then

  `(τ/|Σ|) · d^{t-i} ≤ suffixVertexMatch t σ̃ i m'`. -/
theorem eq9_suffix_bound_of_bridge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m' : V) (hd : 0 < P.d)
    (hir : t - i ≤ ballRadius t) {τ : ℝ} (hτ : 0 ≤ τ)
    (hbridge :
      (P.d : ℝ) ^ (ballRadius t) *
          (P.readCount t sigmaTilde (t - i) m' (P.popularOpinion t sigmaTilde m') : ℝ)
        ≥ τ * (P.d : ℝ) ^ (t - i) *
          (P.readCount t sigmaTilde (ballRadius t) m'
            (P.popularOpinion t sigmaTilde m') : ℝ)) :
    (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i) ≤
      P.suffixVertexMatch t sigmaTilde i m' := by
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hdpowR : (0 : ℝ) < (P.d : ℝ) ^ (ballRadius t) := pow_pos hdR _
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  rw [P.suffixVertexMatch_eq_readingCount t sigmaTilde i m' hir,
    P.suffixReadingCount_eq_readCount t sigmaTilde i m']
  set R1 := (P.readCount t sigmaTilde (t - i) m' (P.popularOpinion t sigmaTilde m') : ℝ)
    with hR1
  set R2 := (P.readCount t sigmaTilde (ballRadius t) m'
      (P.popularOpinion t sigmaTilde m') : ℝ) with hR2
  have hargmax : (P.d : ℝ) ^ (ballRadius t) ≤ (Fintype.card S : ℝ) * R2 := by
    have := P.pow_le_card_mul_readCount_popular t sigmaTilde m'
    rw [hR2]; exact_mod_cast this
  rw [ge_iff_le] at hbridge
  rw [div_mul_eq_mul_div, div_le_iff₀ hcardS]
  have hchain : τ * (P.d : ℝ) ^ (t - i) * (P.d : ℝ) ^ (ballRadius t)
      ≤ (Fintype.card S : ℝ) * ((P.d : ℝ) ^ (ballRadius t) * R1) := by
    calc τ * (P.d : ℝ) ^ (t - i) * (P.d : ℝ) ^ (ballRadius t)
        ≤ τ * (P.d : ℝ) ^ (t - i) * ((Fintype.card S : ℝ) * R2) := by
          apply mul_le_mul_of_nonneg_left hargmax
          exact mul_nonneg hτ (by positivity)
      _ = (Fintype.card S : ℝ) * (τ * (P.d : ℝ) ^ (t - i) * R2) := by ring
      _ ≤ (Fintype.card S : ℝ) * ((P.d : ℝ) ^ (ballRadius t) * R1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hcardS)
          rw [mul_assoc] at hbridge ⊢; exact hbridge
  have hfinal : τ * (P.d : ℝ) ^ (t - i) ≤ R1 * (Fintype.card S : ℝ) := by
    have h := hchain
    rw [show (Fintype.card S : ℝ) * ((P.d : ℝ) ^ (ballRadius t) * R1)
        = (P.d : ℝ) ^ (ballRadius t) * (R1 * (Fintype.card S : ℝ)) by ring] at h
    exact le_of_mul_le_mul_left (by linarith [h]) hdpowR
  exact hfinal

end PoweringData

/-! ## The binomial ratio from Lemma 6.4

In the self-loop walk model each reading probability is a binomial mixture over the number
`j` of moves:

  `readProb k m a = ∑_j binomPMF k p j · q m a j`,   `p = 1 - 1/d`,

with `q m a j ≥ 0` the `j`-move reading probability (a property of the self-loop graph,
not of the loopless `toGraph`).  On the concentration window `W` where `|j - p·k| ≤ c·√k`,
Lemma 6.4 gives the pointwise weight ratio `τ · binomPMF (ballRadius t) p j ≤
binomPMF (i-1) p j`.  If the mixture is supported on `W` (binomial concentration), the
mixture inequality `readProb (i-1) ≥ τ · readProb (ballRadius t)` follows termwise; that
step is `windowed_mixture_ratio`, and `bridge_ratio_of_mixture` combines it with
Lemma 6.4. -/

namespace Binomial

open scoped BigOperators

/-- **Windowed mixture ratio.**  Let `W : Finset ℕ`, `wn wm q : ℕ → ℝ` with `q ≥ 0` on `W`,
and suppose `τ · wm j ≤ wn j` for every `j ∈ W`.  Then

  `τ · (∑ j ∈ W, wm j · q j) ≤ ∑ j ∈ W, wn j · q j`.

This turns Lemma 6.4's pointwise binomial weight ratio on the concentration window into a
ratio between the two mixtures.  The proof is termwise monotonicity. -/
theorem windowed_mixture_ratio (W : Finset ℕ) (wn wm q : ℕ → ℝ) {τ : ℝ}
    (hq : ∀ j ∈ W, 0 ≤ q j)
    (hpt : ∀ j ∈ W, τ * wm j ≤ wn j) :
    τ * (∑ j ∈ W, wm j * q j) ≤ ∑ j ∈ W, wn j * q j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  -- `τ · (wm j · q j) = (τ · wm j) · q j ≤ wn j · q j`
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpt j hj) (hq j hj)

/-- **Pointwise form of Lemma 6.4.**  For `p ∈ (0,1)` and `c > 0` there are `τ ∈ (0,1)` and
`n₀` such that whenever `n₀ < n - √n ≤ m < n + √n`, every `k ≤ m` with
`|k - p·n| ≤ c·√n` satisfies `τ · binomPMF m p k ≤ binomPMF n p k`.  This is the pointwise
hypothesis of `windowed_mixture_ratio`.  The proof clears the positive denominator
`binomPMF m p k` in the lower bound of `lemma_6_4`. -/
theorem lemma_6_4_pointwise {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ} (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      ∀ (n m : ℕ),
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) →
        (m : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ k : ℕ, |(k : ℝ) - p * n| ≤ c * Real.sqrt n →
          k ≤ m →
          τ * binomPMF m p k ≤ binomPMF n p k := by
  obtain ⟨τ, hτ0, hτ1, n₀, hmain⟩ := lemma_6_4 hp0 hp1 hc
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro n m hn0 hwin1 hwin2 k hk hkm
  obtain ⟨hlo, _hhi⟩ := hmain n m hn0 hwin1 hwin2 k hk
  -- Clear the positive denominator in `τ ≤ binomPMF n p k / binomPMF m p k`.
  have hbm : 0 < binomPMF m p k := binomPMF_pos hp0 hp1 hkm
  rw [le_div_iff₀ hbm] at hlo
  linarith [hlo]

/-- **The binomial ratio for mixtures.**  For `p ∈ (0,1)`, `c > 0`, a window `W` and
`q ≥ 0` on `W`, there are `τ ∈ (0,1)` and `n₀` such that whenever
`n₀ < n - √n ≤ m < n + √n` and every `j ∈ W` satisfies `|j - p·n| ≤ c·√n` and `j ≤ m`,

  `τ · ∑ j ∈ W, binomPMF m p j · q j ≤ ∑ j ∈ W, binomPMF n p j · q j`.

Here `τ` is Lemma 6.4's constant: `lemma_6_4_pointwise` gives the ratio for each `j ∈ W`,
and `windowed_mixture_ratio` sums it.  Applied to reading probabilities that are such
mixtures (as in the self-loop walk model), this is the hypothesis `hbridge` of the Eq. 9
lemmas. -/
theorem bridge_ratio_of_mixture {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ}
    (hc : 0 < c) (W : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ j ∈ W, 0 ≤ q j) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      ∀ (n m : ℕ),
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) →
        (m : ℝ) < (n : ℝ) + Real.sqrt n →
        (∀ j ∈ W, |(j : ℝ) - p * n| ≤ c * Real.sqrt n ∧ j ≤ m) →
          τ * (∑ j ∈ W, binomPMF m p j * q j) ≤ ∑ j ∈ W, binomPMF n p j * q j := by
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := lemma_6_4_pointwise hp0 hp1 hc
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro n m hn0 hwin1 hwin2 hwin
  refine windowed_mixture_ratio W (fun j => binomPMF n p j) (fun j => binomPMF m p j)
    q hq ?_
  intro j hj
  obtain ⟨hjwin, hjm⟩ := hwin j hj
  exact hpt n m hn0 hwin1 hwin2 j hjwin hjm

end Binomial

end
end PCP.Dinur
