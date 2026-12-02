import PCP.Dinur.SelfLoop.FirstMomentSplit
import PCP.Dinur.Powering.WalkMeasure

/-!
# The self-looped ("lazy") walk sample space (Eq (9)–(10))

This module builds the per-walk self-looped sample space. It is the Equation (9)–(10)
representation of a length-`t` self-looped walk (Dinur §6.1): mark one self-loop per
vertex; a length-`t` self-looped walk is

  (a stay/move pattern `pat : Fin t → Bool`, `true` = "stay" = use the marked loop)
  × (a loopless walk on the `k = #{move-steps}` moves).

Since mathlib's `SimpleGraph.Walk` is loopless, a walk cannot repeat a vertex in
consecutive steps; we therefore represent a self-looped walk as a pair

  `⟨pat, ⟨u, v, e⟩⟩` with `e : Walk u v` a loopless walk whose length is the move count,

and reconstruct the full self-looped vertex trajectory by `getVertSL`: the vertex at
step `j` is `e.getVert (#move-steps among the first j positions)`.

## Main definitions and results

* `SelfLoopWalkIndex` / `selfLoopWalkSpace`: the Eq (9)–(10) index finset (a `sigma` of
  the pattern `pat` over the `walkSpace`-style triple, with the move-count length match).
* `patMoveCount`, `movePrefixCount`, `getVertSL`: the move counts and the reconstructed
  self-looped trajectory.
* `lazyWalkWeight`: the probability of a self-looped `t`-walk under the uniform self-looped
  walk (Eq (9)–(10)): uniform start `1/|V|` × per-step stay (`1/d`) or specific move
  (`(1−1/d)/d`), i.e. `(1/|V|)(1/d)^t·lazyMoveProb^(patMoveCount)`. It is nonnegative, and
  `∑_w lazyWalkWeight w = 1` is `sum_lazyWalkWeight_eq_one` in `PCP.Dinur.SelfLoop.Split`.
* `hitByEdgeSL` (the analogue of `hitByEdge`, reading `getVertSL`) and its decidability.
* `lazyNcount`: the per-walk Definition-6.1 hit count `#{i∈I : walk hit at i}`, so that
  `lazyNcount² = ∑_{i,j} 1_hit·1_hit` has the pairwise structure of the second moment
  (unlike the single-edge indicator `lazyEdgeN` of `PCP.Dinur.SelfLoop.FirstMomentSplit`).
* `lazyZcountSL`: the bare-`Z` per-walk count (dropping the opinion-match and ball-membership
  conjuncts of `hitByEdgeSL`), and `selfLoop_N_le_Z`, the pointwise bound
  `lazyNcount ≤ lazyZcountSL` (Dinur's `N ≤ Z`: removing conjuncts only adds hits).
* `selfLoop_Nsq_le_Zsq`: `∑ w·N² ≤ ∑ w·Z²` for nonnegative weights.
* `selfLoop_walkRejects_of_Ncount_pos`: a self-looped walk with `lazyNcount > 0` rejects the
  powered constraint on its endpoints.
* `σ`-generic (`On`) versions of the hit predicates and counts, for an explicit decoder `σ`.

The counting identities relating these per-walk quantities to the edge-indexed lazy moments
are in `PCP.Dinur.SelfLoop.Split`.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## (1) The Eq (9)–(10) index type and its finite sample space -/

/-- **A self-looped `t`-walk in the Eq (9)–(10) representation.**
A stay/move pattern `pat : Fin t → Bool` (`true` = "stay" = use the marked self-loop)
together with a loopless walk `moves : Walk u v` on the move steps, whose length
is the number of move steps `#{s : pat s = false}`. The full self-looped trajectory is
reconstructed by `getVertSL`. -/
structure SelfLoopWalkIndex (P : PoweringData V S) (t : ℕ) where
  /-- The stay/move pattern: `true` at step `s` means "stay" (use the marked self-loop). -/
  pat : Fin t → Bool
  /-- The start vertex of the loopless move-walk. -/
  u : V
  /-- The end vertex of the loopless move-walk. -/
  v : V
  /-- The loopless walk on the move steps. -/
  moves : P.toGraph.Walk u v

/-- **The number of move steps** in a stay/move pattern `pat`. -/
def patMoveCount {t : ℕ} (pat : Fin t → Bool) : ℕ :=
  (Finset.univ.filter (fun s => pat s = false)).card

noncomputable instance (P : PoweringData V S) (t : ℕ) :
    DecidableEq (SelfLoopWalkIndex P t) :=
  Classical.decEq _

/-- **The finite self-looped walk sample space** (the Eq (9)–(10) index finset). Built
as a `sigma` of the pattern `pat : Fin t → Bool` over the loopless `walkSpace`-style triple
`⟨u, v, moves⟩` with `moves` of length `patMoveCount pat`: the self-looped walk decomposes
into (where the moves are) × (the loopless walk on the moves). -/
noncomputable def selfLoopWalkSpace (P : PoweringData V S) (t : ℕ) :
    Finset (SelfLoopWalkIndex P t) :=
  (Finset.univ : Finset (Fin t → Bool)).sigma (fun pat =>
    (Finset.univ : Finset V).sigma fun u =>
      (Finset.univ : Finset V).sigma fun v =>
        P.toGraph.finsetWalkLength (patMoveCount pat) u v)
    |>.image (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩)

omit [Fintype S] [DecidableEq S] in
/-- A self-looped walk index is in the sample space iff its move-walk has the move-count
length (the only membership constraint). -/
theorem mem_selfLoopWalkSpace {P : PoweringData V S} {t : ℕ}
    {w : SelfLoopWalkIndex P t} :
    w ∈ P.selfLoopWalkSpace t ↔ w.moves.length = patMoveCount w.pat := by
  classical
  constructor
  · intro hw
    simp only [selfLoopWalkSpace, Finset.mem_image] at hw
    obtain ⟨x, hx, hxe⟩ := hw
    subst hxe
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hx
    exact SimpleGraph.mem_finsetWalkLength_iff.mp hx
  · intro hlen
    simp only [selfLoopWalkSpace, Finset.mem_image]
    refine ⟨⟨w.pat, w.u, w.v, w.moves⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
    exact SimpleGraph.mem_finsetWalkLength_iff.mpr hlen

/-! ## (2) Reconstruction of the self-looped trajectory `getVertSL` -/

/-- **The move-count among the first `j` positions** of a pattern: the number of move
("`false`") steps strictly before position `j`.  This is the loopless-walk index that the
self-looped trajectory has reached after `j` self-looped steps. -/
def movePrefixCount {t : ℕ} (pat : Fin t → Bool) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin t => (s : ℕ) < j ∧ pat s = false)).card

/-- **The reconstructed self-looped vertex trajectory.** The vertex at self-looped step
`j` is the loopless move-walk's vertex after `movePrefixCount pat j` moves: stay
steps do not advance the loopless index, move steps do (the self-looped walk is the
loopless move-walk interleaved with stays at the marked loop). -/
noncomputable def getVertSL (P : PoweringData V S) (t : ℕ)
    (w : SelfLoopWalkIndex P t) (j : ℕ) : V :=
  w.moves.getVert (movePrefixCount w.pat j)

/-! ## (3) The binomial-mixture weight `lazyWalkWeight` (Eq (9)–(10)) -/

/-- **The self-looped walk weight** (Dinur Eq (9)–(10)): the probability of the walk under
the uniform self-looped `t`-walk. A uniformly random start vertex (`1/|V|`), then at each of
the `t` steps the walk either stays at the marked self-loop (probability `1/d`) or moves along
a specific one of the `d` darts of the loopless graph at its current vertex (probability
`(1−1/d)/d = lazyMoveProb/d` each). A walk with `k = patMoveCount pat` move steps therefore has
probability

  `(1/|V|) · (1/d)^(t−k) · (lazyMoveProb/d)^k = (1/|V|) · (1/d)^t · lazyMoveProb^k`.

This is a probability measure: `∑_w lazyWalkWeight w = 1` (`sum_lazyWalkWeight_eq_one` in
`PCP.Dinur.SelfLoop.Split`; the free start-vertex sum `∑_u` and the free move-walk endpoint
sum `∑_v` recover the `d`-power column/row counts, and the pattern sum
`∑_pat (lazyMoveProb·d)^k = d^t` cancels the `(1/d)^t`). In the moment identities the
`(1/|V|)·(1/d)^t` prefactor is compared with `|walkSpace t| = |V|·d^t`. -/
noncomputable def lazyWalkWeight (P : PoweringData V S) (t : ℕ)
    (w : SelfLoopWalkIndex P t) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * (1 / (P.d : ℝ)) ^ t *
    P.lazyMoveProb ^ (patMoveCount w.pat)

omit [Fintype S] [DecidableEq S] in
/-- **The self-looped walk weight is nonnegative**: it is a product of
the nonnegative `1/|V|`, the nonnegative `(1/d)^t`, and `lazyMoveProb^k ≥ 0` (since
`0 ≤ lazyMoveProb`). -/
theorem lazyWalkWeight_nonneg (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) (w : SelfLoopWalkIndex P t) :
    0 ≤ P.lazyWalkWeight t w := by
  unfold lazyWalkWeight
  have hp0 : 0 ≤ P.lazyMoveProb := P.lazyMoveProb_nonneg hd
  positivity

/-! ## (4) The per-walk Definition-6.1 hit indicator `hitByEdgeSL` -/

/-- **The self-looped per-edge hit predicate** (Dinur Definition 6.1), the analogue of
`hitByEdge` reading the reconstructed self-looped trajectory `getVertSL` and using the
self-looped walk's endpoints `w.u`/`w.v` as `v₀`/`v_t`.

A self-looped walk `w` is hit by its `i`-th edge iff:
1. the `i`-th step `(getVertSL (i-1), getVertSL i)` is a `G`-edge whose base relation rejects
   `σ = popularOpinion` (the edge is in `F`); and
2. the endpoints' opinions read the plurality values on this edge; and
3. the two middle vertices are seated in the respective endpoints' `⌈t/2⌉`-balls. -/
def hitByEdgeSL [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) : Prop :=
  let σ := P.popularOpinion t sigmaTilde
  P.toGraph.Adj (P.getVertSL t w (i - 1)) (P.getVertSL t w i) ∧
  (σ (P.getVertSL t w (i - 1)), σ (P.getVertSL t w i)) ∉
      P.rel (P.getVertSL t w (i - 1)) (P.getVertSL t w i) ∧
  P.opinionAt t sigmaTilde w.u (P.getVertSL t w (i - 1)) = σ (P.getVertSL t w (i - 1)) ∧
  P.opinionAt t sigmaTilde w.v (P.getVertSL t w i) = σ (P.getVertSL t w i) ∧
  P.getVertSL t w (i - 1) ∈ P.ballFinset t w.u ∧
  P.getVertSL t w i ∈ P.ballFinset t w.v

noncomputable instance [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    Decidable (P.hitByEdgeSL t sigmaTilde w i) := by
  unfold hitByEdgeSL; infer_instance

/-- **The `σ`-generic self-looped per-edge hit predicate.** Same shape as `hitByEdgeSL`,
but taking the decoded assignment `σ` as an explicit parameter instead of the loopless
plurality `popularOpinion`. -/
def hitByEdgeSLOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) : Prop :=
  P.toGraph.Adj (P.getVertSL t w (i - 1)) (P.getVertSL t w i) ∧
  (σ (P.getVertSL t w (i - 1)), σ (P.getVertSL t w i)) ∉
      P.rel (P.getVertSL t w (i - 1)) (P.getVertSL t w i) ∧
  P.opinionAt t sigmaTilde w.u (P.getVertSL t w (i - 1)) = σ (P.getVertSL t w (i - 1)) ∧
  P.opinionAt t sigmaTilde w.v (P.getVertSL t w i) = σ (P.getVertSL t w i) ∧
  P.getVertSL t w (i - 1) ∈ P.ballFinset t w.u ∧
  P.getVertSL t w i ∈ P.ballFinset t w.v

noncomputable instance [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    Decidable (P.hitByEdgeSLOn t sigmaTilde σ w i) := by
  unfold hitByEdgeSLOn; infer_instance

/-- `hitByEdgeSL` is `hitByEdgeSLOn` at the decoder `popularOpinion`. -/
theorem hitByEdgeSL_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.hitByEdgeSL t sigmaTilde w i ↔
      P.hitByEdgeSLOn t sigmaTilde (P.popularOpinion t sigmaTilde) w i := Iff.rfl

/-- **The bare-`Z` self-looped per-edge hit predicate.** Just `[Adj ∧ rel-reject]`: the
`F`-membership of the `i`-th self-looped edge. Ball-free and opinion-free, like the loopless
bare-`Z` indicators `Zi` and `ZiKernel`. Every `hitByEdgeSL` hit is a `ZhitByEdgeSL` hit
(Dinur's `N ≤ Z`), since `hitByEdgeSL` only adds conjuncts to these two. -/
def ZhitByEdgeSL [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) : Prop :=
  let σ := P.popularOpinion t sigmaTilde
  P.toGraph.Adj (P.getVertSL t w (i - 1)) (P.getVertSL t w i) ∧
  (σ (P.getVertSL t w (i - 1)), σ (P.getVertSL t w i)) ∉
      P.rel (P.getVertSL t w (i - 1)) (P.getVertSL t w i)

noncomputable instance [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    Decidable (P.ZhitByEdgeSL t sigmaTilde w i) := by
  unfold ZhitByEdgeSL; infer_instance

/-- **The `σ`-generic bare-`Z` self-looped per-edge hit predicate.** Same shape as
`ZhitByEdgeSL`, parameterized by an explicit decoder `σ`. -/
def ZhitByEdgeSLOn (P : PoweringData V S) (t : ℕ) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) : Prop :=
  P.toGraph.Adj (P.getVertSL t w (i - 1)) (P.getVertSL t w i) ∧
  (σ (P.getVertSL t w (i - 1)), σ (P.getVertSL t w i)) ∉
      P.rel (P.getVertSL t w (i - 1)) (P.getVertSL t w i)

noncomputable instance (P : PoweringData V S) (t : ℕ) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    Decidable (P.ZhitByEdgeSLOn t σ w i) := by
  unfold ZhitByEdgeSLOn; infer_instance

/-- `ZhitByEdgeSL` is `ZhitByEdgeSLOn` at the decoder `popularOpinion`. -/
theorem ZhitByEdgeSL_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.ZhitByEdgeSL t sigmaTilde w i ↔
      P.ZhitByEdgeSLOn t (P.popularOpinion t sigmaTilde) w i := Iff.rfl

/-- **A self-looped hit is a `Z`-hit** (Dinur's `N ≤ Z`, pointwise per edge): every
conjunct of `ZhitByEdgeSL` is a conjunct of `hitByEdgeSL`, so dropping the opinion-match and
ball-membership conditions only adds hits. -/
theorem hitByEdgeSL_imp_ZhitByEdgeSL [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) (h : P.hitByEdgeSL t sigmaTilde w i) :
    P.ZhitByEdgeSL t sigmaTilde w i := by
  obtain ⟨hAdj, hrel, _, _, _, _⟩ := h
  exact ⟨hAdj, hrel⟩

omit [Fintype S] [DecidableEq S] in
/-- **The `σ`-generic version of `hitByEdgeSL_imp_ZhitByEdgeSL`**, with the same proof at
the explicit decoder `σ`. -/
theorem hitByEdgeSLOn_imp_ZhitByEdgeSLOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) (h : P.hitByEdgeSLOn t sigmaTilde σ w i) :
    P.ZhitByEdgeSLOn t σ w i := by
  obtain ⟨hAdj, hrel, _, _, _, _⟩ := h
  exact ⟨hAdj, hrel⟩

/-! ## (5) The per-walk hit counts `lazyNcount`, `lazyZcountSL` and `N ≤ Z` -/

/-- **The per-walk self-looped indicator `Nᵢ`** at middle-window position `i`. -/
noncomputable def lazyNi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) : ℝ :=
  if P.hitByEdgeSL t sigmaTilde w i then (1 : ℝ) else 0

/-- **The `σ`-generic per-walk self-looped indicator.** Same shape as `lazyNi`, built from
`hitByEdgeSLOn σ`. -/
noncomputable def lazyNiOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) : ℝ :=
  if P.hitByEdgeSLOn t sigmaTilde σ w i then (1 : ℝ) else 0

/-- `lazyNi` is `lazyNiOn` at the decoder `popularOpinion`. -/
theorem lazyNi_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.lazyNi t sigmaTilde w i =
      P.lazyNiOn t sigmaTilde (P.popularOpinion t sigmaTilde) w i := by
  unfold lazyNi lazyNiOn
  simp only [hitByEdgeSL_eq_on]

/-- **The per-walk Definition-6.1 hit count** `N(w) = #{i∈I : w hit at i}`. Because this is a
per-walk count, `lazyNcount² = ∑_{i,j} 1_hit·1_hit` has the pairwise structure of the second
moment `lazy_expectNcountSq`, which the single-edge indicator `lazyEdgeN` does not. -/
noncomputable def lazyNcount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) : ℝ :=
  ∑ i ∈ middleWindow t, P.lazyNi t sigmaTilde w i

/-- **The `σ`-generic per-walk hit count.** Same shape as `lazyNcount`, summing
`lazyNiOn σ`. -/
noncomputable def lazyNcountOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) : ℝ :=
  ∑ i ∈ middleWindow t, P.lazyNiOn t sigmaTilde σ w i

/-- `lazyNcount` is `lazyNcountOn` at the decoder `popularOpinion`. -/
theorem lazyNcount_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) :
    P.lazyNcount t sigmaTilde w =
      P.lazyNcountOn t sigmaTilde (P.popularOpinion t sigmaTilde) w := by
  unfold lazyNcount lazyNcountOn
  exact Finset.sum_congr rfl fun i _ => P.lazyNi_eq_on t sigmaTilde w i

/-- **The per-walk bare-`Z` indicator `Zᵢ`** at middle-window position `i`. -/
noncomputable def lazyZi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) : ℝ :=
  if P.ZhitByEdgeSL t sigmaTilde w i then (1 : ℝ) else 0

/-- **The `σ`-generic per-walk bare-`Z` indicator.** Same shape as `lazyZi`, built from
`ZhitByEdgeSLOn σ`. -/
noncomputable def lazyZiOn [Nonempty S] (P : PoweringData V S) (t : ℕ) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) : ℝ :=
  if P.ZhitByEdgeSLOn t σ w i then (1 : ℝ) else 0

/-- `lazyZi` is `lazyZiOn` at the decoder `popularOpinion`. -/
theorem lazyZi_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.lazyZi t sigmaTilde w i = P.lazyZiOn t (P.popularOpinion t sigmaTilde) w i := by
  unfold lazyZi lazyZiOn
  simp only [ZhitByEdgeSL_eq_on]

/-- **The per-walk bare-`Z` count** `Z(w) = #{i∈I : w Z-hit at i}`. -/
noncomputable def lazyZcountSL [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) : ℝ :=
  ∑ i ∈ middleWindow t, P.lazyZi t sigmaTilde w i

/-- **The `σ`-generic per-walk bare-`Z` count.** Same shape as `lazyZcountSL`, summing
`lazyZiOn σ`. -/
noncomputable def lazyZcountSLOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (σ : Assignment V S) (w : SelfLoopWalkIndex P t) : ℝ :=
  ∑ i ∈ middleWindow t, P.lazyZiOn t σ w i

/-- `lazyZcountSL` is `lazyZcountSLOn` at the decoder `popularOpinion`. -/
theorem lazyZcountSL_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) :
    P.lazyZcountSL t sigmaTilde w =
      P.lazyZcountSLOn t (P.popularOpinion t sigmaTilde) w := by
  unfold lazyZcountSL lazyZcountSLOn
  exact Finset.sum_congr rfl fun i _ => P.lazyZi_eq_on t sigmaTilde w i

/-- `lazyNcount` is nonnegative (a sum of `{0,1}` indicators). -/
theorem lazyNcount_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) :
    0 ≤ P.lazyNcount t sigmaTilde w := by
  unfold lazyNcount lazyNi
  refine Finset.sum_nonneg fun i _ => ?_
  split <;> norm_num

/-- **Per-index `Nᵢ ≤ Zᵢ`.**  At each position the self-looped hit indicator is dominated by
the bare-`Z` indicator, since a hit implies a `Z`-hit (`hitByEdgeSL_imp_ZhitByEdgeSL`). -/
theorem lazyNi_le_lazyZi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.lazyNi t sigmaTilde w i ≤ P.lazyZi t sigmaTilde w i := by
  unfold lazyNi lazyZi
  by_cases h : P.hitByEdgeSL t sigmaTilde w i
  · rw [ite_eq_left h, ite_eq_left (P.hitByEdgeSL_imp_ZhitByEdgeSL t sigmaTilde w i h)]
  · rw [ite_eq_right h]
    split <;> norm_num

omit [Fintype S] in
/-- **The `σ`-generic per-index `Nᵢ ≤ Zᵢ`.** Same proof as `lazyNi_le_lazyZi`, at the
explicit decoder `σ`. -/
theorem lazyNiOn_le_lazyZiOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (i : ℕ) :
    P.lazyNiOn t sigmaTilde σ w i ≤ P.lazyZiOn t σ w i := by
  unfold lazyNiOn lazyZiOn
  by_cases h : P.hitByEdgeSLOn t sigmaTilde σ w i
  · rw [ite_eq_left h, ite_eq_left (P.hitByEdgeSLOn_imp_ZhitByEdgeSLOn t sigmaTilde σ w i h)]
  · rw [ite_eq_right h]
    split <;> norm_num

/-- **The pointwise bound `N ≤ Z`** (Dinur §6.2). Summing `lazyNi_le_lazyZi` over the middle
window: the per-walk hit count is dominated by the per-walk bare-`Z` count. This gives
`∑ w·N² ≤ ∑ w·Z²` (`selfLoop_Nsq_le_Zsq`). -/
theorem selfLoop_N_le_Z [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) :
    P.lazyNcount t sigmaTilde w ≤ P.lazyZcountSL t sigmaTilde w := by
  unfold lazyNcount lazyZcountSL
  refine Finset.sum_le_sum fun i _ => ?_
  exact P.lazyNi_le_lazyZi t sigmaTilde w i

omit [Fintype S] in
/-- **The `σ`-generic `selfLoop_N_le_Z`**, with the same proof at the explicit decoder
`σ`. -/
theorem selfLoop_N_le_ZOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) :
    P.lazyNcountOn t sigmaTilde σ w ≤ P.lazyZcountSLOn t σ w := by
  unfold lazyNcountOn lazyZcountSLOn
  refine Finset.sum_le_sum fun i _ => ?_
  exact P.lazyNiOn_le_lazyZiOn t sigmaTilde σ w i

/-- `lazyZcountSL` is nonnegative (a sum of `{0,1}` indicators). -/
theorem lazyZcountSL_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) :
    0 ≤ P.lazyZcountSL t sigmaTilde w := by
  unfold lazyZcountSL lazyZi
  refine Finset.sum_nonneg fun i _ => ?_
  split <;> norm_num

/-! ## (6) The squared domination `∑ w·N² ≤ ∑ w·Z²`

With nonnegative weights and `0 ≤ N ≤ Z` pointwise, the weighted second moment of `N` is
dominated by that of `Z` (Dinur, proof of Lemma 6.3). The identification of `∑ w·Z²` with
the edge-indexed lazy second moment is `selfLoop_avg_Zsq_eq_of` in
`PCP.Dinur.SelfLoop.Split`. -/

/-- **The squared `N ≤ Z` domination under nonnegative weights.** For any nonnegative
weighting of the self-looped sample space, `∑ w·N² ≤ ∑ w·Z²`. Proved pointwise from
`selfLoop_N_le_Z` (`0 ≤ N ≤ Z`) and `pow_le_pow_left`, then `Finset.sum_le_sum` with the
weights `≥ 0`. -/
theorem selfLoop_Nsq_le_Zsq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (weight : SelfLoopWalkIndex P t → ℝ)
    (hw : ∀ w ∈ P.selfLoopWalkSpace t, 0 ≤ weight w) :
    (∑ w ∈ P.selfLoopWalkSpace t, weight w * P.lazyNcount t sigmaTilde w ^ 2) ≤
      (∑ w ∈ P.selfLoopWalkSpace t, weight w * P.lazyZcountSL t sigmaTilde w ^ 2) := by
  refine Finset.sum_le_sum fun w hw' => ?_
  have hN0 : 0 ≤ P.lazyNcount t sigmaTilde w := P.lazyNcount_nonneg t sigmaTilde w
  have hNZ : P.lazyNcount t sigmaTilde w ≤ P.lazyZcountSL t sigmaTilde w :=
    P.selfLoop_N_le_Z t sigmaTilde w
  have hsq : P.lazyNcount t sigmaTilde w ^ 2 ≤ P.lazyZcountSL t sigmaTilde w ^ 2 :=
    pow_le_pow_left₀ hN0 hNZ 2
  exact mul_le_mul_of_nonneg_left hsq (hw w hw')

/-! ## (7) The per-walk rejection bound (self-looped `walkRejects_of_Ncount_pos`)

A self-looped walk with `lazyNcount > 0` rejects the loopless powered constraint
`walkEdgeRel` on its own endpoints `(w.u, w.v)`. The proof of the loopless
`walkRejects_of_Ncount_pos` does not use the walk model: it reduces to
`walkEdgeRel_rejects`, which depends only on the endpoints and the seat indices of the two
hit middle vertices, never on the loopless `Walk` structure between them. The same proof
works with `getVertSL` in place of `getVert`.

This file proves only the per-walk statement. The measure-level version is in
`PCP.Dinur.SelfLoop.PowerUnsat`, and the finite uniform `ConstraintGraph` realization is
`PoweringData.selfLoopPower` in `PCP.Dinur.SelfLoop.FinitePower`. -/

/-- **The self-looped walk rejects** the loopless powered constraint `walkEdgeRel` on its own
endpoints `(w.u, w.v)`. This is the same constraint relation as the loopless `walkRejects`
(it depends only on endpoints), evaluated at the self-looped walk's endpoints. -/
def selfLoopWalkRejects [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (w : SelfLoopWalkIndex P t) : Prop :=
  (sigmaTilde w.u, sigmaTilde w.v) ∉ P.walkEdgeRel t w.u w.v

/-- `lazyNcount > 0` iff the self-looped walk is hit by some middle-window edge (the
analogue of `Ncount_pos_iff`). -/
theorem lazyNcount_pos_iff [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w : SelfLoopWalkIndex P t) :
    0 < P.lazyNcount t sigmaTilde w ↔
      ∃ i ∈ middleWindow t, P.hitByEdgeSL t sigmaTilde w i := by
  unfold lazyNcount lazyNi
  constructor
  · intro hpos
    by_contra hcon
    push Not at hcon
    have : ∀ i ∈ middleWindow t,
        (if P.hitByEdgeSL t sigmaTilde w i then (1 : ℝ) else 0) = 0 := by
      intro i hi
      rw [ite_eq_right (hcon i hi)]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨i, hi, hhit⟩
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, hi, ?_⟩
    · split <;> norm_num
    · rw [ite_eq_left hhit]; norm_num

/-- **Per-walk rejection bound.** A self-looped walk with `lazyNcount > 0` rejects the
loopless powered constraint on its endpoints. The proof is that of the loopless
`walkRejects_of_Ncount_pos`: the hit carries the two ball memberships, `seat_surjOn_ball`
(under `ballFinset_card_le_sum_pow`) turns them into seat indices, and
`walkEdgeRel_rejects` (the core of `hitByEdge_walkRejects_of_seatExists`) rejects. -/
theorem selfLoop_walkRejects_of_Ncount_pos [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w : SelfLoopWalkIndex P t)
    (hN : 0 < P.lazyNcount t sigmaTilde w) :
    P.selfLoopWalkRejects t sigmaTilde w := by
  obtain ⟨i, _, hhit⟩ := (P.lazyNcount_pos_iff t sigmaTilde w).mp hN
  obtain ⟨hadj, hrelrej, hopU, hopV, hmemU, hmemV⟩ := hhit
  set σ := P.popularOpinion t sigmaTilde with hσ
  -- ball-capacity bounds and the seat indices of the two hit vertices.
  have hcapU : (P.ballFinset t w.u).card ≤ P.ballCap t :=
    P.ballFinset_card_le_sum_pow t w.u
  have hcapV : (P.ballFinset t w.v).card ≤ P.ballCap t :=
    P.ballFinset_card_le_sum_pow t w.v
  have hexU : ∃ k : Fin (P.ballCap t), P.seat t w.u k = P.getVertSL t w (i - 1) :=
    P.seat_surjOn_ball t w.u hcapU hmemU
  have hexV : ∃ k : Fin (P.ballCap t), P.seat t w.v k = P.getVertSL t w i :=
    P.seat_surjOn_ball t w.v hcapV hmemV
  set i' := hexU.choose with hi'
  have hseatU : P.seat t w.u i' = P.getVertSL t w (i - 1) := hexU.choose_spec
  set j' := hexV.choose with hj'
  have hseatV : P.seat t w.v j' = P.getVertSL t w i := hexV.choose_spec
  -- `opinionAt` reads exactly the chosen seat values; pin them to `σ`.
  have haU : sigmaTilde w.u i' = P.opinionAt t sigmaTilde w.u (P.getVertSL t w (i - 1)) := by
    unfold opinionAt; rw [dite_eq_left hexU]
  have haV : sigmaTilde w.v j' = P.opinionAt t sigmaTilde w.v (P.getVertSL t w i) := by
    unfold opinionAt; rw [dite_eq_left hexV]
  have hai : sigmaTilde w.u i' = σ (P.getVertSL t w (i - 1)) := by rw [haU, hopU]
  have hbj : sigmaTilde w.v j' = σ (P.getVertSL t w i) := by rw [haV, hopV]
  -- ball memberships from the seats (for `walkEdgeRel_rejects`).
  have hxmem : P.getVertSL t w (i - 1) ∈ P.ballFinset t w.u ∪ P.ballFinset t w.v :=
    Finset.mem_union_left _ (hseatU ▸ P.seat_mem_ballFinset t w.u i')
  have hymem : P.getVertSL t w i ∈ P.ballFinset t w.u ∪ P.ballFinset t w.v :=
    Finset.mem_union_right _ (hseatV ▸ P.seat_mem_ballFinset t w.v j')
  refine P.walkEdgeRel_rejects t w.u w.v (sigmaTilde w.u) (sigmaTilde w.v)
    (P.getVertSL t w (i - 1)) (P.getVertSL t w i) i' j' hseatU hseatV hxmem hymem hadj ?_
  rw [hai, hbj]
  exact hrelrej

end PoweringData

end
end PCP.Dinur
