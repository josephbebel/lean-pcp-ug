import PCP.Dinur.SelfLoop.Powering
import PCP.Dinur.Amplification.FirstMomentClosure
import PCP.Dinur.SelfLoop.WalkMeasure

/-!
# The lazy/self-looped first moment `E_lazy[N] ≥ c₁√t·ρ`

This module proves the first-moment bound of §6.1 of I. Dinur, *The PCP theorem by gap
amplification* (Lemma 6.2 with Eq. (8)–(10)), for the walk with self-loops (the "lazy"
walk), using the binomial mixture over marked self-loops of Equations (9)–(10).

## Definition of the lazy first moment

For the loopless walk, `FirstMomentFactorization.expectNi_eq_edgeWeighted` writes the
per-index first moment as

  `E[Nᵢ] = (∑_m ∑_{m'} #WL1(m,m')·ZiKernel m m'·prefixVertexMatch m·suffixVertexMatch m')
            / |walkSpace t|`,

with the loopless per-vertex marginals `prefixVertexMatch`/`suffixVertexMatch`.
`lazy_expectNi` is defined by the same edge-indexed formula with the self-loop marginals
`selfLoopPrefixVertexMatchSeated`/`selfLoopSuffixVertexMatchSeated`
(`PCP.Dinur.SelfLoop.Powering`), the binomial-mixture reading counts of Eq. (9)–(10) with
`p = 1 − 1/d = lazyMoveProb`.  It is not equal to the loopless `expectNi` when the walk has
self-loops.

Because `lazy_expectNi` is defined with the self-loop marginals, the lower bound
`(τ/|Σ|)²·ρ ≤ lazy_expectNi` follows from the self-loop Eq. 9 count bounds of
`PCP.Dinur.SelfLoop.Powering`.  The file then proves variants for a fixed decoder `σ`
(`lazy_expectNiOn_ge`, `_v2`, `_v3`, `_v3_uniform`) and the total first moment bound
`lazy_lemma_6_2`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The lazy per-index first moment `E_lazy[Nᵢ]` (self-loop mixture) -/

/-- **Lazy per-index first moment `E_lazy[Nᵢ]`** (Dinur Eq. (8), for the self-looped walk).
The edge-indexed formula of `FirstMomentFactorization.expectNi_eq_edgeWeighted` with the
self-loop per-vertex marginals (the binomial-mixture reading counts of Eq. (9)–(10),
`p = lazyMoveProb`) in place of the loopless ones:

  `E_lazy[Nᵢ] = (∑_m ∑_{m'} #WL1(m,m')·ZiKernel m m'
                   · selfLoopPrefixVertexMatchSeated i m · selfLoopSuffixVertexMatchSeated i m')
                / |walkSpace t|`.

It differs from the loopless `expectNi` when the walk has self-loops.

**Ball restriction (Dinur Def. 6.1).**  The marginals are the ball-restricted (seated)
reading counts: the opinion `~σ(u)_m` is defined only when `m` lies in the `⌈t/2⌉`-ball of
`u`, so ball membership is part of a hit, as in the two `ballFinset` conjuncts of
`hitByEdgeSL`/`lazyNi` (`PCP.Dinur.SelfLoop.WalkSpace`).  On the middle window both
prefix and suffix lengths are at most `ballRadius t`, where the seated marginal equals the
unrestricted one (`selfLoopPrefixVertexMatchSeated_eq`,
`selfLoopSuffixVertexMatchSeated_eq`), so both the Eq. 9 lower bound and
`selfLoop_avg_Ni_eq_of` apply. -/
noncomputable def lazy_expectNi [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) : ℝ :=
  (∑ m : V, ∑ m' : V,
    ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ) *
      P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
      P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m') /
    ((P.walkSpace t).card : ℝ)

/-- **The lazy per-index first moment for a decoder `σ`.**
The edge-indexed formula of `lazy_expectNi` with one decoder `σ` in all three
decoder-dependent factors (`ZiKernelOn σ`, `selfLoopPrefixVertexMatchSeatedOn σ`,
`selfLoopSuffixVertexMatchSeatedOn σ`).  In `lazy_expectNi` these factors use three
different decoders (`popularOpinion` inside `ZiKernel`, and the two `i`-dependent
short-radius argmaxes `selfLoopPopular` inside the seated marginals), so `lazy_expectNiOn`
is not a special case of `lazy_expectNi`. -/
noncomputable def lazy_expectNiOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) (i : ℕ) : ℝ :=
  (∑ m : V, ∑ m' : V,
    ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernelOn σ m m' : ℝ) *
      P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
      P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m') /
    ((P.walkSpace t).card : ℝ)

/-- **Per-edge summand lower bound (self-loop marginals).**  The self-loop analogue
of `FirstMomentFactorization.edge_summand_ge`: for an edge `(m, m')` with nonnegative
weight `w = #WL1(m,m')·ZiKernel m m' ≥ 0`, replacing the self-loop per-vertex
marginals by their Eq-9 lower bounds `c0·d^{i-1}`, `c0·d^{t-i}` only decreases
the summand. -/
theorem lazy_edge_summand_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c0 : ℝ} (hc0 : 0 < c0)
    (m m' : V) {w : ℝ} (hw : 0 ≤ w)
    (hpref : (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤
      P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m)
    (hsuf : (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤
      P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m') :
    (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * w ≤
      w * P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
        P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m' := by
  have hpref0 : 0 ≤ P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m :=
    le_trans (by positivity) hpref
  have h1 : w * (c0 * (P.d : ℝ) ^ (i - 1)) * (c0 * (P.d : ℝ) ^ (t - i)) ≤
      w * P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
        P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m' := by
    apply mul_le_mul _ hsuf (by positivity) _
    · exact mul_le_mul_of_nonneg_left hpref hw
    · exact mul_nonneg hw hpref0
  calc (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * w
      = w * (c0 * (P.d : ℝ) ^ (i - 1)) * (c0 * (P.d : ℝ) ^ (t - i)) := by ring
    _ ≤ _ := h1

omit [Fintype S] in
/-- **The per-edge summand lower bound for a decoder `σ`.**
The statement and proof of `lazy_edge_summand_ge`, for the `On`-marginals. -/
theorem lazy_edge_summand_geOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) (i : ℕ)
    {c0 : ℝ} (hc0 : 0 < c0) (m m' : V) {w : ℝ} (hw : 0 ≤ w)
    (hpref : (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤
      P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m)
    (hsuf : (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤
      P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m') :
    (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * w ≤
      w * P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
        P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m' := by
  have hpref0 : 0 ≤ P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m :=
    le_trans (by positivity) hpref
  have h1 : w * (c0 * (P.d : ℝ) ^ (i - 1)) * (c0 * (P.d : ℝ) ^ (t - i)) ≤
      w * P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
        P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m' := by
    apply mul_le_mul _ hsuf (by positivity) _
    · exact mul_le_mul_of_nonneg_left hpref hw
    · exact mul_nonneg hw hpref0
  calc (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * w
      = w * (c0 * (P.d : ℝ) ^ (i - 1)) * (c0 * (P.d : ℝ) ^ (t - i)) := by ring
    _ ≤ _ := h1

/-! ## The identity `∑_darts ZiKernelOn σ = unsatFracOn σ · (d·|V|)`

`ziKernel_dart_sum_eq_rho` (`PCP.Dinur.Amplification.FirstMomentFactorization`) is stated
for the decoder `popularOpinion` via `rejectingEdgeFrac`.  This section proves the same
identity for an arbitrary decoder `σ` and `ConstraintGraph.unsatFracOn`, repeating the
chain `indicator_unsat_eq_ziKernel`/`card_unsatEdges_baseGraph_eq`/
`rejectingEdgeFrac_baseGraph_eq` of `PCP.Dinur.Amplification.BaseGraphBridge` with
`ZiKernelOn σ` in place of `ZiKernel`; `ConstraintGraph.satisfiesEdge_baseGraph_iff` and
`numEdges_baseGraph_eq_card_mul` hold for any decoder. -/

omit [Fintype S] in
/-- **Per-dart indicator identity for a decoder `σ`.**  The analogue of
`indicator_unsat_eq_ziKernel` for `ZiKernelOn σ`. -/
theorem indicator_unsat_eq_ziKernelOn (P : PoweringData V S) (σ : Assignment V S)
    (d : P.toGraph.Dart) :
    (if ¬ SatisfiesEdge σ
        ({ fst := d.fst, snd := d.snd, rel := P.rel d.fst d.snd } : ConstraintEdge V S)
      then (1 : ℕ) else 0) =
      P.ZiKernelOn σ d.fst d.snd := by
  rw [ZiKernelOn]
  refine if_congr ?_ rfl rfl
  rw [satisfiesEdge_baseGraph_iff]
  constructor
  · intro hrej; exact ⟨d.adj, hrej⟩
  · intro h; exact h.2

omit [Fintype S] in
/-- **The number of edges rejected by `σ` is the `ZiKernelOn σ` dart sum.**  The analogue
of `card_unsatEdges_baseGraph_eq` for an arbitrary decoder `σ`. -/
theorem card_unsatEdges_baseGraph_eqOn (P : PoweringData V S) (σ : Assignment V S) :
    Multiset.card (P.baseGraph.unsatEdges σ) =
      ∑ d : P.toGraph.Dart, P.ZiKernelOn σ d.fst d.snd := by
  classical
  rw [ConstraintGraph.unsatEdges, baseGraph, ← Multiset.countP_eq_card_filter,
    Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact P.indicator_unsat_eq_ziKernelOn σ d

omit [Fintype S] in
/-- **The rejected fraction `unsatFracOn σ` as the average of `ZiKernelOn σ` over darts.**
The analogue of `rejectingEdgeFrac_baseGraph_eq`, stated with
`ConstraintGraph.unsatFracOn σ`. -/
theorem unsatFracOn_baseGraph_eqOn (P : PoweringData V S) (σ : Assignment V S) :
    P.baseGraph.unsatFracOn σ =
      (∑ d : P.toGraph.Dart, (P.ZiKernelOn σ d.fst d.snd : ℝ)) /
        ((P.d * Fintype.card V : ℕ) : ℝ) := by
  unfold unsatFracOn unsatCount
  rw [card_unsatEdges_baseGraph_eqOn, numEdges_baseGraph_eq_card_mul, Nat.cast_sum]

omit [Fintype S] in
/-- **`∑_darts ZiKernelOn σ = unsatFracOn σ · (d·|V|)`.**  The analogue of
`ziKernel_dart_sum_eq_rho` for an arbitrary decoder `σ`. -/
theorem ziKernel_dart_sum_eq_unsatFracOn (P : PoweringData V S) (σ : Assignment V S)
    (hd : 0 < P.d) [Nonempty V] :
    (∑ d : P.toGraph.Dart, (P.ZiKernelOn σ d.fst d.snd : ℝ)) =
      P.baseGraph.unsatFracOn σ * ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [P.unsatFracOn_baseGraph_eqOn σ]
  have hpos : ((P.d * Fintype.card V : ℕ) : ℝ) ≠ 0 := by
    have : 0 < P.d * Fintype.card V := Nat.mul_pos hd Fintype.card_pos
    exact_mod_cast this.ne'
  field_simp

/-- **Edge-sum lower bound from the self-loop Eq. 9 bounds.**  The self-loop analogue of
`FirstMomentFactorization.edgeWeighted_num_ge`: substitute the per-vertex Eq. 9 lower bounds
into the edge-indexed numerator of `lazy_expectNi`, and evaluate the remaining edge sum as
`ρ·(d·|V|)` (`sum_wl1_eq_dart_sum`, `ziKernel_dart_sum_eq_rho`). -/
theorem lazy_edgeWeighted_num_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c0 : ℝ} (hc0 : 0 < c0)
    (hd : 0 < P.d) [Nonempty V]
    (hpref : ∀ m, (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤
      P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m)
    (hsuf : ∀ m', (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤
      P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m') :
    (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph * ((P.d * Fintype.card V : ℕ) : ℝ))
      ≤ ∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
            P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m' := by
  rw [← P.ziKernel_dart_sum_eq_rho t sigmaTilde hd,
    ← P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernel t sigmaTilde m m' : ℝ))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m' _ => ?_
  have hw : (0 : ℝ) ≤ ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ) := by positivity
  have hge := P.lazy_edge_summand_ge t sigmaTilde i hc0 m m' hw (hpref m) (hsuf m')
  calc (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernel t sigmaTilde m m' : ℝ))
      ≤ (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ)) *
          P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
          P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m' := hge
    _ = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.selfLoopPrefixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m *
            P.selfLoopSuffixVertexMatchSeated t sigmaTilde P.lazyMoveProb i m' := by ring

omit [Fintype S] in
/-- **The edge-sum lower bound for a decoder `σ`.**  The statement and proof of
`lazy_edgeWeighted_num_ge`, with `σ` in `ZiKernelOn` and the `On`-marginals, and the edge sum
evaluated as `unsatFracOn σ · (d·|V|)` by `ziKernel_dart_sum_eq_unsatFracOn`. -/
theorem lazy_edgeWeighted_num_geOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) (i : ℕ)
    {c0 : ℝ} (hc0 : 0 < c0) (hd : 0 < P.d) [Nonempty V]
    (hpref : ∀ m, (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤
      P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m)
    (hsuf : ∀ m', (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤
      P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m') :
    (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (P.baseGraph.unsatFracOn σ * ((P.d * Fintype.card V : ℕ) : ℝ))
      ≤ ∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernelOn σ m m' : ℝ) *
            P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
            P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m' := by
  rw [← P.ziKernel_dart_sum_eq_unsatFracOn σ hd,
    ← P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernelOn σ m m' : ℝ))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m' _ => ?_
  have hw : (0 : ℝ) ≤ ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernelOn σ m m' : ℝ) := by positivity
  have hge := P.lazy_edge_summand_geOn t sigmaTilde σ i hc0 m m' hw (hpref m) (hsuf m')
  calc (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernelOn σ m m' : ℝ))
      ≤ (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernelOn σ m m' : ℝ)) *
          P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
          P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m' := hge
    _ = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernelOn σ m m' : ℝ) *
            P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m *
            P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ P.lazyMoveProb i m' := by ring

/-- **The lazy per-index first moment lower bound (from Eq. 9).**
For a middle index `i` (both `i - 1` and `t - i` at most `ballRadius t`) and under the
hypotheses `hpopP`/`hpopS` that the popular opinions do not depend on the radius, there are
`τ ∈ (0,1)` (Lemma 6.4's constant) and `n₀` such that, if the binomial window conditions
`SelfLoopWindowInputs` hold at both lengths,

  `(τ/|Σ|)² · ρ ≤ E_lazy[Nᵢ]`.

The proof feeds `selfLoop_eq9_count_bounds_uniform` (the self-loop Eq. 9 count bounds) into
`lazy_edgeWeighted_num_ge`.  The support condition in `SelfLoopWindowInputs` fails for long
walks (see its docstring), so this bound applies only to short lengths;
`lazy_expectNiOn_ge_v2` and `lazy_expectNiOn_ge_v3` do not assume it. -/
theorem lazy_expectNi_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c : ℝ} (hc : 0 < c)
    (hd : 0 < P.d) [Nonempty V]
    (hp0 : 0 < P.lazyMoveProb) (hp1 : P.lazyMoveProb < 1)
    (hi : 1 ≤ i) (hle : i ≤ t)
    (hirP : i - 1 ≤ ballRadius t) (hirS : t - i ≤ ballRadius t)
    (hpopP : ∀ m : V, P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m =
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ m' : V, P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m' =
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      SelfLoopWindowInputs P.lazyMoveProb c (i - 1) (ballRadius t) n₀ →
      SelfLoopWindowInputs P.lazyMoveProb c (t - i) (ballRadius t) n₀ →
        ((τ / (Fintype.card S : ℝ)) ^ 2) *
            P.rejectingEdgeFrac t sigmaTilde P.baseGraph ≤
          P.lazy_expectNi t sigmaTilde i := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbounds⟩ :=
    P.selfLoop_eq9_count_bounds_seated_uniform t sigmaTilde i hp0 hp1 hc hd hirP hirS hpopP hpopS
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hinP hinS
  obtain ⟨hpfx, hsfx⟩ := hbounds hinP hinS
  set c0 : ℝ := τ / (Fintype.card S : ℝ) with hc0def
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  -- `E_lazy[Nᵢ] = E / N` with `N = |V|·dᵗ > 0`.
  unfold lazy_expectNi
  rw [P.walkSpace_card_eq_pow t]
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [le_div_iff₀ hNpos]
  have hnum := P.lazy_edgeWeighted_num_ge t sigmaTilde i hc0pos hd hpfx hsfx
  refine le_trans (le_of_eq ?_) hnum
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  have hrw : (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = (c0 ^ 2) * ρ *
          ((Fintype.card V : ℝ) *
            ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [hrw, hpow]

/-- **First moment lower bound for the anchor decoder, without `hpop`.**
The analogue of `lazy_expectNi_ge` with the fixed decoder
`σₐ := selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb` used throughout (`ZiKernelOn`, the
seated `On`-marginals, and `unsatFracOn`), so the hypotheses `hpopP`/`hpopS` are not needed:
there are `τ ∈ (0,1)` and `n₀` such that, under `SelfLoopWindowInputs` at both lengths,

  `(τ/|Σ|)² · unsatFracOn σₐ ≤ E_lazy,On[Nᵢ] σₐ`.

The proof feeds `selfLoop_eq9_count_bounds_anchor_seated` into
`lazy_edgeWeighted_num_geOn`. -/
theorem lazy_expectNiOn_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c : ℝ} (hc : 0 < c)
    (hd : 0 < P.d) [Nonempty V]
    (hp0 : 0 < P.lazyMoveProb) (hp1 : P.lazyMoveProb < 1)
    (hi : 1 ≤ i) (hle : i ≤ t)
    (hirP : i - 1 ≤ ballRadius t) (hirS : t - i ≤ ballRadius t) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      SelfLoopWindowInputs P.lazyMoveProb c (i - 1) (ballRadius t) n₀ →
      SelfLoopWindowInputs P.lazyMoveProb c (t - i) (ballRadius t) n₀ →
        ((τ / (Fintype.card S : ℝ)) ^ 2) *
            P.baseGraph.unsatFracOn
              (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) ≤
          P.lazy_expectNiOn t sigmaTilde
            (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) i := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbounds⟩ :=
    P.selfLoop_eq9_count_bounds_anchor_seated t sigmaTilde i hp0 hp1 hc hd hirP hirS
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hinP hinS
  obtain ⟨hpfx, hsfx⟩ := hbounds hinP hinS
  set σ := P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb with hσdef
  set c0 : ℝ := τ / (Fintype.card S : ℝ) with hc0def
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  -- `E_lazy,On[Nᵢ] σ = E / N` with `N = |V|·dᵗ > 0`.
  unfold lazy_expectNiOn
  rw [P.walkSpace_card_eq_pow t]
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [le_div_iff₀ hNpos]
  have hnum := P.lazy_edgeWeighted_num_geOn t sigmaTilde σ i hc0pos hd hpfx hsfx
  refine le_trans (le_of_eq ?_) hnum
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  have hrw : (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = (c0 ^ 2) * ρ *
          ((Fintype.card V : ℝ) *
            ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [hrw, hpow]

/-- **First moment lower bound for the anchor decoder, restricted window (v2).**  A version
of `lazy_expectNiOn_ge` that does not assume `SelfLoopWindowInputs`, whose support
hypothesis fails for long walks; it uses the binomial ratio on a restricted window, with a
Chebyshev bound on the tail outside it.  For the anchor decoder
`σₐ := selfLoopPopularOpinion …`, a constant `c > p` with
`hS : 2·p(1−p)/(c−p)² ≤ 1/(2|S|)`, and the size relations between `i-1`, `t-i` and
`ballRadius t`, there are `τ ∈ (0,1)` and `n₀` such that, once
`n₀ < n - √n` for `n = i-1` and `n = t-i`,

  `(τ/(2|S|))² · unsatFracOn σₐ ≤ E_lazy,On[Nᵢ] σₐ`.

The proof feeds `selfLoop_eq9_count_bounds_anchor_seated_v2` into
`lazy_edgeWeighted_num_geOn`. -/
theorem lazy_expectNiOn_ge_v2 [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c : ℝ}
    (hc : P.lazyMoveProb < c) (hd : 0 < P.d) [Nonempty V]
    (hp0 : 0 < P.lazyMoveProb) (hp1 : P.lazyMoveProb < 1)
    (hS : 2 * P.lazyMoveProb * (1 - P.lazyMoveProb) / (c - P.lazyMoveProb) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (hi : 1 ≤ i) (hle : i ≤ t)
    (hiP1 : 1 ≤ i - 1) (hirP : i - 1 ≤ ballRadius t)
    (hwP1 : ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwP2 : (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ))
    (hiS1 : 1 ≤ t - i) (hirS : t - i ≤ ballRadius t)
    (hwS1 : ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwS2 : (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
      n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
        ((τ / (2 * (Fintype.card S : ℝ))) ^ 2) *
            P.baseGraph.unsatFracOn
              (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) ≤
          P.lazy_expectNiOn t sigmaTilde
            (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) i := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbounds⟩ :=
    P.selfLoop_eq9_count_bounds_anchor_seated_v2 t sigmaTilde i hp0 hp1 hc hd hS
      hiP1 hirP hwP1 hwP2 hiS1 hirS hwS1 hwS2
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0P hn0S
  obtain ⟨hpfx, hsfx⟩ := hbounds hn0P hn0S
  set σ := P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb with hσdef
  set c0 : ℝ := τ / (2 * (Fintype.card S : ℝ)) with hc0def
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  unfold lazy_expectNiOn
  rw [P.walkSpace_card_eq_pow t]
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [le_div_iff₀ hNpos]
  have hnum := P.lazy_edgeWeighted_num_geOn t sigmaTilde σ i hc0pos hd hpfx hsfx
  refine le_trans (le_of_eq ?_) hnum
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  have hrw : (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = (c0 ^ 2) * ρ *
          ((Fintype.card V : ℝ) *
            ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [hrw, hpow]

/-- **First moment lower bound for the anchor decoder on the whole middle window (v3).**  The
version of `lazy_expectNiOn_ge_v2` without the conditions `i−1 ≤ ballRadius t` and
`t−i ≤ ballRadius t`, which fail near the ends of the window.  There are `τ ∈ (0,1)` and
`n₀` such that, if for `n = i-1` and `n = t-i` one has `n₀ < n - √n`, the Chebyshev tail
bound `n·p(1−p)/(ballRadius t − p·n)² ≤ τ/(4|S|)` and `p·n < ballRadius t`, then

  `(τ/(4|S|))² · unsatFracOn σₐ ≤ E_lazy,On[Nᵢ] σₐ`,   `σₐ := selfLoopPopularOpinion …`.

The proof feeds `selfLoop_eq9_count_bounds_anchor_v3` into `lazy_edgeWeighted_num_geOn`. -/
theorem lazy_expectNiOn_ge_v3 [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c : ℝ}
    (hc : P.lazyMoveProb < c) (hd : 0 < P.d) [Nonempty V]
    (hp0 : 0 < P.lazyMoveProb) (hp1 : P.lazyMoveProb < 1)
    (hS : 2 * P.lazyMoveProb * (1 - P.lazyMoveProb) / (c - P.lazyMoveProb) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (hi : 1 ≤ i) (hle : i ≤ t)
    (hiP1 : 1 ≤ i - 1)
    (hwP1 : ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwP2 : (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ))
    (hiS1 : 1 ≤ t - i)
    (hwS1 : ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwS2 : (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
      n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
      ((i - 1 : ℕ) : ℝ) * P.lazyMoveProb * (1 - P.lazyMoveProb)
          / ((ballRadius t : ℝ) - P.lazyMoveProb * ((i - 1 : ℕ) : ℝ)) ^ 2
        ≤ τ / (4 * (Fintype.card S : ℝ)) →
      P.lazyMoveProb * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ) →
      ((t - i : ℕ) : ℝ) * P.lazyMoveProb * (1 - P.lazyMoveProb)
          / ((ballRadius t : ℝ) - P.lazyMoveProb * ((t - i : ℕ) : ℝ)) ^ 2
        ≤ τ / (4 * (Fintype.card S : ℝ)) →
      P.lazyMoveProb * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ) →
        ((τ / (4 * (Fintype.card S : ℝ))) ^ 2) *
            P.baseGraph.unsatFracOn
              (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) ≤
          P.lazy_expectNiOn t sigmaTilde
            (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) i := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbounds⟩ :=
    P.selfLoop_eq9_count_bounds_anchor_v3 t sigmaTilde i hp0 hp1 hc hd hS
      hiP1 hwP1 hwP2 hiS1 hwS1 hwS2
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0P hn0S hmoveP hradP hmoveS hradS
  obtain ⟨hpfx, hsfx⟩ := hbounds hn0P hn0S hmoveP hradP hmoveS hradS
  set σ := P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb with hσdef
  set c0 : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hc0def
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  unfold lazy_expectNiOn
  rw [P.walkSpace_card_eq_pow t]
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [le_div_iff₀ hNpos]
  have hnum := P.lazy_edgeWeighted_num_geOn t sigmaTilde σ i hc0pos hd hpfx hsfx
  refine le_trans (le_of_eq ?_) hnum
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  have hrw : (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = (c0 ^ 2) * ρ *
          ((Fintype.card V : ℝ) *
            ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [hrw, hpow]

/-! ## v3 with a uniform constant: `τ, n₀` chosen before `t`, `sigmaTilde`, `i`

`lazy_expectNiOn_ge_v3` provides its own `τ, n₀` for each `t`, `sigmaTilde`, `i`.  The
amplification theorem fixes its constants before quantifying over `t`, so it needs one
`τ, n₀` valid for all of them.  Lemma 6.4's constants come from
`Binomial.lemma_6_4_pointwise hp0 hp1 hc0` and depend only on `p` and `c`, so the uniform
form below obtains `τ, n₀` once and then proves the seated bound for each `(t, i)` with
that fixed constant. -/

/-- **Seated reading probability at least `τ/(4|S|)`, from a fixed pointwise ratio.**
Given Lemma 6.4's pointwise ratio `hpt` for fixed `τ, n₀`, the condition `hS` on `c`, and
the window and move-tail conditions for one length `n`, the seated reading probability at
the anchor decoder is at least `τ/(4|S|)`.  The proof takes the unrestricted lower bound
`τ/(2|S|)` from `selfLoopBridge_general_of_pt`, `inv_card_le_selfLoopPopularOpinion` and
`hS`, and subtracts the difference between the seated and unrestricted probabilities
(`selfLoopReadProbSeated_ge_sub_moveTail`), which `hmove` bounds by `τ/(4|S|)`. -/
theorem lazy_seat_readProb_ge_of_pt [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℝ} (hc : p < c) (hd : 0 < P.d) {τ : ℝ} (hτ0 : 0 < τ) (n₀ : ℝ)
    (hpt : ∀ (n m : ℕ), n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) → (m : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ k : ℕ, |(k : ℝ) - p * n| ≤ c * Real.sqrt n → k ≤ m →
          τ * Binomial.binomPMF m p k ≤ Binomial.binomPMF n p k)
    (hS : 2 * p * (1 - p) / (c - p) ^ 2 ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (n : ℕ) (hn : 1 ≤ n)
    (hn0 : n₀ < (n : ℝ) - Real.sqrt n)
    (hlo : (n : ℝ) - Real.sqrt n ≤ (ballRadius t : ℝ))
    (hhi : (ballRadius t : ℝ) < (n : ℝ) + Real.sqrt n)
    (hmove : (n : ℝ) * p * (1 - p) / ((ballRadius t : ℝ) - p * (n : ℝ)) ^ 2
        ≤ τ / (4 * (Fintype.card S : ℝ)))
    (hrad : p * (n : ℝ) < (ballRadius t : ℝ)) (m : V) :
    τ / (4 * (Fintype.card S : ℝ)) ≤
      P.selfLoopReadProbSeated t sigmaTilde p n m
        (P.selfLoopPopularOpinion t sigmaTilde p m) := by
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hbridge := P.selfLoopBridge_general_of_pt t sigmaTilde hp0 hp1 hc hd hτ0 n₀ hpt
    n (ballRadius t) hn hn0 hlo hhi m (P.selfLoopPopularOpinion t sigmaTilde p m)
  have hanchor : (Fintype.card S : ℝ)⁻¹ ≤
      P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
        (P.selfLoopPopularOpinion t sigmaTilde p m) :=
    P.inv_card_le_selfLoopPopularOpinion t sigmaTilde p hd m
  have heq : (Fintype.card S : ℝ)⁻¹ - 1 / (2 * (Fintype.card S : ℝ))
      = 1 / (2 * (Fintype.card S : ℝ)) := by field_simp; ring
  have hAtb : 1 / (2 * (Fintype.card S : ℝ)) ≤
      P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
        (P.selfLoopPopularOpinion t sigmaTilde p m) - 2 * p * (1 - p) / (c - p) ^ 2 := by
    linarith [hanchor, hS, heq]
  have hballfree : τ / (2 * (Fintype.card S : ℝ)) ≤
      P.selfLoopReadProb t sigmaTilde p n m
        (P.selfLoopPopularOpinion t sigmaTilde p m) := by
    calc τ / (2 * (Fintype.card S : ℝ))
        = τ * (1 / (2 * (Fintype.card S : ℝ))) := by rw [mul_one_div]
      _ ≤ τ * (P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
            (P.selfLoopPopularOpinion t sigmaTilde p m) - 2 * p * (1 - p) / (c - p) ^ 2) :=
          mul_le_mul_of_nonneg_left hAtb hτ0.le
      _ ≤ _ := hbridge
  have hpartA := P.selfLoopReadProbSeated_ge_sub_moveTail t sigmaTilde hp0.le hp1.le hd n m
    (P.selfLoopPopularOpinion t sigmaTilde p m) hrad
  have hsplit : τ / (2 * (Fintype.card S : ℝ)) - τ / (4 * (Fintype.card S : ℝ))
      = τ / (4 * (Fintype.card S : ℝ)) := by field_simp; ring
  linarith [hpartA, hballfree, hmove, hsplit]

/-- **First moment lower bound for the anchor decoder with a uniform constant.**  There are
`τ ∈ (0,1)` and `n₀` such that for all `t`, `sigmaTilde` and `i` satisfying the window and
move-tail conditions at lengths `i-1` and `t-i` (stated after the `∀ t sigmaTilde i`
binder, prefix first),
`((τ/(4|S|))²)·unsatFracOn σₐ ≤ E_lazy,On[Nᵢ] σₐ`; this is `lazy_expectNiOn_ge_v3` with one
constant for all `t`, `sigmaTilde`, `i`.  The proof obtains `τ, n₀, hpt` once from
`Binomial.lemma_6_4_pointwise`, bounds the prefix and suffix seated marginals by
`lazy_seat_readProb_ge_of_pt`, and applies `lazy_edgeWeighted_num_geOn`. -/
theorem lazy_expectNiOn_ge_v3_uniform [Nonempty S] (P : PoweringData V S)
    {c : ℝ} (hc : P.lazyMoveProb < c) (hd : 0 < P.d) [Nonempty V]
    (hp0 : 0 < P.lazyMoveProb) (hp1 : P.lazyMoveProb < 1)
    (hS : 2 * P.lazyMoveProb * (1 - P.lazyMoveProb) / (c - P.lazyMoveProb) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ))) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      ∀ (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ),
        1 ≤ i → i ≤ t → 1 ≤ i - 1 →
        n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
        ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ) →
        (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ) →
        ((i - 1 : ℕ) : ℝ) * P.lazyMoveProb * (1 - P.lazyMoveProb)
            / ((ballRadius t : ℝ) - P.lazyMoveProb * ((i - 1 : ℕ) : ℝ)) ^ 2
          ≤ τ / (4 * (Fintype.card S : ℝ)) →
        P.lazyMoveProb * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ) →
        1 ≤ t - i →
        n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
        ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ) →
        (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ) →
        ((t - i : ℕ) : ℝ) * P.lazyMoveProb * (1 - P.lazyMoveProb)
            / ((ballRadius t : ℝ) - P.lazyMoveProb * ((t - i : ℕ) : ℝ)) ^ 2
          ≤ τ / (4 * (Fintype.card S : ℝ)) →
        P.lazyMoveProb * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ) →
          ((τ / (4 * (Fintype.card S : ℝ))) ^ 2) *
              P.baseGraph.unsatFracOn
                (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) ≤
            P.lazy_expectNiOn t sigmaTilde
              (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) i := by
  have hc0 : (0 : ℝ) < c := lt_trans hp0 hc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc0
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro t sigmaTilde i hi hle hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1 hn0S hwS1 hwS2 hmoveS hradS
  have hpfx : ∀ m, (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1) ≤
      P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde
        (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) P.lazyMoveProb i m := by
    intro m
    have hpr := P.lazy_seat_readProb_ge_of_pt t sigmaTilde hp0 hp1 hc hd hτ0 n₀ hpt hS
      (i - 1) hiP1 hn0P hwP1 hwP2 hmoveP hradP m
    unfold selfLoopPrefixVertexMatchSeatedOn selfLoopReadCountSeated
    calc (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1)
        = (P.d : ℝ) ^ (i - 1) * (τ / (4 * (Fintype.card S : ℝ))) := by ring
      _ ≤ (P.d : ℝ) ^ (i - 1) *
            P.selfLoopReadProbSeated t sigmaTilde P.lazyMoveProb (i - 1) m
              (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb m) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
  have hsfx : ∀ m', (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i) ≤
      P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde
        (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb) P.lazyMoveProb i m' := by
    intro m'
    have hsu := P.lazy_seat_readProb_ge_of_pt t sigmaTilde hp0 hp1 hc hd hτ0 n₀ hpt hS
      (t - i) hiS1 hn0S hwS1 hwS2 hmoveS hradS m'
    unfold selfLoopSuffixVertexMatchSeatedOn selfLoopReadCountSeated
    calc (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ (t - i) * (τ / (4 * (Fintype.card S : ℝ))) := by ring
      _ ≤ (P.d : ℝ) ^ (t - i) *
            P.selfLoopReadProbSeated t sigmaTilde P.lazyMoveProb (t - i) m'
              (P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb m') :=
          mul_le_mul_of_nonneg_left hsu (by positivity)
  set σ := P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb with hσdef
  set c0 : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hc0def
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  unfold lazy_expectNiOn
  rw [P.walkSpace_card_eq_pow t]
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [le_div_iff₀ hNpos]
  have hnum := P.lazy_edgeWeighted_num_geOn t sigmaTilde σ i hc0pos hd hpfx hsfx
  refine le_trans (le_of_eq ?_) hnum
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  have hrw : (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = (c0 ^ 2) * ρ *
          ((Fintype.card V : ℝ) *
            ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [hrw, hpow]

/-! ## The total lazy first moment `E_lazy[N] = ∑_{i∈I} E_lazy[Nᵢ]` (Lemma 6.2) -/

/-- **The total lazy first moment `E_lazy[N]`** (the left side of Dinur's Lemma 6.2),
the self-looped analogue of `expectNcount`, defined by linearity of expectation as the
sum of the lazy per-index first moments over the middle window. -/
noncomputable def lazy_expectN [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) : ℝ :=
  ∑ i ∈ middleWindow t, P.lazy_expectNi t sigmaTilde i

/-- **The total lazy first moment for a decoder `σ`**: `lazy_expectNiOn σ` summed over the
middle window. -/
noncomputable def lazy_expectNOn [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) : ℝ :=
  ∑ i ∈ middleWindow t, P.lazy_expectNiOn t sigmaTilde σ i

/-- **Dinur Lemma 6.2 (first moment) for the lazy walk.**  The self-looped analogue of
`FirstMomentClosure.lemma_6_2_closed`: if `ρ ≥ 0`, `c0²·ρ ≤ E_lazy[Nᵢ]` for every `i` in
the middle window `I` (`hper`, provided by `lazy_expectNi_ge`), and `c₁√t ≤ c0²·|I|`
(`hwin`), then

  `c₁·√t·ρ ≤ c0²·|I|·ρ ≤ ∑_{i∈I} E_lazy[Nᵢ] = E_lazy[N]`. -/
theorem lazy_lemma_6_2 (P : PoweringData V S) [Nonempty V] [Nonempty S] (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (c0 c1 : ℝ)
    (hrho : 0 ≤ P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (hper : ∀ i ∈ middleWindow t,
      (c0 ^ 2) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph ≤ P.lazy_expectNi t sigmaTilde i)
    (hwin : c1 * Real.sqrt t ≤ (c0 ^ 2) * ((middleWindow t).card : ℝ)) :
    c1 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph ≤
      P.lazy_expectN t sigmaTilde := by
  unfold lazy_expectN
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  have hlb : ∑ i ∈ middleWindow t, (c0 ^ 2) * ρ ≤
      ∑ i ∈ middleWindow t, P.lazy_expectNi t sigmaTilde i :=
    Finset.sum_le_sum fun i hi => hper i hi
  rw [Finset.sum_const, nsmul_eq_mul] at hlb
  refine le_trans ?_ hlb
  have hmul : c1 * Real.sqrt t * ρ ≤ ((c0 ^ 2) * ((middleWindow t).card : ℝ)) * ρ :=
    mul_le_mul_of_nonneg_right hwin hrho
  calc c1 * Real.sqrt t * ρ
      ≤ ((c0 ^ 2) * ((middleWindow t).card : ℝ)) * ρ := hmul
    _ = ((middleWindow t).card : ℝ) * ((c0 ^ 2) * ρ) := by ring

omit [Fintype S] in
/-- **Dinur Lemma 6.2 for a decoder `σ`.**  The statement and proof of `lazy_lemma_6_2`, with
`rejectingEdgeFrac` replaced by `unsatFracOn σ` and `lazy_expectNi` by `lazy_expectNiOn σ`. -/
theorem lazy_lemma_6_2On (P : PoweringData V S) [Nonempty V] [Nonempty S] (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) (c0 c1 : ℝ)
    (hrho : 0 ≤ P.baseGraph.unsatFracOn σ)
    (hper : ∀ i ∈ middleWindow t,
      (c0 ^ 2) * P.baseGraph.unsatFracOn σ ≤ P.lazy_expectNiOn t sigmaTilde σ i)
    (hwin : c1 * Real.sqrt t ≤ (c0 ^ 2) * ((middleWindow t).card : ℝ)) :
    c1 * Real.sqrt t * P.baseGraph.unsatFracOn σ ≤
      P.lazy_expectNOn t sigmaTilde σ := by
  unfold lazy_expectNOn
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  have hlb : ∑ i ∈ middleWindow t, (c0 ^ 2) * ρ ≤
      ∑ i ∈ middleWindow t, P.lazy_expectNiOn t sigmaTilde σ i :=
    Finset.sum_le_sum fun i hi => hper i hi
  rw [Finset.sum_const, nsmul_eq_mul] at hlb
  refine le_trans ?_ hlb
  have hmul : c1 * Real.sqrt t * ρ ≤ ((c0 ^ 2) * ((middleWindow t).card : ℝ)) * ρ :=
    mul_le_mul_of_nonneg_right hwin hrho
  calc c1 * Real.sqrt t * ρ
      ≤ ((c0 ^ 2) * ((middleWindow t).card : ℝ)) * ρ := hmul
    _ = ((middleWindow t).card : ℝ) * ((c0 ^ 2) * ρ) := by ring

end PoweringData

end
end PCP.Dinur
