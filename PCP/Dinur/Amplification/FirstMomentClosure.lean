import PCP.Dinur.Amplification.FirstMomentFactorization
import PCP.Dinur.SelfLoop.Eq9Binomial

/-!
# The first moment: Dinur's Lemma 6.2

This file sums the per-index bound `PoweringData.expectNi_ge_of_selfLoop`
(`c0² · ρ ≤ E[Nᵢ]` given the Eq-9 per-vertex self-loop lower bounds) over the middle window,
in the same way as `PoweringData.lemma_6_3_closed` does for the second moment, giving

> `E[N] = ∑_{i∈I} E[Nᵢ] ≥ ∑_{i∈I} c0²·ρ = |I|·c0²·ρ ≥ c1·√t·ρ`

(`lemma_6_2_closed`).  The explicit inputs are, per middle index `i ∈ I`:

* the **regime splits** (`1 ≤ i`, `i ≤ t`, the prefix/suffix/edge length
  recompositions `hit`/`hb`/`hti`), i.e. the asymptotic window regime; and
* the **Eq-9 per-vertex self-loop lower bounds**
  `prefixVertexMatch m ≥ c0·d^{i-1}`, `suffixVertexMatch m' ≥ c0·d^{t-i}`
  (the binomial argument of Dinur Eq 9–10);

collected into a single per-index hypothesis `hreg`, plus the window-size fact
`hwin : c1·√t ≤ c0²·|I|`.

The file also proves the **diagonal value** of Lemma 6.3
(`expectZi_eq_rho`, `hdiag`): `E[Zᵢ] = ρ` for each middle index `i`, by
the same edge-weighted collapse specialised to the bare
`ZiKernel` (no opinion-match factors).  This supplies the `hdiag` hypothesis of
`lemma_6_3_closed`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The diagonal value `E[Zᵢ] = ρ` (Lemma 6.3 diagonal, `hdiag`)

The diagonal term `∑_{i∈I} E[Zᵢ] = |I|·ρ` of Dinur's Lemma 6.3 (`hdiag`) reduces to
the per-index identity `E[Zᵢ] = ρ`: each `i`-th edge of a uniform length-`t` walk is
distributed as a uniform dart, so the average of its `F`-indicator `Zᵢ = ZiKernel`
is exactly the rejecting-edge fraction `ρ` of the base graph.  We prove this by the
same edge-weighted collapse as `expectNi_eq_edgeWeighted`, specialised to the bare
`ZiKernel` (no opinion-match factors): the prefix and suffix walk counts collapse to
`d^{i-1}` (column sum) and `d^{t-i}` (row sum), the single `i`-th edge to the dart
sum `ρ·(d·|V|)`, and the normalizer to `|walkSpace t| = |V|·dᵗ`. -/

/-- The **bare edge-`F` suffix statistic** `ziSuffixStat ⟨m, w, r⟩ := ZiKernel m
(r.getVert 1)`: the `F`-indicator of the first edge `(m, r.getVert 1)` of the suffix
walk `r`, as a real number.  This is the `niSuffixStat` of `FirstMomentFactorization`
with the suffix opinion-match factor dropped (it is the `Zᵢ` analogue: `Zᵢ` keeps only
clauses 1–2 of `hitByEdge`, i.e. the bare `ZiKernel`). -/
noncomputable def ziSuffixStat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (mwr : (m : V) × (w : V) × P.toGraph.Walk m w) : ℝ :=
  (P.ZiKernel t sigmaTilde mwr.1 (mwr.2.2.getVert 1) : ℝ)

/-- **Pointwise factorization of `Zᵢ` on a reassembled walk.**  For `1 ≤ i`, a
length-`(i-1)` prefix `q : u → m` and a suffix `r : m → w`, the real `Zᵢ` of the
reassembled walk `⟨u, w, q.append r⟩` equals `ziSuffixStat ⟨m, w, r⟩`: it depends only
on the midpoint `m = v_{i-1}` and the first suffix step `v_i = r.getVert 1` (not on the
start `u` or the prefix interior).  Proven via `Zi_eq_kernel` and the `getVert`
rewrites of `FirstMomentFactorization`. -/
theorem Zi_real_append_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (hi : 1 ≤ i)
    {u m w : V} (q : P.toGraph.Walk u m) (r : P.toGraph.Walk m w)
    (hq : q.length = i - 1) :
    (P.Zi t sigmaTilde ⟨u, w, q.append r⟩ i : ℝ) =
      P.ziSuffixStat t sigmaTilde ⟨m, w, r⟩ := by
  rw [P.Zi_eq_kernel t sigmaTilde ⟨u, w, q.append r⟩ i]
  unfold ziSuffixStat
  have hmid : (q.append r).getVert (i - 1) = m := by
    rw [← hq, getVert_length_append]
  have hcur : (q.append r).getVert i = r.getVert 1 := by
    rw [getVert_append_prefix P q r hq (by omega)]
    congr 1
    omega
  simp only []
  rw [hmid, hcur]

/-- **The prefix-weighted form of `E[Zᵢ]`.**  For a middle index with `1 ≤ i` and the
split `t = (i-1) + (t-(i-1))`,

  `E[Zᵢ] = (∑_u ∑_m #(len-(i-1) walks u→m) · (∑_w ∑_{r∈WL(t-(i-1))} ziSuffixStat ⟨m,w,r⟩)) / |walkSpace t|`.

Proven via `walkSpace_sum_split` (a = i-1, b = t-(i-1)) and `Zi_real_append_eq`; the
`Zᵢ`-summand is constant over the prefix `q`, so the `q`-sum collapses to the prefix
walk count `#WL(i-1)(u,m)`. -/
theorem expectZi_eq_prefixWeighted [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ)
    (hi : 1 ≤ i) (hit : i - 1 + (t - (i - 1)) = t) :
    P.expectZi t sigmaTilde i =
      (∑ u : V, ∑ m : V,
        ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
          (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
            P.ziSuffixStat t sigmaTilde ⟨m, w, r⟩)) /
        ((P.walkSpace t).card : ℝ) := by
  unfold expectZi walkAvg
  congr 1
  have hsplit := P.walkSpace_sum_split (i - 1) (t - (i - 1))
    (fun x => (P.Zi t sigmaTilde x i : ℝ))
  rw [hit] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpt : ∀ q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
      (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
          (P.Zi t sigmaTilde ⟨u, w, q.append r⟩ i : ℝ)) =
        (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
            P.ziSuffixStat t sigmaTilde ⟨m, w, r⟩) := by
    intro q hq
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hq
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    exact P.Zi_real_append_eq t sigmaTilde i hi q r hq
  rw [Finset.sum_congr rfl hpt]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **First-edge split of `ziSuffixStat`.**  For a suffix length `b ≥ 1`
(`b = 1 + (b-1)`), the inner suffix sum factors over the first step:

  `∑_{r∈WL(b)(m,w)} ziSuffixStat ⟨m,w,r⟩ = ∑_{m'} ∑_{p∈WL1(m,m')} ∑_{r'∈WL(b-1)(m',w)} ZiKernel m m'`.

Proven via `sum_walk_eq_sum_split` (a = 1) and `getVert_one_append_one`. -/
theorem ziSuffix_sum_firstStep [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (b : ℕ) (hb : 1 + (b - 1) = b) (m w : V) :
    (∑ r ∈ P.toGraph.finsetWalkLength b m w,
        P.ziSuffixStat t sigmaTilde ⟨m, w, r⟩) =
      ∑ m' : V, ∑ _p ∈ P.toGraph.finsetWalkLength 1 m m',
        ∑ _r' ∈ P.toGraph.finsetWalkLength (b - 1) m' w,
          (P.ZiKernel t sigmaTilde m m' : ℝ) := by
  have hsplit := sum_walk_eq_sum_split P.toGraph 1 (b - 1) m w
    (fun r => P.ziSuffixStat t sigmaTilde ⟨m, w, r⟩)
  rw [hb] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl fun m' _ => ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
  refine Finset.sum_congr rfl fun r' _ => ?_
  unfold ziSuffixStat
  simp only []
  rw [getVert_one_append_one P p r' hp]

/-- **The edge-weighted collapse of `E[Zᵢ]`.**  For a middle index with `1 ≤ i` and
the splits `t = (i-1)+(t-(i-1))`, `t-(i-1) = 1+(t-i)`,

  `E[Zᵢ] = (∑_m ∑_{m'} d^{i-1}·#WL1(m,m')·ZiKernel m m'·d^{t-i}) / |walkSpace t|`.

The prefix collapses to the column-sum `∑_u #WL(i-1)(u,m) = d^{i-1}`
(`sum_card_finsetWalkLength_eq_pow_col`) and the suffix tail to the row-sum
`∑_w #WL(t-i)(m',w) = d^{t-i}` (`sum_card_finsetWalkLength_eq_pow`); the single
`i`-th edge stays as `#WL1(m,m')·ZiKernel m m'`. -/
theorem expectZi_eq_edgeWeighted [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ)
    (hi : 1 ≤ i) (hit : i - 1 + (t - (i - 1)) = t)
    (hb : 1 + (t - (i - 1) - 1) = t - (i - 1)) (hti : t - (i - 1) - 1 = t - i) :
    P.expectZi t sigmaTilde i =
      (∑ m : V, ∑ m' : V,
        (P.d : ℝ) ^ (i - 1) *
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
          (P.d : ℝ) ^ (t - i)) /
        ((P.walkSpace t).card : ℝ) := by
  rw [P.expectZi_eq_prefixWeighted t sigmaTilde i hi hit]
  congr 1
  -- Step 1: split the inner suffix sum at its first edge, collapsing the tail to d^{t-i}.
  have hinner : ∀ m : V,
      (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
          P.ziSuffixStat t sigmaTilde ⟨m, w, r⟩)
        = ∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) * (P.d : ℝ) ^ (t - i) := by
    intro m
    rw [Finset.sum_congr rfl fun w _ =>
      P.ziSuffix_sum_firstStep t sigmaTilde (t - (i - 1)) hb m w]
    -- swap the m'-sum past the w-sum
    rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    -- ∑_w ∑_{p∈WL1} ∑_{r'∈WL(t-i)} ZiKernel = #WL1·ZiKernel·(∑_w #WL(t-i)(m',w))
    rw [Finset.sum_comm (s := (Finset.univ : Finset V))
      (t := P.toGraph.finsetWalkLength 1 m m')]
    have hp : (∑ p ∈ P.toGraph.finsetWalkLength 1 m m', ∑ w : V,
          ∑ _r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
            (P.ZiKernel t sigmaTilde m m' : ℝ))
        = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) * (P.d : ℝ) ^ (t - i) := by
      -- inner ∑_w ∑_{r'} c = (∑_w #WL(t-i)(m',w))·c = d^{t-i}·c
      have hwsum : (∑ w : V, ∑ _r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
            (P.ZiKernel t sigmaTilde m m' : ℝ))
          = (P.d : ℝ) ^ (t - i) * (P.ZiKernel t sigmaTilde m m' : ℝ) := by
        rw [Finset.sum_congr rfl fun w _ => by
          rw [P.sum_finsetWalkLength_const (t - (i - 1) - 1) m' w]]
        rw [hti, ← Finset.sum_mul]
        congr 1
        rw [← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow (t - i) m']
        push_cast; ring
      rw [Finset.sum_congr rfl fun p _ => hwsum]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hp]
  rw [Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun m _ => by rw [hinner m]]
  -- Collapse the u-sum to the column count d^{i-1}, and reorder.
  -- LHS num: ∑_u ∑_m #WL(i-1)(u,m)·(∑_{m'} #WL1·ZiKernel·d^{t-i})
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- ∑_u #WL(i-1)(u,m)·block(m) = (∑_u #WL(i-1)(u,m))·block(m) = d^{i-1}·block(m)
  rw [← Finset.sum_mul, ← Nat.cast_sum, P.sum_card_finsetWalkLength_eq_pow_col (i - 1) m]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  push_cast
  ring

/-- **The diagonal value `E[Zᵢ] = ρ` (Dinur Lemma 6.3 diagonal).**  For a middle
index with `1 ≤ i ≤ t` and the length-recomposition splits, the per-index second
moment equals the rejecting-edge fraction of the base graph:

  `E[Zᵢ] = ρ = rejectingEdgeFrac P.baseGraph`.

Proof: `expectZi_eq_edgeWeighted` writes `E[Zᵢ] = E / |walkSpace t|` with
`|walkSpace t| = |V|·dᵗ` (`walkSpace_card_eq_pow`); the constant prefactors
`d^{i-1}`, `d^{t-i}` pull out of the edge sum, `sum_wl1_eq_dart_sum` turns the
remaining `#WL1`-weighted edge sum into the dart sum, `ziKernel_dart_sum_eq_rho`
evaluates it at `ρ·(d·|V|)`, and `pow_prefix_suffix_edge_eq`
(`d^{i-1}·d^{t-i}·d = dᵗ`) cancels against `|V|·dᵗ` to leave `ρ`. -/
theorem expectZi_eq_rho [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V]
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t)
    (hit : i - 1 + (t - (i - 1)) = t) (hb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hti : t - (i - 1) - 1 = t - i) :
    P.expectZi t sigmaTilde i = P.rejectingEdgeFrac t sigmaTilde P.baseGraph := by
  rw [P.expectZi_eq_edgeWeighted t sigmaTilde i hi hit hb hti,
    P.walkSpace_card_eq_pow t]
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  -- numerator = d^{i-1}·d^{t-i}·(∑_m ∑_m' #WL1·ZiKernel) = d^{i-1}·d^{t-i}·(ρ·(d·|V|))
  have hnum : (∑ m : V, ∑ m' : V,
        (P.d : ℝ) ^ (i - 1) *
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
          (P.d : ℝ) ^ (t - i))
      = (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
          (ρ * ((P.d * Fintype.card V : ℕ) : ℝ)) := by
    rw [hρ, ← P.ziKernel_dart_sum_eq_rho t sigmaTilde hd,
      ← P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernel t sigmaTilde m m' : ℝ))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    ring
  rw [hnum]
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [div_eq_iff (ne_of_gt hNpos)]
  -- d^{i-1}·d^{t-i}·(ρ·(d·|V|)) = ρ·(|V|·dᵗ)
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  have : (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = ρ * ((Fintype.card V : ℝ) *
          ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [this, hpow]

/-- **The Lemma 6.3 diagonal hypothesis `hdiag`.**
`∑_{i∈I} E[Zᵢ] = |I|·ρ`, given the length-recomposition regime for each middle index.
Each summand is `ρ` by `expectZi_eq_rho`, so the sum is `|I|·ρ`. -/
theorem sum_expectZi_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V]
    (hreg : ∀ i ∈ middleWindow t,
      1 ≤ i ∧ i ≤ t ∧
      i - 1 + (t - (i - 1)) = t ∧
      1 + (t - (i - 1) - 1) = t - (i - 1) ∧
      t - (i - 1) - 1 = t - i) :
    ∑ i ∈ middleWindow t, P.expectZi t sigmaTilde i =
      ((middleWindow t).card : ℝ) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph := by
  rw [Finset.sum_congr rfl fun i hi => by
    obtain ⟨h1, hle, hit, hb, hti⟩ := hreg i hi
    exact P.expectZi_eq_rho t sigmaTilde hd i h1 hle hit hb hti]
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The first moment `lemma_6_2_closed` -/

/-- **Dinur Lemma 6.2 (first moment).**  `E[N] ≥ c1·√t·ρ` in the
form used by `amplification_envelope`, with the per-index lower bound
supplied by `expectNi_ge_of_selfLoop` under its explicit matching bounds.

For every middle index `i ∈ I`, the hypothesis `hreg` collects the asymptotic window
regime (the length-recomposition splits `1 ≤ i`, `i ≤ t`, `hit`/`hb`/`hti`) together
with the Eq-9 per-vertex self-loop lower bounds
`prefixVertexMatch m ≥ c0·d^{i-1}`, `suffixVertexMatch m' ≥ c0·d^{t-i}` (the binomial
argument of Dinur Eq 9–10).  Each per-index lower bound `c0²·ρ ≤ E[Nᵢ]` is then
`expectNi_ge_of_selfLoop`; summed over the window and combined with the window-size
fact `hwin : c1·√t ≤ c0²·|I|` (`|I| ≈ √2·√t`), this gives `c1·√t·ρ ≤ E[N]`. -/
theorem lemma_6_2_closed (P : PoweringData V S) (hd : 0 < P.d) [Nonempty V]
    [Nonempty S] (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (c0 c1 : ℝ) (hc0 : 0 < c0)
    (hrho : 0 ≤ P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (hreg : ∀ i ∈ middleWindow t,
      1 ≤ i ∧ i ≤ t ∧
      i - 1 + (t - (i - 1)) = t ∧
      1 + (t - (i - 1) - 1) = t - (i - 1) ∧
      t - (i - 1) - 1 = t - i ∧
      (∀ m, (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤ P.prefixVertexMatch t sigmaTilde i m) ∧
      (∀ m', (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤ P.suffixVertexMatch t sigmaTilde i m'))
    (hwin : c1 * Real.sqrt t ≤ (c0 ^ 2) * ((middleWindow t).card : ℝ)) :
    c1 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph ≤
      P.expectNcount t sigmaTilde := by
  -- E[N] = ∑_{i∈I} E[Nᵢ] ≥ ∑_{i∈I} c0²·ρ = |I|·c0²·ρ ≥ c1·√t·ρ.
  rw [expectNcount_eq_sum_expectNi]
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  -- each E[Nᵢ] ≥ c0²·ρ via `expectNi_ge_of_selfLoop`.
  have hlb : ∑ i ∈ middleWindow t, (c0 ^ 2) * ρ ≤
      ∑ i ∈ middleWindow t, P.expectNi t sigmaTilde i := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1, hle, hit, hb, hti, hpref, hsuf⟩ := hreg i hi
    exact P.expectNi_ge_of_selfLoop t sigmaTilde i hc0 hd h1 hle hit hb hti hpref hsuf
  rw [Finset.sum_const, nsmul_eq_mul] at hlb
  refine le_trans ?_ hlb
  -- c1·√t·ρ ≤ |I|·(c0²·ρ): from c1·√t ≤ c0²·|I| and ρ ≥ 0.
  have hmul : c1 * Real.sqrt t * ρ ≤ ((c0 ^ 2) * ((middleWindow t).card : ℝ)) * ρ :=
    mul_le_mul_of_nonneg_right hwin hrho
  calc c1 * Real.sqrt t * ρ
      ≤ ((c0 ^ 2) * ((middleWindow t).card : ℝ)) * ρ := hmul
    _ = ((middleWindow t).card : ℝ) * ((c0 ^ 2) * ρ) := by ring

end PoweringData

end
end PCP.Dinur
