import PCP.Dinur.Powering.WalkFactorization
import PCP.Dinur.Amplification.MomentBounds
import PCP.Dinur.Amplification.SuffixFactorization
import PCP.Dinur.Amplification.BaseGraphBridge
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# First-moment (Eq 8) factorization of `E[Nᵢ]` (Dinur §6.1)

This module is the **first-moment analogue** of `PCP.Dinur.Amplification.SuffixFactorization`
(which factors the second moment `E[ZᵢZⱼ]`).  Its subject is Dinur's Eq (8)
factorization of the per-index first moment `E[Nᵢ]`:

> `E[Nᵢ] = ρ · pᵤ · p_v`,

where `ρ = rejectingEdgeFrac` is the rejecting-edge fraction, `pᵤ` is the
prefix-walk marginal probability that the start `v₀ = u` reads its `(i-1)`-step
endpoint `v_{i-1}` at the popular value, and `p_v` is the symmetric suffix-walk
marginal for the endpoint `v_t`.  As a formal identity the file
proves the edge-indexed form `expectNi_eq_edgeWeighted`, in which the prefix and suffix
marginals are taken per vertex; the product form needs the self-loop binomial bound
`pᵤ, p_v ≥ τ/(2|Σ|)` (Eq 9), which is not proved here and enters the final reduction
`expectNi_ge_of_selfLoop` as hypotheses.

## Structure (mirroring `SuffixFactorization`)

* **STEP 1 (Nᵢ as a 3-part product).**  `Nᵢ(e)` is the product of three `{0,1}`
  indicators:
  - the `i`-th-edge `F`-indicator `ZiKernel σ v_{i-1} v_i` (clauses 1–2 of
    `hitByEdge`), depending on the `i`-th edge;
  - the **prefix opinion-match** indicator `prefixMatchKernel u v_{i-1}` (clauses
    3, 5), depending only on the start `u = v₀` and the midpoint `v_{i-1}`; and
  - the **suffix opinion-match** indicator `suffixMatchKernel w v_i` (clauses
    4, 6), depending only on the endpoint `w = v_t` and `v_i`.
  Proven as a `{0,1}`-natural identity (`Ni_eq_triple_product`) and cast to `ℝ`
  (`Ni_real_eq_product`).

* **STEP 2 (three-way walk split).**  Via `PoweringData.walkSpace_sum_split`
  with the split `a = i-1`, `b = t-(i-1)`, the sum of `Nᵢ` over `walkSpace t`
  factors over the start `u`, the midpoint `m = v_{i-1}`, the length-`(i-1)`
  prefix `q : u → m`, the endpoint `w`, and the length-`(t-(i-1))` suffix
  `r : m → w`.  The prefix opinion-match factor `prefixMatchKernel u m` then
  depends only on `(u, m)` (not on the prefix walk interior), so it pulls out
  front of the prefix/suffix sums (`expectNi_eq_prefixWeighted`), leaving the
  edge·suffix factor as a suffix-walk statistic.  This is the Eq-8 split
  (the analogue of `crossSuffix_sum_firstStep`).

* **STEP 3 (define `pᵤ`, `p_v`, identify the edge factor as `ρ`).**  The file defines
  the marginals `prefixMatchProb` (Dinur's `pᵤ`) and `suffixMatchProb`
  (`p_v`), and uses `PoweringData.rejectingEdgeFrac_baseGraph_eq` for the
  edge-`F`-average `= ρ`.

* **STEP 4 (the Eq-9 reduction).**  `expectNi_ge_of_selfLoop`: given the per-vertex
  Eq-9 lower bounds on the prefix and suffix marginals as hypotheses, `c0² · ρ ≤ E[Nᵢ]`.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## STEP 1 — the two opinion-match kernels and the 3-part product -/

/-- The **prefix opinion-match indicator** as a pure function of the start `u = v₀`
and a candidate middle vertex `a = v_{i-1}`: `1` iff the start's opinion of `a`
reads the popular value `σ a` *and* `a` lies in `u`'s `⌈t/2⌉`-ball, else `0`.
These are exactly clauses 3 and 5 of `hitByEdge`.  It depends on the walk only
through the start `u` and the midpoint `a` (not the prefix interior), so it pulls
out of the prefix sum in the Eq-8 factorization. -/
noncomputable def prefixMatchKernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (u a : V) : ℕ :=
  let σ := P.popularOpinion t sigmaTilde
  if P.opinionAt t sigmaTilde u a = σ a ∧ a ∈ P.ballFinset t u then 1 else 0

/-- The **suffix opinion-match indicator** as a pure function of the endpoint
`w = v_t` and a candidate middle vertex `b = v_i`: `1` iff the endpoint's opinion
of `b` reads the popular value `σ b` *and* `b` lies in `w`'s `⌈t/2⌉`-ball, else
`0`.  These are clauses 4 and 6 of `hitByEdge`. -/
noncomputable def suffixMatchKernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (w b : V) : ℕ :=
  let σ := P.popularOpinion t sigmaTilde
  if P.opinionAt t sigmaTilde w b = σ b ∧ b ∈ P.ballFinset t w then 1 else 0

/-- **STEP 1 (the 3-part product, `{0,1}`-natural form).**  `Nᵢ(e)` is the product
of the three indicators: the `i`-th-edge `F`-indicator `ZiKernel`, the prefix
opinion-match `prefixMatchKernel`, and the suffix opinion-match `suffixMatchKernel`.

This is Dinur's Definition 6.1 decomposition: the six conjuncts of `hitByEdge`
split as (1,2) = `ZiKernel`, (3,5) = `prefixMatchKernel`, (4,6) =
`suffixMatchKernel`.  Proven by case-splitting on each conjunct. -/
theorem Ni_eq_triple_product [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    P.Ni t sigmaTilde x i =
      P.ZiKernel t sigmaTilde (x.2.2.getVert (i - 1)) (x.2.2.getVert i) *
      P.prefixMatchKernel t sigmaTilde x.1 (x.2.2.getVert (i - 1)) *
      P.suffixMatchKernel t sigmaTilde x.2.1 (x.2.2.getVert i) := by
  simp only [Ni, ZiKernel, prefixMatchKernel, suffixMatchKernel]
  by_cases h : P.hitByEdge t sigmaTilde x i
  · have h' := h
    unfold hitByEdge at h'
    rw [ite_eq_left h]
    split_ifs <;> simp_all
  · have h' := h
    unfold hitByEdge at h'
    rw [ite_eq_right h]
    split_ifs <;> simp_all

/-- **STEP 1 (real form).**  The cast of `Ni_eq_triple_product` to `ℝ`: the real
`Nᵢ(e)` is the product of the three real-cast indicators. -/
theorem Ni_real_eq_product [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    (P.Ni t sigmaTilde x i : ℝ) =
      (P.ZiKernel t sigmaTilde (x.2.2.getVert (i - 1)) (x.2.2.getVert i) : ℝ) *
      (P.prefixMatchKernel t sigmaTilde x.1 (x.2.2.getVert (i - 1)) : ℝ) *
      (P.suffixMatchKernel t sigmaTilde x.2.1 (x.2.2.getVert i) : ℝ) := by
  rw [P.Ni_eq_triple_product t sigmaTilde x i]
  push_cast
  ring

/-! ## STEP 2 — the prefix/edge·suffix walk split of `E[Nᵢ]` -/

omit [Fintype S] [DecidableEq S] in
/-- For a length-`a` prefix `q : u → m` and a suffix `r : m → w`, the `k`-th vertex
(`k ≥ a`) of `q.append r` is the `(k-a)`-th vertex of `r`.  (Generalizes
`getVert_one_append` to arbitrary prefix length `a`.) -/
theorem getVert_append_prefix [Nonempty S] (P : PoweringData V S)
    {u m w : V} (q : P.toGraph.Walk u m) (r : P.toGraph.Walk m w)
    {a : ℕ} (hq : q.length = a) {k : ℕ} (hk : a ≤ k) :
    (q.append r).getVert k = r.getVert (k - a) := by
  rw [SimpleGraph.Walk.getVert_append, ite_eq_right (by rw [hq]; omega), hq]

/-- The **edge·suffix statistic** `niSuffixStat i ⟨m, w, r⟩`: the product of the
first-edge `F`-indicator `ZiKernel m (r.getVert 1)` and the suffix opinion-match
`suffixMatchKernel w (r.getVert 1)` (as a real number).  For `i ≥ 1` this is the
`ZiKernel·suffixMatch` part of `Nᵢ` once `m = v_{i-1}`, `r = e.drop (i-1)` (so
`v_i = r.getVert 1`); it depends only on the midpoint `m`, the endpoint `w`, and
the length-`(t-(i-1))` suffix `r` — *not* on the start `u` or the prefix. -/
noncomputable def niSuffixStat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (mwr : (m : V) × (w : V) × P.toGraph.Walk m w) : ℝ :=
  (P.ZiKernel t sigmaTilde mwr.1 (mwr.2.2.getVert 1) : ℝ) *
    (P.suffixMatchKernel t sigmaTilde mwr.2.1 (mwr.2.2.getVert 1) : ℝ)

/-- **STEP 2 (pointwise factorization on a reassembled walk).**  For `1 ≤ i`, a
length-`(i-1)` prefix `q : u → m` and a suffix `r : m → w`, the real `Nᵢ` of the
reassembled walk `⟨u, w, q.append r⟩` factors as

  `Nᵢ ⟨u, w, q.append r⟩
     = prefixMatchKernel u m · niSuffixStat ⟨m, w, r⟩`,

the first factor depending only on the start `u` and the midpoint `m`, the second
only on the midpoint/endpoint/suffix.  This is the Eq-8 split (the analogue
of `crossSuffixStat_append_eq`), proven via `Ni_real_eq_product` and the
`getVert` rewrites. -/
theorem Ni_real_append_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (hi : 1 ≤ i)
    {u m w : V} (q : P.toGraph.Walk u m) (r : P.toGraph.Walk m w)
    (hq : q.length = i - 1) :
    (P.Ni t sigmaTilde ⟨u, w, q.append r⟩ i : ℝ) =
      (P.prefixMatchKernel t sigmaTilde u m : ℝ) *
        P.niSuffixStat t sigmaTilde ⟨m, w, r⟩ := by
  rw [P.Ni_real_eq_product t sigmaTilde ⟨u, w, q.append r⟩ i]
  unfold niSuffixStat
  -- `v_{i-1} = (q.append r).getVert (i-1) = m`; `v_i = (q.append r).getVert i = r.getVert 1`.
  have hmid : (q.append r).getVert (i - 1) = m := by
    rw [← hq, getVert_length_append]
  have hcur : (q.append r).getVert i = r.getVert 1 := by
    rw [getVert_append_prefix P q r hq (by omega)]
    congr 1
    omega
  simp only []
  rw [hmid, hcur]
  ring

/-- **STEP 2 (the Eq-8 walk split).**  For a middle index with `1 ≤ i` and
the split `t = (i-1) + (t-(i-1))`, the per-index first moment factors through the
prefix/edge·suffix decomposition of the uniform walk measure:

  `E[Nᵢ] = (∑_u ∑_m #(length-(i-1) walks u→m) · prefixMatchKernel u m ·
      (∑_w ∑_{r : length-(t-(i-1)) walk m→w} niSuffixStat ⟨m, w, r⟩)) / |walkSpace t|`.

This is the Eq-8 factorization: picking a uniform length-`t` walk is the
same as picking a start `u`, a length-`(i-1)` prefix to the midpoint `m = v_{i-1}`,
and a length-`(t-(i-1))` suffix; the prefix opinion-match factor `prefixMatchKernel
u m` depends only on `(u, m)` (so its only walk dependence is through the prefix
*count* `#(length-(i-1) walks u→m)` — Dinur's prefix marginal `pᵤ`), and the
edge·suffix factor `niSuffixStat ⟨m, w, r⟩` is the symmetric suffix marginal.
Proven via `PoweringData.walkSpace_sum_split` and `Ni_real_append_eq`. -/
theorem expectNi_eq_prefixWeighted [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ)
    (hi : 1 ≤ i) (hit : i - 1 + (t - (i - 1)) = t) :
    P.expectNi t sigmaTilde i =
      (∑ u : V, ∑ m : V,
        ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
          (P.prefixMatchKernel t sigmaTilde u m : ℝ) *
          (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
            P.niSuffixStat t sigmaTilde ⟨m, w, r⟩)) /
        ((P.walkSpace t).card : ℝ) := by
  unfold expectNi walkAvg
  congr 1
  -- numerator: ∑_x Ni = ∑_x (split), then factor the prefix out of the q/w/r sums.
  have hsplit := P.walkSpace_sum_split (i - 1) (t - (i - 1))
    (fun x => (P.Ni t sigmaTilde x i : ℝ))
  rw [hit] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  -- factor `Ni` along `q.append r` and pull the prefix out of the inner sums.
  have hpt : ∀ q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
      (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
          (P.Ni t sigmaTilde ⟨u, w, q.append r⟩ i : ℝ)) =
        (P.prefixMatchKernel t sigmaTilde u m : ℝ) *
          (∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
            P.niSuffixStat t sigmaTilde ⟨m, w, r⟩) := by
    intro q hq
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact P.Ni_real_append_eq t sigmaTilde i hi q r hq
  rw [Finset.sum_congr rfl hpt]
  -- The summand no longer depends on q; the q-sum gives `#WL(i-1) u m` copies.
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## STEP 3 — the first-edge (ρ) split of `niSuffixStat` and the marginals -/

omit [Fintype S] [DecidableEq S] in
/-- For a length-`1` prefix `p : m → m'` and any suffix `r' : m' → w`, the `1`-st
vertex of `p.append r'` is `m'` (the gluing vertex). -/
theorem getVert_one_append_one [Nonempty S] (P : PoweringData V S)
    {m m' w : V} (p : P.toGraph.Walk m m') (r' : P.toGraph.Walk m' w)
    (hp : p.length = 1) :
    (p.append r').getVert 1 = m' := by
  rw [getVert_append_prefix P p r' hp (le_refl 1), Nat.sub_self,
    SimpleGraph.Walk.getVert_zero]

/-- **STEP 3 (first-edge split of `niSuffixStat`, pointwise).**  For a length-`1`
prefix `p : m → m'` and a suffix `r' : m' → w`, the edge·suffix statistic on the
reassembled suffix walk `p.append r'` factors as

  `niSuffixStat ⟨m, w, p.append r'⟩
     = (ZiKernel m m') · (suffixMatchKernel w m')`,

the first factor being the `i`-th-edge `F`-indicator (the `ρ`-weight, depending
only on the edge `(m, m')`), the second the suffix opinion match at the post-edge
vertex `m' = v_i` (depending only on `(w, m')`).  Proven via
`getVert_one_append_one`. -/
theorem niSuffixStat_append_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    {m m' w : V} (p : P.toGraph.Walk m m') (r' : P.toGraph.Walk m' w)
    (hp : p.length = 1) :
    P.niSuffixStat t sigmaTilde ⟨m, w, p.append r'⟩ =
      (P.ZiKernel t sigmaTilde m m' : ℝ) *
        (P.suffixMatchKernel t sigmaTilde w m' : ℝ) := by
  unfold niSuffixStat
  simp only []
  rw [getVert_one_append_one P p r' hp]

/-- **STEP 3 (first-edge suffix-sum factorization).**  For a suffix length
`b ≥ 1` with `b = 1 + (b-1)`, the inner edge·suffix sum over length-`b` walks
`r : m → w` factors over the first step:

  `∑_{r : len-b walk m→w} niSuffixStat ⟨m, w, r⟩
     = ∑_{m'} ∑_{p : len-1 walk m→m'} ∑_{r' : len-(b-1) walk m'→w}
         (ZiKernel m m') · (suffixMatchKernel w m')`.

The first-edge `F`-indicator `ZiKernel m m'` (the `ρ`-weight, depending only on the
first neighbour `m'`) is pulled out, leaving the suffix opinion match at `m' = v_i`.
This is Dinur's "pick a uniform first edge `(v_{i-1}, v_i)`, then a uniform length-
`(t-i)` suffix", proven via `PoweringData.sum_walk_eq_sum_split` (the
`a = 1` split) and `niSuffixStat_append_eq`. -/
theorem niSuffix_sum_firstStep [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (b : ℕ) (hb : 1 + (b - 1) = b) (m w : V) :
    (∑ r ∈ P.toGraph.finsetWalkLength b m w,
        P.niSuffixStat t sigmaTilde ⟨m, w, r⟩) =
      ∑ m' : V, ∑ _p ∈ P.toGraph.finsetWalkLength 1 m m',
        ∑ _r' ∈ P.toGraph.finsetWalkLength (b - 1) m' w,
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
            (P.suffixMatchKernel t sigmaTilde w m' : ℝ) := by
  have hsplit := sum_walk_eq_sum_split P.toGraph 1 (b - 1) m w
    (fun r => P.niSuffixStat t sigmaTilde ⟨m, w, r⟩)
  rw [hb] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl fun m' _ => ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
  refine Finset.sum_congr rfl fun r' _ => ?_
  exact P.niSuffixStat_append_eq t sigmaTilde p r' hp

/-! ## STEP 1bis — the `d`-regularity marginal (column-sum) identities

The Eq-8 decoupling rests on the fact that, in a `d`-regular graph, *both* the
row-sum `∑_v #(walks u→v) = dᵗ` (`sum_card_finsetWalkLength_eq_pow`, the start-`u`
marginal) *and* the **column-sum** `∑_u #(walks u→m) = dᵗ` (the endpoint-`m`
marginal) are uniform.  The column-sum is the "reverse walk count":
reversing a walk is a length-preserving bijection between length-`n` walks `u → m`
and length-`n` walks `m → u`, so `#(walks u→m) = #(walks m→u)` and the column-sum
collapses to the row-sum.  These uniform marginals are what allow
the entangled prefix/edge/suffix sum to factor as the product `ρ · pᵤ · p_v`. -/

omit [Fintype S] [DecidableEq S] in
/-- **Walk-reversal card symmetry.**  In any `SimpleGraph` (loopless or not), the
number of length-`n` walks `u → m` equals the number of length-`n` walks `m → u`:
walk reversal (`SimpleGraph.Walk.reverse`) is a length-preserving involution, hence
a bijection between the two `finsetWalkLength` Finsets. -/
theorem card_finsetWalkLength_reverse (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (u m : V) :
    (G.finsetWalkLength n u m).card = (G.finsetWalkLength n m u).card := by
  refine Finset.card_nbij' (fun p => p.reverse) (fun p => p.reverse) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, SimpleGraph.mem_finsetWalkLength_iff] at hp ⊢
    rw [SimpleGraph.Walk.length_reverse, hp]
  · intro p hp
    simp only [Finset.mem_coe, SimpleGraph.mem_finsetWalkLength_iff] at hp ⊢
    rw [SimpleGraph.Walk.length_reverse, hp]
  · intro p _; exact SimpleGraph.Walk.reverse_reverse p
  · intro p _; exact SimpleGraph.Walk.reverse_reverse p

omit [Fintype S] [DecidableEq S] in
/-- **Column-sum walk count `= dⁿ` (the endpoint marginal).**  In a `d`-regular
graph, the total number of length-`n` walks *ending* at a fixed vertex `m` (summed
over all starts `u`) is `dⁿ`, the column-sum analogue of
`sum_card_finsetWalkLength_eq_pow`.  Proven by reversing each walk
(`card_finsetWalkLength_reverse`) to reduce to the start-marginal row-sum. -/
theorem sum_card_finsetWalkLength_eq_pow_col (P : PoweringData V S) (n : ℕ) (m : V) :
    ∑ u : V, (P.toGraph.finsetWalkLength n u m).card = P.d ^ n := by
  have : ∀ u : V, (P.toGraph.finsetWalkLength n u m).card
      = (P.toGraph.finsetWalkLength n m u).card :=
    fun u => card_finsetWalkLength_reverse P.toGraph n u m
  rw [Finset.sum_congr rfl fun u _ => this u]
  exact P.sum_card_finsetWalkLength_eq_pow n m

omit [Fintype S] [DecidableEq S] in
/-- **Sample-space cardinality `= |V|·dᵗ`.**  Combining `walkSpace_card`
(`|walkSpace t| = ∑_u ∑_v #(walks u→v)`) with the start-marginal row-sum
`∑_v #(walks u→v) = dᵗ` gives `|walkSpace t| = |V|·dᵗ`. -/
theorem walkSpace_card_eq_pow (P : PoweringData V S) (t : ℕ) :
    (P.walkSpace t).card = Fintype.card V * P.d ^ t := by
  rw [P.walkSpace_card]
  rw [Finset.sum_congr rfl fun u _ => P.sum_card_finsetWalkLength_eq_pow t u]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ## STEP 3 — the marginals `pᵤ`, `p_v` and the edge factor `= ρ` -/

/-- **Dinur's prefix marginal `pᵤ`** — `Pr[X_{u, i-1} = σ(u)]` of Eq (8): the
prefix-walk average of the start-opinion-match indicator.  Concretely, summing over
all length-`(i-1)` walks (from every start `u` to every midpoint `m`) of the
prefix opinion-match `prefixMatchKernel u m`, normalized by the total length-`(i-1)`
walk count `|V|·d^{i-1}`.  (This is the marginal whose Eq-9 lower bound
`pᵤ ≥ τ/(2|Σ|)` is the self-loop binomial step.) -/
noncomputable def prefixMatchProb [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) : ℝ :=
  (∑ u : V, ∑ m : V,
    ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
      (P.prefixMatchKernel t sigmaTilde u m : ℝ)) /
    ((P.walkSpace (i - 1)).card : ℝ)

/-- **Dinur's suffix marginal `p_v`** — `Pr[X_{v, t-i} = σ(v)]` of Eq (8): the
suffix-walk average of the endpoint-opinion-match indicator, symmetric to `pᵤ`.
Summing over all length-`(t-i)` walks (from every post-edge vertex `m'` to every
endpoint `w`) of the suffix opinion-match `suffixMatchKernel w m'`, normalized by
the total length-`(t-i)` walk count. -/
noncomputable def suffixMatchProb [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) : ℝ :=
  (∑ m' : V, ∑ w : V,
    ((P.toGraph.finsetWalkLength (t - i) m' w).card : ℝ) *
      (P.suffixMatchKernel t sigmaTilde w m' : ℝ)) /
    ((P.walkSpace (t - i)).card : ℝ)

/-- **STEP 3 (edge factor = `ρ`).**  The single-step edge `F`-indicator sum over
all darts equals `ρ · (d · |V|)`: the rejecting fraction `ρ = rejectingEdgeFrac`
of the canonical base graph, scaled by the dart count.  Directly from
`PoweringData.rejectingEdgeFrac_baseGraph_eq` (which identifies `ρ` with the
single-step `ZiKernel` dart-average). -/
theorem ziKernel_dart_sum_eq_rho [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d)
    [Nonempty V] :
    (∑ d : P.toGraph.Dart, (P.ZiKernel t sigmaTilde d.fst d.snd : ℝ)) =
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph * ((P.d * Fintype.card V : ℕ) : ℝ) := by
  rw [P.rejectingEdgeFrac_baseGraph_eq t sigmaTilde]
  have hpos : ((P.d * Fintype.card V : ℕ) : ℝ) ≠ 0 := by
    have : 0 < P.d * Fintype.card V := Nat.mul_pos hd Fintype.card_pos
    exact_mod_cast this.ne'
  field_simp

/-- **STEP 2 ∘ STEP 3 (the full Eq-8 three-way split).**  For a middle index
with `1 ≤ i` and the splits `t = (i-1) + (t-(i-1))` and `t-(i-1) = 1 + (t-i)`, the
per-index first moment factors over the *prefix*, the *`i`-th edge*, and the
*suffix*:

  `E[Nᵢ] = (∑_u ∑_m #(len-(i-1) walks u→m) · prefixMatchKernel u m ·
       ∑_{m'} ZiKernel m m' · ∑_w #(len-(t-i) walks m'→w) · suffixMatchKernel w m')
     / |walkSpace t|`.

This is Dinur's Eq (8) made explicit: the uniform length-`t` walk decomposes as a
length-`(i-1)` prefix `u → v_{i-1} = m`, the `i`-th edge `(m, m') = (v_{i-1}, v_i)`,
and a length-`(t-i)` suffix `m' → v_t = w`; the prefix opinion-match factor depends
only on `(u, m)`, the edge `F`-indicator `ZiKernel m m'` is the `ρ`-weight, and the
suffix opinion-match factor depends only on `(w, m')`.  Proven by chaining
`expectNi_eq_prefixWeighted` (the prefix split) with `niSuffix_sum_firstStep` (the
first-edge split).

The three sums correspond to Dinur's `ρ · pᵤ · p_v` (`ziKernel_dart_sum_eq_rho`,
`prefixMatchProb`, `suffixMatchProb`); the lower bound on `E[Nᵢ]` additionally needs
the Eq-9 self-loop bound `pᵤ, p_v ≥ τ/(2|Σ|)`. -/
theorem expectNi_eq_threeWaySplit [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ)
    (hi : 1 ≤ i) (hit : i - 1 + (t - (i - 1)) = t)
    (hb : 1 + (t - (i - 1) - 1) = t - (i - 1)) :
    P.expectNi t sigmaTilde i =
      (∑ u : V, ∑ m : V,
        ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
          (P.prefixMatchKernel t sigmaTilde u m : ℝ) *
          (∑ m' : V, ∑ _p ∈ P.toGraph.finsetWalkLength 1 m m',
            ∑ w : V, ∑ _r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
              (P.ZiKernel t sigmaTilde m m' : ℝ) *
                (P.suffixMatchKernel t sigmaTilde w m' : ℝ))) /
        ((P.walkSpace t).card : ℝ) := by
  rw [P.expectNi_eq_prefixWeighted t sigmaTilde i hi hit]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  -- inner edge·suffix sum: split the length-`(t-(i-1))` walk at its first step,
  -- then swap the freed `m'`-sum past the outer `w`-sum.
  rw [Finset.sum_congr rfl fun w _ =>
    P.niSuffix_sum_firstStep t sigmaTilde (t - (i - 1)) hb m w]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm (s := P.toGraph.finsetWalkLength 1 m m')
    (t := (Finset.univ : Finset V))]

/-! ## STEP 2bis — the edge-weighted collapse of `E[Nᵢ]`

Dinur's Eq (8) *product* `E[Nᵢ] = ρ · pᵤ · p_v` (with the **global**
marginals `prefixMatchProb`, `suffixMatchProb`) is *not* a literal algebraic
identity in the loopless model: as Dinur's derivation makes explicit, `pᵤ` and
`p_v` are the prefix/suffix match probabilities *conditioned on the `i`-th edge
`(u, v) = (v_{i-1}, v_i)`*, so the factorization holds **per edge** and the global
product only follows once the uniform Eq-9 bound `pᵤ, p_v ≥ τ/(2|Σ|)` (which is
edge-independent) is in hand.  What *is* an identity is the **edge-indexed
collapse**: the entangled prefix/edge/suffix sum decouples into a sum over the
`i`-th edge `(m, m')` of `ZiKernel m m'` weighted by the per-vertex prefix marginal
at `m` and the per-vertex suffix marginal at `m'`.  The lower bound on `E[Nᵢ]`
then follows once the per-vertex marginals are bounded below (the Eq-9 step). -/

/-- **Per-vertex prefix marginal numerator** at edge-start `m = v_{i-1}`: the total
over all starts `u` and length-`(i-1)` prefix walks `u → m` of the prefix
opinion-match `prefixMatchKernel u m`.  Dividing by the per-vertex prefix walk
count `d^{i-1}` (= `sum_card_finsetWalkLength_eq_pow_col`) gives Dinur's per-edge
`pᵤ = Pr_{v₀}[~σ(v₀)^m = σ(m)]`.  This is the factor that multiplies the `i`-th
edge `(m, m')` in the edge-indexed collapse. -/
noncomputable def prefixVertexMatch [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m : V) : ℝ :=
  ∑ u : V, ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
    (P.prefixMatchKernel t sigmaTilde u m : ℝ)

/-- **Per-vertex suffix marginal numerator** at the post-edge vertex `m' = v_i`:
the total over all endpoints `w` and length-`(t-i)` suffix walks `m' → w` of the
suffix opinion-match `suffixMatchKernel w m'`.  Dividing by `d^{t-i}` gives Dinur's
per-edge `p_v = Pr_{vₜ}[~σ(vₜ)^{m'} = σ(m')]`. -/
noncomputable def suffixVertexMatch [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) (m' : V) : ℝ :=
  ∑ w : V, ((P.toGraph.finsetWalkLength (t - i) m' w).card : ℝ) *
    (P.suffixMatchKernel t sigmaTilde w m' : ℝ)

omit [Fintype S] [DecidableEq S] in
/-- **Constant-summand collapse over a `finsetWalkLength` set.**  When a summand
does not depend on the walk `p`, the sum over `finsetWalkLength a m m'` of it is the
walk count `#WL(a)(m, m')` times the summand. It turns the inner `WL1`/`WL(t-i)` sums into
walk-count coefficients. -/
theorem sum_finsetWalkLength_const [Nonempty S] (P : PoweringData V S)
    (a : ℕ) (m m' : V) (c : ℝ) :
    (∑ _p ∈ P.toGraph.finsetWalkLength a m m', c)
      = ((P.toGraph.finsetWalkLength a m m').card : ℝ) * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **STEP 2bis (the edge-indexed collapse of `E[Nᵢ]`).**  For a middle
index with `1 ≤ i` and the splits `t = (i-1) + (t-(i-1))`, `t-(i-1) = 1 + (t-i)`, the
per-index first moment collapses to a sum over the `i`-th edge `(m, m')`:

  `E[Nᵢ] = (∑_m ∑_{m'} #(len-1 walks m→m') · ZiKernel m m'
              · prefixVertexMatch m · suffixVertexMatch m') / |walkSpace t|`,

where `prefixVertexMatch m` is the per-vertex prefix marginal at the edge-start
`m = v_{i-1}` and `suffixVertexMatch m'` the per-vertex suffix marginal at the
post-edge vertex `m' = v_i`.  This is the Eq-8 decoupling: the prefix
(through `m` only) and the suffix (through `m'` only) detach from one another and
from the `i`-th edge, leaving a single edge-indexed sum.  Proven by collapsing
the `WL1`/`WL(t-i)` inner sums to walk counts (`sum_finsetWalkLength_const`), pulling
the start-`u` sum into `prefixVertexMatch`, and reordering.

Passing to Dinur's *product* `ρ · pᵤ · p_v` requires the per-edge
uniformity of `prefixVertexMatch`/`suffixVertexMatch`, i.e. the Eq-9 self-loop
bound `pᵤ, p_v ≥ τ/(2|Σ|)`. -/
theorem expectNi_eq_edgeWeighted [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ)
    (hi : 1 ≤ i) (hit : i - 1 + (t - (i - 1)) = t)
    (hb : 1 + (t - (i - 1) - 1) = t - (i - 1)) (hti : t - (i - 1) - 1 = t - i) :
    P.expectNi t sigmaTilde i =
      (∑ m : V, ∑ m' : V,
        ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
          P.prefixVertexMatch t sigmaTilde i m *
          P.suffixVertexMatch t sigmaTilde i m') /
        ((P.walkSpace t).card : ℝ) := by
  rw [P.expectNi_eq_threeWaySplit t sigmaTilde i hi hit hb]
  congr 1
  -- The threeWaySplit numerator is
  --   ∑_u ∑_m #WL(i-1)(u,m)·PM(u,m) · (∑_{m'} ∑_{p∈WL1} ∑_w ∑_{r'∈WL(t-i)} Z·SM).
  -- The edge·suffix block depends on (m, m') only, so collapse the WL1/WL(t-i)
  -- sums to walk counts, pull the u-sum into prefixVertexMatch, and reorder.
  have hinner : ∀ m : V,
      (∑ m' : V, ∑ _p ∈ P.toGraph.finsetWalkLength 1 m m',
        ∑ w : V, ∑ _r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
            (P.suffixMatchKernel t sigmaTilde w m' : ℝ))
        = ∑ m' : V, ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.suffixVertexMatch t sigmaTilde i m' := by
    intro m
    refine Finset.sum_congr rfl fun m' _ => ?_
    -- collapse the w/r' sums: ∑_w ∑_{r'} Z·SM = Z · ∑_w #WL(t-i)(m',w)·SM(w,m').
    have hwr : (∑ w : V, ∑ _r' ∈ P.toGraph.finsetWalkLength (t - (i - 1) - 1) m' w,
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
            (P.suffixMatchKernel t sigmaTilde w m' : ℝ))
        = (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.suffixVertexMatch t sigmaTilde i m' := by
      unfold suffixVertexMatch
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [P.sum_finsetWalkLength_const (t - (i - 1) - 1) m' w, hti]
      ring
    rw [Finset.sum_congr rfl fun _p _ => hwr]
    rw [P.sum_finsetWalkLength_const 1 m m'
      ((P.ZiKernel t sigmaTilde m m' : ℝ) * P.suffixVertexMatch t sigmaTilde i m')]
    ring
  rw [Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun m _ => by rw [hinner m]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- ∑_u #WL(i-1)(u,m)·PM(u,m) · block(m) = prefixVertexMatch m · block(m).
  unfold prefixVertexMatch
  -- both sides equal (∑_u prefix(u,m)) · (∑_{m'} #WL1(m,m')·Z·suffixVertexMatch m');
  -- distribute and swap the two sums.
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ## STEP 2ter — bridging the per-vertex marginals to the global `pᵤ`, `p_v`

The global marginals `prefixMatchProb`/`suffixMatchProb` are exactly the
walk-count-weighted *averages* of the per-vertex marginals `prefixVertexMatch`/
`suffixVertexMatch`: summing the per-vertex prefix numerators over all edge-start
vertices `m` recovers the global prefix numerator (a `Finset.sum_comm`), which when
divided by `|walkSpace (i-1)| = |V|·d^{i-1}` is `prefixMatchProb`.  These identities
relate `expectNi_eq_edgeWeighted` to the Eq-8 product `ρ · pᵤ · p_v`. -/

/-- **Prefix bridge.**  Summing the per-vertex prefix marginal numerator
`prefixVertexMatch m` over all edge-start vertices `m` equals the global prefix
numerator `∑_u ∑_m #WL(i-1)(u,m)·prefixMatchKernel u m` (= `prefixMatchProb ·
|walkSpace (i-1)|`).  Pure `Finset.sum_comm` — the per-vertex view and the global
view of `pᵤ` agree. -/
theorem sum_prefixVertexMatch_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    (∑ m : V, P.prefixVertexMatch t sigmaTilde i m)
      = ∑ u : V, ∑ m : V,
          ((P.toGraph.finsetWalkLength (i - 1) u m).card : ℝ) *
            (P.prefixMatchKernel t sigmaTilde u m : ℝ) := by
  unfold prefixVertexMatch
  rw [Finset.sum_comm]

/-- **Suffix bridge.**  Summing the per-vertex suffix marginal numerator
`suffixVertexMatch m'` over all post-edge vertices `m'` equals the global suffix
numerator `∑_{m'} ∑_w #WL(t-i)(m',w)·suffixMatchKernel w m'` (= `suffixMatchProb ·
|walkSpace (t-i)|`).  Definitional: `suffixVertexMatch` is already the inner sum. -/
theorem sum_suffixVertexMatch_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    (∑ m' : V, P.suffixVertexMatch t sigmaTilde i m')
      = ∑ m' : V, ∑ w : V,
          ((P.toGraph.finsetWalkLength (t - i) m' w).card : ℝ) *
            (P.suffixMatchKernel t sigmaTilde w m' : ℝ) := by
  rfl

/-- **Prefix bridge (probability form).**  The global prefix marginal
`prefixMatchProb` is the `|walkSpace (i-1)|`-average of the per-vertex prefix
marginals: `prefixMatchProb = (∑_m prefixVertexMatch m) / |walkSpace (i-1)|`.
Directly from `sum_prefixVertexMatch_eq` and the definition of `prefixMatchProb`. -/
theorem prefixMatchProb_eq_avg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    P.prefixMatchProb t sigmaTilde i =
      (∑ m : V, P.prefixVertexMatch t sigmaTilde i m) /
        ((P.walkSpace (i - 1)).card : ℝ) := by
  unfold prefixMatchProb
  rw [P.sum_prefixVertexMatch_eq t sigmaTilde i]

/-- **Suffix bridge (probability form).**  The global suffix marginal
`suffixMatchProb` is the `|walkSpace (t-i)|`-average of the per-vertex suffix
marginals.  Directly from `sum_suffixVertexMatch_eq`. -/
theorem suffixMatchProb_eq_avg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) :
    P.suffixMatchProb t sigmaTilde i =
      (∑ m' : V, P.suffixVertexMatch t sigmaTilde i m') /
        ((P.walkSpace (t - i)).card : ℝ) := by
  unfold suffixMatchProb
  rw [P.sum_suffixVertexMatch_eq t sigmaTilde i]

/-! ## STEP 4 — the dart-sum bridge and the Eq-9 self-loop reduction

This section proves the first-moment reduction: given the Eq-9 per-vertex self-loop
lower bounds on the per-vertex marginals `prefixVertexMatch`/`suffixVertexMatch`
(the binomial argument of Dinur Eq 9–10) as hypotheses, `expectNi ≥ c0² · ρ`
(`expectNi_ge_of_selfLoop`).

The arithmetic spine:
* `expectNi_eq_edgeWeighted` collapses `E[Nᵢ]` to a single edge-indexed sum
  `(∑_m ∑_m' #WL1(m,m')·ZiKernel m m'·prefixVertexMatch m·suffixVertexMatch m')
   / |walkSpace t|`.
* `sum_wl1_eq_dart_sum` (STEP 4a) turns the `#WL1`-weighted edge sum into a dart
  sum (`#WL1(m,m') = 1` iff `m ~ m'`, i.e. exactly the darts).
* `ziKernel_dart_sum_eq_rho` evaluates the bare edge factor at `ρ·(d·|V|)`.
* `walkSpace_card_eq_pow` evaluates the normalizer at `|V|·dᵗ`.
* the per-vertex marginals are bounded below by `c0·d^{i-1}` / `c0·d^{t-i}` (the
  Eq-9 hypotheses), and `d^{i-1}·d^{t-i}·(d·|V|)/(|V|·dᵗ) = 1`. -/

omit [Fintype S] [DecidableEq S] in
/-- **STEP 4a (WL1-edge-sum ↔ dart-sum bridge).**  A `#(length-1 walks m→m')`-weighted
double sum over ordered vertex pairs equals the sum over darts: since
`#WL1(m, m') = 1` iff `m ~ m'` (and `0` otherwise), the `(m, m')`-pairs with nonzero
weight are exactly the oriented adjacent pairs, i.e. the darts.  Proven by rewriting
`#WL1` via `card_finsetWalkLength_one_real` (an adjacency indicator) and identifying
the indicator double sum with the dart sum through the dart Fintype equiv. -/
theorem sum_wl1_eq_dart_sum (P : PoweringData V S) (f : V → V → ℝ) :
    (∑ m : V, ∑ m' : V,
        ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) * f m m')
      = ∑ d : P.toGraph.Dart, f d.fst d.snd := by
  classical
  -- rewrite #WL1 as the adjacency indicator
  have hcard : ∀ m m' : V,
      ((P.toGraph.finsetWalkLength 1 m m').card : ℝ)
        = if P.toGraph.Adj m m' then 1 else 0 := by
    intro m m'
    rw [← adjPow_apply_eq_card_walks P.toGraph ℝ 1 m m', pow_one,
      SimpleGraph.adjMatrix_apply]
  simp only [hcard]
  -- the dart sum equals the indicator double sum over ordered pairs
  rw [← Finset.sum_product']
  -- drop the zero (non-adjacent) summands: ∑ over pairs with the indicator
  --   = ∑ over the adjacency-filtered pairs, of `f`.
  rw [show (∑ x ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
        (if P.toGraph.Adj x.1 x.2 then (1 : ℝ) else 0) * f x.1 x.2)
        = ∑ x ∈ ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
              (fun p => P.toGraph.Adj p.1 p.2), f x.1 x.2 from ?_]
  · -- the filtered ordered-adjacent-pair sum equals the dart sum (toProd is a bijection)
    refine (Finset.sum_bij (fun d _ => d.toProd) ?_ ?_ ?_ ?_).symm
    · intro d _; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, d.adj⟩
    · intro d₁ _ d₂ _ h; exact SimpleGraph.Dart.toProd_injective h
    · intro p hp; rw [Finset.mem_filter] at hp
      exact ⟨⟨p, hp.2⟩, Finset.mem_univ _, rfl⟩
    · intro d _; rfl
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : P.toGraph.Adj x.1 x.2 <;> simp [h]

omit [Fintype S] [DecidableEq S] in
/-- **Exponent collapse.**  For `1 ≤ i ≤ t`, `d^{i-1} · d^{t-i} · d = d^t`: the
prefix length `i-1`, the suffix length `t-i`, and the single `i`-th edge recompose
to the full walk length `t`.  (Used to cancel the per-edge normalizers against
`|walkSpace t| = |V|·dᵗ`.) -/
theorem pow_prefix_suffix_edge_eq (P : PoweringData V S) {i t : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ t) :
    (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ) = (P.d : ℝ) ^ t := by
  have h : (i - 1) + ((t - i) + 1) = t := by omega
  rw [mul_assoc, ← pow_succ, ← pow_add, h]

/-- **Per-edge summand lower bound.**  For an edge `(m, m')` with nonnegative weight
`w = #WL1(m,m')·ZiKernel m m' ≥ 0`, replacing the per-vertex marginals
`prefixVertexMatch m`, `suffixVertexMatch m'` by their Eq-9 lower bounds
`c0·d^{i-1}`, `c0·d^{t-i}` only decreases the summand:

  `c0²·d^{i-1}·d^{t-i}·w ≤ w · prefixVertexMatch m · suffixVertexMatch m'`.

Pure monotonicity of multiplication by nonnegatives. -/
theorem edge_summand_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c0 : ℝ} (hc0 : 0 < c0)
    (m m' : V) {w : ℝ} (hw : 0 ≤ w)
    (hpref : (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤ P.prefixVertexMatch t sigmaTilde i m)
    (hsuf : (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤ P.suffixVertexMatch t sigmaTilde i m') :
    (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * w ≤
      w * P.prefixVertexMatch t sigmaTilde i m *
        P.suffixVertexMatch t sigmaTilde i m' := by
  have hpref0 : 0 ≤ P.prefixVertexMatch t sigmaTilde i m :=
    le_trans (by positivity) hpref
  -- w · prefix · suffix ≥ w · (c0·d^{i-1}) · (c0·d^{t-i})
  have h1 : w * (c0 * (P.d : ℝ) ^ (i - 1)) * (c0 * (P.d : ℝ) ^ (t - i)) ≤
      w * P.prefixVertexMatch t sigmaTilde i m *
        P.suffixVertexMatch t sigmaTilde i m' := by
    apply mul_le_mul _ hsuf (by positivity) _
    · exact mul_le_mul_of_nonneg_left hpref hw
    · exact mul_nonneg hw hpref0
  calc (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * w
      = w * (c0 * (P.d : ℝ) ^ (i - 1)) * (c0 * (P.d : ℝ) ^ (t - i)) := by ring
    _ ≤ _ := h1

/-- **Edge-sum lower bound (Eq-9 substituted).**  Substituting the Eq-9 per-vertex
lower bounds into the edge-indexed numerator of `expectNi_eq_edgeWeighted` and
factoring out the (constant) `c0²·d^{i-1}·d^{t-i}` gives a clean lower bound by the
bare edge `F`-sum, which `sum_wl1_eq_dart_sum`/`ziKernel_dart_sum_eq_rho` evaluate
at `ρ·(d·|V|)`:

  `c0²·d^{i-1}·d^{t-i}·ρ·(d·|V|)
     ≤ ∑_m ∑_m' #WL1(m,m')·ZiKernel m m'·prefixVertexMatch m·suffixVertexMatch m'`.

Proven by termwise `edge_summand_ge` (with `w = #WL1·ZiKernel ≥ 0`), pulling out the
constant, and the dart-sum/`ρ` evaluation. -/
theorem edgeWeighted_num_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c0 : ℝ} (hc0 : 0 < c0)
    (hd : 0 < P.d) [Nonempty V]
    (hpref : ∀ m, (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤ P.prefixVertexMatch t sigmaTilde i m)
    (hsuf : ∀ m', (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤ P.suffixVertexMatch t sigmaTilde i m') :
    (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph * ((P.d * Fintype.card V : ℕ) : ℝ))
      ≤ ∑ m : V, ∑ m' : V,
          ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.prefixVertexMatch t sigmaTilde i m *
            P.suffixVertexMatch t sigmaTilde i m' := by
  -- LHS: rewrite ρ·(d·|V|) = ∑_d ZiKernel = ∑_m ∑_m' #WL1·ZiKernel, then pull the
  -- constant inside; RHS dominates termwise by `edge_summand_ge`.
  rw [← P.ziKernel_dart_sum_eq_rho t sigmaTilde hd,
    ← P.sum_wl1_eq_dart_sum (fun m m' => (P.ZiKernel t sigmaTilde m m' : ℝ))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m' _ => ?_
  have hw : (0 : ℝ) ≤ ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
      (P.ZiKernel t sigmaTilde m m' : ℝ) := by positivity
  have hge := P.edge_summand_ge t sigmaTilde i hc0 m m' hw (hpref m) (hsuf m')
  calc (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
          (P.ZiKernel t sigmaTilde m m' : ℝ))
      = (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
          (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ)) := rfl
    _ ≤ (((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ)) *
          P.prefixVertexMatch t sigmaTilde i m *
          P.suffixVertexMatch t sigmaTilde i m' := hge
    _ = ((P.toGraph.finsetWalkLength 1 m m').card : ℝ) *
            (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.prefixVertexMatch t sigmaTilde i m *
            P.suffixVertexMatch t sigmaTilde i m' := by ring

/-- **STEP 4 — the Eq-9 self-loop reduction.**  *Given* the Eq-9 per-vertex self-loop
lower bounds on the prefix/suffix
per-vertex marginals (the binomial argument of Dinur Eq 9–10) — namely
`prefixVertexMatch m ≥ c0·d^{i-1}` for every edge-start `m` and
`suffixVertexMatch m' ≥ c0·d^{t-i}` for every post-edge vertex `m'`, with the Dinur
constant `c0 = τ/(2|Σ|) > 0` — the per-index first moment satisfies

  `c0² · ρ ≤ E[Nᵢ]`,

the per-index first-moment lower bound used by `PoweringData.lemma_6_2_closed`.

**Proof.** `expectNi_eq_edgeWeighted` writes `E[Nᵢ] = E / |walkSpace t|`
with `E` the edge-indexed numerator and `|walkSpace t| = |V|·dᵗ` (`walkSpace_card_eq_pow`).
`edgeWeighted_num_ge` lower-bounds `E` by `c0²·d^{i-1}·d^{t-i}·ρ·(d·|V|)`, and
`pow_prefix_suffix_edge_eq` collapses `d^{i-1}·d^{t-i}·d = dᵗ`, so the lower bound is
exactly `c0²·ρ·(|V|·dᵗ) = c0²·ρ·|walkSpace t|`; dividing by the positive normalizer
gives `c0²·ρ ≤ E[Nᵢ]`.  The hypotheses `hpref`/`hsuf` are the Eq-9 binomial
step. -/
theorem expectNi_ge_of_selfLoop [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {c0 : ℝ} (hc0 : 0 < c0)
    (hd : 0 < P.d) [Nonempty V] (hi : 1 ≤ i) (hle : i ≤ t)
    (hit : i - 1 + (t - (i - 1)) = t) (hb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hti : t - (i - 1) - 1 = t - i)
    (hpref : ∀ m, (c0 : ℝ) * (P.d : ℝ) ^ (i - 1) ≤ P.prefixVertexMatch t sigmaTilde i m)
    (hsuf : ∀ m', (c0 : ℝ) * (P.d : ℝ) ^ (t - i) ≤ P.suffixVertexMatch t sigmaTilde i m') :
    (c0 ^ 2) * P.rejectingEdgeFrac t sigmaTilde P.baseGraph ≤
      P.expectNi t sigmaTilde i := by
  -- write `E[Nᵢ] = E / N`, `N = |V|·dᵗ > 0`.
  rw [P.expectNi_eq_edgeWeighted t sigmaTilde i hi hit hb hti,
    P.walkSpace_card_eq_pow t]
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  have hNpos : (0 : ℝ) < ((Fintype.card V * P.d ^ t : ℕ) : ℝ) := by
    have : 0 < Fintype.card V * P.d ^ t := by
      have : 0 < P.d ^ t := pow_pos hd t
      exact Nat.mul_pos Fintype.card_pos this
    exact_mod_cast this
  rw [le_div_iff₀ hNpos]
  have hnum := P.edgeWeighted_num_ge t sigmaTilde i hc0 hd hpref hsuf
  refine le_trans (le_of_eq ?_) hnum
  -- c0²·ρ·(|V|·dᵗ) = c0²·d^{i-1}·d^{t-i}·(ρ·(d·|V|)).
  have hpow := P.pow_prefix_suffix_edge_eq hi hle
  have hVcast : (((P.d * Fintype.card V : ℕ)) : ℝ) = (P.d : ℝ) * (Fintype.card V : ℝ) := by
    push_cast; ring
  rw [hVcast]
  push_cast
  -- both sides reduce via `d^{i-1}·d^{t-i}·d = dᵗ`.
  have : (c0 ^ 2) * (P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) *
        (ρ * ((P.d : ℝ) * (Fintype.card V : ℝ)))
      = (c0 ^ 2) * ρ *
          ((Fintype.card V : ℝ) *
            ((P.d : ℝ) ^ (i - 1) * (P.d : ℝ) ^ (t - i) * (P.d : ℝ))) := by ring
  rw [this, hpow]

end PoweringData

end
end PCP.Dinur
