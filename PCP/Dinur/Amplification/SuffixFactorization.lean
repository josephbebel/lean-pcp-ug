import PCP.Dinur.Powering.WalkFactorization
import PCP.Dinur.Amplification.MomentBounds
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Suffix factorization of the second-moment cross terms (Dinur §6.2 / Prop 6.5)

This module proves the suffix factorization behind the per-pair second-moment bound
`E[ZᵢZⱼ] ≤ ρ(ρ + (λ/d)^{j-i-1})` (Proposition 6.5 of Dinur, *The PCP theorem by gap
amplification*). The joint event `Zᵢ = Zⱼ = 1` depends on the length-`t` walk only through
its suffix starting at the `(i-1)`-th vertex, and the suffix of a uniform walk (conditioned
on its starting vertex) is itself uniform, so `E[ZᵢZⱼ]` is an average over the shorter walk
space of length `t - (i-1)`.

The three combinatorial steps:

* **`Zᵢ` as a function of two vertices.**  `Zi` depends on the walk `e` only through the
  vertices `e.getVert (i-1)` and `e.getVert i`.  Via mathlib's
  `SimpleGraph.Walk.drop_getVert` (`(e.drop n).getVert m = e.getVert (n+m)`), for
  `i ≥ 1` these are the `0`-th and `1`-st vertices of the suffix `e.drop (i-1)`,
  and for `j ≥ i` the `j`-th edge vertices are the `(j-i)`-th and `(j-i+1)`-st
  vertices of the same suffix: `Zi_eq_kernel` (`Zi` through `ZiKernel`),
  `Zi_eq_suffix_getVert`, `Zj_eq_suffix_getVert`.

* **The product as a suffix statistic.**  `Zᵢ(e)·Zⱼ(e)` equals a
  fixed statistic `crossSuffixStat ⟨m, w, r⟩` of the suffix triple
  `⟨e.getVert (i-1), e.endpoint, e.drop (i-1)⟩` (`ZiZj_eq_crossSuffixStat`), and
  `expectZiZj` factors through `WalkFactorization.walkSpace_sum_suffix` with the
  split `a = i-1`, `b = t-(i-1)` (`expectZiZj_eq_suffixAvg`).

* **First-step split.**  The cross-term suffix sum over length-`b`
  walks splits at its first step: the first-edge `F`-indicator `ZiKernel m m'`
  (the `ρ`-weight) is pulled out in front of the length-`(b-1)` statistic `tailStat`
  (`crossSuffixStat_append_eq` pointwise, `crossSuffix_sum_firstStep` summed), via
  `WalkFactorization.sum_walk_eq_sum_split` with `a = 1`.

The spectral bound on the result is `KVector.crossTerm_le_assembled`, and
`CrossTermClosure.crossTerm_le_closed` states the cross-term bound under explicit
spectral and index conditions.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## `Zi` as a function of two `getVert` values -/

/-- The **edge-`F` indicator** as a pure function of the two endpoint vertices `a`
`b` of a step: `1` iff `(a,b)` is a `G`-edge whose base relation rejects the
popular opinion `σ`, else `0`.  This is the vertex-level kernel of `Zi`: the
`i`-th edge of a walk `e` lies in `F` iff `ZiKernel σ (e.getVert (i-1)) (e.getVert i) = 1`. -/
noncomputable def ZiKernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (a b : V) : ℕ :=
  let σ := P.popularOpinion t sigmaTilde
  if P.toGraph.Adj a b ∧ (σ a, σ b) ∉ P.rel a b then 1 else 0

/-- **The `σ`-generic edge-`F` indicator.**  The same
vertex-level kernel as `ZiKernel`, for an explicit assignment `σ`
in place of the plurality decoder `popularOpinion`; it does not depend on `t` or
`sigmaTilde`. -/
noncomputable def ZiKernelOn (P : PoweringData V S) (σ : Assignment V S) (a b : V) :
    ℕ :=
  if P.toGraph.Adj a b ∧ (σ a, σ b) ∉ P.rel a b then 1 else 0

/-- `ZiKernel` is `ZiKernelOn` at the decoder `popularOpinion`. -/
theorem ZiKernel_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (a b : V) :
    P.ZiKernel t sigmaTilde a b =
      P.ZiKernelOn (P.popularOpinion t sigmaTilde) a b := rfl

/-- `Zᵢ(e)` equals `ZiKernel` evaluated at the two vertices
`e.getVert (i-1)`, `e.getVert i` (both sides unfold to the same `if`). -/
theorem Zi_eq_kernel [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) (i : ℕ) :
    P.Zi t sigmaTilde x i =
      P.ZiKernel t sigmaTilde (x.2.2.getVert (i - 1)) (x.2.2.getVert i) := by
  rfl

/-- **Suffix form.**  For `1 ≤ i`, the two vertices of the `i`-th edge of
`e` are the `0`-th and `1`-st vertices of the suffix `e.drop (i-1)`:
`e.getVert (i-1) = (e.drop (i-1)).getVert 0` and
`e.getVert i = (e.drop (i-1)).getVert 1`.  Hence `Zᵢ(e)` is a function of the
suffix `e.drop (i-1)` alone. -/
theorem Zi_eq_suffix_getVert [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    {u v : V} (e : P.toGraph.Walk u v) (i : ℕ) (hi : 1 ≤ i) :
    P.ZiKernel t sigmaTilde (e.getVert (i - 1)) (e.getVert i) =
      P.ZiKernel t sigmaTilde
        ((e.drop (i - 1)).getVert 0) ((e.drop (i - 1)).getVert 1) := by
  rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert]
  congr 2
  omega

/-- **Offset form.**  For `1 ≤ i ≤ j`, the `j`-th edge of `e` is the
`(j-i+1)`-th edge of the suffix `e.drop (i-1)`: its two vertices are
`(e.drop (i-1)).getVert (j-i)` and `(e.drop (i-1)).getVert (j-i+1)`.
Hence `Zⱼ(e)` is also a function of the same suffix `e.drop (i-1)`. -/
theorem Zj_eq_suffix_getVert [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    {u v : V} (e : P.toGraph.Walk u v) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    P.ZiKernel t sigmaTilde (e.getVert (j - 1)) (e.getVert j) =
      P.ZiKernel t sigmaTilde
        ((e.drop (i - 1)).getVert (j - i)) ((e.drop (i - 1)).getVert (j - i + 1)) := by
  rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert]
  congr 2
  · omega
  · omega

/-! ## The suffix statistic and the cross-term factorization -/

/-- The **cross-term suffix statistic** `g i j ⟨m, w, r⟩`: the product of the
`F`-indicators of the `1`-st edge and the `(j-i+1)`-th edge of the suffix walk
`r`, as a real number.  By `Zi_eq_suffix_getVert` and `Zj_eq_suffix_getVert`
it equals `Zᵢ(e)·Zⱼ(e)` when `r = e.drop (i-1)` and `1 ≤ i ≤ j`, and it depends
only on the suffix triple, as `walkSpace_sum_suffix` requires. -/
noncomputable def crossSuffixStat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (mwr : (m : V) × (w : V) × P.toGraph.Walk m w) : ℝ :=
  (P.ZiKernel t sigmaTilde (mwr.2.2.getVert 0) (mwr.2.2.getVert 1) : ℝ) *
    (P.ZiKernel t sigmaTilde
      (mwr.2.2.getVert (j - i)) (mwr.2.2.getVert (j - i + 1)) : ℝ)

/-- For `1 ≤ i ≤ j` and any walk `x` in the sample space,
the real product `Zᵢ(x)·Zⱼ(x)` equals the cross-term suffix statistic evaluated at
the suffix triple `⟨x.2.2.getVert (i-1), x.2.1, x.2.2.drop (i-1)⟩`. -/
theorem ZiZj_eq_crossSuffixStat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j)
    (x : (u : V) × (v : V) × P.toGraph.Walk u v) :
    (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x j : ℝ) =
      P.crossSuffixStat t sigmaTilde i j
        ⟨x.2.2.getVert (i - 1), x.2.1, x.2.2.drop (i - 1)⟩ := by
  rw [P.Zi_eq_kernel t sigmaTilde x i, P.Zi_eq_kernel t sigmaTilde x j]
  rw [P.Zi_eq_suffix_getVert t sigmaTilde x.2.2 i hi]
  rw [P.Zj_eq_suffix_getVert t sigmaTilde x.2.2 i j hi hij]
  rfl

/-- **Suffix factorization of `E[ZᵢZⱼ]`.**  For middle indices with `1 ≤ i ≤ j` and the
split `t = (i-1) + (t-(i-1))`, the per-pair second moment factors through the
suffix marginal:

  `E[ZᵢZⱼ] = (∑_u ∑_m #(length-(i-1) walks u→m)·(sum of g over
    length-(t-(i-1)) walks from m)) / |walkSpace t|`,

written here in the raw `walkSpace_sum_suffix` form.  This is the Markov
factorization (the suffix of a uniform length-`t` walk, conditioned on its
starting vertex, is a uniform length-`(t-(i-1))` walk), proven via
`WalkFactorization.walkSpace_sum_suffix`. -/
theorem expectZiZj_eq_suffixAvg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hit : i - 1 + (t - (i - 1)) = t) :
    P.expectZiZj t sigmaTilde i j =
      (∑ u : V, ∑ m : V, ∑ _q ∈ P.toGraph.finsetWalkLength (i - 1) u m,
        ∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength (t - (i - 1)) m w,
          P.crossSuffixStat t sigmaTilde i j ⟨m, w, r⟩) /
        ((P.walkSpace t).card : ℝ) := by
  unfold expectZiZj walkAvg
  congr 1
  -- numerator: ∑_x Zᵢ·Zⱼ = ∑_x g ⟨getVert (i-1), w, drop (i-1)⟩, then factor.
  have hpt : ∀ x ∈ P.walkSpace t,
      (P.Zi t sigmaTilde x i : ℝ) * (P.Zi t sigmaTilde x j : ℝ) =
        P.crossSuffixStat t sigmaTilde i j
          ⟨x.2.2.getVert (i - 1), x.2.1, x.2.2.drop (i - 1)⟩ :=
    fun x _ => P.ZiZj_eq_crossSuffixStat t sigmaTilde i j hi hij x
  rw [Finset.sum_congr rfl hpt]
  -- rewrite walkSpace t = walkSpace ((i-1) + (t-(i-1))) and apply the suffix split.
  have hsplit := P.walkSpace_sum_suffix (i - 1) (t - (i - 1))
    (fun mwr => P.crossSuffixStat t sigmaTilde i j mwr)
  rw [hit] at hsplit
  rw [hsplit]

/-! ## The first-edge split of the cross-term suffix statistic

The cross-term suffix statistic over length-`b` suffix walks from `m` splits at
the first step (Dinur's "pick a uniform first edge, then a uniform length-`(b-1)`
walk").  Combined with `WalkFactorization.sum_walk_eq_sum_split` (the `a = 1`
split), this pulls the first-edge `F`-indicator out in front (it depends only on the
length-`1` prefix), leaving a tail statistic on the length-`(b-1)` suffix.  This
is the `ρ · condProb` form of Dinur's Prop 6.5: the first-edge factor,
summed over walks, produces the weight `|F|/|E| = ρ`, and the tail statistic is
the conditional `F`-hit probability bounded by `randomWalkDecay_prob_le`.  The spectral
bound itself is applied in `PCP.Dinur.Amplification.KVector`. -/

omit [Fintype S] [DecidableEq S] in
/-- For a length-`1` prefix `q : u → m` and any suffix `r : m → w`, the `k`-th
vertex (`k ≥ 1`) of `q.append r` is the `(k-1)`-th vertex of `r`. -/
theorem getVert_one_append [Nonempty S] (P : PoweringData V S)
    {u m w : V} (q : P.toGraph.Walk u m) (r : P.toGraph.Walk m w)
    (hq : q.length = 1) {k : ℕ} (hk : 1 ≤ k) :
    (q.append r).getVert k = r.getVert (k - 1) := by
  rw [SimpleGraph.Walk.getVert_append, ite_eq_right (by rw [hq]; omega), hq]

/-- The **tail statistic** of the cross term: the `F`-indicator of the `(j-i)`-th
edge of the *length-`(b-1)`* suffix walk `r` (a real number).  For `i < j` this is
the second factor of `crossSuffixStat` after the first step is split off
(`crossSuffixStat_append_eq` below); its sum over length-`(b-1)` walks is the
conditional `F`-hit probability of Dinur's Prop 6.5. -/
noncomputable def tailStat [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ)
    (mwr : (m : V) × (w : V) × P.toGraph.Walk m w) : ℝ :=
  (P.ZiKernel t sigmaTilde
    (mwr.2.2.getVert (j - i - 1)) (mwr.2.2.getVert (j - i)) : ℝ)

/-- **First-edge split, pointwise.**  For `i < j`, a length-`1` prefix
`q : u → m` and a suffix `r : m → w`, the cross-term suffix statistic on the
reassembled walk `q.append r` factors as

  `crossSuffixStat i j ⟨u, w, q.append r⟩
     = (first-edge F-indicator of (u, m)) · (tailStat i j ⟨m, w, r⟩)`,

the first factor depending only on the first step `(u, m)` and
the second only on the length-`(b-1)` suffix `r`.  Proven via
`getVert_one_append` and `getVert_zero`. -/
theorem crossSuffixStat_append_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j)
    {u m w : V} (q : P.toGraph.Walk u m) (r : P.toGraph.Walk m w)
    (hq : q.length = 1) :
    P.crossSuffixStat t sigmaTilde i j ⟨u, w, q.append r⟩ =
      (P.ZiKernel t sigmaTilde u m : ℝ) *
        P.tailStat t sigmaTilde i j ⟨m, w, r⟩ := by
  unfold crossSuffixStat tailStat
  -- first edge: getVert 0 = u, getVert 1 = m (= r.getVert 0); offsets shift by 1.
  have hv0 : (q.append r).getVert 0 = u := SimpleGraph.Walk.getVert_zero _
  have hv1 : (q.append r).getVert 1 = m := by
    rw [getVert_one_append P q r hq (le_refl 1), SimpleGraph.Walk.getVert_zero]
  have hvji : (q.append r).getVert (j - i) = r.getVert (j - i - 1) := by
    rw [getVert_one_append P q r hq (by omega)]
  have hvji1 : (q.append r).getVert (j - i + 1) = r.getVert (j - i) := by
    rw [getVert_one_append P q r hq (by omega), Nat.add_sub_cancel]
  rw [hv0, hv1, hvji, hvji1]

/-- **First-step factorization of the suffix sum.**  For `i < j` and a suffix
length `b` with `b = 1 + (b-1)`, the inner sum of the cross-term statistic
over length-`b` suffix walks `r : m → w` factors over the first step:

  `∑_{r : len-b walk m→w} crossSuffixStat i j ⟨m, w, r⟩
     = ∑_{m'} ∑_{q : len-1 walk m→m'} ∑_{r' : len-(b-1) walk m'→w}
         (ZiKernel m m') · (tailStat i j ⟨m', w, r'⟩)`.

The first-edge `F`-indicator `ZiKernel m m'` (the `ρ`-weight, depending only on the
first neighbour `m'`) is pulled out in front of the length-`(b-1)` tail statistic.
Proven via `WalkFactorization.sum_walk_eq_sum_split` (the `a = 1` split) and
`crossSuffixStat_append_eq`. -/
theorem crossSuffix_sum_firstStep [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i j : ℕ) (hij : i < j)
    (b : ℕ) (hb : 1 + (b - 1) = b) (m w : V) :
    (∑ r ∈ P.toGraph.finsetWalkLength b m w,
        P.crossSuffixStat t sigmaTilde i j ⟨m, w, r⟩) =
      ∑ m' : V, ∑ _q ∈ P.toGraph.finsetWalkLength 1 m m',
        ∑ r' ∈ P.toGraph.finsetWalkLength (b - 1) m' w,
          (P.ZiKernel t sigmaTilde m m' : ℝ) *
            P.tailStat t sigmaTilde i j ⟨m', w, r'⟩ := by
  -- Split the length-b walk at its first step (a = 1, b' = b - 1).
  have hsplit := sum_walk_eq_sum_split P.toGraph 1 (b - 1) m w
    (fun r => P.crossSuffixStat t sigmaTilde i j ⟨m, w, r⟩)
  rw [hb] at hsplit
  rw [hsplit]
  -- For each first-neighbour m' and length-1 prefix q, the reassembled statistic
  -- `crossSuffixStat ⟨m, w, q.append r'⟩` factors (crossSuffixStat_append_eq).
  refine Finset.sum_congr rfl fun m' _ => ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [SimpleGraph.mem_finsetWalkLength_iff] at hq
  refine Finset.sum_congr rfl fun r' _ => ?_
  exact P.crossSuffixStat_append_eq t sigmaTilde i j hij q r' hq

end PoweringData

end
end PCP.Dinur
