import PCP.Dinur.Spectral.RandomWalkDecay
import PCP.Dinur.Amplification.WalkSpectralBridge
import PCP.Dinur.Amplification.BaseGraphBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The `K`-distribution start vector for Dinur's Proposition 6.5

This module proves the facts about the stationary component that the spectral
bound for Dinur Prop 6.5 in `PCP.Dinur.Amplification.KVector` needs in order to
discharge the hypotheses of `randomWalkDecay_prob_le`
(`PCP.Dinur.Spectral.RandomWalkDecay`).

Recall that `randomWalkDecay_prob_le` takes a start vector decomposed as
`stat • 𝟙 + xperp` with `xperp ⟂ 𝟙` and a "stationary identity"
`⟪y, Mⁱ (stat • 𝟙)⟫ = Fcard/Ecard`.  The algebraic core of that
hypothesis is the **iterate-fixes-the-all-ones** fact: for a `d`-regular graph
(`d > 0`) the normalized adjacency operator `M = (1/d)·A` fixes `𝟙`
(`normalizedAdj_allOnes`), so every iterate also fixes `𝟙`, and the stationary
inner product collapses to `stat · ⟪y, 𝟙⟫ = stat · (∑_{w∈T} y w)`.

## Main results

* `normalizedAdj_pow_allOnes` — `Mᵏ 𝟙 = 𝟙` (induction on `k`, base
  `normalizedAdj_allOnes`).
* `normalizedAdj_pow_smul_allOnes` — `Mᵏ (stat • 𝟙) = stat • 𝟙` (scalar pulled
  through the linear map).
* `inner_indicatorVec_normalizedAdj_pow_smul_allOnes` — the **stationary readout**
  `⟪𝟙_T, Mᵏ (stat • 𝟙)⟫ = stat · |T|`: the iterate-fixed all-ones component reads
  off `stat` times the `T`-cardinality (the `Fcard/Ecard` main term, once
  `stat · |T|` is set to that fraction).
* `inner_indicatorVec_normalizedAdj_pow_smul_allOnes_general` — the same against an
  arbitrary right vector `y`: `⟪y, Mᵏ (stat • 𝟙)⟫ = stat · ⟪y, 𝟙⟫`.
* `eigenCoord_normalizedAdj_pow_smul_allOnes` — the iterate of `stat • 𝟙` keeps the
  same top eigen-coordinate as `stat • 𝟙` (the stationary direction is preserved),
  a consequence of `normalizedAdj_pow_smul_allOnes`.

These are the `d`-regular convention applied to the **base graph at degree `2d`**
(`normalizedAdj_baseGraph_two_mul` / `isRegularWithLoops_baseGraph_two_mul`): the
`d`-regular walk operator is `normalizedAdj baseGraph (2d)`, and `𝟙` is its
fixed point. This file also proves the single-position edge-statistic
factorization `sum_walk_edge_pos_factor`. These facts are used by
`PoweringData.crossTerm_le_assembled` and `PoweringData.crossTerm_le_closed`, which prove the
cross-term bound.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The iterate fixes the all-ones (stationary) vector -/

/-- **`Mᵏ 𝟙 = 𝟙`.**  For a `d`-regular graph (`d > 0`), every iterate of the
normalized adjacency operator fixes the all-ones (stationary) vector.  Proven by
induction on `k`, with the base step `normalizedAdj_allOnes`. -/
theorem normalizedAdj_pow_allOnes (G : ConstraintGraph V S) (d : ℕ) (hd0 : 0 < d)
    (hd : G.IsRegularWithLoops d) (k : ℕ) :
    ((normalizedAdj G d) ^ k) (indicatorVec (Finset.univ : Finset V)) =
      indicatorVec (Finset.univ : Finset V) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, normalizedAdj_allOnes G d hd0 hd]

/-- **`Mᵏ (stat • 𝟙) = stat • 𝟙`.**  The iterate fixes any scalar multiple of the
all-ones vector (the stationary direction), by linearity and
`normalizedAdj_pow_allOnes`. -/
theorem normalizedAdj_pow_smul_allOnes (G : ConstraintGraph V S) (d : ℕ)
    (hd0 : 0 < d) (hd : G.IsRegularWithLoops d) (k : ℕ) (stat : ℝ) :
    ((normalizedAdj G d) ^ k) (stat • indicatorVec (Finset.univ : Finset V)) =
      stat • indicatorVec (Finset.univ : Finset V) := by
  rw [map_smul, normalizedAdj_pow_allOnes G d hd0 hd k]

/-! ## The stationary inner-product readout -/

/-- **Stationary readout against an arbitrary `y`.**  Since `Mᵏ` fixes `stat • 𝟙`,
the stationary quadratic form is `⟪y, Mᵏ (stat • 𝟙)⟫ = stat · ⟪y, 𝟙⟫`. -/
theorem inner_indicatorVec_normalizedAdj_pow_smul_allOnes_general
    (G : ConstraintGraph V S) (d : ℕ) (hd0 : 0 < d) (hd : G.IsRegularWithLoops d)
    (k : ℕ) (stat : ℝ) (y : EuclideanSpace ℝ V) :
    ⟪y, ((normalizedAdj G d) ^ k)
        (stat • indicatorVec (Finset.univ : Finset V))⟫ =
      stat * ⟪y, indicatorVec (Finset.univ : Finset V)⟫ := by
  rw [normalizedAdj_pow_smul_allOnes G d hd0 hd k stat, inner_smul_right]

/-- **Stationary readout against an indicator `𝟙_T`.**  Combining the fixed-point
fact with the indicator inner product `⟪𝟙_T, 𝟙⟫ = |T|`, the stationary term is
`⟪𝟙_T, Mᵏ (stat • 𝟙)⟫ = stat · |T|`.  This is the algebraic source of the
`Fcard/Ecard` main term of `randomWalkDecay_prob_le` (set `stat · |T| =
Fcard/Ecard`). -/
theorem inner_indicatorVec_normalizedAdj_pow_smul_allOnes
    (G : ConstraintGraph V S) (d : ℕ) (hd0 : 0 < d) (hd : G.IsRegularWithLoops d)
    (k : ℕ) (stat : ℝ) (T : Finset V) :
    ⟪indicatorVec T, ((normalizedAdj G d) ^ k)
        (stat • indicatorVec (Finset.univ : Finset V))⟫ =
      stat * (T.card : ℝ) := by
  rw [inner_indicatorVec_normalizedAdj_pow_smul_allOnes_general G d hd0 hd k stat,
    inner_indicatorVec]
  congr 1
  rw [Finset.inter_univ]

/-- **The top eigen-coordinate is preserved by the iterate of `stat • 𝟙`.**
Since `Mᵏ (stat • 𝟙) = stat • 𝟙`, its eigen-coordinates agree with those of
`stat • 𝟙`; in particular the top (all-ones) coordinate is unchanged.  Recorded as
the `eigenCoord` equality at every index. -/
theorem eigenCoord_normalizedAdj_pow_smul_allOnes
    (G : ConstraintGraph V S) (d : ℕ) (hd0 : 0 < d) (hd : G.IsRegularWithLoops d)
    (k : ℕ) (stat : ℝ) (i : V) :
    G.eigenCoord (((normalizedAdj G d) ^ k)
        (stat • indicatorVec (Finset.univ : Finset V))) i =
      G.eigenCoord (stat • indicatorVec (Finset.univ : Finset V)) i := by
  rw [normalizedAdj_pow_smul_allOnes G d hd0 hd k stat]

/-! ## Specialization to the base graph at degree `2d` (the `d`-regular walk) -/

/-- **`(normalizedAdj baseGraph (2d))ᵏ 𝟙 = 𝟙`.**  The `d`-regular walk
operator (the base graph at degree `2d`, by `normalizedAdj_baseGraph_two_mul`)
fixes the all-ones vector at every iterate.  Specializes
`normalizedAdj_pow_allOnes` to the `2d`-regular-with-loops base graph
(`isRegularWithLoops_baseGraph_two_mul`). -/
theorem normalizedAdj_pow_allOnes_baseGraph {V S : Type*} [Fintype V]
    [DecidableEq V] [Fintype S] [DecidableEq S]
    (P : PCP.Dinur.PoweringData V S) (hd : 0 < P.d) (k : ℕ) :
    ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
        (indicatorVec (Finset.univ : Finset V)) =
      indicatorVec (Finset.univ : Finset V) :=
  normalizedAdj_pow_allOnes P.baseGraph (2 * P.d) (by omega)
    P.isRegularWithLoops_baseGraph_two_mul k

/-- **Base-graph stationary readout.**  For the `d`-regular walk operator
`normalizedAdj baseGraph (2d)`, the stationary quadratic form against `𝟙_T` is
`stat · |T|` — the `Fcard/Ecard` main term of Dinur Prop 6.5. -/
theorem inner_indicatorVec_normalizedAdj_pow_smul_allOnes_baseGraph
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (P : PCP.Dinur.PoweringData V S) (hd : 0 < P.d) (k : ℕ) (stat : ℝ)
    (T : Finset V) :
    ⟪indicatorVec T, ((normalizedAdj P.baseGraph (2 * P.d)) ^ k)
        (stat • indicatorVec (Finset.univ : Finset V))⟫ =
      stat * (T.card : ℝ) :=
  inner_indicatorVec_normalizedAdj_pow_smul_allOnes P.baseGraph (2 * P.d)
    (by omega) P.isRegularWithLoops_baseGraph_two_mul k stat T

end ConstraintGraph

/-! ## The single-position edge-statistic walk factorization

The conditional `F`-hit probability of Dinur's Prop 6.5 is the sum over length-`K`
suffix walks of the `F`-indicator of the *edge at position `k`* of the walk.  We
factor that sum at position `k`, isolating the single edge `(a,b)` and the two
flanking walk-count weights.  In the proof of Proposition 6.5
(`PCP.Dinur.Amplification.KVector`) this turns the `tailStat` sum into the walk-count weighted
single-edge sum that the spectral quadratic form reads off. -/

namespace PoweringData

open scoped BigOperators
open ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The `(k+1)`-st vertex of `q.append r`, for `q` of length `k`, is the `1`-st
vertex of the suffix `r` (`= r.getVert 1`). -/
theorem getVert_succ_append_of_length {G : SimpleGraph V} {u m w : V}
    (q : G.Walk u m) (r : G.Walk m w) {k : ℕ} (hq : q.length = k) :
    (q.append r).getVert (k + 1) = r.getVert 1 := by
  rw [SimpleGraph.Walk.getVert_append, ite_eq_right (by rw [hq]; omega), hq,
    Nat.add_sub_cancel_left]

omit [DecidableEq V] [Fintype V] in
/-- The `k`-th vertex of `q.append r`, for `q` of length `k`, is the gluing vertex
`m` (`= (q.append r).getVert q.length`). -/
theorem getVert_append_of_length {G : SimpleGraph V} {u m w : V}
    (q : G.Walk u m) (r : G.Walk m w) {k : ℕ} (hq : q.length = k) :
    (q.append r).getVert k = m := by
  rw [← hq]; exact getVert_length_append q r

/-- **Single-position edge-statistic factorization.**  For a `SimpleGraph` `G`, a position
`k` with `k + 1 ≤ K` (i.e. the
`k`-th edge exists), and any edge statistic `φ : V → V → M`, summing
`φ (r.getVert k) (r.getVert (k+1))` over length-`K` walks `r : m → w` factors as

  `∑_{r∈WL K m w} φ (r.getVert k) (r.getVert (k+1))
     = ∑_a ∑_b #(WL k m a) · #(WL 1 a b) · #(WL (K-k-1) b w) · φ a b`,

where the middle factor `#(WL 1 a b)` is the length-`1`-walk count `= [Adj a b]`,
restricting the `b`-sum to neighbours of `a` (the single middle edge `(a, b)`).
The three walk-count factors are the prefix count `#(WL k m a)` (reaching the
`k`-th vertex `a`), the single-edge count `#(WL 1 a b)`, and the suffix count
`#(WL (K-k-1) b w)` (from the `(k+1)`-st vertex `b`); the middle edge `(a, b)` is
where `φ` is evaluated.

Proven by splitting the walk at position `k` (`sum_walk_eq_sum_split`, `a := k`,
`b := K-k`), then splitting the suffix at its first step (`a := 1`,
`b := K-k-1`), and reading off `getVert k = a`, `getVert (k+1) = b` via
`getVert_append_of_length` / `getVert_succ_append_of_length`. -/
theorem sum_walk_edge_pos_factor {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K k : ℕ) (hk : k + 1 ≤ K)
    (m w : V) (φ : V → V → M) :
    (∑ r ∈ G.finsetWalkLength K m w,
        φ (r.getVert k) (r.getVert (k + 1))) =
      ∑ a : V, ∑ b : V,
        ((G.finsetWalkLength k m a).card : ℕ) •
          (((G.finsetWalkLength 1 a b).card : ℕ) •
            (((G.finsetWalkLength (K - k - 1) b w).card : ℕ) • φ a b)) := by
  classical
  -- Split at position `k`: `K = k + (K - k)`, prefix `q : m → a`, suffix `s : a → w`.
  have hKk : k + (K - k) = K := by omega
  have hsplit1 := sum_walk_eq_sum_split G k (K - k) m w
    (fun r => φ (r.getVert k) (r.getVert (k + 1)))
  rw [hKk] at hsplit1
  rw [hsplit1]
  -- For each midpoint `a` and prefix `q : m → a` (length `k`), the statistic on
  -- `q.append s` depends on `s` only: `getVert k = a`, `getVert (k+1) = s.getVert 1`.
  refine Finset.sum_congr rfl fun a _ => ?_
  -- pull the inner double sum (over q and s) to a clean form, then re-split s.
  have hperq : ∀ q ∈ G.finsetWalkLength k m a,
      (∑ s ∈ G.finsetWalkLength (K - k) a w,
          φ ((q.append s).getVert k) ((q.append s).getVert (k + 1))) =
        ∑ s ∈ G.finsetWalkLength (K - k) a w, φ a (s.getVert 1) := by
    intro q hq
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hq
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [getVert_append_of_length q s hq, getVert_succ_append_of_length q s hq]
  rw [Finset.sum_congr rfl hperq]
  -- The inner term no longer depends on `q`, so `∑_q (…) = #(WL k m a) • (…)`.
  rw [Finset.sum_const]
  rw [← Finset.smul_sum]
  congr 1
  -- Now split the suffix `s : a → w` at its first step: `K-k = 1 + (K-k-1)`.
  have hKk1 : 1 + (K - k - 1) = K - k := by omega
  have hsplit2 := sum_walk_eq_sum_split G 1 (K - k - 1) a w
    (fun s => φ a (s.getVert 1))
  rw [hKk1] at hsplit2
  rw [hsplit2]
  -- For each first-neighbour `b` and length-`1` prefix `p : a → b`, `(p.append s').getVert 1 = b`.
  refine Finset.sum_congr rfl fun b _ => ?_
  have hperp : ∀ p ∈ G.finsetWalkLength 1 a b,
      (∑ s' ∈ G.finsetWalkLength (K - k - 1) b w, φ a ((p.append s').getVert 1)) =
        ∑ s' ∈ G.finsetWalkLength (K - k - 1) b w, φ a b := by
    intro p hp
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [getVert_append_of_length p s' hp]
  rw [Finset.sum_congr rfl hperp]
  -- The inner term is now constant in `p` and in `s'`.
  rw [Finset.sum_const, Finset.sum_const]

/-- **Real-valued single-position edge-statistic factorization.**  The `ℝ`-cast
specialization of `sum_walk_edge_pos_factor` for a real edge statistic
`φ : V → V → ℝ`: the `nsmul`s become `ℝ`-multiplications by the (cast) walk
counts.  This factors a `tailStat` sum when the
`tailStat` is `ZiKernel (r.getVert (j-i-1)) (r.getVert (j-i))`, an `ℝ`-valued edge
statistic at position `k = j-i-1`. -/
theorem sum_walk_edge_pos_factor_real
    (G : SimpleGraph V) [DecidableRel G.Adj] (K k : ℕ) (hk : k + 1 ≤ K)
    (m w : V) (φ : V → V → ℝ) :
    (∑ r ∈ G.finsetWalkLength K m w,
        φ (r.getVert k) (r.getVert (k + 1))) =
      ∑ a : V, ∑ b : V,
        ((G.finsetWalkLength k m a).card : ℝ) *
          (((G.finsetWalkLength 1 a b).card : ℝ) *
            (((G.finsetWalkLength (K - k - 1) b w).card : ℝ) * φ a b)) := by
  rw [sum_walk_edge_pos_factor G K k hk m w φ]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [nsmul_eq_mul]

/-- **The single middle edge selects neighbours.**  `#(WL 1 a b) = if Adj a b then
1 else 0` as a real number: there is exactly one length-`1` walk `a → b` when `a,b`
are adjacent, and none otherwise.  Hence the `b`-sum of
`sum_walk_edge_pos_factor_real` ranges effectively over the neighbours of `a`. -/
theorem card_finsetWalkLength_one_real (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    ((G.finsetWalkLength 1 a b).card : ℝ) = if G.Adj a b then 1 else 0 := by
  rw [← adjPow_apply_eq_card_walks G ℝ 1 a b, pow_one, SimpleGraph.adjMatrix_apply]

end PoweringData

end
end PCP.Dinur
