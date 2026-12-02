import PCP.Dinur.Powering.WalkMeasure
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# The Markov factorization of the uniform walk measure (Dinur §6)

This module proves the counting facts behind the moment analysis of §6.1 of I. Dinur, *The PCP
theorem by gap amplification*. Dinur's first- and second-moment bounds use that the uniform
distribution on length-`t` walks factors through any split point `a + b = t`: a length-`t` walk
`p` is the same data as the triple `(p.take a, p.getVert a, p.drop a)` of a length-`a` prefix from
the start `u` to the midpoint `m`, the midpoint, and a length-`b` suffix from `m`. Since the
number of length-`a` prefixes from `u` to `m` is a weight depending only on `u` and `m`, the
suffix of a uniform walk, conditioned on its midpoint, is uniform.

For a `d`-regular `SimpleGraph` (the loopless model of `PoweringData`) the file proves:

* `append_mem_finsetWalkLength` / `take_mem_finsetWalkLength` / `drop_mem_finsetWalkLength`: the
  membership of `append`, `take` and `drop` in the `finsetWalkLength` Finsets.
* `sum_walk_eq_sum_split`: for any statistic `f` on length-`t` walks `u → w` and any split
  `a + b = t`,
  `∑_{p : length-t walk u→w} f p
     = ∑_{m} ∑_{q : length-a walk u→m} ∑_{r : length-b walk m→w} f (q.append r)`,
  by a `Finset` bijection via `append`/`take`/`drop` (`append_take_drop_eq`).
* `walkSpace_sum_split`: the same identity on the whole sample space `walkSpace t` (summing also
  over the start `u` and the endpoint `w`).
* `walkSpace_sum_suffix`: the sum over `walkSpace t` of a statistic `g` that depends only on the
  midpoint `m = p.getVert a` and the suffix `p.drop a` equals the sum of `g` over length-`b`
  walks weighted by the number of prefixes; that is, the suffix of a uniform length-`t` walk,
  conditioned on its midpoint, is a uniform length-`b` walk. This is the Markov property Dinur
  uses to turn `Pr[Zⱼ = 1 | Zᵢ = 1]` into a probability over a walk of length `t-i+1`.
* `walkSpace_card_pos`: `0 < |walkSpace t|` (for `d ≥ 1` and `V` nonempty).

## From walk counts to the spectral operator

`adjPow_apply_eq_card_walks` is the identity `(A^n) u v = #(length-n walks u → v)`
(`A = adjMatrix`), which connects the walk counts above to the operator `normalizedAdj` of
`PCP.Dinur.Spectral.RandomWalkDecay`. With it, the probability of hitting `F` after `k` steps is
a quadratic form `⟨1_F, (normalizedAdj)^k v_K⟩`, which `randomWalkDecay_prob_le` bounds.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## Basic membership facts for `take`, `drop`, `append` -/

omit [Fintype V] [DecidableEq V] in
/-- The append of a length-`a` walk `u → m` and a length-`b` walk `m → w` is a
length-`(a+b)` walk `u → w`. -/
theorem append_length_eq {G : SimpleGraph V} {u m w : V}
    (q : G.Walk u m) (r : G.Walk m w) {a b : ℕ}
    (hq : q.length = a) (hr : r.length = b) :
    (q.append r).length = a + b := by
  rw [SimpleGraph.Walk.length_append, hq, hr]

omit [Fintype V] [DecidableEq V] in
/-- The vertex of `q.append r` at position `q.length` is the gluing vertex `m`. -/
theorem getVert_length_append {G : SimpleGraph V} {u m w : V}
    (q : G.Walk u m) (r : G.Walk m w) :
    (q.append r).getVert q.length = m := by
  rw [SimpleGraph.Walk.getVert_append, ite_eq_right (lt_irrefl _),
    Nat.sub_self, SimpleGraph.Walk.getVert_zero]

omit [Fintype V] [DecidableEq V] in
/-- A `copy` of a walk is heterogeneously equal to the original. -/
theorem copy_heq {G : SimpleGraph V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : HEq (p.copy hu hv) p := by
  subst hu; subst hv; rw [SimpleGraph.Walk.copy_rfl_rfl]

omit [Fintype V] [DecidableEq V] in
/-- `cons`-congruence under heterogeneous equality of the tail (endpoints may
differ): if the tails are heq and their endpoints agree, the `cons`es are heq. -/
theorem cons_heq {G : SimpleGraph V} {u v w w' : V} (h : G.Adj u v)
    (p : G.Walk v w) (p' : G.Walk v w') (hww : w' = w) (hp : HEq p' p) :
    HEq (SimpleGraph.Walk.cons h p') (SimpleGraph.Walk.cons h p) := by
  subst hww
  rw [eq_of_heq hp]

omit [Fintype V] [DecidableEq V] in
/-- Heterogeneous equality of dependent walk pairs `⟨w, p⟩` whose starts differ
by `m = m'`: if the walks are heq, the pairs are heq. -/
theorem sigmaWalk_heq {G : SimpleGraph V} {m m' w : V} (e : m = m')
    (p : G.Walk m w) (p' : G.Walk m' w) (hp : HEq p p') :
    HEq (⟨w, p⟩ : (w' : V) × G.Walk m w') (⟨w, p'⟩ : (w' : V) × G.Walk m' w') := by
  subst e
  rw [eq_of_heq hp]

omit [Fintype V] [DecidableEq V] in
/-- Dropping the first `q.length` darts of `q.append r` recovers `r`
(heterogeneously: the start vertex `(q.append r).getVert q.length` is `m`). -/
theorem drop_length_append_heq {G : SimpleGraph V} {u m w : V}
    (q : G.Walk u m) (r : G.Walk m w) :
    HEq ((q.append r).drop q.length) r := by
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.length_nil,
      SimpleGraph.Walk.drop_zero]
    exact copy_heq r _ _
  | cons h q' ih =>
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.drop_cons_eq _ _ _ (Nat.succ_ne_zero _)]
    simp only [Nat.succ_sub_one]
    exact (copy_heq _ _ _).trans (ih r)

omit [Fintype V] [DecidableEq V] in
/-- Taking the first `q.length` darts of `q.append r` recovers `q`
(heterogeneously: the end vertex `(q.append r).getVert q.length` is `m`). -/
theorem take_length_append_heq {G : SimpleGraph V} {u m w : V}
    (q : G.Walk u m) (r : G.Walk m w) :
    HEq ((q.append r).take q.length) q := by
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.length_nil,
      SimpleGraph.Walk.take_zero]
    exact copy_heq _ _ _
  | cons h q' ih =>
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.take_cons_eq _ _ _ (Nat.succ_ne_zero _)]
    simp only [Nat.succ_sub_one]
    refine cons_heq h q' _ (getVert_length_append q' r) ?_
    exact (copy_heq _ _ _).trans (ih r)

/-- `q.append r ∈ finsetWalkLength (a+b) u w` whenever `q` has length `a` and `r`
has length `b`. -/
theorem append_mem_finsetWalkLength (G : SimpleGraph V) [DecidableRel G.Adj]
    {u m w : V} (q : G.Walk u m) (r : G.Walk m w) {a b : ℕ}
    (hq : q.length = a) (hr : r.length = b) :
    q.append r ∈ G.finsetWalkLength (a + b) u w := by
  rw [SimpleGraph.mem_finsetWalkLength_iff]
  exact append_length_eq q r hq hr

/-- The length-`a` prefix `p.take a` of a length-`(a+b)` walk `p : u → w` is a
length-`a` walk from `u` to its midpoint `p.getVert a`. -/
theorem take_mem_finsetWalkLength (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} {a b : ℕ} (p : G.Walk u w) (hp : p.length = a + b) :
    p.take a ∈ G.finsetWalkLength a u (p.getVert a) := by
  rw [SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.take_length, hp]
  omega

/-- The length-`b` suffix `p.drop a` of a length-`(a+b)` walk `p : u → w` is a
length-`b` walk from the midpoint `p.getVert a` to `w`. -/
theorem drop_mem_finsetWalkLength (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} {a b : ℕ} (p : G.Walk u w) (hp : p.length = a + b) :
    p.drop a ∈ G.finsetWalkLength b (p.getVert a) w := by
  rw [SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.drop_length, hp]
  omega

/-! ## Splitting a walk sum at a midpoint -/

/-- **Walk factorization (fixed start and end).** For any statistic `f` on length-`(a+b)` walks
`u → w`, the sum of `f` over those walks equals the iterated sum over the midpoint `m`, the
length-`a` prefix `q : u → m`, and the length-`b` suffix `r : m → w`, of `f (q.append r)`.

This is the `Finset` form of Dinur's "pick a random walk by picking a prefix and a suffix": the
maps `p ↦ (p.getVert a, p.take a, p.drop a)` and `(m, q, r) ↦ q.append r` are mutually inverse
(`append_take_drop_eq` and the `take`/`drop` of an `append`). -/
theorem sum_walk_eq_sum_split {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ) (u w : V)
    (f : G.Walk u w → M) :
    ∑ p ∈ G.finsetWalkLength (a + b) u w, f p =
      ∑ m : V, ∑ q ∈ G.finsetWalkLength a u m,
        ∑ r ∈ G.finsetWalkLength b m w, f (q.append r) := by
  classical
  -- partition the walks by their midpoint `m = p.getVert a`
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset V)) (g := fun p => p.getVert a)
    (fun p _ => Finset.mem_univ _) f]
  -- for each midpoint `m`, the walks with midpoint `m` are in bijection with
  -- `WL a u m ×ˢ WL b m w` via `take`/`drop` and `append`
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (i := fun p hp =>
      ((p.take a).copy rfl (Finset.mem_filter.mp hp).2,
        (p.drop a).copy (Finset.mem_filter.mp hp).2 rfl))
    (j := fun x _ => x.1.append x.2)
    ?_ ?_ ?_ ?_ ?_
  · -- the forward map sends the walks with midpoint `m` into the product
    intro p hp
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hp
    obtain ⟨hlen, hmid⟩ := hp
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length, hlen]
      omega
    · rw [SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.drop_length, hlen]
      omega
  · -- the inverse map sends the product into the walks with midpoint `m`
    rintro ⟨q, r⟩ hmem
    rw [Finset.mem_product] at hmem
    obtain ⟨hq, hr⟩ := hmem
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hq hr
    rw [Finset.mem_filter, SimpleGraph.mem_finsetWalkLength_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, hq, hr]
    · -- `(q.append r).getVert a = m`
      rw [SimpleGraph.Walk.getVert_append, ite_eq_right (by rw [hq]; exact lt_irrefl a),
        hq, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
  · -- `(p.take a).append (p.drop a) = p`
    intro p hp
    dsimp only
    rw [SimpleGraph.Walk.append_copy_copy, SimpleGraph.Walk.append_take_drop_eq,
      SimpleGraph.Walk.copy_rfl_rfl]
  · -- `take` and `drop` of `q.append r` recover `q` and `r`
    rintro ⟨q, r⟩ hmem
    rw [Finset.mem_product] at hmem
    obtain ⟨hq, hr⟩ := hmem
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hq hr
    dsimp only at hq ⊢
    subst hq
    refine Prod.ext ?_ ?_ <;> dsimp only
    · -- `((q.append r).take q.length).copy rfl _ = q`
      exact eq_of_heq ((copy_heq _ _ _).trans (take_length_append_heq q r))
    · -- `((q.append r).drop q.length).copy _ rfl = r`
      exact eq_of_heq ((copy_heq _ _ _).trans (drop_length_append_heq q r))
  · -- the summands agree
    intro p hp
    dsimp only
    rw [SimpleGraph.Walk.append_copy_copy, SimpleGraph.Walk.append_take_drop_eq,
      SimpleGraph.Walk.copy_rfl_rfl]

/-! ## The factorization on the whole sample space `walkSpace t` -/

variable [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- **Walk factorization on `walkSpace t`.**  For any statistic `f` on the
sample space and any split `a + b = t`, the sum of `f` over all length-`t` walks
factors as the iterated sum over the start `u`, midpoint `m`, the length-`a`
prefix `q : u → m`, the global endpoint `w`, and the length-`b` suffix
`r : m → w`, evaluated on the reassembled triple `⟨u, w, q.append r⟩`.

This is `sum_walk_eq_sum_split` lifted through the `Finset.sigma` definition of
`walkSpace` (summing over start `u` and endpoint `w` as well). -/
theorem walkSpace_sum_split {M : Type*} [AddCommMonoid M]
    (P : PoweringData V S) (a b : ℕ)
    (f : ((u : V) × (v : V) × P.toGraph.Walk u v) → M) :
    ∑ x ∈ P.walkSpace (a + b), f x =
      ∑ u : V, ∑ m : V, ∑ q ∈ P.toGraph.finsetWalkLength a u m,
        ∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength b m w,
          f ⟨u, w, q.append r⟩ := by
  classical
  rw [walkSpace]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_sigma]
  -- for each `w`, split the length-`(a+b)` walks `u → w` at the midpoint
  have hperw : ∀ w : V,
      ∑ p ∈ P.toGraph.finsetWalkLength (a + b) u w, f ⟨u, w, p⟩ =
        ∑ m : V, ∑ q ∈ P.toGraph.finsetWalkLength a u m,
          ∑ r ∈ P.toGraph.finsetWalkLength b m w, f ⟨u, w, q.append r⟩ := by
    intro w
    exact sum_walk_eq_sum_split P.toGraph a b u w (fun p => f ⟨u, w, p⟩)
  rw [Finset.sum_congr rfl (fun w _ => hperw w)]
  -- exchange the `w`-sum with the `m`- and `q`-sums
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

omit [Fintype S] [DecidableEq S] in
/-- **Suffix marginal (Markov property).** Summing over `walkSpace t` (with `t = a + b`) a
statistic `g` that depends only on the midpoint `m = p.getVert a` and the length-`b` suffix
`p.drop a` gives the sum over the start `u`, midpoint `m`, length-`a` prefixes `u → m`, endpoint
`w`, and length-`b` suffixes `r : m → w`, of `g m r`.

Thus the suffix `p.drop a` of a uniform length-`t` walk, conditioned on its midpoint `m`, is a
uniform length-`b` walk from `m`: the prefix enters only through the multiplicity
`#(length-a walks u → m)`. This is the identity used in Dinur's Proposition 6.5
(`Pr_{|e|=t}[… | Zᵢ=1] = Pr_{|e'|=t-i+1}[…]`). -/
theorem walkSpace_sum_suffix {M : Type*} [AddCommMonoid M]
    (P : PoweringData V S) (a b : ℕ)
    (g : ((m : V) × (w : V) × P.toGraph.Walk m w) → M) :
    ∑ x ∈ P.walkSpace (a + b),
        g ⟨x.2.2.getVert a, x.2.1, x.2.2.drop a⟩ =
      ∑ u : V, ∑ m : V, ∑ _q ∈ P.toGraph.finsetWalkLength a u m,
        ∑ w : V, ∑ r ∈ P.toGraph.finsetWalkLength b m w, g ⟨m, w, r⟩ := by
  classical
  rw [walkSpace_sum_split P a b
    (fun x => g ⟨x.2.2.getVert a, x.2.1, x.2.2.drop a⟩)]
  -- after reassembling `q.append r`, the suffix data `⟨getVert, w, drop⟩` is `⟨m, w, r⟩`
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [SimpleGraph.mem_finsetWalkLength_iff] at hq
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  subst hq
  refine Sigma.ext (getVert_length_append q r) ?_
  exact sigmaWalk_heq (getVert_length_append q r) _ r (drop_length_append_heq q r)

/-! ## From walk counts to the adjacency matrix -/

omit [Fintype S] [DecidableEq S] in
/-- **Adjacency powers count walks.** The `(u, v)` entry of the `n`-th power of the `0/1`
adjacency matrix is the number of length-`n` walks `u → v`:
`(A ^ n) u v = #(finsetWalkLength n u v)`. This is mathlib's
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`; it connects the walk counts above to the operator
`normalizedAdj` of `PCP.Dinur.Spectral.RandomWalkDecay`, whose matrix is the adjacency matrix
scaled by `1/d`. -/
theorem adjPow_apply_eq_card_walks (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] (n : ℕ) (u v : V) :
    (G.adjMatrix R ^ n) u v = (G.finsetWalkLength n u v).card := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.card_set_walk_length_eq]

/-! ## Nonemptiness of the sample space -/

omit [Fintype S] [DecidableEq S] in
/-- **The sample space is nonempty** for a `d`-regular graph with `d ≥ 1` on a nonempty vertex
type. By `sum_card_finsetWalkLength_eq_pow` (`∑_v #(length-t walks u→v) = dᵗ`),
`(walkSpace t).card = ∑_u dᵗ = |V|·dᵗ > 0`. -/
theorem walkSpace_card_pos (P : PoweringData V S) (t : ℕ)
    [Nonempty V] (hd : 1 ≤ P.d) :
    0 < (P.walkSpace t).card := by
  rw [walkSpace_card]
  have hv : ∀ u : V, ∑ v : V, (P.toGraph.finsetWalkLength t u v).card = P.d ^ t :=
    fun u => P.sum_card_finsetWalkLength_eq_pow t u
  rw [Finset.sum_congr rfl (fun u _ => hv u)]
  rw [Finset.sum_const, smul_eq_mul]
  apply Nat.mul_pos
  · rw [Finset.card_univ]; exact Fintype.card_pos
  · exact pow_pos (by omega) t

end PoweringData

end
end PCP.Dinur
