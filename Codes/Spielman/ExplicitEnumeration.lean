import Codes.Spielman.TannerAssembly

/-!
# Explicit `Fin`-enumerations for the strong expander family

The Tanner wiring of an encoder layer of Spielman's code is

```
neighborhood v i = expanderEdgeFin X hE ((X.graph.incident (expanderVertexFin X v) i).1)
```

and `expanderVertexFin` / `expanderEdgeFin` (`Codes.Spielman.TannerAssembly`) are defined through
`Fintype.equivFin`, which is `(Fintype.truncEquivFin _).out`, i.e. `Quot.out ∘ Trunc.mk`.  This is
not merely noncomputable but unspecified: `Trunc.out` is constant on a `Trunc`, and all
inhabitants of a `Trunc` are equal, so no lemma can determine `Fintype.equivFin α`, not even for
`α = Fin n`.  Consequently one cannot prove that a fixed algorithm (for instance a Turing machine)
which outputs the wiring at every recursion level outputs this labelling; moreover the vertex type
`LVtx m × StrongFiber` of the strong family varies with the level `m`.

The same is true of the third ingredient of the wiring, `X.graph.incident`: for the fiber-power
family it comes from `FiberSeparatedPower.toRegularGraph`, which builds it with
`Fintype.equivFinOfCardEq`, again unspecified and again varying with the level.

This file defines all three by arithmetic.  Here `LVtx m = ZMod m × ZMod m × ZMod 5` is the vertex
set of the lift of the Margulis–Gabber–Galil (MGG) expander on level `m`.

* `natRank` / `rankFin` / `rankEquiv`: an enumeration of any fintype from an injective `ℕ`-valued
  key, defined by a `Finset.card` count rather than by a choice, with `natRank_eq_val_of_equiv`
  showing that a key which is already an enumeration is its own rank;
* `lvtxEnum`: the mixed-radix enumeration `LVtx m ≃ Fin (5 * m ^ 2)`, computed by
  `lvtxEnum_apply_val`;
* `strongVertexEnum` / `strongVertexKey`: the enumeration of `LVtx m × StrongFiber`, computed by
  `strongVertexEnum_apply_val` from `lvtxEnum` and the level-independent constant
  `strongFiberEnum`.  By `natRank_strongVertexKey` the rank of a vertex is its key, and by
  `strongVertexKey_div` / `strongVertexKey_mod` / `strongVertexOfFin_eq_iff` (and
  `strongVertexOfFinMul_eq_iff`) a vertex label is decoded into its two coordinates by one
  division and one remainder by the constant `strongFiberQ`;
* `orientedEdgeKey`: the edge key, symmetric in the two endpoints, so that the orientation
  convention in the type `OrientedEdges` (it is cut out using `vertexIndex`, itself
  `Fintype.equivFin`-derived) cannot influence the label; `natRank_orientedEdgeKey` rewrites the
  label as a count of key-ordered adjacent pairs, in which no orientation occurs;
* `KeyEnumeration`: a pair of injective keys (vertices and edges) for an `ExpanderGraphAt`, with
  the vertex labelling (`vertexOfFin`), edge labelling (`edgeToFin`), incidence enumeration
  (`keyIncident`) and Tanner wiring (`orderedTannerGraph`) derived from them, each characterized
  by a decidable condition on the keys (`vertexOfFin_eq_iff`, `edgeToFin_val`,
  `keyIncident_eq_iff`, `orderedTannerGraph_neighborhood_eq_iff`).  The graph's own `incident`
  field is used only to prove `Fintype.card (incidentEdges X v) = D`;
* `strongKeyEnumeration` / `strongKeyEnumerationMul` and `strongOrderedTannerGraphMul`: the
  instances for the strong family `strongExpanderGraphAtMul` used by
  `explicitStrongRecursiveData`.

Two choices remain: `strongFiberEnum`, a single finite table that does not depend on the level
(`StrongFiber` does not mention it), and the inverse directions of `rankEquiv`, which are inverses
of explicit functions and are characterized by the `_eq_iff` lemmas above.  The recursive encoder
layers of `Codes.Spielman.RecursiveDistance` (`StrongPaddedLayer.encoderCircuit`) are built over
these enumerations.
-/

namespace Codes.Spielman

open PCP
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.MGGLift
open PCP.DinurReingold.FiberSeparatedPower

/-! ## 1. Enumeration by rank of an injective key

The label of `a` is the number of elements with a strictly smaller key.  This definition involves
no choice, and `rankFin_val` computes it.
-/

section Rank

variable {α : Type*} [Fintype α]

/-- The number of elements of `α` whose `key` is strictly below that of `a`. -/
def natRank (key : α → ℕ) (a : α) : ℕ :=
  (Finset.univ.filter fun b => key b < key a).card

theorem natRank_lt_card (key : α → ℕ) (a : α) : natRank key a < Fintype.card α := by
  classical
  have hsub : (Finset.univ.filter fun b => key b < key a) ⊂ (Finset.univ : Finset α) := by
    refine (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2 ⟨a, Finset.mem_univ a, ?_⟩
    simp
  simpa [natRank, Finset.card_univ] using Finset.card_lt_card hsub

theorem natRank_lt_natRank (key : α → ℕ) {a b : α} (h : key a < key b) :
    natRank key a < natRank key b := by
  classical
  refine Finset.card_lt_card ?_
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨a, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_trans hc h
  · simp [h]
  · simp

/-- The rank enumeration: an explicit `α → Fin (Fintype.card α)`. -/
def rankFin (key : α → ℕ) (a : α) : Fin (Fintype.card α) :=
  ⟨natRank key a, natRank_lt_card key a⟩

@[simp] theorem rankFin_val (key : α → ℕ) (a : α) :
    (rankFin key a : ℕ) = natRank key a := rfl

theorem rankFin_injective {key : α → ℕ} (hkey : Function.Injective key) :
    Function.Injective (rankFin key) := by
  intro a b hab
  have hval : natRank key a = natRank key b := congrArg Fin.val hab
  rcases lt_trichotomy (key a) (key b) with h | h | h
  · exact absurd hval (Nat.ne_of_lt (natRank_lt_natRank key h))
  · exact hkey h
  · exact absurd hval.symm (Nat.ne_of_lt (natRank_lt_natRank key h))

theorem rankFin_bijective {key : α → ℕ} (hkey : Function.Injective key) :
    Function.Bijective (rankFin key) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨rankFin_injective hkey, by simp⟩

/-- The enumeration of `α` induced by an injective key.  Its forward direction is the explicit
counting function `rankFin`; only the inverse direction is obtained from bijectivity, and it is
characterized by `rankEquiv_symm_apply_eq_iff`. -/
noncomputable def rankEquiv {key : α → ℕ} (hkey : Function.Injective key) :
    α ≃ Fin (Fintype.card α) :=
  Equiv.ofBijective _ (rankFin_bijective hkey)

@[simp] theorem rankEquiv_apply {key : α → ℕ} (hkey : Function.Injective key) (a : α) :
    rankEquiv hkey a = rankFin key a := rfl

theorem rankEquiv_symm_apply_eq_iff {key : α → ℕ} (hkey : Function.Injective key)
    (i : Fin (Fintype.card α)) (a : α) :
    (rankEquiv hkey).symm i = a ↔ rankFin key a = i := by
  constructor
  · rintro rfl
    exact (rankEquiv hkey).apply_symm_apply i
  · intro h
    have : rankEquiv hkey a = i := h
    rw [← this, (rankEquiv hkey).symm_apply_apply]

/-- If the key is itself an enumeration, the rank *is* the key: no counting is needed to decode
the label. -/
theorem natRank_eq_val_of_equiv (g : α ≃ Fin (Fintype.card α)) (a : α) :
    natRank (fun b => ((g b : Fin (Fintype.card α)) : ℕ)) a = ((g a : Fin (Fintype.card α)) : ℕ) := by
  classical
  have hcard : (Finset.univ.filter fun b : α => ((g b : Fin (Fintype.card α)) : ℕ) <
        ((g a : Fin (Fintype.card α)) : ℕ)).card
      = (Finset.univ.filter fun i : Fin (Fintype.card α) => i < g a).card := by
    refine Finset.card_equiv g ?_
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rw [natRank, hcard, ← Fin.card_Iio]
  congr 1
  ext i
  simp

/-- `natRank_eq_val_of_equiv` at an enumeration stated against a named cardinality. -/
theorem natRank_eq_val_of_equiv' {N : ℕ} (hN : Fintype.card α = N) (g : α ≃ Fin N) (a : α) :
    natRank (fun b => ((g b : Fin N) : ℕ)) a = ((g a : Fin N) : ℕ) := by
  subst hN
  exact natRank_eq_val_of_equiv g a

end Rank

/-! ## 2. The vertex enumeration of the MGG lift

`LVtx m = ZMod m × ZMod m × ZMod 5` is a product of concrete cyclic types, so its enumeration is
mixed-radix arithmetic, not a choice.
-/

/-- The explicit enumeration `ZMod m ≃ Fin m` by `ZMod.val`.  Unlike `Fintype.equivFin` this is a
named arithmetic function, computed by `zmodFinEquivVal_val`. -/
def zmodFinEquivVal (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := ((i : ℕ) : ZMod m)
  left_inv x := by simp [ZMod.natCast_val, ZMod.cast_id]
  right_inv i := by
    ext
    simpa using ZMod.val_cast_of_lt i.isLt

@[simp] theorem zmodFinEquivVal_val (m : ℕ) [NeZero m] (x : ZMod m) :
    ((zmodFinEquivVal m x : Fin m) : ℕ) = x.val := rfl

/-- The mixed-radix enumeration of the lifted vertex set. -/
def lvtxEnum (m : ℕ) [NeZero m] : LVtx m ≃ Fin (5 * m ^ 2) :=
  (((zmodFinEquivVal m).prodCongr
        ((zmodFinEquivVal m).prodCongr (zmodFinEquivVal 5))).trans
      (((Equiv.refl (Fin m)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
    (finCongr (by ring))

/-- The lifted-vertex enumeration is explicit arithmetic in the three coordinates. -/
theorem lvtxEnum_apply_val (m : ℕ) [NeZero m] (v : LVtx m) :
    (lvtxEnum m v : ℕ) = v.2.2.val + 5 * v.2.1.val + 5 * m * v.1.val := by
  simp only [lvtxEnum, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Equiv.refl_apply,
    zmodFinEquivVal_val]
  ring

/-- The vertex key of the MGG lift: the numeric value of `lvtxEnum`. -/
def lvtxKey (m : ℕ) [NeZero m] (v : LVtx m) : ℕ := (lvtxEnum m v : ℕ)

theorem lvtxKey_injective (m : ℕ) [NeZero m] : Function.Injective (lvtxKey m) := by
  intro a b hab
  exact (lvtxEnum m).injective (Fin.ext hab)

theorem lvtxKey_lt (m : ℕ) [NeZero m] (v : LVtx m) : lvtxKey m v < 5 * m ^ 2 :=
  (lvtxEnum m v).isLt

/-! ## 3. The strong family: an explicit vertex enumeration

The vertex type of `strongExpanderGraphAt m hm` is `LVtx m × StrongFiber`.  Only the first factor
varies with the level, and it is enumerated by `lvtxEnum` above.  The second factor is a single
finite type, `StrongFiber = FiberNegPartition.Fib strongFiberT`, which does not depend on the
level, so its enumeration by `Fintype.equivFinOfCardEq` is one fixed finite table.
`strongFiberEnum_const` records the level-independence.
-/

/-- The enumeration of the (level-independent) fiber.  This is the only remaining choice on the
vertex side, and it is a choice of *one finite object*. -/
noncomputable def strongFiberEnum : StrongFiber ≃ Fin strongFiberQ :=
  Fintype.equivFinOfCardEq card_StrongFiber

/-- The fiber enumeration does not depend on the recursion level: it is a constant. -/
theorem strongFiberEnum_const (m m' : ℕ) :
    (fun _ : ℕ => strongFiberEnum) m = (fun _ : ℕ => strongFiberEnum) m' := rfl

/-- The numeric label of a fiber element. -/
noncomputable def strongFiberKey (a : StrongFiber) : ℕ := (strongFiberEnum a : ℕ)

theorem strongFiberKey_lt (a : StrongFiber) : strongFiberKey a < strongFiberQ :=
  (strongFiberEnum a).isLt

theorem strongFiberKey_injective : Function.Injective strongFiberKey := fun _ _ hab =>
  strongFiberEnum.injective (Fin.ext hab)

/-- The vertex enumeration of the strong family: mixed radix in the level-dependent MGG coordinate
and the level-independent fiber coordinate. -/
noncomputable def strongVertexEnum (m : ℕ) [NeZero m] :
    (LVtx m × StrongFiber) ≃ Fin (5 * m ^ 2 * strongFiberQ) :=
  ((lvtxEnum m).prodCongr strongFiberEnum).trans finProdFinEquiv

/-- The vertex label is `strongFiberQ * (MGG label) + (fiber label)`. -/
theorem strongVertexEnum_apply_val (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) :
    (strongVertexEnum m x : ℕ) = strongFiberKey x.2 + strongFiberQ * lvtxKey m x.1 := by
  simp only [strongVertexEnum, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    finProdFinEquiv_apply_val, strongFiberKey, lvtxKey]

/-- The vertex key of the strong family. -/
noncomputable def strongVertexKey (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) : ℕ :=
  (strongVertexEnum m x : ℕ)

theorem strongVertexKey_eq (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) :
    strongVertexKey m x = strongFiberKey x.2 + strongFiberQ * lvtxKey m x.1 :=
  strongVertexEnum_apply_val m x

theorem strongVertexKey_lt (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) :
    strongVertexKey m x < 5 * m ^ 2 * strongFiberQ :=
  (strongVertexEnum m x).isLt

theorem strongVertexKey_injective (m : ℕ) [NeZero m] :
    Function.Injective (strongVertexKey m) := fun _ _ hab =>
  (strongVertexEnum m).injective (Fin.ext hab)

/-! ## 4. Keys for oriented edges

`OrientedEdges G` picks, for each undirected edge, the representative ordered by `vertexIndex` —
and `vertexIndex` is itself `Fintype.equivFin`-derived, hence unspecified.  The edge key below is
**symmetric** in the two endpoints, so the unspecified orientation cannot influence the label it
assigns: the label depends only on the unordered pair of endpoint keys.
-/

/-- Mixed-radix digits are recovered from their packed value. -/
theorem digits_eq_of_mul_add_eq {b p q p' q' : ℕ} (hq : q < b) (hq' : q' < b)
    (h : b * p + q = b * p' + q') : p = p' ∧ q = q' := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hq
  have hp : p = p' := by
    have h1 : (b * p + q) / b = p := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hq, Nat.add_zero]
    have h2 : (b * p' + q') / b = p' := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hq', Nat.add_zero]
    rw [← h1, h, h2]
  refine ⟨hp, ?_⟩
  subst hp
  omega

section OrientedEdgeKey

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The key of an oriented edge: the packed pair of endpoint keys, smaller digit first.  It is
symmetric in the endpoints, hence independent of the orientation convention. -/
def orientedEdgeKey (key : W → ℕ) (bound : ℕ) (e : OrientedEdges G) : ℕ :=
  bound * min (key e.1.1) (key e.1.2) + max (key e.1.1) (key e.1.2)

omit [DecidableEq W] [DecidableRel G.Adj] in
theorem orientedEdgeKey_injective {key : W → ℕ} (hkey : Function.Injective key)
    {bound : ℕ} (hbound : ∀ w : W, key w < bound) :
    Function.Injective (orientedEdgeKey G key bound) := by
  intro e e' h
  have hmaxlt : max (key e.1.1) (key e.1.2) < bound := by
    rcases max_cases (key e.1.1) (key e.1.2) with ⟨hm, -⟩ | ⟨hm, -⟩ <;>
      rw [hm] <;> exact hbound _
  have hmaxlt' : max (key e'.1.1) (key e'.1.2) < bound := by
    rcases max_cases (key e'.1.1) (key e'.1.2) with ⟨hm, -⟩ | ⟨hm, -⟩ <;>
      rw [hm] <;> exact hbound _
  obtain ⟨hmin, hmax⟩ := digits_eq_of_mul_add_eq hmaxlt hmaxlt' h
  have hcases : (key e.1.1 = key e'.1.1 ∧ key e.1.2 = key e'.1.2) ∨
      (key e.1.1 = key e'.1.2 ∧ key e.1.2 = key e'.1.1) := by
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext (hkey h1) (hkey h2))
  · exfalso
    have hv1 : e.1.1 = e'.1.2 := hkey h1
    have hv2 : e.1.2 = e'.1.1 := hkey h2
    have hlt := e.2.2
    have hlt' := e'.2.2
    rw [hv1, hv2] at hlt
    exact absurd (lt_trans hlt hlt') (lt_irrefl _)

/-! ### The edge label does not read the orientation convention

`OrientedEdges G` is cut out by `vertexIndex`, which is `Fintype.equivFin`-derived and therefore
unspecified: *which* ordered pair represents an undirected edge is not determined.  The rank of
`orientedEdgeKey` is nevertheless a function of the graph and the vertex key alone — the count
below runs over the key-ordered adjacent pairs, and mentions no orientation at all.
-/

/-- The key-ordered representative of an oriented edge. -/
def orientedEdgePair (key : W → ℕ) (e : OrientedEdges G) : W × W :=
  if key e.1.1 < key e.1.2 then (e.1.1, e.1.2) else (e.1.2, e.1.1)

omit [DecidableEq W] [DecidableRel G.Adj] in
theorem orientedEdgeKey_eq_pair (key : W → ℕ) (bound : ℕ) (e : OrientedEdges G) :
    orientedEdgeKey G key bound e =
      bound * key (orientedEdgePair G key e).1 + key (orientedEdgePair G key e).2 := by
  unfold orientedEdgeKey orientedEdgePair
  split_ifs with h
  · rw [min_eq_left h.le, max_eq_right h.le]
  · rw [min_eq_right (not_lt.mp h), max_eq_left (not_lt.mp h)]

omit [DecidableEq W] [DecidableRel G.Adj] in
theorem orientedEdgePair_adj (key : W → ℕ) (e : OrientedEdges G) :
    G.Adj (orientedEdgePair G key e).1 (orientedEdgePair G key e).2 := by
  unfold orientedEdgePair
  split_ifs
  · exact e.2.1
  · exact e.2.1.symm

omit [DecidableEq W] [DecidableRel G.Adj] in
theorem orientedEdgePair_key_lt {key : W → ℕ} (hkey : Function.Injective key)
    (e : OrientedEdges G) :
    key (orientedEdgePair G key e).1 < key (orientedEdgePair G key e).2 := by
  have hne : key e.1.1 ≠ key e.1.2 := fun h => e.2.1.ne (hkey h)
  unfold orientedEdgePair
  split_ifs with h
  · exact h
  · dsimp only
    omega

omit [DecidableEq W] [DecidableRel G.Adj] in
/-- Every key-ordered adjacent pair is the representative of an oriented edge. -/
theorem exists_orientedEdge_of_pair {key : W → ℕ} {a b : W} (hab : G.Adj a b)
    (hlt : key a < key b) :
    ∃ e : OrientedEdges G, orientedEdgePair G key e = (a, b) := by
  refine ⟨orient G hab, ?_⟩
  have hpair : (orient G hab).1 = (a, b) ∨ (orient G hab).1 = (b, a) := by
    unfold orient
    split_ifs <;> simp
  unfold orientedEdgePair
  rcases hpair with h | h <;> rw [h] <;> simp [hlt, Nat.not_lt.mpr hlt.le]

omit [DecidableEq W] in
/-- **The edge label is orientation-free.**  The rank of an oriented edge under the symmetric key
equals the number of *key-ordered adjacent pairs* whose packed key is smaller — a count that reads
only `G.Adj` and the vertex key, never `vertexIndex`. -/
theorem natRank_orientedEdgeKey {key : W → ℕ} (hkey : Function.Injective key)
    {bound : ℕ} (hbound : ∀ w : W, key w < bound) (e : OrientedEdges G) :
    natRank (orientedEdgeKey G key bound) e =
      (Finset.univ.filter fun p : W × W =>
        G.Adj p.1 p.2 ∧ key p.1 < key p.2 ∧
          bound * key p.1 + key p.2 < orientedEdgeKey G key bound e).card := by
  classical
  refine Finset.card_bij (fun e' _ => orientedEdgePair G key e') ?_ ?_ ?_
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    refine ⟨orientedEdgePair_adj G key e', orientedEdgePair_key_lt G hkey e', ?_⟩
    rw [← orientedEdgeKey_eq_pair]
    exact he'
  · intro e₁ h₁ e₂ h₂ heq
    refine orientedEdgeKey_injective G hkey hbound ?_
    rw [orientedEdgeKey_eq_pair, orientedEdgeKey_eq_pair, heq]
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hadj, hlt, hkeylt⟩ := hp
    obtain ⟨e', he'⟩ := exists_orientedEdge_of_pair G hadj hlt
    refine ⟨e', ?_, he'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [orientedEdgeKey_eq_pair, he']
    exact hkeylt

end OrientedEdgeKey

/-! ## 5. Key enumerations of an `ExpanderGraphAt`

A `KeyEnumeration` of one member of an expander family consists of two injective numeric keys, on
the vertices and on the edges.  Everything the Tanner wiring reads is derived from them by
counting (`rankFin`), not by a choice:

* `vertexOfFin`: the `Fin n`-indexed vertex list, in key order;
* `edgeToFin`: the edge labelling, in key order;
* `keyIncident`: the ordered incidence enumeration at a vertex, in key order.

The third is needed as well as the first two: the `incident` field of a `RegularGraph` obtained
from `FiberSeparatedPower.toRegularGraph` is built with `Fintype.equivFinOfCardEq`, hence is also
unspecified.  `keyIncident` uses the supplied graph only through the proposition
`Fintype.card {e // …} = D`, and takes its data from the key order.
-/

/-- Explicit numeric keys for the vertex and edge types of an `ExpanderGraphAt`. -/
structure KeyEnumeration {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) where
  /-- The numeric name of a vertex. -/
  vertexKey : X.V → ℕ
  /-- Vertices have distinct names. -/
  vertexKey_injective : Function.Injective vertexKey
  /-- The numeric name of an edge. -/
  edgeKey : X.E → ℕ
  /-- Edges have distinct names. -/
  edgeKey_injective : Function.Injective edgeKey

namespace KeyEnumeration

variable {D n M : ℕ} {rho : ℝ} {X : ExpanderGraphAt D rho n} (K : KeyEnumeration X)

/-- The vertex labelling in key order: an explicit replacement for `expanderVertexFin`, whose
`Fintype.equivFin` no lemma can pin down. -/
noncomputable def vertexOfFin (v : Fin n) : X.V :=
  (rankEquiv K.vertexKey_injective).symm (Fin.cast X.card_V.symm v)

/-- Characterization of the vertex labelling: `vertexOfFin K v` is the vertex whose key has
rank `v`. -/
theorem vertexOfFin_eq_iff (v : Fin n) (x : X.V) :
    K.vertexOfFin v = x ↔ natRank K.vertexKey x = (v : ℕ) := by
  rw [vertexOfFin, rankEquiv_symm_apply_eq_iff]
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

/-- The edge labelling in key order: an explicit replacement for `expanderEdgeFin`. -/
def edgeToFin (hE : Fintype.card X.E = M) (e : X.E) : Fin M :=
  Fin.cast hE (rankFin K.edgeKey e)

/-- The edge label of `e` is the rank of its edge key. -/
@[simp] theorem edgeToFin_val (hE : Fintype.card X.E = M) (e : X.E) :
    (K.edgeToFin hE e : ℕ) = natRank K.edgeKey e := rfl

theorem edgeToFin_injective (hE : Fintype.card X.E = M) :
    Function.Injective (K.edgeToFin hE) := by
  intro e e' h
  have hval : natRank K.edgeKey e = natRank K.edgeKey e' := congrArg Fin.val h
  exact rankFin_injective K.edgeKey_injective (Fin.ext hval)

end KeyEnumeration

/-- The edges at a vertex, as a subtype of the edge type. -/
abbrev incidentEdges {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) (v : X.V) : Type :=
  {e : X.E // X.graph.fst e = v ∨ X.graph.snd e = v}

/-- Every vertex carries exactly `D` edges.  This is the *only* use made of the supplied
(unspecified) `incident` field: a proposition, never data. -/
theorem card_incidentEdges {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) (v : X.V) :
    Fintype.card (incidentEdges X v) = D := by
  have h := Fintype.card_congr (X.graph.incident v)
  simpa using h.symm

namespace KeyEnumeration

variable {D n M : ℕ} {rho : ℝ} {X : ExpanderGraphAt D rho n} (K : KeyEnumeration X)

theorem incidentEdgeKey_injective (v : X.V) :
    Function.Injective (fun e : incidentEdges X v => K.edgeKey e.1) :=
  fun _ _ hab => Subtype.ext (K.edgeKey_injective hab)

/-- The ordered incidence enumeration in key order.  This is the explicit replacement for the
`incident` field of the supplied `RegularGraph`, which is `Fintype.equivFinOfCardEq`-derived. -/
noncomputable def keyIncident (v : X.V) : Fin D ≃ incidentEdges X v :=
  (finCongr (card_incidentEdges X v).symm).trans
    (rankEquiv (K.incidentEdgeKey_injective v)).symm

/-- Characterization of the incidence enumeration: `keyIncident K v i` is the edge at `v` whose
key has rank `i` among the edges at `v`. -/
theorem keyIncident_eq_iff (v : X.V) (i : Fin D) (e : incidentEdges X v) :
    K.keyIncident v i = e ↔
      natRank (fun e' : incidentEdges X v => K.edgeKey e'.1) e = (i : ℕ) := by
  rw [keyIncident]
  simp only [Equiv.trans_apply, finCongr_apply]
  rw [rankEquiv_symm_apply_eq_iff]
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

/-- The regular graph with its incidence enumeration replaced by the key order.  Only the
`incident` field changes; the endpoints — and therefore the adjacency counts and every spectral
statement — are untouched. -/
noncomputable def keyGraph : TannerCode.RegularGraph X.V X.E D where
  fst := X.graph.fst
  snd := X.graph.snd
  fst_ne_snd := X.graph.fst_ne_snd
  incident := K.keyIncident

@[simp] theorem keyGraph_fst : K.keyGraph.fst = X.graph.fst := rfl

@[simp] theorem keyGraph_snd : K.keyGraph.snd = X.graph.snd := rfl

@[simp] theorem keyGraph_incident (v : X.V) : K.keyGraph.incident v = K.keyIncident v := rfl

/-- Replacing the incidence enumeration does not touch the constraint graph, hence not the
spectral data either: `toConstraintGraph` reads only the endpoints. -/
theorem keyGraph_toConstraintGraph :
    K.keyGraph.toConstraintGraph = X.graph.toConstraintGraph := rfl

set_option maxRecDepth 1024 in
/-- The supplied spectral witness, read as a witness for the re-enumerated graph. -/
noncomputable def keyWitness : TannerCode.SpectralWitness K.keyGraph rho where
  i₀ := X.witness.i₀
  hi₀ := X.witness.hi₀
  hev₀ := X.witness.hev₀
  hgap := X.witness.hgap

/-- The expander datum with the explicit incidence enumeration.  The spectral witness is carried
over unchanged: `SpectralWitness` reads only the endpoints. -/
noncomputable def keyExpander : ExpanderGraphAt D rho n where
  V := X.V
  E := X.E
  graph := K.keyGraph
  card_V := X.card_V
  witness := K.keyWitness

@[simp] theorem keyExpander_V : (K.keyExpander).V = X.V := rfl

@[simp] theorem keyExpander_graph : (K.keyExpander).graph = K.keyGraph := rfl

/-- The Tanner wiring read through the explicit enumerations: the `i`-th edge at the `v`-th vertex,
named by its own key rank. -/
noncomputable def orderedTannerGraph (hE : Fintype.card X.E = M) :
    OrderedTannerGraph (Fin M) (Fin n) D where
  neighborhood v i := K.edgeToFin hE (K.keyIncident (K.vertexOfFin v) i).1

theorem orderedTannerGraph_neighborhood (hE : Fintype.card X.E = M) (v : Fin n) (i : Fin D) :
    (K.orderedTannerGraph hE).neighborhood v i =
      K.edgeToFin hE (K.keyIncident (K.vertexOfFin v) i).1 := rfl

/-- **The wiring is determined by counting.**  `neighborhood v i = j` holds exactly when there are
a vertex `x` and an edge `e` at `x` such that `x` has vertex-key rank `v`, `e` has rank `i` among
the edges at `x`, and `e` has edge-key rank `j`.  Every clause on the right is a decidable
arithmetic condition on the keys: no `Fintype.equivFin`, and nothing chosen. -/
theorem orderedTannerGraph_neighborhood_eq_iff (hE : Fintype.card X.E = M)
    (v : Fin n) (i : Fin D) (j : Fin M) :
    (K.orderedTannerGraph hE).neighborhood v i = j ↔
      ∃ (x : X.V) (e : incidentEdges X x),
        natRank K.vertexKey x = (v : ℕ) ∧
        natRank (fun e' : incidentEdges X x => K.edgeKey e'.1) e = (i : ℕ) ∧
        natRank K.edgeKey e.1 = (j : ℕ) := by
  constructor
  · intro h
    refine ⟨K.vertexOfFin v, K.keyIncident (K.vertexOfFin v) i, ?_, ?_, ?_⟩
    · exact (K.vertexOfFin_eq_iff v _).1 rfl
    · exact (K.keyIncident_eq_iff _ i _).1 rfl
    · exact congrArg Fin.val h
  · rintro ⟨x, e, hx, he, hj⟩
    have hxv : K.vertexOfFin v = x := (K.vertexOfFin_eq_iff v x).2 hx
    have hei : K.keyIncident x i = e := (K.keyIncident_eq_iff x i e).2 he
    apply Fin.ext
    rw [orderedTannerGraph_neighborhood, hxv, hei]
    exact hj

/-! ### The two labellings as an `ExpanderLabelling`

`ExpanderLabelling` (`Codes.Spielman.TannerAssembly`) is the pair of `Fin`-labellings that the
padded Tanner layer reads.  The encoder uses the pair below instead of `Fintype.equivFin`, on the
graph `keyExpander`, whose incidence enumeration is the key order. -/

/-- The vertex labelling as an equivalence: its forward map is `vertexOfFin`
(`vertexEquiv_apply`), and its inverse is the counting function `rankFin`. -/
noncomputable def vertexEquiv : Fin n ≃ X.V :=
  (finCongr X.card_V.symm).trans (rankEquiv K.vertexKey_injective).symm

@[simp] theorem vertexEquiv_apply (v : Fin n) : K.vertexEquiv v = K.vertexOfFin v := rfl

/-- The edge labelling as an equivalence; its forward direction is `edgeToFin`. -/
noncomputable def edgeEquiv (hE : Fintype.card X.E = M) : X.E ≃ Fin M :=
  (rankEquiv K.edgeKey_injective).trans (finCongr hE)

@[simp] theorem edgeEquiv_apply (hE : Fintype.card X.E = M) (e : X.E) :
    K.edgeEquiv hE e = K.edgeToFin hE e := rfl

/-- The labelling of `keyExpander` by `vertexEquiv` and `edgeEquiv`; it involves no
`Fintype.equivFin`. -/
noncomputable def labelling (hE : Fintype.card X.E = M) :
    ExpanderLabelling K.keyExpander M where
  vertexEquiv := K.vertexEquiv
  edgeEquiv := K.edgeEquiv hE

/-- **The labelled wiring of `keyExpander` is the explicitly enumerated wiring.**  So the padded
Tanner layer built over `keyExpander` at this labelling is the layer over
`KeyEnumeration.orderedTannerGraph`, which `orderedTannerGraph_neighborhood_eq_iff`
characterizes by arithmetic. -/
theorem labelledOrderedTannerGraph_labelling (hE : Fintype.card X.E = M) :
    labelledOrderedTannerGraph K.keyExpander (K.labelling hE) =
      K.orderedTannerGraph hE := rfl

end KeyEnumeration

/-! ## 6. The strong family, enumerated

The vertex key is the mixed-radix `strongVertexKey`; the edge key is the endpoint-symmetric
`orientedEdgeKey` built from it.  Both are arithmetic in the level `m` (apart from the single
level-independent constant `strongFiberEnum`), so the resulting Tanner wiring is an explicit
function of `m`.
-/

/-- The bit width `⌊log₂ (5 m² · strongFiberQ)⌋ + 1` of a strong-expander vertex key. -/
noncomputable def strongVertexKeyFieldWidth (m : ℕ) : ℕ :=
  Nat.log 2 (5 * m ^ 2 * strongFiberQ) + 1

/-- The power-of-two radix that makes an edge key the concatenation of its endpoint keys. -/
noncomputable def strongEdgeKeyRadix (m : ℕ) : ℕ :=
  2 ^ strongVertexKeyFieldWidth m

/-- Every strong vertex key fits in one endpoint field. -/
theorem strongVertexKey_lt_edgeRadix (m : ℕ) [NeZero m]
    (x : LVtx m × StrongFiber) :
    strongVertexKey m x < strongEdgeKeyRadix m := by
  exact lt_trans (strongVertexKey_lt m x)
    (by
      simpa [strongEdgeKeyRadix, strongVertexKeyFieldWidth] using
        Nat.lt_pow_succ_log_self (by omega : 1 < 2) (5 * m ^ 2 * strongFiberQ))

/-- The key enumeration of the strong expander family, at any presentation of the vertex count. -/
noncomputable def strongKeyEnumerationCount (m : ℕ) (hm : 2 ≤ m) (N : ℕ)
    (hN : 5 * m ^ 2 * strongFiberQ = N) :
    KeyEnumeration (strongExpanderGraphAtCount m hm N hN) := by
  haveI : NeZero m := ⟨by omega⟩
  exact
    { vertexKey := strongVertexKey m
      vertexKey_injective := strongVertexKey_injective m
      edgeKey := orientedEdgeKey (fiberGraph (strongFiberLabel m)) (strongVertexKey m)
        (strongEdgeKeyRadix m)
      edgeKey_injective := orientedEdgeKey_injective (fiberGraph (strongFiberLabel m))
        (strongVertexKey_injective m) (strongVertexKey_lt_edgeRadix m) }

/-- The key enumeration of the strong expander family at level `m`. -/
noncomputable def strongKeyEnumeration (m : ℕ) (hm : 2 ≤ m) :
    KeyEnumeration (strongExpanderGraphAt m hm) :=
  strongKeyEnumerationCount m hm _ rfl

@[simp] theorem strongKeyEnumeration_vertexKey (m : ℕ) (hm : 2 ≤ m) [NeZero m] :
    (strongKeyEnumeration m hm).vertexKey = strongVertexKey m := rfl

@[simp] theorem strongKeyEnumeration_edgeKey (m : ℕ) (hm : 2 ≤ m) [NeZero m] :
    (strongKeyEnumeration m hm).edgeKey =
      orientedEdgeKey (fiberGraph (strongFiberLabel m)) (strongVertexKey m)
        (strongEdgeKeyRadix m) := rfl

/-- The vertex labelling of the strong family needs no counting: the rank of a vertex key *is* the
key, so `vertexOfFin` decodes the mixed-radix name of the vertex. -/
theorem natRank_strongVertexKey (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) :
    natRank (strongVertexKey m) x = strongVertexKey m x := by
  have hcard : Fintype.card (LVtx m × StrongFiber) = 5 * m ^ 2 * strongFiberQ := by
    rw [Fintype.card_prod, MGGLift.card_LVtx, card_StrongFiber]
  exact natRank_eq_val_of_equiv' hcard (strongVertexEnum m) x

/-- The MGG digit of a vertex label is recovered by dividing by the fiber size. -/
theorem strongVertexKey_div (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) :
    strongVertexKey m x / strongFiberQ = lvtxKey m x.1 := by
  rw [strongVertexKey_eq, Nat.add_mul_div_left _ _ strongFiberQ_pos,
    Nat.div_eq_of_lt (strongFiberKey_lt x.2), Nat.zero_add]

/-- The fiber digit of a vertex label is recovered as the remainder mod the fiber size. -/
theorem strongVertexKey_mod (m : ℕ) [NeZero m] (x : LVtx m × StrongFiber) :
    strongVertexKey m x % strongFiberQ = strongFiberKey x.2 := by
  rw [strongVertexKey_eq, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (strongFiberKey_lt x.2)]

/-- **The strong family's vertex labelling needs no counting.**  `vertexOfFin v` is the vertex
whose mixed-radix key is `v`; by `strongVertexKey_div` and `strongVertexKey_mod` that key is
decoded by one division and one remainder. -/
theorem strongVertexOfFin_eq_iff (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (v : Fin (5 * m ^ 2 * strongFiberQ)) (x : LVtx m × StrongFiber) :
    (strongKeyEnumeration m hm).vertexOfFin v = x ↔ strongVertexKey m x = (v : ℕ) :=
  ((strongKeyEnumeration m hm).vertexOfFin_eq_iff v x).trans
    (by
      rw [strongKeyEnumeration_vertexKey]
      exact iff_of_eq (congrArg (fun k => k = (v : ℕ)) (natRank_strongVertexKey m x)))

/-- The key enumeration of the strong family with the vertex count written
`5 * strongFiberQ * m ^ 2`, i.e. of `strongExpanderGraphAtMul`, the family used by
`explicitStrongRecursiveData` (`explicitStrongRecursiveData_graph_at`). -/
noncomputable def strongKeyEnumerationMul (m : ℕ) (hm : 2 ≤ m) :
    KeyEnumeration (strongExpanderGraphAtMul m hm) :=
  strongKeyEnumerationCount m hm _ (by ring)

@[simp] theorem strongKeyEnumerationMul_vertexKey (m : ℕ) (hm : 2 ≤ m) [NeZero m] :
    (strongKeyEnumerationMul m hm).vertexKey = strongVertexKey m := rfl

/-- `strongVertexOfFin_eq_iff` for `strongKeyEnumerationMul`. -/
theorem strongVertexOfFinMul_eq_iff (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (v : Fin (5 * strongFiberQ * m ^ 2)) (x : LVtx m × StrongFiber) :
    (strongKeyEnumerationMul m hm).vertexOfFin v = x ↔ strongVertexKey m x = (v : ℕ) :=
  ((strongKeyEnumerationMul m hm).vertexOfFin_eq_iff v x).trans
    (by
      rw [strongKeyEnumerationMul_vertexKey]
      exact iff_of_eq (congrArg (fun k => k = (v : ℕ)) (natRank_strongVertexKey m x)))

/-- The strong family's Tanner wiring, read through the explicit enumerations. -/
noncomputable def strongOrderedTannerGraph (m : ℕ) (hm : 2 ≤ m) {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAt m hm).E = M) :
    OrderedTannerGraph (Fin M) (Fin (5 * m ^ 2 * strongFiberQ)) strongFiberDegree :=
  (strongKeyEnumeration m hm).orderedTannerGraph hE

theorem strongOrderedTannerGraph_neighborhood (m : ℕ) (hm : 2 ≤ m) {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAt m hm).E = M)
    (v : Fin (5 * m ^ 2 * strongFiberQ)) (i : Fin strongFiberDegree) :
    (strongOrderedTannerGraph m hm hE).neighborhood v i =
      (strongKeyEnumeration m hm).edgeToFin hE
        ((strongKeyEnumeration m hm).keyIncident
          ((strongKeyEnumeration m hm).vertexOfFin v) i).1 := rfl

/-- The Tanner wiring of `strongExpanderGraphAtMul`, read through the explicit enumerations.  It
has the same type as `expanderOrderedTannerGraph (strongExpanderGraphAtMul m hm) hE`, but no
`Fintype.equivFin` occurs in it. -/
noncomputable def strongOrderedTannerGraphMul (m : ℕ) (hm : 2 ≤ m) {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAtMul m hm).E = M) :
    OrderedTannerGraph (Fin M) (Fin (5 * strongFiberQ * m ^ 2)) strongFiberDegree :=
  (strongKeyEnumerationMul m hm).orderedTannerGraph hE

/-- **The wiring of `strongExpanderGraphAtMul` is determined by arithmetic.**  Unfolded, the right
side speaks only of the mixed-radix vertex key `strongVertexKey`, the endpoint-symmetric edge key
built from it, and `Finset.card` counts; no unspecified bijection occurs. -/
theorem strongOrderedTannerGraphMul_neighborhood_eq_iff (m : ℕ) (hm : 2 ≤ m) {M : ℕ}
    (hE : Fintype.card (strongExpanderGraphAtMul m hm).E = M)
    (v : Fin (5 * strongFiberQ * m ^ 2)) (i : Fin strongFiberDegree) (j : Fin M) :
    (strongOrderedTannerGraphMul m hm hE).neighborhood v i = j ↔
      ∃ (x : (strongExpanderGraphAtMul m hm).V)
        (e : incidentEdges (strongExpanderGraphAtMul m hm) x),
        natRank (strongKeyEnumerationMul m hm).vertexKey x = (v : ℕ) ∧
        natRank (fun e' : incidentEdges (strongExpanderGraphAtMul m hm) x =>
          (strongKeyEnumerationMul m hm).edgeKey e'.1) e = (i : ℕ) ∧
        natRank (strongKeyEnumerationMul m hm).edgeKey e.1 = (j : ℕ) :=
  (strongKeyEnumerationMul m hm).orderedTannerGraph_neighborhood_eq_iff hE v i j

end Codes.Spielman
