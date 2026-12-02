import PCP.Dinur.Preprocess.Expander
import Expanders.ZigZag.Dinur.Spectral

/-!
# Expander edge sets for `prep₂` on every finite vertex type

Dinur's expander dilution `prep₂` (Lemma 4.2 of I. Dinur, *The PCP theorem by gap
amplification*) needs, for each vertex set `V`, a regular multiset of edges with the trivial
constraint: a term of `ExpanderEdges V S d0'`. `preprocessContractOfPrep2`
(`PCP.Dinur.MainStep.Assembly`) takes such a family
`Xf : ConstraintGraph V S → ExpanderEdges V S d0'` as an argument. This file constructs one for an arbitrary finite vertex type `V` and alphabet
`S`, from the spectral expander supply `ConstraintGraph.spectralExpanderGraphSupply`
(`Expanders.ZigZag.Dinur.Spectral`).

## The construction

Given `supply : ExpanderGraphSupply S`, `expanderEdgesOfSupply` builds
`ExpanderEdges V S (2 * supply.d)` for every finite `V`, by cases on `Fintype.card V`:

* `Fintype.card V = 0`: the empty edge multiset satisfies `regular` and `null` vacuously, for
  any target degree.
* `Fintype.card V = 1`: the only possible edges are self-loops at the unique vertex. `supply.d`
  self-loops, each counted once in the `fst`-filter and once in the `snd`-filter, give incidence
  degree `2 * supply.d`. This is why the target degree is the even number `2 * supply.d` rather
  than `supply.d`, which may be odd.
* `Fintype.card V ≥ 2`: the supply's `d`-regular expander on `Fin (Fintype.card V)` is
  transported to `V` along `Fintype.equivFin`, every edge is given the trivial constraint
  `fullRel S` (always satisfied, as `ExpanderEdges.null`, `prep2_unsatCount` and
  `prep2_completeness` require), and the transported edge multiset is taken twice, raising the
  degree from `d` to `2 * supply.d`.

The case `≥ 2` uses `degreeOn_eq_sum_adjCount`: the incidence degree `degreeOn`
(`PCP.Dinur.Preprocess.Basic`), in which `ExpanderEdges.regular` is stated, equals the adjacency
row sum `∑ j, adjCount i j` (`PCP.Dinur.Spectral.ExpanderInterface`), in which
`IsRegularWithLoops`, the regularity condition of an `Expander`, is stated.

The file supplies only the edge sets. The size and ratio hypotheses `hsize` and `hratio` of
`preprocessContractOfPrep2` are not proved here; `hratio : ∀ G, b1 ≤ |E|/|E'|` fails for
`G.numEdges = 0`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V S : Type*}

/-! ## The incidence degree `degreeOn` equals the adjacency row sum -/

section Bridge

variable [DecidableEq V] [Fintype V] [DecidableEq S] [Fintype S]

omit [DecidableEq S] [Fintype S] in
/-- The number of edges with first endpoint `w` equals the number of pairs `(w, ·)` in the
underlying multiset (from `card_filter_underlying_eq_sum` at the cut `{w}`). -/
private theorem card_filter_fst_eq_sum_count (G : ConstraintGraph V S) (w : V) :
    (G.edges.filter (fun e => e.fst = w)).card =
      ∑ j : V, Multiset.count (w, j) (underlyingMultiset G) := by
  have hmap : (G.edges.filter (fun e => e.fst = w)).card =
      Multiset.card ((underlyingMultiset G).filter (fun p => p.1 = w)) := by
    unfold underlyingMultiset
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hmap, card_filter_underlying_eq_sum G (fun p => p.1 = w)]
  have hX := sum_count_fst_mem (underlyingMultiset G) ({w} : Finset V)
  simp only [Finset.sum_singleton, Finset.mem_singleton] at hX
  exact hX.symm

omit [DecidableEq S] [Fintype S] in
/-- The number of edges with second endpoint `w` equals the number of pairs `(·, w)` in the
underlying multiset. -/
private theorem card_filter_snd_eq_sum_count (G : ConstraintGraph V S) (w : V) :
    (G.edges.filter (fun e => e.snd = w)).card =
      ∑ j : V, Multiset.count (j, w) (underlyingMultiset G) := by
  have hmap : (G.edges.filter (fun e => e.snd = w)).card =
      Multiset.card ((underlyingMultiset G).filter (fun p => p.2 = w)) := by
    unfold underlyingMultiset
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hmap, card_filter_underlying_eq_sum G (fun p => p.2 = w)]
  have hX := sum_count_snd_mem (underlyingMultiset G) ({w} : Finset V)
  simp only [Finset.sum_singleton, Finset.mem_singleton] at hX
  exact hX.symm

omit [DecidableEq S] [Fintype S] in
/-- **The two degrees agree.** The incidence degree `degreeOn` (`PCP.Dinur.Preprocess.Basic`, in
which `ExpanderEdges.regular` and `ConstraintGraph.IsRegular` are stated) equals the adjacency
row sum `∑ j, adjCount w j` (in which `IsRegularWithLoops` is stated). Both count edge endpoints
at `w`; a self-loop at `w` contributes `2` to each. -/
theorem degreeOn_eq_sum_adjCount (G : ConstraintGraph V S) (w : V) :
    G.degreeOn w = ∑ j : V, G.adjCount w j := by
  unfold degreeOn adjCount
  rw [Finset.sum_add_distrib, card_filter_fst_eq_sum_count G w,
    card_filter_snd_eq_sum_count G w]

omit [DecidableEq S] [Fintype S] in
/-- A graph that is `IsRegularWithLoops` of degree `d` is `IsRegular` of degree `d` (from
`degreeOn_eq_sum_adjCount`). This gives the field `ExpanderEdges.regular` for a spectral
`Expander`. -/
theorem isRegular_of_isRegularWithLoops {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) : G.IsRegular d := by
  intro v
  rw [degreeOn_eq_sum_adjCount]
  exact hreg v

end Bridge

/-! ## The three vertex-count cases -/

section Cases

variable [DecidableEq S] [Fintype S]

/-- **`Fintype.card V = 0`.** With no vertices, `regular` and `null` hold vacuously, so the empty
edge multiset is an `ExpanderEdges V S d0'` for every degree `d0'`. -/
def expanderEdgesOfCardZero {V : Type*} [DecidableEq V] [Fintype V]
    (hV : Fintype.card V = 0) (d0' : ℕ) : ExpanderEdges V S d0' where
  edges := 0
  regular := by
    intro v
    exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)
  null := by
    intro e he
    exact absurd he (by simp)

/-- **`Fintype.card V = 1`.**  The unique vertex `v₀` gets `d` self-loops
(constraint `fullRel S`, so `null` holds); each self-loop contributes `1` to
the `fst`-filter and `1` to the `snd`-filter, for total incidence degree
`2 * d`. -/
noncomputable def expanderEdgesOfCardOne {V : Type*} [DecidableEq V] [Fintype V]
    (hV : Fintype.card V = 1) (d : ℕ) : ExpanderEdges V S (2 * d) where
  edges :=
    Multiset.replicate d
      ({ fst := (Fintype.card_eq_one_iff.mp hV).choose,
         snd := (Fintype.card_eq_one_iff.mp hV).choose,
         rel := fullRel S } : ConstraintEdge V S)
  regular := by
    intro v
    set v0 := (Fintype.card_eq_one_iff.mp hV).choose with hv0
    have hveq : v = v0 := (Fintype.card_eq_one_iff.mp hV).choose_spec v
    have hfilter : ∀ p : ConstraintEdge V S → Prop, [DecidablePred p] →
        p { fst := v0, snd := v0, rel := fullRel S } →
        ((Multiset.replicate d
            ({ fst := v0, snd := v0, rel := fullRel S } : ConstraintEdge V S)).filter p).card
          = d := by
      intro p _ hp
      rw [Multiset.filter_eq_self.mpr (fun a ha => by
        rw [Multiset.eq_of_mem_replicate ha]; exact hp)]
      exact Multiset.card_replicate d _
    have h1 := hfilter (fun e => e.fst = v) (by rw [hveq])
    have h2 := hfilter (fun e => e.snd = v) (by rw [hveq])
    omega
  null := by
    intro e he
    rw [Multiset.eq_of_mem_replicate he]

end Cases

section CardTwo

variable {V : Type*} [DecidableEq V] [Fintype V] {S : Type*} [DecidableEq S] [Fintype S]

/-- **`Fintype.card V ≥ 2`.** The edges of a `d`-regular expander on `Fin (Fintype.card V)`,
transported to `V` along `Fintype.equivFin`, each given the trivial constraint `fullRel S`, and
taken twice, so that the incidence degree is `2 * d`. -/
noncomputable def expanderEdgesOfExpander {d : ℕ} {lam : ℝ}
    (E : Expander (Fin (Fintype.card V)) S d lam) :
    ExpanderEdges V S (2 * d) where
  edges :=
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let transported : Multiset (ConstraintEdge V S) :=
      E.graph.edges.map (fun edg =>
        ({ fst := e edg.fst, snd := e edg.snd, rel := fullRel S } : ConstraintEdge V S))
    transported + transported
  regular := by
    intro v
    set e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm with he
    set g : ConstraintEdge (Fin (Fintype.card V)) S → ConstraintEdge V S :=
      fun edg => { fst := e edg.fst, snd := e edg.snd, rel := fullRel S } with hg
    set transported : Multiset (ConstraintEdge V S) := E.graph.edges.map g with htrans
    show ((transported + transported).filter (fun e' => e'.fst = v)).card +
        ((transported + transported).filter (fun e' => e'.snd = v)).card = 2 * d
    rw [Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add]
    have hfst : (transported.filter (fun e' => e'.fst = v)).card =
        (E.graph.edges.filter (fun edg => edg.fst = e.symm v)).card := by
      rw [htrans, Multiset.filter_map, Multiset.card_map]
      congr 1
      exact Multiset.filter_congr (fun edg _ => e.eq_symm_apply.symm)
    have hsnd : (transported.filter (fun e' => e'.snd = v)).card =
        (E.graph.edges.filter (fun edg => edg.snd = e.symm v)).card := by
      rw [htrans, Multiset.filter_map, Multiset.card_map]
      congr 1
      exact Multiset.filter_congr (fun edg _ => e.eq_symm_apply.symm)
    rw [hfst, hsnd]
    have hdeg : E.graph.degreeOn (e.symm v) = d :=
      isRegular_of_isRegularWithLoops E.regular (e.symm v)
    unfold degreeOn at hdeg
    omega
  null := by
    intro edg hedg
    rcases Multiset.mem_add.mp hedg with h | h <;>
      · obtain ⟨edg0, -, rfl⟩ := Multiset.mem_map.mp h
        rfl

end CardTwo

/-! ## `ExpanderEdges` for an arbitrary finite `V`, from a spectral supply -/

variable [DecidableEq S] [Fintype S]

/-- For every finite vertex type `V` and every expander supply `supply : ExpanderGraphSupply S`
(for instance `spectralExpanderGraphSupply S`), an `ExpanderEdges V S (2 * supply.d)`, defined
by cases on `Fintype.card V`. -/
noncomputable def expanderEdgesOfSupply (V : Type*) [DecidableEq V] [Fintype V]
    (supply : ExpanderGraphSupply S) : ExpanderEdges V S (2 * supply.d) := by
  by_cases h0 : Fintype.card V = 0
  · exact expanderEdgesOfCardZero h0 (2 * supply.d)
  by_cases h1 : Fintype.card V = 1
  · exact expanderEdgesOfCardOne h1 supply.d
  · have hge : 2 ≤ Fintype.card V := by omega
    exact expanderEdgesOfExpander (supply.expander (Fintype.card V) hge)

/-- `expanderEdgesOfSupply` for the spectral supply `spectralExpanderGraphSupply S`
(`Expanders.ZigZag.Dinur.Spectral`): an `ExpanderEdges V S (2 * (spectralExpanderGraphSupply S).d)`
for every finite `V` and `S`. -/
noncomputable def expanderEdgesOfSpectralSupply (V : Type*) [DecidableEq V] [Fintype V] :
    ExpanderEdges V S (2 * (spectralExpanderGraphSupply S).d) :=
  expanderEdgesOfSupply V (spectralExpanderGraphSupply S)

end ConstraintGraph
end
end PCP.Dinur
