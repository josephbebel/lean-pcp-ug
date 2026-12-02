import PCP.Dinur.Preprocess.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Dinur Lemma 1.7: the preprocessing constructions `prep₁` and `prep₂`

This file develops the combinatorial parts of the preprocessing step of I. Dinur, *The PCP
theorem by gap amplification* (§4): the two graph constructions, their sizes and edge counts,
their completeness (satisfiability is preserved), and the combinatorial part of their soundness
lower bounds `β · UNSAT G ≤ UNSAT (transform G)`.

The soundness of `prep₂` (Lemma 4.2) is pure edge dilution: adding always-satisfied edges
scales the unsat fraction by the edge-count ratio. It needs no spectral input and is proved
outright (`prep2_soundness`).

For `prep₁` (Lemma 4.1, degree reduction) the lower bound is proved from the plurality
assignment (Dinur (2)) and the charging inequality (Dinur (3), `prep1_charging`), both
combinatorial. The one step that uses the expansion of the cloud expanders, a bound on the edges
charged to the disagreement set `S`, is the hypothesis `hexp` of `prep1_soundness`, which then
gives `c · UNSAT G ≤ UNSAT (prep₁ G)` with an explicit `c`.

The file builds on `PCP.Dinur.Preprocess.Basic` (`fullRel`, `eqRel`, `degreeOn`, `IsRegular`,
`HasSelfLoops`, `addSelfLoops`).

## `prep₂` (Definition 4.2, expander dilution)

`prep₂ G X` is `G` together with a `d₀'`-regular multiset of edges with the trivial constraint
(the data `X : ExpanderEdges`) and a self-loop at every vertex. All added edges carry `fullRel`,
so they are always satisfied.

## `prep₁` (Definition 4.1, degree reduction by clouds)

Each vertex `v` is replaced by a cloud `[v]` indexed by `Fin (degreeOn v)`
(`CloudVertex := Σ v, Fin (degreeOn v)`). Intra-cloud edges (the data `cloudEdges`, an expander
on each cloud) carry the equality constraint `eqRel`; each edge of `G` is moved to an inter-cloud
edge between representatives of the two clouds, with its original relation.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

variable {V S : Type*}

/-! ## The handshake identity -/

section Handshake

variable [DecidableEq V] [Fintype V]

/-- Counting the edges of a multiset by their first endpoint: every edge is
counted once (in the fiber of its own first endpoint). -/
theorem sum_card_filter_fst (s : Multiset (ConstraintEdge V S)) :
    (∑ v : V, (s.filter (fun e => e.fst = v)).card) = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsplit : ∀ v : V,
        ((a ::ₘ s).filter (fun e => e.fst = v)).card =
          (if a.fst = v then 1 else 0) + (s.filter (fun e => e.fst = v)).card := by
      intro v
      rw [Multiset.filter_cons]
      by_cases h : a.fst = v
      · simp only [h, ite_true, Multiset.card_add, Multiset.card_singleton]
      · simp [h]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ x : V, if a.fst = x then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single a.fst]
      · simp
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    rw [h1, Multiset.card_cons]; omega

/-- Counting the edges of a multiset by their second endpoint. -/
theorem sum_card_filter_snd (s : Multiset (ConstraintEdge V S)) :
    (∑ v : V, (s.filter (fun e => e.snd = v)).card) = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hsplit : ∀ v : V,
        ((a ::ₘ s).filter (fun e => e.snd = v)).card =
          (if a.snd = v then 1 else 0) + (s.filter (fun e => e.snd = v)).card := by
      intro v
      rw [Multiset.filter_cons]
      by_cases h : a.snd = v
      · simp only [h, ite_true, Multiset.card_add, Multiset.card_singleton]
      · simp [h]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ x : V, if a.snd = x then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single a.snd]
      · simp
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    rw [h1, Multiset.card_cons]; omega

/-- **Handshake identity.** The sum of incidence degrees equals twice the number
of edges (each edge contributes one endpoint to each of its two endpoints). -/
theorem sum_degreeOn (G : ConstraintGraph V S) :
    (∑ v : V, G.degreeOn v) = 2 * G.numEdges := by
  unfold degreeOn numEdges
  rw [Finset.sum_add_distrib, sum_card_filter_fst, sum_card_filter_snd, two_mul]

omit [Fintype V] in
/-- Every edge gives its first endpoint positive incidence degree. -/
theorem degreeOn_fst_pos (G : ConstraintGraph V S) {e : ConstraintEdge V S}
    (he : e ∈ G.edges) : 0 < G.degreeOn e.fst := by
  have hmem : e ∈ G.edges.filter (fun e' => e'.fst = e.fst) :=
    Multiset.mem_filter.mpr ⟨he, rfl⟩
  have hpos : 0 < (G.edges.filter (fun e' => e'.fst = e.fst)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨e, hmem⟩
  unfold degreeOn
  omega

omit [Fintype V] in
/-- Every edge gives its second endpoint positive incidence degree. -/
theorem degreeOn_snd_pos (G : ConstraintGraph V S) {e : ConstraintEdge V S}
    (he : e ∈ G.edges) : 0 < G.degreeOn e.snd := by
  have hmem : e ∈ G.edges.filter (fun e' => e'.snd = e.snd) :=
    Multiset.mem_filter.mpr ⟨he, rfl⟩
  have hpos : 0 < (G.edges.filter (fun e' => e'.snd = e.snd)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨e, hmem⟩
  unfold degreeOn
  omega

end Handshake

/-! ## `prep₂` — expander dilution (Definition 4.2) -/

/-- A `d₀'`-regular multiset of edges on the vertex set, all carrying the trivial constraint
`fullRel`. An `ExpanderFamily` (`PCP.Dinur.Spectral.ExpanderInterface`) supplies such edge sets;
this structure records only the edges, their regularity, and that every edge is trivial. -/
structure ExpanderEdges (V S : Type*) [DecidableEq V] [Fintype V]
    [DecidableEq S] [Fintype S] (d0' : ℕ) where
  /-- The expander edge multiset. -/
  edges : Multiset (ConstraintEdge V S)
  /-- Each vertex has incidence degree `d₀'` in the edge multiset (counted as first plus second
endpoint). -/
  regular : ∀ v : V,
    (edges.filter (fun e => e.fst = v)).card +
      (edges.filter (fun e => e.snd = v)).card = d0'
  /-- Every expander edge carries the null constraint, hence is always satisfied. -/
  null : ∀ e ∈ edges, e.rel = fullRel S

namespace ExpanderEdges

variable [DecidableEq V] [Fintype V] [DecidableEq S] [Fintype S] {d0' : ℕ}

/-- The number of edges of `X` (the cardinality of the edge multiset). -/
def numEdges (X : ExpanderEdges V S d0') : ℕ := Multiset.card X.edges

end ExpanderEdges

variable [DecidableEq V] [Fintype V] [DecidableEq S] [Fintype S]

/-- **`prep₂`** (Definition 4.2): `G` with the edges `X` and one self-loop per vertex added, all
with the trivial constraint `fullRel`. -/
def prep2 {d0' : ℕ} (G : ConstraintGraph V S) (X : ExpanderEdges V S d0') :
    ConstraintGraph V S where
  edges := G.edges + X.edges +
    (Finset.univ : Finset V).val.map (fun v => { fst := v, snd := v, rel := fullRel S })

variable {d0' : ℕ}

/-- The edge count of `prep₂`: original edges plus expander edges plus one
self-loop per vertex. -/
theorem prep2_numEdges (G : ConstraintGraph V S) (X : ExpanderEdges V S d0') :
    (prep2 G X).numEdges = G.numEdges + X.numEdges + Fintype.card V := by
  unfold numEdges ExpanderEdges.numEdges prep2
  rw [Multiset.card_add, Multiset.card_add, Multiset.card_map]
  rfl

/-- `prep₂` adds a self-loop at every vertex. -/
theorem prep2_hasSelfLoops (G : ConstraintGraph V S) (X : ExpanderEdges V S d0') :
    (prep2 G X).HasSelfLoops := by
  intro v
  refine ⟨{ fst := v, snd := v, rel := fullRel S }, ?_, rfl, rfl⟩
  unfold prep2
  rw [Multiset.mem_add]
  exact Or.inr (Multiset.mem_map.mpr ⟨v, Finset.mem_val.mpr (Finset.mem_univ v), rfl⟩)

/-- Both kinds of added edges (expander and self-loops) carry null constraints, so
the count of unsatisfied edges is unchanged by `prep₂`. -/
theorem prep2_unsatCount (G : ConstraintGraph V S) (X : ExpanderEdges V S d0')
    (σ : Assignment V S) :
    (prep2 G X).unsatCount σ = G.unsatCount σ := by
  unfold unsatCount unsatEdges prep2
  rw [Multiset.filter_add, Multiset.filter_add]
  have hX : (X.edges.filter (fun e => ¬ SatisfiesEdge σ e)) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro e he
    exact not_not.mpr (satisfiesEdge_of_rel_fullRel σ e (X.null e he))
  have hloops :
      ((Finset.univ : Finset V).val.map
        (fun v => ({ fst := v, snd := v, rel := fullRel S } : ConstraintEdge V S))).filter
        (fun e => ¬ SatisfiesEdge σ e) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro e he
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp he
    exact not_not.mpr (satisfiesEdge_of_rel_fullRel σ _ rfl)
  rw [hX, hloops, add_zero, add_zero]

/-- The size of `prep₂`: `size (prep₂ G X) = size G + |X| + |V|`. -/
theorem prep2_size_le (G : ConstraintGraph V S) (X : ExpanderEdges V S d0') :
    (prep2 G X).size = G.size + X.numEdges + Fintype.card V := by
  have h1 : (prep2 G X).size = Fintype.card V + (prep2 G X).numEdges := rfl
  have h2 : G.size = Fintype.card V + G.numEdges := rfl
  rw [h1, prep2_numEdges, h2]
  omega

variable [Nonempty S]

/-- **Completeness of `prep₂`** (Lemma 4.2, upper bound): the added edges are always satisfied,
so `UNSAT (prep₂ G X) ≤ UNSAT G`. The analogue of `addSelfLoops_UNSAT_le`. -/
theorem prep2_completeness (G : ConstraintGraph V S) (X : ExpanderEdges V S d0') :
    (prep2 G X).UNSAT ≤ G.UNSAT := by
  obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
  calc (prep2 G X).UNSAT
      ≤ (prep2 G X).unsatFracOn σ := UNSAT_le _ σ
    _ ≤ G.unsatFracOn σ := by
        unfold unsatFracOn
        rw [prep2_unsatCount]
        rcases Nat.eq_zero_or_pos G.numEdges with hm | hm
        · have hedges : G.edges = 0 := Multiset.card_eq_zero.mp hm
          have huc : G.unsatCount σ = 0 := by
            simp [unsatCount, unsatEdges, hedges]
          rw [huc]; simp
        · have hle : (G.numEdges : ℝ) ≤ ((prep2 G X).numEdges : ℝ) := by
            rw [prep2_numEdges]; push_cast
            have : (0 : ℝ) ≤ (X.numEdges : ℝ) + (Fintype.card V : ℝ) := by positivity
            linarith
          have hmpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hm
          gcongr
    _ = G.UNSAT := hσ

omit [Nonempty S] in
/-- `prep₂` has a positive number of edges when `G` does. -/
private theorem prep2_numEdges_cast_pos (G : ConstraintGraph V S)
    (X : ExpanderEdges V S d0') (hm : 0 < G.numEdges) :
    (0 : ℝ) < ((prep2 G X).numEdges : ℝ) := by
  rw [prep2_numEdges]
  have : 0 < G.numEdges + X.numEdges + Fintype.card V := by omega
  exact_mod_cast this

/-- **Soundness of `prep₂`** (Lemma 4.2, lower bound). Adding `|X| + |V|` always-satisfied edges
scales the unsat value by the edge-count ratio:

`(|E| / (|E| + |X| + |V|)) · UNSAT G ≤ UNSAT (prep₂ G X)`.

For a `d`-regular `G` with a `d₀'`-regular `X` and one self-loop per vertex, Dinur's Lemma 4.2
states the ratio as `d / (d + d₀' + 2)`; that form follows from this one by the handshake
identity. -/
theorem prep2_soundness (G : ConstraintGraph V S) (X : ExpanderEdges V S d0') :
    (G.numEdges : ℝ) / ((prep2 G X).numEdges : ℝ) * G.UNSAT ≤ (prep2 G X).UNSAT := by
  rcases Nat.eq_zero_or_pos G.numEdges with hm | hm
  · -- no edges: the left side is `0`
    rw [hm]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact UNSAT_nonneg _
  · obtain ⟨σ, hσ⟩ := (prep2 G X).exists_unsatFracOn_eq_UNSAT
    have htot_pos : (0 : ℝ) < ((prep2 G X).numEdges : ℝ) :=
      prep2_numEdges_cast_pos G X hm
    have hmpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hm
    -- compare with the unsat fraction of a minimizing assignment `σ` of `prep₂`
    rw [← hσ]
    have key : (G.numEdges : ℝ) / ((prep2 G X).numEdges : ℝ) * G.UNSAT ≤
        (G.numEdges : ℝ) / ((prep2 G X).numEdges : ℝ) * G.unsatFracOn σ := by
      have hratio_nonneg : (0 : ℝ) ≤ (G.numEdges : ℝ) / ((prep2 G X).numEdges : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) htot_pos.le
      exact mul_le_mul_of_nonneg_left (UNSAT_le G σ) hratio_nonneg
    refine le_trans key (le_of_eq ?_)
    -- both sides equal `unsatCount G σ / numEdges (prep₂)`
    unfold unsatFracOn
    rw [prep2_unsatCount, div_mul_div_comm,
      mul_comm (↑G.numEdges : ℝ) (↑(G.unsatCount σ) : ℝ),
      mul_div_mul_right _ _ (ne_of_gt hmpos)]

/-! ## `prep₁`: degree reduction by clouds (Definition 4.1) -/

/-- A vertex of `prep₁ G`: a pair of an original vertex `v` and an index in `Fin (degreeOn v)`
(one cloud vertex per edge endpoint at `v`). It is a `Sigma` type, so `Fintype` and
`DecidableEq` are inferred. -/
def CloudVertex (G : ConstraintGraph V S) : Type _ := Σ v : V, Fin (G.degreeOn v)

instance (G : ConstraintGraph V S) : Fintype (CloudVertex G) :=
  inferInstanceAs (Fintype (Σ v : V, Fin (G.degreeOn v)))

instance (G : ConstraintGraph V S) : DecidableEq (CloudVertex G) :=
  inferInstanceAs (DecidableEq (Σ v : V, Fin (G.degreeOn v)))

omit [DecidableEq S] [Fintype S] [Nonempty S] in
/-- The total number of cloud vertices is `∑ v, degreeOn v = 2 |E|` (handshake);
in particular `|V'| ≤ 2 |E|` (Lemma 4.1). -/
theorem card_cloudVertex (G : ConstraintGraph V S) :
    Fintype.card (CloudVertex G) = 2 * G.numEdges := by
  rw [show Fintype.card (CloudVertex G)
      = Fintype.card (Σ v : V, Fin (G.degreeOn v)) from rfl, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact G.sum_degreeOn

/-- Intra-cloud edges of `prep₁`, given as data: a multiset of index pairs on each cloud
`Fin (degreeOn v)` (in Dinur's construction, an expander). Each pair `(i, j)` becomes an equality
(`eqRel`) edge between `⟨v, i⟩` and `⟨v, j⟩`. An `ExpanderFamily` supplies such edges. -/
def CloudEdges (G : ConstraintGraph V S) : Type _ :=
  (v : V) → Multiset (Fin (G.degreeOn v) × Fin (G.degreeOn v))

/-- The intra-cloud edge multiset built from `cloudEdges`. -/
def prep1IntraEdges (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    Multiset (ConstraintEdge (CloudVertex G) S) :=
  (Finset.univ : Finset V).val.bind (fun v =>
    (cloudEdges v).map (fun p =>
      { fst := ⟨v, p.1⟩, snd := ⟨v, p.2⟩, rel := eqRel S }))

/-- The inter-cloud edges: each original edge `e` moved to representatives of the clouds of its
two endpoints, with its relation `e.rel`. The representative is the index `0`, which exists
because both endpoints of an edge of `G` have positive incidence degree (`degreeOn_fst_pos`,
`degreeOn_snd_pos`); the definition uses `Multiset.pmap` with these proofs. -/
def prep1InterEdges (G : ConstraintGraph V S) :
    Multiset (ConstraintEdge (CloudVertex G) S) :=
  G.edges.pmap
    (fun e (h : 0 < G.degreeOn e.fst ∧ 0 < G.degreeOn e.snd) =>
      ({ fst := ⟨e.fst, ⟨0, h.1⟩⟩, snd := ⟨e.snd, ⟨0, h.2⟩⟩, rel := e.rel } :
        ConstraintEdge (CloudVertex G) S))
    (fun _e he => ⟨G.degreeOn_fst_pos he, G.degreeOn_snd_pos he⟩)

/-- **`prep₁`** (Definition 4.1), the degree-reduction transform. Its vertices are the cloud
vertices; its edges are the intra-cloud equality edges and the inter-cloud edges. -/
def prep1 (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    ConstraintGraph (CloudVertex G) S where
  edges := prep1IntraEdges G cloudEdges + prep1InterEdges G

omit [DecidableEq S] [Fintype S] [Nonempty S] [Fintype V] in
/-- The number of inter-cloud edges equals the number of original edges. -/
theorem prep1InterEdges_card (G : ConstraintGraph V S) :
    Multiset.card (prep1InterEdges G) = G.numEdges := by
  unfold prep1InterEdges numEdges
  rw [Multiset.card_pmap]

omit [Nonempty S] in
/-- The number of intra-cloud edges is the total over clouds of the cloud-edge
counts. -/
theorem prep1IntraEdges_card (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    Multiset.card (prep1IntraEdges G cloudEdges) =
      ∑ v : V, Multiset.card (cloudEdges v) := by
  unfold prep1IntraEdges
  rw [Multiset.card_bind]
  simp only [Function.comp, Multiset.card_map]
  rw [Finset.sum_eq_multiset_sum]

omit [Nonempty S] in
/-- The total edge count of `prep₁`: intra-cloud edges plus the `|E|` inter-cloud
edges. -/
theorem prep1_numEdges (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    (prep1 G cloudEdges).numEdges =
      (∑ v : V, Multiset.card (cloudEdges v)) + G.numEdges := by
  show Multiset.card (prep1 G cloudEdges).edges = _
  unfold prep1
  rw [Multiset.card_add, prep1IntraEdges_card, prep1InterEdges_card]

omit [Nonempty S] in
/-- The size of `prep₁`: `|V'| + |E'| = 2|E| + (intra-cloud edges + |E|)`
(Lemma 4.1's linear blow-up). -/
theorem prep1_size (G : ConstraintGraph V S) (cloudEdges : CloudEdges G) :
    (prep1 G cloudEdges).size =
      2 * G.numEdges + ((∑ v : V, Multiset.card (cloudEdges v)) + G.numEdges) := by
  unfold size
  rw [← card_cloudVertex G]
  congr 1
  rw [show Multiset.card (prep1 G cloudEdges).edges = (prep1 G cloudEdges).numEdges from rfl,
    prep1_numEdges]

/-! ### Completeness of `prep₁`

A satisfying assignment `σ` for `G` extends to the constant-per-cloud assignment
`σ'(⟨v, i⟩) = σ v`, which satisfies every equality (intra-cloud) edge and every
rerouted (inter-cloud) edge. -/

/-- The constant-per-cloud extension of an assignment of `G`. -/
def cloudExtend (G : ConstraintGraph V S) (σ : Assignment V S) :
    Assignment (CloudVertex G) S := fun w => σ w.1

omit [Nonempty S] in
theorem cloudExtend_satisfies_intra (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ : Assignment V S)
    {e : ConstraintEdge (CloudVertex G) S} (he : e ∈ prep1IntraEdges G cloudEdges) :
    SatisfiesEdge (cloudExtend G σ) e := by
  unfold prep1IntraEdges at he
  rw [Multiset.mem_bind] at he
  obtain ⟨v, _, he⟩ := he
  rw [Multiset.mem_map] at he
  obtain ⟨p, _, rfl⟩ := he
  -- an equality edge inside the cloud of `v`: both endpoints get the value `σ v`
  unfold SatisfiesEdge cloudExtend
  simp only [mem_eqRel]

omit [DecidableEq S] [Fintype S] [Nonempty S] [Fintype V] in
theorem cloudExtend_satisfies_inter (G : ConstraintGraph V S)
    (σ : Assignment V S)
    {e : ConstraintEdge (CloudVertex G) S} (he : e ∈ prep1InterEdges G)
    (hσ : G.Satisfies σ) :
    SatisfiesEdge (cloudExtend G σ) e := by
  unfold prep1InterEdges at he
  rw [Multiset.mem_pmap] at he
  obtain ⟨e0, he0, rfl⟩ := he
  -- the inter-cloud edge of `e0`: the values `(σ e0.fst, σ e0.snd)` lie in `e0.rel`
  unfold SatisfiesEdge cloudExtend
  exact hσ e0 he0

omit [Nonempty S] in
/-- The constant-per-cloud extension of a satisfying assignment satisfies all of
`prep₁`. -/
theorem cloudExtend_satisfies (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (σ : Assignment V S) (hσ : G.Satisfies σ) :
    (prep1 G cloudEdges).Satisfies (cloudExtend G σ) := by
  intro e he
  unfold prep1 at he
  rw [Multiset.mem_add] at he
  rcases he with hi | hi
  · exact cloudExtend_satisfies_intra G cloudEdges σ hi
  · exact cloudExtend_satisfies_inter G σ hi hσ

/-- **Completeness of `prep₁`** (Lemma 4.1, upper bound, satisfiability form): if
`G` is satisfiable then so is `prep₁ G`, i.e. `UNSAT (prep₁ G) = 0` whenever
`UNSAT G = 0`. -/
theorem prep1_completeness (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (hG : G.UNSAT = 0) :
    (prep1 G cloudEdges).UNSAT = 0 := by
  rw [UNSAT_eq_zero_iff_satisfiable] at hG ⊢
  obtain ⟨σ, hσ⟩ := hG
  exact ⟨cloudExtend G σ, cloudExtend_satisfies G cloudEdges σ hσ⟩

/-! ### Soundness of `prep₁`: the plurality assignment and the charging argument

The lower bound `c · UNSAT G ≤ UNSAT (prep₁ G)` (the lower half of Lemma 4.1 (1)) uses the
plurality construction (Dinur (2)): given an assignment `σ'` of `prep₁`, let `σ(v)` be the most
frequent value in `v`'s cloud. Each edge of `G` rejected by `σ` (the set `F`) is charged either to
an inter-cloud edge rejected by `σ'` (the set `F'`) or to a cloud vertex disagreeing with its
plurality (the set `S`):

`|F'| + |S| ≥ |F|`  (Dinur (3)).

This charging inequality is combinatorial and is proved below (`prep1_charging`). The remaining
step, which bounds the edges charged to `S` by the number of unsatisfied intra-cloud edges using
the edge expansion of the cloud expanders, is the hypothesis `hexp` of `prep1_soundness`. -/

/-- The number of cloud positions `i ∈ Fin (degreeOn v)` at which the
`prep₁`-assignment `σ'` takes the value `a`. -/
def cloudCount (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (v : V) (a : S) : ℕ :=
  (Finset.univ.filter (fun i : Fin (G.degreeOn v) => σ' ⟨v, i⟩ = a)).card

/-- The **plurality value** at `v` (Dinur (2)): a value of `S` occurring at least as often as any
other in `v`'s cloud, chosen with `Finset.exists_max_image` over the nonempty alphabet. -/
noncomputable def pluralityValue (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) : S :=
  (Finset.exists_max_image (Finset.univ : Finset S)
    (fun a => G.cloudCount σ' v a) Finset.univ_nonempty).choose

omit [Fintype V] in
/-- The plurality value is an argmax: no value occurs more often in the
cloud than the plurality value. -/
theorem cloudCount_le_pluralityValue (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (v : V) (a : S) :
    G.cloudCount σ' v a ≤ G.cloudCount σ' v (G.pluralityValue σ' v) :=
  ((Finset.exists_max_image (Finset.univ : Finset S)
    (fun a => G.cloudCount σ' v a) Finset.univ_nonempty).choose_spec.2 a
    (Finset.mem_univ a))

/-- The plurality assignment of `G` induced by an assignment `σ'` of `prep₁ G`: each vertex gets
the plurality value of its cloud. -/
noncomputable def pluralityAssign (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) : Assignment V S :=
  fun v => G.pluralityValue σ' v

/-- The set `S ⊆ V'` of cloud vertices whose value disagrees with the plurality of
their cloud (Dinur's `S`). -/
noncomputable def disagreeSet (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) : Finset (CloudVertex G) :=
  Finset.univ.filter (fun w => σ' w ≠ G.pluralityValue σ' w.1)

omit [DecidableEq S] [Fintype S] [Nonempty S] [Fintype V] in
/-- For an edge `e ∈ G.edges`, the edge between the `0`-indexed representatives of the clouds of
its endpoints, with relation `e.rel`, belongs to `prep1InterEdges G`. -/
theorem mem_prep1InterEdges_of_mem (G : ConstraintGraph V S)
    {e : ConstraintEdge V S} (he : e ∈ G.edges) :
    ({ fst := ⟨e.fst, ⟨0, G.degreeOn_fst_pos he⟩⟩,
       snd := ⟨e.snd, ⟨0, G.degreeOn_snd_pos he⟩⟩, rel := e.rel } :
      ConstraintEdge (CloudVertex G) S) ∈ prep1InterEdges G := by
  unfold prep1InterEdges
  rw [Multiset.mem_pmap]
  exact ⟨e, he, rfl⟩

/-- **The charging step for one edge (Dinur (3)).** If an original edge `e` is rejected by the
plurality assignment `σ := pluralityAssign σ'`, then its inter-cloud edge is rejected by `σ'`, or
one of the two `0`-indexed endpoints lies in the disagreement set `S`.

Indeed, if the inter-cloud edge is satisfied and both endpoints agree with their plurality, then
`σ` satisfies `e`, since the inter-cloud edge carries the same relation `e.rel`. -/
theorem prep1_charging_pointwise (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) {e : ConstraintEdge V S} (he : e ∈ G.edges)
    (hF : ¬ SatisfiesEdge (G.pluralityAssign σ') e) :
    let e' : ConstraintEdge (CloudVertex G) S :=
      { fst := ⟨e.fst, ⟨0, G.degreeOn_fst_pos he⟩⟩,
        snd := ⟨e.snd, ⟨0, G.degreeOn_snd_pos he⟩⟩, rel := e.rel }
    ¬ SatisfiesEdge σ' e' ∨
      e'.fst ∈ G.disagreeSet σ' ∨ e'.snd ∈ G.disagreeSet σ' := by
  intro e'
  by_contra hcon
  push Not at hcon
  obtain ⟨hsat, hfst, hsnd⟩ := hcon
  -- both endpoints agree with their plurality
  have hfst' : σ' e'.fst = G.pluralityValue σ' e'.fst.1 := by
    by_contra h
    exact hfst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsnd' : σ' e'.snd = G.pluralityValue σ' e'.snd.1 := by
    by_contra h
    exact hsnd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  -- so `σ'` satisfying `e'` (which carries `e.rel`) means `σ` satisfies `e`
  apply hF
  unfold SatisfiesEdge pluralityAssign
  show (G.pluralityValue σ' e.fst, G.pluralityValue σ' e.snd) ∈ e.rel
  have hrel : e'.rel = e.rel := rfl
  unfold SatisfiesEdge at hsat
  rw [hrel] at hsat
  rw [hfst', hsnd'] at hsat
  exact hsat

omit [DecidableEq S] [Fintype S] [Nonempty S] [Fintype V] in
/-- `prep1InterEdges` as a `map` over the attached edge multiset, a form to which the generic
`filter`/`card` lemmas apply. -/
theorem prep1InterEdges_eq_attach_map (G : ConstraintGraph V S) :
    prep1InterEdges G =
      G.edges.attach.map (fun x =>
        ({ fst := ⟨x.1.fst, ⟨0, G.degreeOn_fst_pos x.2⟩⟩,
           snd := ⟨x.1.snd, ⟨0, G.degreeOn_snd_pos x.2⟩⟩, rel := x.1.rel } :
          ConstraintEdge (CloudVertex G) S)) := by
  unfold prep1InterEdges
  rw [Multiset.pmap_eq_map_attach]

/-- For an edge `x` of `G` (as an element of the attached multiset), its inter-cloud edge is not
satisfied by `σ'`. -/
def interRerouteUnsat (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (x : {e // e ∈ G.edges}) : Prop :=
  ¬ SatisfiesEdge σ'
    ({ fst := ⟨x.1.fst, ⟨0, G.degreeOn_fst_pos x.2⟩⟩,
       snd := ⟨x.1.snd, ⟨0, G.degreeOn_snd_pos x.2⟩⟩, rel := x.1.rel } :
      ConstraintEdge (CloudVertex G) S)

instance (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (x : {e // e ∈ G.edges}) : Decidable (G.interRerouteUnsat σ' x) :=
  inferInstanceAs (Decidable (¬ _))

omit [Fintype S] [Nonempty S] [Fintype V] in
/-- The number of inter-cloud edges unsatisfied by `σ'` equals the number of
attached `G`-edges whose reroute is unsatisfied. -/
theorem card_interUnsat_eq (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((prep1InterEdges G).filter (fun e => ¬ SatisfiesEdge σ' e)) =
      Multiset.card (G.edges.attach.filter (fun x => G.interRerouteUnsat σ' x)) := by
  rw [prep1InterEdges_eq_attach_map, Multiset.filter_map, Multiset.card_map]
  rfl

omit [Nonempty S] in
/-- The count of inter-cloud unsatisfied edges is at most the total `prep₁` unsat
count (inter-cloud edges are a sub-multiset of all `prep₁` edges). -/
theorem card_interUnsat_le_unsatCount (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) :
    Multiset.card ((prep1InterEdges G).filter (fun e => ¬ SatisfiesEdge σ' e)) ≤
      (prep1 G cloudEdges).unsatCount σ' := by
  unfold unsatCount unsatEdges prep1
  rw [Multiset.filter_add]
  refine le_trans ?_ (Multiset.card_le_card (Multiset.le_add_left _ _))
  exact le_rfl

/-- An edge `x` of `G` is rejected by the plurality assignment while its inter-cloud edge is
satisfied by `σ'`. These are the edges charged to the disagreement set `S`: by
`prep1_charging_pointwise`, each has a `0`-indexed endpoint in `S`. -/
def disagreeCharged (G : ConstraintGraph V S) (σ' : Assignment (CloudVertex G) S)
    (x : {e // e ∈ G.edges}) : Prop :=
  ¬ SatisfiesEdge (G.pluralityAssign σ') x.1 ∧ ¬ G.interRerouteUnsat σ' x

noncomputable instance (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) (x : {e // e ∈ G.edges}) :
    Decidable (G.disagreeCharged σ' x) := Classical.dec _

omit [Fintype V] in
/-- **The charging inequality (Dinur (3)).** The number of edges of `G` rejected by the plurality
assignment `σ := pluralityAssign σ'` is at most the number of inter-cloud edges rejected by `σ'`
plus the number of edges of `G` satisfying `disagreeCharged σ'`:

`|F| ≤ |F'_inter| + |{x | disagreeCharged σ' x}|`.

This is the combinatorial part of the soundness of Lemma 4.1; bounding the second term by a
multiple of the number of unsatisfied intra-cloud edges is where the edge expansion of the cloud
expanders enters. -/
theorem prep1_charging (G : ConstraintGraph V S)
    (σ' : Assignment (CloudVertex G) S) :
    G.unsatCount (G.pluralityAssign σ') ≤
      Multiset.card ((prep1InterEdges G).filter (fun e => ¬ SatisfiesEdge σ' e)) +
        Multiset.card (G.edges.attach.filter (fun x => G.disagreeCharged σ' x)) := by
  rw [card_interUnsat_eq]
  -- `F`, the edges rejected by the plurality assignment, counted on the attached multiset
  have hF : G.unsatCount (G.pluralityAssign σ') =
      Multiset.card (G.edges.attach.filter
        (fun x => ¬ SatisfiesEdge (G.pluralityAssign σ') x.1)) := by
    unfold unsatCount unsatEdges
    rw [Multiset.filter_attach G.edges (fun e => ¬ SatisfiesEdge (G.pluralityAssign σ') e),
      Multiset.card_map, Multiset.card_attach]
  rw [hF]
  -- partition F by `interRerouteUnsat`
  have hpart : G.edges.attach.filter (fun x => ¬ SatisfiesEdge (G.pluralityAssign σ') x.1) =
      (G.edges.attach.filter (fun x => ¬ SatisfiesEdge (G.pluralityAssign σ') x.1)).filter
          (fun x => G.interRerouteUnsat σ' x) +
      (G.edges.attach.filter (fun x => ¬ SatisfiesEdge (G.pluralityAssign σ') x.1)).filter
          (fun x => ¬ G.interRerouteUnsat σ' x) :=
    (Multiset.filter_add_not _ _).symm
  rw [hpart, Multiset.card_add]
  gcongr
  · -- the edges whose inter-cloud edge is unsatisfied are among the unsatisfied inter-cloud edges
    exact Multiset.filter_le _ _
  · -- the remaining edges are exactly those satisfying `disagreeCharged`
    rw [Multiset.filter_filter]
    apply le_of_eq
    apply Multiset.filter_congr
    intro x _
    show (¬ G.interRerouteUnsat σ' x ∧ ¬ SatisfiesEdge (G.pluralityAssign σ') x.1)
      ↔ G.disagreeCharged σ' x
    unfold disagreeCharged
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- The unsat count of `G` under the plurality assignment is at most the unsat count of `prep₁`
under `σ'` plus the number of edges satisfying `disagreeCharged σ'` (from `prep1_charging` and
`card_interUnsat_le_unsatCount`). -/
theorem prep1_unsatCount_plurality_le (G : ConstraintGraph V S)
    (cloudEdges : CloudEdges G) (σ' : Assignment (CloudVertex G) S) :
    G.unsatCount (G.pluralityAssign σ') ≤
      (prep1 G cloudEdges).unsatCount σ' +
        Multiset.card (G.edges.attach.filter (fun x => G.disagreeCharged σ' x)) := by
  refine le_trans (prep1_charging G σ') ?_
  gcongr
  exact card_interUnsat_le_unsatCount G cloudEdges σ'

/-- **Soundness of `prep₁`** (Lemma 4.1, lower bound), assuming the expansion bound `hexp`.

The step of Dinur's argument that uses the expansion of the cloud expanders charges the
disagreement set against the unsatisfied intra-cloud edges. Here it is the hypothesis `hexp`: for
every assignment `σ'` of `prep₁`, the number of edges satisfying `disagreeCharged σ'` is at most
`K · unsatCount (prep₁) σ'`.

Under `hexp`, the plurality and charging argument gives

`c · UNSAT G ≤ UNSAT (prep₁ G)`,  `c = (numEdges G / numEdges (prep₁ G)) / (K+1)`.

(Dinur's Lemma 4.1 states the constant for a `d`-regular `G` and expanders with edge expansion
`h₀` as `c = min(1/2d, h₀/4d)`.) -/
theorem prep1_soundness (G : ConstraintGraph V S) (cloudEdges : CloudEdges G)
    (K : ℕ)
    (hexp : ∀ σ' : Assignment (CloudVertex G) S,
      Multiset.card (G.edges.attach.filter (fun x => G.disagreeCharged σ' x)) ≤
        K * (prep1 G cloudEdges).unsatCount σ') :
    ((G.numEdges : ℝ) / ((prep1 G cloudEdges).numEdges : ℝ)) / ((K : ℝ) + 1) * G.UNSAT
      ≤ (prep1 G cloudEdges).UNSAT := by
  -- a minimizing assignment `σ'` of `prep₁`
  obtain ⟨σ', hσ'⟩ := (prep1 G cloudEdges).exists_unsatFracOn_eq_UNSAT
  set σ : Assignment V S := G.pluralityAssign σ' with hσdef
  -- `unsatCount G σ ≤ (K+1) · unsatCount (prep₁) σ'`
  have hcomb : (G.unsatCount σ : ℝ) ≤ ((K : ℝ) + 1) * ((prep1 G cloudEdges).unsatCount σ' : ℝ) := by
    have h1 := prep1_unsatCount_plurality_le G cloudEdges σ'
    have h2 := hexp σ'
    have hnat : G.unsatCount σ ≤ (K + 1) * (prep1 G cloudEdges).unsatCount σ' := by
      have hrw : (K + 1) * (prep1 G cloudEdges).unsatCount σ' =
          (prep1 G cloudEdges).unsatCount σ' + K * (prep1 G cloudEdges).unsatCount σ' := by
        rw [add_one_mul, Nat.add_comm]
      rw [hrw]
      exact le_trans h1 (Nat.add_le_add_left h2 _)
    exact_mod_cast hnat
  -- the case `numEdges G = 0`
  rcases Nat.eq_zero_or_pos G.numEdges with hm | hm
  · rw [hm]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact UNSAT_nonneg _
  have hmpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hm
  -- numEdges (prep₁) ≥ numEdges G > 0
  have htot : (prep1 G cloudEdges).numEdges = (∑ v : V, Multiset.card (cloudEdges v)) + G.numEdges :=
    prep1_numEdges G cloudEdges
  have htot_pos : (0 : ℝ) < ((prep1 G cloudEdges).numEdges : ℝ) := by
    rw [htot]; push_cast
    have : (0 : ℝ) ≤ (∑ v : V, Multiset.card (cloudEdges v) : ℕ) := by positivity
    linarith
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  -- UNSAT G ≤ unsatFracOn G σ = unsatCount G σ / numEdges G
  have hUNSAT_G : G.UNSAT ≤ (G.unsatCount σ : ℝ) / (G.numEdges : ℝ) :=
    UNSAT_le G σ
  rw [← hσ']
  unfold unsatFracOn
  set e : ℝ := (G.numEdges : ℝ) with he
  set p : ℝ := ((prep1 G cloudEdges).numEdges : ℝ) with hp
  set u : ℝ := ((prep1 G cloudEdges).unsatCount σ' : ℝ) with hu
  set g : ℝ := (G.unsatCount σ : ℝ) with hg
  have hg_nonneg : (0 : ℝ) ≤ g := by rw [hg]; positivity
  have hu_nonneg : (0 : ℝ) ≤ u := by rw [hu]; positivity
  have hcoef_nonneg : (0 : ℝ) ≤ e / p / ((K : ℝ) + 1) :=
    div_nonneg (div_nonneg hmpos.le htot_pos.le) hK1.le
  -- replace `UNSAT G` by its upper bound `g / e`
  calc e / p / ((K : ℝ) + 1) * G.UNSAT
      ≤ e / p / ((K : ℝ) + 1) * (g / e) :=
        mul_le_mul_of_nonneg_left hUNSAT_G hcoef_nonneg
    _ = g / (p * ((K : ℝ) + 1)) := by
        have hene : e ≠ 0 := ne_of_gt hmpos
        have hpne : p ≠ 0 := ne_of_gt htot_pos
        have hkne : (K : ℝ) + 1 ≠ 0 := ne_of_gt hK1
        field_simp
    _ ≤ (((K : ℝ) + 1) * u) / (p * ((K : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hcomb (by positivity)
    _ = u / p := by
        have hpne : p ≠ 0 := ne_of_gt htot_pos
        have hkne : (K : ℝ) + 1 ≠ 0 := ne_of_gt hK1
        field_simp

end ConstraintGraph
end
end PCP.Dinur
