import PCP.Dinur.Preprocess.Basic
import PCP.Dinur.Spectral.ExpanderInterface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic

/-!
# Constraint-graph powering with multiset edges

Dinur's graph powering `G ↦ Gᵗ` (I. Dinur, *The PCP theorem by gap amplification*) for
constraint graphs whose edges form a multiset. The `PoweringData` model of
`PCP.Dinur.Powering.Basic` starts from a simple regular graph; here the `ConstraintGraph` model
is kept throughout: parallel labelled edges remain distinct edge occurrences, and a self-loop
contributes two outgoing darts to the walk choices at its vertex, matching
`ConstraintGraph.degreeOn`.

The first half builds the walk model on edge occurrences and darts: outgoing darts, walks given
by a start vertex and a sequence of dart choices in `Fin d`, walk counts (equal to powers of the
adjacency-count matrix), and the balls of radius `⌈t/2⌉`. The second half builds the powered
graph `power G hreg t`: one powered edge for each start vertex and each length-`t` choice
sequence, whose relation requires a common assignment that agrees with both endpoint labels on
their balls and satisfies every original edge occurrence with both endpoints in the union of the
two balls. It also proves completeness and the size bound `|Gᵗ| ≤ (1 + dᵗ)|G|`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Edge occurrences and directed darts -/

/-- The edge multiset of `G` as a list, used to index edge occurrences, including repeated
parallel labelled edges. -/
noncomputable def occList (G : ConstraintGraph V S) : List (ConstraintEdge V S) :=
  G.edges.toList

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem occList_length (G : ConstraintGraph V S) :
    (occList G).length = G.numEdges := by
  simp [occList, numEdges]

/-- An edge occurrence index. -/
abbrev Occ (G : ConstraintGraph V S) : Type _ :=
  Fin (occList G).length

/-- The labelled edge selected by an occurrence index. -/
noncomputable def occAt (G : ConstraintGraph V S) (r : Occ G) : ConstraintEdge V S :=
  (occList G).get r

/-- A directed incidence occurrence.  The Boolean chooses one of the two
incidences of the underlying undirected edge occurrence.  A self-loop therefore
contributes two darts, as `degreeOn` does. -/
abbrev Dart (G : ConstraintGraph V S) : Type _ :=
  Occ G × Bool

/-- The labelled edge underlying a dart. -/
noncomputable def dartEdge (G : ConstraintGraph V S) (a : Dart G) : ConstraintEdge V S :=
  occAt G a.1

/-- Source endpoint of a directed dart. -/
noncomputable def dartSrc (G : ConstraintGraph V S) (a : Dart G) : V :=
  if a.2 then (dartEdge G a).fst else (dartEdge G a).snd

/-- Target endpoint of a directed dart. -/
noncomputable def dartTgt (G : ConstraintGraph V S) (a : Dart G) : V :=
  if a.2 then (dartEdge G a).snd else (dartEdge G a).fst

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem dartSrc_true (G : ConstraintGraph V S) (r : Occ G) :
    dartSrc G (r, true) = (occAt G r).fst := by
  simp [dartSrc, dartEdge]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem dartSrc_false (G : ConstraintGraph V S) (r : Occ G) :
    dartSrc G (r, false) = (occAt G r).snd := by
  simp [dartSrc, dartEdge]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem dartTgt_true (G : ConstraintGraph V S) (r : Occ G) :
    dartTgt G (r, true) = (occAt G r).snd := by
  simp [dartTgt, dartEdge]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem dartTgt_false (G : ConstraintGraph V S) (r : Occ G) :
    dartTgt G (r, false) = (occAt G r).fst := by
  simp [dartTgt, dartEdge]

/-- Darts leaving a fixed vertex. -/
abbrev OutgoingDart (G : ConstraintGraph V S) (v : V) : Type _ :=
  {a : Dart G // dartSrc G a = v}

/-- Darts with specified source and target. -/
abbrev DartFromTo (G : ConstraintGraph V S) (u v : V) : Type _ :=
  {a : Dart G // dartSrc G a = u ∧ dartTgt G a = v}

theorem card_subtype_fin_get {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {i : Fin l.length // p (l.get i)} = (l.filter p).length := by
  classical
  induction l with
  | nil =>
      simp
  | cons a xs ih =>
      have ihsum :
          (∑ i : Fin xs.length, if p (xs.get i) then 1 else 0) =
            (List.filter (fun b => decide (p b)) xs).length := by
        rw [← ih]
        rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
        simp only [Finset.sum_filter]
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]
      change
        (∑ i : Fin (xs.length + 1), if p ((a :: xs).get i) then 1 else 0) =
          (List.filter (fun b => decide (p b)) (a :: xs)).length
      rw [Fin.sum_univ_succ]
      by_cases ha : p a
      · simp [ha, Nat.add_comm]
        rw [Finset.card_filter]
        exact ihsum
      · simp [ha]
        rw [Finset.card_filter]
        exact ihsum

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
theorem occList_filter_length (G : ConstraintGraph V S) (p : ConstraintEdge V S → Prop)
    [DecidablePred p] :
    ((occList G).filter p).length = (G.edges.filter p).card := by
  rw [← Multiset.countP_eq_card_filter]
  rw [← List.countP_eq_length_filter]
  change List.countP (fun b => decide (p b)) G.edges.toList =
    Multiset.countP p G.edges
  rw [← Multiset.coe_countP (p := p) (l := G.edges.toList)]
  simp

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
theorem card_occ_subtype (G : ConstraintGraph V S) (p : ConstraintEdge V S → Prop)
    [DecidablePred p] :
    Fintype.card {r : Occ G // p (occAt G r)} = (G.edges.filter p).card := by
  unfold Occ occAt
  rw [card_subtype_fin_get, occList_filter_length]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Occurrences with a fixed ordered endpoint pair are counted by the underlying
multiset endpoint count. -/
theorem card_occ_endpointPair (G : ConstraintGraph V S) (u v : V) :
    Fintype.card
        {r : Occ G // (occAt G r).fst = u ∧ (occAt G r).snd = v} =
      Multiset.count (u, v) G.underlyingMultiset := by
  rw [card_occ_subtype (G := G) (p := fun e => e.fst = u ∧ e.snd = v)]
  unfold underlyingMultiset
  rw [Multiset.count_map]
  simp [Prod.ext_iff, eq_comm]

/-- Outgoing darts are the disjoint sum of edge occurrences whose first endpoint
is `v` and edge occurrences whose second endpoint is `v`. -/
def outgoingDartEquiv (G : ConstraintGraph V S) (v : V) :
    OutgoingDart G v ≃
      ({r : Occ G // (occAt G r).fst = v} ⊕ {r : Occ G // (occAt G r).snd = v}) where
  toFun a :=
    match a with
    | ⟨(r, true), hsrc⟩ => Sum.inl ⟨r, by simpa [dartSrc, dartEdge] using hsrc⟩
    | ⟨(r, false), hsrc⟩ => Sum.inr ⟨r, by simpa [dartSrc, dartEdge] using hsrc⟩
  invFun a :=
    match a with
    | Sum.inl r => ⟨(r.1, true), by simpa [dartSrc, dartEdge] using r.2⟩
    | Sum.inr r => ⟨(r.1, false), by simpa [dartSrc, dartEdge] using r.2⟩
  left_inv a := by
    rcases a with ⟨⟨r, b⟩, hsrc⟩
    cases b <;> simp [dartSrc, dartEdge] at hsrc ⊢ <;> rfl
  right_inv a := by
    rcases a with a | a <;> rcases a with ⟨r, hr⟩ <;> simp

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The number of outgoing darts at `v` is the incidence degree `G.degreeOn v`; in particular a
self-loop contributes two darts. -/
theorem card_outgoingDart (G : ConstraintGraph V S) (v : V) :
    Fintype.card (OutgoingDart G v) = G.degreeOn v := by
  classical
  rw [Fintype.card_congr (outgoingDartEquiv G v), Fintype.card_sum]
  rw [card_occ_subtype (G := G) (p := fun e => e.fst = v)]
  rw [card_occ_subtype (G := G) (p := fun e => e.snd = v)]
  rfl

/-- Darts from `u` to `v` are exactly the `u → v` edge occurrences plus the
reverse orientation of `v → u` edge occurrences. -/
def dartFromToEquiv (G : ConstraintGraph V S) (u v : V) :
    DartFromTo G u v ≃
      ({r : Occ G // (occAt G r).fst = u ∧ (occAt G r).snd = v} ⊕
        {r : Occ G // (occAt G r).fst = v ∧ (occAt G r).snd = u}) where
  toFun a :=
    match a with
    | ⟨(r, true), h⟩ =>
        Sum.inl ⟨r, by
          constructor
          · simpa [dartSrc, dartEdge] using h.1
          · simpa [dartTgt, dartEdge] using h.2⟩
    | ⟨(r, false), h⟩ =>
        Sum.inr ⟨r, by
          constructor
          · simpa [dartTgt, dartEdge] using h.2
          · simpa [dartSrc, dartEdge] using h.1⟩
  invFun a :=
    match a with
    | Sum.inl r =>
        ⟨(r.1, true), by
          constructor
          · simpa [dartSrc, dartEdge] using r.2.1
          · simpa [dartTgt, dartEdge] using r.2.2⟩
    | Sum.inr r =>
        ⟨(r.1, false), by
          constructor
          · simpa [dartSrc, dartEdge] using r.2.2
          · simpa [dartTgt, dartEdge] using r.2.1⟩
  left_inv a := by
    rcases a with ⟨⟨r, b⟩, h⟩
    cases b <;> simp [dartSrc, dartTgt, dartEdge] at h ⊢ <;> rfl
  right_inv a := by
    rcases a with a | a <;> rcases a with ⟨r, hr⟩ <;> simp

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- One-step occurrence walks from `u` to `v` are counted by the adjacency count
`adjCount u v`.  Parallel edges are counted with multiplicity, and a self-loop
contributes two darts on both sides. -/
theorem card_dartFromTo (G : ConstraintGraph V S) (u v : V) :
    Fintype.card (DartFromTo G u v) = G.adjCount u v := by
  rw [Fintype.card_congr (dartFromToEquiv G u v), Fintype.card_sum]
  rw [card_occ_endpointPair G u v, card_occ_endpointPair G v u]
  rfl

/-! ## Regular walks -/

/-- An enumeration by `Fin d` of the outgoing darts at `v`, which exists because `G` is
`d`-regular. The enumeration is an arbitrary fixed choice. -/
noncomputable def outgoingDartFinEquiv (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (v : V) : OutgoingDart G v ≃ Fin d :=
  Fintype.equivFinOfCardEq (by rw [card_outgoingDart, hreg v])

/-- The `i`-th outgoing dart from `v` under the regularity enumeration. -/
noncomputable def dartAt (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (v : V) (i : Fin d) : Dart G :=
  ((outgoingDartFinEquiv G hreg v).symm i).1

omit [Fintype V] [Fintype S] [DecidableEq S] in
@[simp]
theorem dartAt_src (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (v : V) (i : Fin d) :
    dartSrc G (dartAt G hreg v i) = v :=
  ((outgoingDartFinEquiv G hreg v).symm i).2

/-- Endpoint of the walk obtained from a start vertex and a sequence of outgoing
dart choices. -/
noncomputable def walkEnd (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) :
    (n : ℕ) → V → (Fin n → Fin d) → V
  | 0, u, _ => u
  | n + 1, u, choices =>
      let a := dartAt G hreg u (choices 0)
      walkEnd G hreg n (dartTgt G a) (fun j : Fin n => choices (Fin.succ j))

omit [Fintype V] [Fintype S] [DecidableEq S] in
@[simp]
theorem walkEnd_zero (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (u : V) (choices : Fin 0 → Fin d) :
    walkEnd G hreg 0 u choices = u := by
  rfl

omit [Fintype V] [Fintype S] [DecidableEq S] in
@[simp]
theorem walkEnd_succ (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (n : ℕ) (u : V) (choices : Fin (n + 1) → Fin d) :
    walkEnd G hreg (n + 1) u choices =
      walkEnd G hreg n
        (dartTgt G (dartAt G hreg u (choices 0)))
        (fun j : Fin n => choices (Fin.succ j)) := by
  simp [walkEnd]

/-- The number of length-`n` choice sequences from `u` whose walk ends at `v` (sequences are
counted, not endpoints). -/
noncomputable def walkCount (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) : ℕ :=
  Fintype.card {choices : Fin n → Fin d // walkEnd G hreg n u choices = v}

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- One-step choice sequences are exactly source-target darts. -/
noncomputable def oneStepChoiceEquiv (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u v : V) :
    {choices : Fin 1 → Fin d // walkEnd G hreg 1 u choices = v} ≃
      DartFromTo G u v where
  toFun choices :=
    let a := dartAt G hreg u (choices.1 0)
    ⟨a, by
      constructor
      · exact dartAt_src G hreg u (choices.1 0)
      · simpa [walkEnd] using choices.2⟩
  invFun a :=
    ⟨fun _ => (outgoingDartFinEquiv G hreg u) ⟨a.1, a.2.1⟩, by
      have hdart :
          dartAt G hreg u ((outgoingDartFinEquiv G hreg u) ⟨a.1, a.2.1⟩) = a.1 := by
        simp [dartAt]
      simpa [walkEnd, hdart] using a.2.2⟩
  left_inv choices := by
    ext i
    fin_cases i
    simp [dartAt]
  right_inv a := by
    apply Subtype.ext
    show dartAt G hreg u ((outgoingDartFinEquiv G hreg u) ⟨a.1, a.2.1⟩) = a.1
    simp [dartAt]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The one-step walk count is `adjCount`. -/
theorem walkCount_one (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u v : V) :
    walkCount G hreg 1 u v = G.adjCount u v := by
  unfold walkCount
  rw [Fintype.card_congr (oneStepChoiceEquiv G hreg u v), card_dartFromTo]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Prepend one outgoing-dart choice to a length-`n` suffix choice sequence. -/
def prependChoice {n d : ℕ} (head : Fin d) (tail : Fin n → Fin d) :
    Fin (n + 1) → Fin d :=
  @Fin.cons n (fun _ => Fin d) head tail

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem prependChoice_zero {n d : ℕ} (head : Fin d) (tail : Fin n → Fin d) :
    prependChoice head tail 0 = head := by
  simp [prependChoice]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
@[simp]
theorem prependChoice_succ {n d : ℕ} (head : Fin d) (tail : Fin n → Fin d)
    (j : Fin n) :
    prependChoice head tail (Fin.succ j) = tail j := by
  simp [prependChoice]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Splitting a length-`n+1` choice sequence into its first choice and suffix. -/
noncomputable def choiceSuccEquiv {n d : ℕ} :
    (Fin (n + 1) → Fin d) ≃ (Fin d × (Fin n → Fin d)) where
  toFun choices := (choices 0, fun j => choices (Fin.succ j))
  invFun p := prependChoice p.1 p.2
  left_inv choices := by
    funext i
    cases i using Fin.cases <;> simp [prependChoice]
  right_inv p := by
    ext i <;> simp [prependChoice]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- A first-choice/suffix split of length-`n+1` walks, indexed by the first
regular-walk choice. -/
noncomputable def succChoiceEquiv (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) :
    {choices : Fin (n + 1) → Fin d // walkEnd G hreg (n + 1) u choices = v} ≃
      (Σ first : Fin d,
        {tail : Fin n → Fin d //
          walkEnd G hreg n (dartTgt G (dartAt G hreg u first)) tail = v}) where
  toFun choices :=
    ⟨choices.1 0,
      ⟨fun j : Fin n => choices.1 (Fin.succ j), by
        simpa [walkEnd] using choices.2⟩⟩
  invFun x :=
    ⟨prependChoice x.1 x.2.1, by
      simpa [walkEnd] using x.2.2⟩
  left_inv choices := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp [prependChoice]
  right_inv x := by
    rcases x with ⟨first, tail⟩
    apply Sigma.ext rfl
    simp [prependChoice]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Length-`n+1` walk counts split by the first regular-walk choice. -/
theorem walkCount_succ_eq_sum_first (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) :
    walkCount G hreg (n + 1) u v =
      ∑ first : Fin d,
        walkCount G hreg n (dartTgt G (dartAt G hreg u first)) v := by
  classical
  unfold walkCount
  rw [Fintype.card_congr (succChoiceEquiv G hreg n u v), Fintype.card_sigma]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Reindex the first regular-walk choice as the corresponding outgoing dart. -/
theorem sum_firstChoice_eq_sum_outgoing (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u : V) (f : V → ℕ) :
    (∑ first : Fin d, f (dartTgt G (dartAt G hreg u first))) =
      ∑ a : OutgoingDart G u, f (dartTgt G a.1) := by
  classical
  rw [← (outgoingDartFinEquiv G hreg u).symm.sum_comp
    (fun a : OutgoingDart G u => f (dartTgt G a.1))]
  simp [dartAt]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Length-`n+1` walk counts split by the first outgoing dart. -/
theorem walkCount_succ_eq_sum_outgoing (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) :
    walkCount G hreg (n + 1) u v =
      ∑ a : OutgoingDart G u, walkCount G hreg n (dartTgt G a.1) v := by
  rw [walkCount_succ_eq_sum_first]
  exact sum_firstChoice_eq_sum_outgoing G hreg u (fun m => walkCount G hreg n m v)

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Darts leaving `u` and targeting `v` are the same finite fibers as
`DartFromTo G u v`. -/
def outgoingTargetEquiv (G : ConstraintGraph V S) (u v : V) :
    {a : OutgoingDart G u // dartTgt G a.1 = v} ≃ DartFromTo G u v where
  toFun a := ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
  invFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  left_inv a := by
    rfl
  right_inv a := by
    rfl

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The fiber of outgoing darts from `u` with target `v` has cardinality
`adjCount u v`. -/
theorem card_outgoingTarget (G : ConstraintGraph V S) (u v : V) :
    Fintype.card {a : OutgoingDart G u // dartTgt G a.1 = v} = G.adjCount u v := by
  rw [Fintype.card_congr (outgoingTargetEquiv G u v), card_dartFromTo]

omit [Fintype S] [DecidableEq S] in
/-- Sum an outgoing-dart statistic by grouping outgoing darts according to their
target vertex. -/
theorem sum_outgoingDart_by_target (G : ConstraintGraph V S) (u : V)
    (f : V → ℕ) :
    (∑ a : OutgoingDart G u, f (dartTgt G a.1)) =
      ∑ v : V, G.adjCount u v * f v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (OutgoingDart G u)))
    (t := (Finset.univ : Finset V)) (g := fun a => dartTgt G a.1)
    (f := fun a => f (dartTgt G a.1)) (by simp)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_filter]
  trans (Fintype.card {a : OutgoingDart G u // dartTgt G a.1 = v}) * f v
  · rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
    simp only [Finset.sum_filter]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : dartTgt G a.1 = v <;> simp [h]
  · rw [card_outgoingTarget G u v]

omit [Fintype S] [DecidableEq S] in
/-- Walk counts satisfy the adjacency-matrix recurrence
`walkCount (n+1) u v = ∑_w adjCount u w · walkCount n w v`. -/
theorem walkCount_succ (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) :
    walkCount G hreg (n + 1) u v =
      ∑ m : V, G.adjCount u m * walkCount G hreg n m v := by
  rw [walkCount_succ_eq_sum_outgoing]
  exact sum_outgoingDart_by_target G u (fun m => walkCount G hreg n m v)

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The empty-walk count is the identity matrix. -/
theorem walkCount_zero_count (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u v : V) :
    walkCount G hreg 0 u v = if u = v then 1 else 0 := by
  classical
  unfold walkCount
  by_cases h : u = v
  · subst h
    simp
  · simp [h]

omit [Fintype S] [DecidableEq S] in
/-- The entries of the `n`-th power of the real adjacency-count matrix are the walk counts
`walkCount n u v`. -/
theorem adjCountMatrix_pow_apply_eq_walkCount (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) :
    (G.adjCountMatrix ^ n) u v = (walkCount G hreg n u v : ℝ) := by
  classical
  induction n generalizing u with
  | zero =>
      rw [pow_zero, Matrix.one_apply, walkCount_zero_count]
      by_cases h : u = v <;> simp [h]
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, walkCount_succ]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih m]
      simp [ConstraintGraph.adjCountMatrix, Nat.cast_mul]

/-- Endpoints reachable by length-`n` regular-walk choice sequences from `u`. -/
noncomputable def endpointsAtLength (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u : V) : Finset V :=
  Finset.univ.image (fun choices : Fin n → Fin d => walkEnd G hreg n u choices)

omit [Fintype V] [Fintype S] [DecidableEq S] in
theorem mem_endpointsAtLength (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u v : V) :
    v ∈ endpointsAtLength G hreg n u ↔
      ∃ choices : Fin n → Fin d, walkEnd G hreg n u choices = v := by
  classical
  simp [endpointsAtLength]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- A length-`n` endpoint set has at most `d^n` vertices, since it is the image of
the `d^n` choice sequences. -/
theorem endpointsAtLength_card_le (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (n : ℕ) (u : V) :
    (endpointsAtLength G hreg n u).card ≤ d ^ n := by
  classical
  unfold endpointsAtLength
  calc
    (Finset.univ.image (fun choices : Fin n → Fin d =>
        walkEnd G hreg n u choices)).card
        ≤ (Finset.univ : Finset (Fin n → Fin d)).card := Finset.card_image_le
    _ = d ^ n := by
      simp

/-! ## Balls, seating, and the powered alphabet -/

/-- Dinur's ball radius `⌈t/2⌉`, represented as `(t + 1) / 2`. -/
def ballRadius (t : ℕ) : ℕ := (t + 1) / 2

/-- The seating capacity for a radius-`⌈t/2⌉` ball in a `d`-regular multigraph. -/
def ballCap (d t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (ballRadius t + 1), d ^ k

/-- The ball of `u`: all endpoints of walks from `u` of length at most `⌈t/2⌉`. -/
noncomputable def ballFinset (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V) : Finset V :=
  (Finset.range (ballRadius t + 1)).biUnion fun n => endpointsAtLength G hreg n u

omit [Fintype V] [Fintype S] [DecidableEq S] in
theorem mem_ballFinset (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (t : ℕ) (u v : V) :
    v ∈ ballFinset G hreg t u ↔
      ∃ n ∈ Finset.range (ballRadius t + 1),
        ∃ choices : Fin n → Fin d, walkEnd G hreg n u choices = v := by
  classical
  simp [ballFinset, mem_endpointsAtLength]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The start vertex is in its own ball via the empty walk. -/
theorem self_mem_ballFinset (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V) :
    u ∈ ballFinset G hreg t u := by
  classical
  rw [mem_ballFinset]
  refine ⟨0, by simp [ballRadius], ?_⟩
  exact ⟨fun i => Fin.elim0 i, by simp⟩

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The ball of `u` has at most `ballCap d t` vertices. -/
theorem ballFinset_card_le (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V) :
    (ballFinset G hreg t u).card ≤ ballCap d t := by
  classical
  unfold ballFinset ballCap
  calc
    ((Finset.range (ballRadius t + 1)).biUnion fun n =>
        endpointsAtLength G hreg n u).card
        ≤ ∑ n ∈ Finset.range (ballRadius t + 1),
            (endpointsAtLength G hreg n u).card := Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.range (ballRadius t + 1), d ^ n := by
      exact Finset.sum_le_sum fun n _hn => endpointsAtLength_card_le G hreg n u

/-- The alphabet of the powered graph: a value in `S` for each of the `ballCap d t` seats of a
ball. -/
abbrev BallAlphabet (d t : ℕ) : Type _ :=
  Fin (ballCap d t) → S

/-- A canonical seating of the ball of `u`, padded with `u` past the end. -/
noncomputable def seat (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V) : Fin (ballCap d t) → V :=
  fun i => ((ballFinset G hreg t u).toList).getD i.val u

omit [Fintype V] [Fintype S] [DecidableEq S] in
theorem length_toList_ballFinset (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V) :
    ((ballFinset G hreg t u).toList).length = (ballFinset G hreg t u).card := by
  rw [Finset.length_toList]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Every seated vertex lies in the ball being seated. -/
theorem seat_mem_ballFinset (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V) (i : Fin (ballCap d t)) :
    seat G hreg t u i ∈ ballFinset G hreg t u := by
  unfold seat
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i.val < ((ballFinset G hreg t u).toList).length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hmem : ((ballFinset G hreg t u).toList)[i.val] ∈
        (ballFinset G hreg t u).toList :=
      List.getElem_mem hlt
    exact (Finset.mem_toList).mp hmem
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact self_mem_ballFinset G hreg t u

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Every ball vertex is seated at some index. -/
theorem seat_surjOn_ball (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u : V)
    {v : V} (hv : v ∈ ballFinset G hreg t u) :
    ∃ i : Fin (ballCap d t), seat G hreg t u i = v := by
  have hcap := ballFinset_card_le G hreg t u
  have hmem : v ∈ (ballFinset G hreg t u).toList := (Finset.mem_toList).mpr hv
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hklen : k < (ballFinset G hreg t u).toList.length := hk
  have hkcap : k < ballCap d t := by
    rw [length_toList_ballFinset] at hklen
    exact lt_of_lt_of_le hklen hcap
  refine ⟨⟨k, hkcap⟩, ?_⟩
  unfold seat
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some]
  exact hget

/-! ## The powered constraint graph -/

/-- The local consistency predicate for a powered edge from `u` to `v`: `σ` satisfies every
original edge occurrence with both endpoints in the union of the balls of `u` and `v`. -/
def onBallSatisfies (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (t : ℕ) (u v : V) (σ : Assignment V S) : Prop :=
  ∀ r : Occ G,
    (occAt G r).fst ∈ ballFinset G hreg t u ∪ ballFinset G hreg t v →
    (occAt G r).snd ∈ ballFinset G hreg t u ∪ ballFinset G hreg t v →
      SatisfiesEdge σ (occAt G r)

/-- The existence of an assignment witnessing membership in `poweredRel` is decidable. -/
noncomputable instance poweredRelDecidable (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u v : V)
    (ab : BallAlphabet (S := S) d t × BallAlphabet (S := S) d t) :
    Decidable
      (∃ σ : Assignment V S,
        (∀ i, ab.1 i = σ (seat G hreg t u i)) ∧
        (∀ i, ab.2 i = σ (seat G hreg t v i)) ∧
        onBallSatisfies G hreg t u v σ) :=
  by
    classical
    exact Fintype.decidableExistsFintype

/-- The relation of the powered edge from `u` to `v`: the pairs of ball labellings `(a, b)` for
which some assignment `σ` agrees with `a` on the seats of `u`'s ball and with `b` on the seats of
`v`'s ball, and satisfies `onBallSatisfies G hreg t u v σ`. -/
noncomputable def poweredRel (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u v : V) :
    Finset (BallAlphabet (S := S) d t × BallAlphabet (S := S) d t) :=
  Finset.univ.filter
    (fun ab => ∃ σ : Assignment V S,
      (∀ i, ab.1 i = σ (seat G hreg t u i)) ∧
      (∀ i, ab.2 i = σ (seat G hreg t v i)) ∧
      onBallSatisfies G hreg t u v σ)

theorem mem_poweredRel (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (u v : V)
    {ab : BallAlphabet (S := S) d t × BallAlphabet (S := S) d t} :
    ab ∈ poweredRel G hreg t u v ↔
      ∃ σ : Assignment V S,
        (∀ i, ab.1 i = σ (seat G hreg t u i)) ∧
        (∀ i, ab.2 i = σ (seat G hreg t v i)) ∧
        onBallSatisfies G hreg t u v σ := by
  rw [poweredRel, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- One powered edge for each start vertex and each length-`t` regular-walk
choice sequence.  If many choice sequences end at the same vertex, the multiset
keeps those parallel powered edges. -/
noncomputable def powerEdges (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    Multiset (ConstraintEdge V (BallAlphabet (S := S) d t)) :=
  (Finset.univ : Finset V).val.bind fun u =>
    (Finset.univ : Finset (Fin t → Fin d)).val.map fun choices =>
      let v := walkEnd G hreg t u choices
      { fst := u, snd := v, rel := poweredRel G hreg t u v }

/-- The `t`-th power of `G`: the constraint graph on `V` over `BallAlphabet d t` with edge
multiset `powerEdges G hreg t`. -/
noncomputable def power (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    ConstraintGraph V (BallAlphabet (S := S) d t) where
  edges := powerEdges G hreg t

/-- The lift of an assignment `σ` of `G` to the powered graph: each vertex labels its seats with
the values of `σ`. -/
noncomputable def liftAssignment (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) :
    Assignment V (BallAlphabet (S := S) d t) :=
  fun u i => σ (seat G hreg t u i)

theorem mem_powerEdges (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    {e : ConstraintEdge V (BallAlphabet (S := S) d t)} :
    e ∈ powerEdges G hreg t ↔
      ∃ u : V, ∃ choices : Fin t → Fin d,
        e =
          let v := walkEnd G hreg t u choices
          { fst := u, snd := v, rel := poweredRel G hreg t u v } := by
  classical
  unfold powerEdges
  simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_map]
  constructor
  · rintro ⟨u, choices, he⟩
    exact ⟨u, choices, he.symm⟩
  · rintro ⟨u, choices, he⟩
    exact ⟨u, choices, he.symm⟩

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
theorem occAt_mem_edges (G : ConstraintGraph V S) (r : Occ G) :
    occAt G r ∈ G.edges := by
  have hmem : occAt G r ∈ occList G := List.get_mem _ _
  exact Multiset.mem_toList.mp (by simpa [occList] using hmem)

/-- Completeness of powering: if `σ` satisfies `G`, its lift `liftAssignment G hreg t σ`
satisfies `power G hreg t`. -/
theorem power_satisfies_liftAssignment (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S)
    (hσ : G.Satisfies σ) :
    (power G hreg t).Satisfies (liftAssignment G hreg t σ) := by
  classical
  intro e he
  rw [power] at he
  rw [mem_powerEdges G hreg t] at he
  obtain ⟨u, choices, rfl⟩ := he
  rw [SatisfiesEdge, mem_poweredRel]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    rfl
  · intro r _hfst _hsnd
    exact hσ (occAt G r) (occAt_mem_edges G r)

/-- If `G` is satisfiable then so is `power G hreg t`. -/
theorem power_satisfiable (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S)
    (hσ : G.Satisfies σ) :
    (power G hreg t).Satisfiable :=
  ⟨liftAssignment G hreg t σ, power_satisfies_liftAssignment G hreg t σ hσ⟩

/-- Completeness in `UNSAT = 0` form: if `G` is satisfiable then `UNSAT (power G hreg t) = 0`. -/
theorem UNSAT_power_eq_zero_of_satisfies (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) [Nonempty S] (σ : Assignment V S)
    (hσ : G.Satisfies σ) :
    (power G hreg t).UNSAT = 0 :=
  (UNSAT_eq_zero_iff_satisfiable (power G hreg t)).mpr
    (power_satisfiable G hreg t σ hσ)

theorem numEdges_power (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    (power G hreg t).numEdges = Fintype.card V * d ^ t := by
  classical
  unfold power numEdges powerEdges
  rw [Multiset.card_bind]
  simp

/-- The powered graph has size `|V| + |V|·dᵗ`. -/
theorem size_power_eq (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    (power G hreg t).size = Fintype.card V + Fintype.card V * d ^ t := by
  change Fintype.card V + (power G hreg t).numEdges =
    Fintype.card V + Fintype.card V * d ^ t
  rw [numEdges_power G hreg t]

/-- The powered graph has size at most `(1 + dᵗ) · G.size`. -/
theorem size_power_le_const_mul_size (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    ((power G hreg t).size : ℝ) ≤ ((1 + d ^ t : ℕ) : ℝ) * (G.size : ℝ) := by
  have hsize : (power G hreg t).size = (1 + d ^ t) * Fintype.card V := by
    rw [size_power_eq G hreg t]
    ring
  have hcard_le_size : (Fintype.card V : ℝ) ≤ (G.size : ℝ) := by
    have hcard_le_size_nat : Fintype.card V ≤ G.size := by
      unfold size
      omega
    exact_mod_cast hcard_le_size_nat
  rw [hsize, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hcard_le_size (Nat.cast_nonneg _)

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
