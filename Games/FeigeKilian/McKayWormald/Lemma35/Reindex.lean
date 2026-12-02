import Games.FeigeKilian.McKayWormald.FixedD.Moment
import Games.FeigeKilian.McKayWormald.FixedD.EdgeDeletion

/-!
# McKay--Wormald: the Lemma 3.5 adjacent-degree reindex

Fix a configuration class `C_{ell,delta,t}` and a vertex `v` (McKay--Wormald, *Asymptotic
enumeration by degree sequence of graphs with degrees `o(n^(1/2))`*, Lemma 3.5). Counting the
pairings in which `v` has double-link degree `r`, with one marked incident double link, and deleting
the marked double link gives a bijection onto pairs (residual graph `R`, neighbour `w ∈ W(R)`,
pairing with double-link graph `R + vw`). Likewise, pairings of degree `r - 1` with one marked
double link not incident to `v` correspond to pairs (`R`, edge `xy ∈ X(R)`, pairing with
double-link graph `R + xy`). This file proves these two bijections, the resulting exact
cardinality identities `r · n_r = ∑ ...` and `(delta - r + 1) · n_(r-1) = ∑ ...`, and the exact
formula for the ratio `n_r / n_(r-1)`. Its asymptotics are treated in other files of this
directory.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The graph `D` with the edge `xx'` removed, written as `deleteEdges` of a one-element
`Finset`. -/
noncomputable def mckayWormaldLemma35DeleteEdge {n : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n) : SimpleGraph (Fin n) :=
  D.deleteEdges (↑({s(x, x')} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))

/-- The residual graphs `R(i)` of Lemma 3.5: graphs on `Fin n` with one edge fewer than the
number `delta = i.2.1.1` of double links of the class, in which `v` has degree `r - 1`. The two
constraints are stated additively to avoid natural-number subtraction. -/
def mckayWormaldLemma35ResidualGraph {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :=
  {R : SimpleGraph (Fin n) //
    R.edgeFinset.card + 1 = i.2.1.1 ∧
      mckayWormaldCanonicalDegree R v + 1 = r}

noncomputable instance mckayWormaldLemma35ResidualGraphFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    Fintype (mckayWormaldLemma35ResidualGraph i v r) := by
  unfold mckayWormaldLemma35ResidualGraph
  infer_instance

/-- The set `W(R)` of Lemma 3.5: the vertices `w ≠ v` not adjacent to `v` in `R`, i.e. the
possible endpoints of an added edge at `v`. -/
noncomputable def mckayWormaldLemma35W
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n}
    (R : mckayWormaldLemma35ResidualGraph i v r) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter
    (fun w => w ≠ v ∧ ¬ R.1.Adj v w)

/-- The set `X(R)` of Lemma 3.5: the non-edges `xy` of `R` avoiding `v`, each unordered pair
represented once by the ordered pair with `x < y`. -/
noncomputable def mckayWormaldLemma35X
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n}
    (R : mckayWormaldLemma35ResidualGraph i v r) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun xx => xx.1 < xx.2 ∧ xx.1 ≠ v ∧ xx.2 ≠ v ∧ ¬ R.1.Adj xx.1 xx.2)

/-- The edges of `G` avoiding the vertex `v`, each represented once by an ordered pair
`(x, y)` with `x < y`. -/
noncomputable def mckayWormaldLemma35NonincidentEdgeFinset
    {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun xx => xx.1 < xx.2 ∧ xx.1 ≠ v ∧ xx.2 ≠ v ∧ G.Adj xx.1 xx.2)

/-- The ordered representatives of edges avoiding `v` are as many as the edges of `G` with the
edges at `v` deleted. -/
theorem mckayWormaldLemma35_nonincident_edge_card
    {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (mckayWormaldLemma35NonincidentEdgeFinset G v).card =
      (G.deleteIncidenceSet v).edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_deleteIncidenceSet_eq_filter]
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter
      (fun xx => xx.1 < xx.2 ∧ xx.1 ≠ v ∧ xx.2 ≠ v ∧ G.Adj xx.1 xx.2)
  let T : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter (fun e => v ∉ e)
  change S.card = T.card
  apply Finset.card_bij
    (fun xx _ => s(xx.1, xx.2))
  · intro xx hxx
    rcases Finset.mem_filter.mp hxx with ⟨_, hlt, hne1, hne2, hAdj⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact (SimpleGraph.mem_edgeFinset).2
        ((SimpleGraph.mem_edgeSet G).2 hAdj)
    · intro hv
      have hcases : v = xx.1 ∨ v = xx.2 := by
        simpa using hv
      rcases hcases with hcases | hcases
      · exact hne1 hcases.symm
      · exact hne2 hcases.symm
  · intro xx hxx yy hyy heq
    rcases Finset.mem_filter.mp hxx with ⟨_, hlt, hne1, hne2, hAdj⟩
    rcases Finset.mem_filter.mp hyy with ⟨_, hlt', hne1', hne2', hAdj'⟩
    rcases (Sym2.eq_iff.mp heq) with h | h
    · exact Prod.ext h.1 h.2
    · exfalso
      omega
  · intro e he
    revert he
    refine Sym2.inductionOn e ?_
    intro a b heab
    have heab' := Finset.mem_filter.mp heab
    have hEdge : G.Adj a b := by
      exact (SimpleGraph.mem_edgeSet G).1
        ((SimpleGraph.mem_edgeFinset).1 heab'.1)
    have hab_ne : a ≠ b := by
      intro hab
      subst b
      exact (SimpleGraph.loopless G).irrefl a hEdge
    have hane : a ≠ v := by
      intro hav
      apply heab'.2
      simp [hav]
    have hbne : b ≠ v := by
      intro hbv
      apply heab'.2
      simp [hbv]
    rcases lt_or_gt_of_ne hab_ne with hab | hba
    · refine ⟨(a, b), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hane, hbne, hEdge⟩
    · refine ⟨(b, a), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, hbne, hane,
          (G.adj_comm a b).mp hEdge⟩
      · exact (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)).symm

/-- Deleting an edge of `D` removes exactly one edge. -/
theorem mckayWormaldLemma35DeleteEdge_edge_card_add_one
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) (hD : D.Adj x x') :
    (mckayWormaldLemma35DeleteEdge D x x').edgeFinset.card + 1 = D.edgeFinset.card := by
  unfold mckayWormaldLemma35DeleteEdge
  rw [SimpleGraph.edgeFinset_deleteEdges]
  have hmem : s(x, x') ∈ D.edgeFinset :=
    (SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_edgeSet D).2 hD)
  have hsub : ({s(x, x')} : Finset (Sym2 (Fin n))) ⊆ D.edgeFinset := by
    intro e he
    have heq : e = s(x, x') := Finset.mem_singleton.mp he
    rw [heq]
    exact hmem
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨s(x, x'), hmem⟩)

/-- Deleting an edge lowers the degree of each endpoint by one. -/
theorem mckayWormaldLemma35DeleteEdge_degree_endpoint_add_one
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hD : D.Adj x x') :
    mckayWormaldCanonicalDegree
        (mckayWormaldLemma35DeleteEdge D x x') x + 1 =
      mckayWormaldCanonicalDegree D x := by
  have heq : mckayWormaldLemma35DeleteEdge D x x' =
      D.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n))) := by
    unfold mckayWormaldLemma35DeleteEdge
    rw [Finset.coe_singleton]
  rw [heq, mckayWormaldCanonicalDegree_delete_edge D x x' hne hD x]
  simp
  exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr
    (mckayWormaldCanonicalDegree_pos_of_adj D x x' hD))

/-- Deleting an edge does not change the degree of a vertex that is not an endpoint. -/
theorem mckayWormaldLemma35DeleteEdge_degree_of_not_endpoint
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' v : Fin n)
    (hne : x ≠ x') (hD : D.Adj x x') (hvx : v ≠ x) (hvx' : v ≠ x') :
    mckayWormaldCanonicalDegree
        (mckayWormaldLemma35DeleteEdge D x x') v =
      mckayWormaldCanonicalDegree D v := by
  have heq : mckayWormaldLemma35DeleteEdge D x x' =
      D.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n))) := by
    unfold mckayWormaldLemma35DeleteEdge
    rw [Finset.coe_singleton]
  rw [heq, mckayWormaldCanonicalDegree_delete_edge D x x' hne hD v]
  simp [hvx, hvx']

/-- Adding back a deleted edge recovers the original graph. -/
theorem mckayWormaldLemma35DeleteEdge_sup_edge_eq
    {n : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hD : D.Adj x x') (hne : x ≠ x') :
    mckayWormaldLemma35DeleteEdge D x x' ⊔ SimpleGraph.edge x x' = D := by
  ext a b
  simp [mckayWormaldLemma35DeleteEdge, SimpleGraph.deleteEdges_adj,
    SimpleGraph.edge_adj]
  constructor
  · intro h
    rcases h with hdel | hedge
    · exact hdel.1
    · rcases hedge with ⟨hcase, hab⟩
      rcases hcase with ⟨hax, hbx⟩ | ⟨hax, hbx⟩
      · subst a
        subst b
        exact hD
      · subst a
        subst b
        exact (D.adj_comm x x').mp hD
  · intro hab
    by_cases hax : a = x <;>
      by_cases hax' : a = x' <;>
      by_cases hbx : b = x <;>
      by_cases hbx' : b = x' <;>
      simp_all

/-- Adding a non-edge and then deleting it recovers the original graph. -/
theorem mckayWormaldLemma35DeleteEdge_sup_edge_delete_eq
    {n : ℕ} (R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hR : ¬ R.Adj x x') :
    mckayWormaldLemma35DeleteEdge (R ⊔ SimpleGraph.edge x x') x x' = R := by
  ext a b
  simp [mckayWormaldLemma35DeleteEdge, SimpleGraph.deleteEdges_adj]
  intro hab
  constructor
  · intro hax hbx
    apply hR
    simpa [hax, hbx] using hab
  · intro hax hbx
    apply hR
    have hab' : R.Adj x' x := by
      simpa [hax, hbx] using hab
    exact (R.adj_comm x' x).mp hab'

/-- Pairings of the class `i` in which `v` has double-link degree `r`, together with one marked
double-link neighbour `w` of `v`. -/
def mckayWormaldLemma35MarkedIncidentType {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :=
  Σ p : {p : mckayWormaldConfigurationClass i //
      p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r},
    {w : Fin n // (mckayWormaldDoubleLinkGraph p.1.1.1).Adj v w}

/-- Triples `(R, w, q)`: a residual graph `R`, a vertex `w ∈ W(R)`, and a pairing `q` of the
class `i` whose double-link graph is `R + vw`. -/
def mckayWormaldLemma35ResidualMarkedType {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :=
  Σ R : mckayWormaldLemma35ResidualGraph i v r,
    Σ w : {w : Fin n // w ∈ mckayWormaldLemma35W R},
      mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w.1)

/-- Deletion of the marked double link `vw`: sends a marked pairing to its residual graph, the
mark `w`, and the pairing itself. -/
noncomputable def mckayWormaldLemma35MarkedIncidentToResidual
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    mckayWormaldLemma35MarkedIncidentType i v r →
      mckayWormaldLemma35ResidualMarkedType i v r := by
  intro z
  let p := z.1.1
  let w := z.2.1
  let D := mckayWormaldDoubleLinkGraph p.1.1
  have hDadj : D.Adj v w := z.2.2
  have hne : v ≠ w := by
    intro h
    have hbad : D.Adj v v := by
      have hbad := hDadj
      simp [w, h] at hbad
    exact D.loopless.irrefl v hbad
  have hcard :
      (mckayWormaldLemma35DeleteEdge D v w).edgeFinset.card + 1 =
        i.2.1.1 := by
    calc
      (mckayWormaldLemma35DeleteEdge D v w).edgeFinset.card + 1 =
          D.edgeFinset.card :=
        mckayWormaldLemma35DeleteEdge_edge_card_add_one D v w hDadj
      _ = mckayWormaldDoubleLinkCount p.1.1 := by
        simpa [D] using
          (mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count p.1.1)
      _ = i.2.1.1 := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
  have hdegreeD : mckayWormaldCanonicalDegree D v = r := by
    rw [mckayWormaldCanonicalDegree_eq_simpleGraph_degree,
      mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
    exact (Finset.mem_filter.mp z.1.2).2
  have hdegree :
      mckayWormaldCanonicalDegree
          (mckayWormaldLemma35DeleteEdge D v w) v + 1 = r := by
    exact (mckayWormaldLemma35DeleteEdge_degree_endpoint_add_one
      D v w hne hDadj).trans hdegreeD
  let R : mckayWormaldLemma35ResidualGraph i v r :=
    ⟨mckayWormaldLemma35DeleteEdge D v w, hcard, hdegree⟩
  have hwne : w ≠ v := Ne.symm hne
  have hwno : ¬ R.1.Adj v w := by
    intro h
    have h' := (SimpleGraph.deleteEdges_adj.mp h)
    exact h'.2 (by simp)
  have hgraph :
      mckayWormaldDoubleLinkGraph p.1.1 =
        R.1 ⊔ SimpleGraph.edge v w := by
    dsimp [R]
    exact (mckayWormaldLemma35DeleteEdge_sup_edge_eq D v w hDadj hne).symm
  refine ⟨R, ⟨⟨w, ?_⟩, ⟨p, ?_⟩⟩⟩
  · simp [mckayWormaldLemma35W, hwne, hwno]
  · exact hgraph

/-- A pairing whose double-link graph is `R + vw` with `w ∈ W(R)` has double-link degree `r`
at `v`. -/
theorem mckayWormaldLemma35ResidualMarked_inv_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (w : {w : Fin n // w ∈ mckayWormaldLemma35W R})
    (q : mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w.1)) :
    q.1 ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r := by
  have hw : w.1 ≠ v ∧ ¬ R.1.Adj v w.1 :=
    (Finset.mem_filter.mp w.2).2
  have hne : v ≠ w.1 := Ne.symm hw.1
  have hdegreeTarget :
      mckayWormaldCanonicalDegree (R.1 ⊔ SimpleGraph.edge v w.1) v = r := by
    rw [mckayWormaldCanonicalDegree_add_edge R.1 v w.1 hne hw.2 v]
    simp
    exact R.2.2
  have hdegreeD :
      mckayWormaldCanonicalDegree
          (mckayWormaldDoubleLinkGraph q.1.1.1) v = r := by
    rw [q.2]
    exact hdegreeTarget
  have hcell : mckayWormaldDoubleLinkCellDegree q.1.1.1 v = r := by
    calc
      mckayWormaldDoubleLinkCellDegree q.1.1.1 v =
          (mckayWormaldDoubleLinkGraph q.1.1.1).degree v :=
        (mckayWormaldDoubleLinkGraph_degree_eq_cellDegree q.1.1.1 v).symm
      _ = mckayWormaldCanonicalDegree
          (mckayWormaldDoubleLinkGraph q.1.1.1) v :=
        (mckayWormaldCanonicalDegree_eq_simpleGraph_degree
          (mckayWormaldDoubleLinkGraph q.1.1.1) v).symm
      _ = r := hdegreeD
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcell⟩

/-- A pairing whose double-link graph is `R + vw` has `w` as a double-link neighbour of `v`. -/
theorem mckayWormaldLemma35ResidualMarked_inv_adj
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (w : {w : Fin n // w ∈ mckayWormaldLemma35W R})
    (q : mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w.1)) :
    (mckayWormaldDoubleLinkGraph q.1.1.1).Adj v w.1 := by
  have hw : w.1 ≠ v ∧ ¬ R.1.Adj v w.1 :=
    (Finset.mem_filter.mp w.2).2
  have hne : v ≠ w.1 := Ne.symm hw.1
  have hedge : (R.1 ⊔ SimpleGraph.edge v w.1).Adj v w.1 := by
    rw [SimpleGraph.sup_adj]
    right
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  rw [q.2]
  exact hedge

/-- Restoration of the deleted edge: the inverse of
`mckayWormaldLemma35MarkedIncidentToResidual`. -/
noncomputable def mckayWormaldLemma35ResidualToMarked
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    mckayWormaldLemma35ResidualMarkedType i v r →
      mckayWormaldLemma35MarkedIncidentType i v r := by
  intro z
  let R := z.1
  let w := z.2.1
  let q := z.2.2
  let p : {p : mckayWormaldConfigurationClass i //
      p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r} :=
    ⟨q.1, mckayWormaldLemma35ResidualMarked_inv_mem i v r R w q⟩
  exact ⟨p, ⟨w, mckayWormaldLemma35ResidualMarked_inv_adj i v r R w q⟩⟩

theorem mckayWormaldLemma35MarkedIncidentToResidual_graph
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (z : mckayWormaldLemma35MarkedIncidentType i v r) :
    (mckayWormaldLemma35MarkedIncidentToResidual i v r z).1.1 =
      mckayWormaldLemma35DeleteEdge
        (mckayWormaldDoubleLinkGraph z.1.1.1.1) v z.2.1 := by
  rfl

theorem mckayWormaldLemma35MarkedIncidentToResidual_mark
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (z : mckayWormaldLemma35MarkedIncidentType i v r) :
    (mckayWormaldLemma35MarkedIncidentToResidual i v r z).2.1.1 = z.2.1 := by
  rfl

theorem mckayWormaldLemma35MarkedIncidentToResidual_fibre
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (z : mckayWormaldLemma35MarkedIncidentType i v r) :
    (mckayWormaldLemma35MarkedIncidentToResidual i v r z).2.2.1 = z.1.1 := by
  rfl

theorem mckayWormaldLemma35ResidualToMarked_config
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (z : mckayWormaldLemma35ResidualMarkedType i v r) :
    (mckayWormaldLemma35ResidualToMarked i v r z).1.1 = z.2.2.1 := by
  rfl

theorem mckayWormaldLemma35ResidualToMarked_mark
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (z : mckayWormaldLemma35ResidualMarkedType i v r) :
    (mckayWormaldLemma35ResidualToMarked i v r z).2.1 = z.2.1.1 := by
  rfl

/-- Two residual marked triples are equal when their residual graphs, marked vertices and
pairings agree. -/
theorem mckayWormaldLemma35ResidualMarked_ext
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    {x y : mckayWormaldLemma35ResidualMarkedType i v r}
    (hR : x.1 = y.1)
    (hw : x.2.1.1 = y.2.1.1)
    (hq : x.2.2.1 = y.2.2.1) : x = y := by
  rcases x with ⟨R', w', q'⟩
  rcases y with ⟨R, w, q⟩
  cases hR
  have hws : w' = w := Subtype.ext hw
  cases hws
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      exact hq

set_option linter.constructorNameAsVariable false in
/-- The bijection between marked pairings of degree `r` at `v` and residual triples
`(R, w, q)`, given by deleting and restoring the marked double link. -/
noncomputable def mckayWormaldLemma35_markedIncident_equiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    (Σ p : {p : mckayWormaldConfigurationClass i //
        p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r},
      {w : Fin n // (mckayWormaldDoubleLinkGraph p.1.1.1).Adj v w}) ≃
      (Σ R : mckayWormaldLemma35ResidualGraph i v r,
        Σ w : {w : Fin n // w ∈ mckayWormaldLemma35W R},
          mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w.1)) := by
  change mckayWormaldLemma35MarkedIncidentType i v r ≃
    mckayWormaldLemma35ResidualMarkedType i v r
  let e : mckayWormaldLemma35MarkedIncidentType i v r ≃
      mckayWormaldLemma35ResidualMarkedType i v r :=
    { toFun := mckayWormaldLemma35MarkedIncidentToResidual i v r
      invFun := mckayWormaldLemma35ResidualToMarked i v r
      left_inv := by
        intro z
        apply Sigma.ext
        · apply Subtype.ext
          calc
            (mckayWormaldLemma35ResidualToMarked i v r
                (mckayWormaldLemma35MarkedIncidentToResidual i v r z)).1.1 =
                (mckayWormaldLemma35MarkedIncidentToResidual i v r z).2.2.1 :=
              mckayWormaldLemma35ResidualToMarked_config i v r
                (mckayWormaldLemma35MarkedIncidentToResidual i v r z)
            _ = z.1.1 :=
              mckayWormaldLemma35MarkedIncidentToResidual_fibre i v r z
        · apply heq_of_eq
          apply Subtype.ext
          rw [mckayWormaldLemma35ResidualToMarked_mark,
            mckayWormaldLemma35MarkedIncidentToResidual_mark]
      right_inv := by
        intro z
        rcases z with ⟨R, w, q⟩
        have hw : w.1 ≠ v ∧ ¬ R.1.Adj v w.1 :=
          (Finset.mem_filter.mp w.2).2
        have hRgraph :
            mckayWormaldLemma35DeleteEdge
                (mckayWormaldDoubleLinkGraph q.1.1.1) v w.1 = R.1 := by
          rw [q.2]
          exact mckayWormaldLemma35DeleteEdge_sup_edge_delete_eq R.1 v w.1 hw.2
        let y : mckayWormaldLemma35ResidualMarkedType i v r := ⟨R, ⟨w, q⟩⟩
        let x := mckayWormaldLemma35MarkedIncidentToResidual i v r
          (mckayWormaldLemma35ResidualToMarked i v r y)
        have hRsub : x.1 = R := by
          apply Subtype.ext
          rw [mckayWormaldLemma35MarkedIncidentToResidual_graph]
          change mckayWormaldLemma35DeleteEdge
              (mckayWormaldDoubleLinkGraph q.1.1.1) v w.1 = R.1
          exact hRgraph
        have hwval : x.2.1.1 = w.1 := by
          calc
            x.2.1.1 =
                (mckayWormaldLemma35ResidualToMarked i v r y).2.1 := by
              exact mckayWormaldLemma35MarkedIncidentToResidual_mark i v r
                (mckayWormaldLemma35ResidualToMarked i v r y)
            _ = w.1 := mckayWormaldLemma35ResidualToMarked_mark i v r y
        have hqval : x.2.2.1 = q.1 := by
          calc
            x.2.2.1 =
                (mckayWormaldLemma35ResidualToMarked i v r y).1.1 := by
              exact mckayWormaldLemma35MarkedIncidentToResidual_fibre i v r
                (mckayWormaldLemma35ResidualToMarked i v r y)
            _ = q.1 := mckayWormaldLemma35ResidualToMarked_config i v r y
        exact mckayWormaldLemma35ResidualMarked_ext hRsub hwval hqval }
  exact e

set_option linter.constructorNameAsVariable false in
/-- The first exact reindex of Lemma 3.5: `r · n_r` equals the sum over residual graphs `R` and
`w ∈ W(R)` of the number of class-`i` pairings with double-link graph `R + vw`. -/
theorem mckayWormaldConfigurationClass_vertexDegreeFiber_card_mul_eq_W_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :
    r * (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card =
      ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) := by
  let P := {p : mckayWormaldConfigurationClass i //
    p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r}
  let A := Σ p : P,
    {w : Fin n // (mckayWormaldDoubleLinkGraph p.1.1.1).Adj v w}
  let B := Σ R : mckayWormaldLemma35ResidualGraph i v r,
    Σ w : {w : Fin n // w ∈ mckayWormaldLemma35W R},
      mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w.1)
  have hleft : Fintype.card A =
      r * (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
    change Fintype.card (Σ p : P,
      {w : Fin n // (mckayWormaldDoubleLinkGraph p.1.1.1).Adj v w}) = _
    have hPcard : Fintype.card P =
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
      exact Fintype.card_coe _
    have hneighbor (p : P) :
        Fintype.card {w : Fin n //
          (mckayWormaldDoubleLinkGraph p.1.1.1).Adj v w} = r := by
      change Fintype.card ((mckayWormaldDoubleLinkGraph p.1.1.1).neighborSet v) = r
      rw [(mckayWormaldDoubleLinkGraph p.1.1.1).card_neighborSet_eq_degree]
      rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
      exact (Finset.mem_filter.mp p.2).2
    rw [Fintype.card_sigma]
    have hsum :
        (∑ p : P, Fintype.card {w : Fin n //
          (mckayWormaldDoubleLinkGraph p.1.1.1).Adj v w}) =
          ∑ _p : P, r := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hneighbor p
    rw [hsum]
    calc
      (∑ _p : P, r) = Fintype.card P * r := by simp
      _ = r * (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
        rw [hPcard]
        exact Nat.mul_comm _ _
  have hcard : Fintype.card A = Fintype.card B := by
    exact Fintype.card_congr (mckayWormaldLemma35_markedIncident_equiv i v r)
  have hright : Fintype.card B =
      ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) := by
    change Fintype.card (Σ R : mckayWormaldLemma35ResidualGraph i v r,
      Σ w : {w : Fin n // w ∈ mckayWormaldLemma35W R},
        mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w.1)) = _
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro R hR
    rw [Fintype.card_sigma]
    symm
    exact Finset.sum_subtype (mckayWormaldLemma35W R) (fun w => Iff.rfl)
      (fun w => Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w)))
  calc
    r * (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card =
        Fintype.card A := hleft.symm
    _ = Fintype.card B := hcard
    _ = _ := hright

/-- The pairings of the class `i` in which `v` has double-link degree `s`. -/
abbrev mckayWormaldLemma35VertexFiberType {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ) :=
  {p : mckayWormaldConfigurationClass i //
    p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s}

/-- Pairings of the class `i` in which `v` has double-link degree `s`, together with one marked
double link not incident to `v` (an ordered pair `(x, y)` with `x < y`). -/
abbrev mckayWormaldLemma35MarkedNonincidentType {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ) :=
  Σ p : mckayWormaldLemma35VertexFiberType i v s,
    {xx : Fin n × Fin n //
      xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
        (mckayWormaldDoubleLinkGraph p.1.1.1) v}

/-- Triples `(R, xy, q)`: a residual graph `R`, a non-edge `xy ∈ X(R)`, and a pairing `q` of the
class `i` whose double-link graph is `R + xy`. -/
abbrev mckayWormaldLemma35ResidualNonincidentType {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ) :=
  Σ R : mckayWormaldLemma35ResidualGraph i v r,
    Σ xx : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R},
      mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge xx.1.1 xx.1.2)

/-- Deletion of the marked non-incident double link `xy`: sends a marked pairing of degree
`s = r - 1` to its residual graph, the mark `xy`, and the pairing itself. -/
noncomputable def mckayWormaldLemma35MarkedNonincidentToResidual
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r) :
    mckayWormaldLemma35MarkedNonincidentType i v s →
      mckayWormaldLemma35ResidualNonincidentType i v r := by
  intro z
  let p := z.1.1
  let xx := z.2.1
  let D := mckayWormaldDoubleLinkGraph p.1.1
  have hxx := Finset.mem_filter.mp z.2.2
  have hDadj : D.Adj xx.1 xx.2 := hxx.2.2.2.2
  have hne : xx.1 ≠ xx.2 := ne_of_lt hxx.2.1
  have hvx : v ≠ xx.1 := hxx.2.2.1.symm
  have hvx' : v ≠ xx.2 := hxx.2.2.2.1.symm
  have hcard :
      (mckayWormaldLemma35DeleteEdge D xx.1 xx.2).edgeFinset.card + 1 =
        i.2.1.1 := by
    calc
      (mckayWormaldLemma35DeleteEdge D xx.1 xx.2).edgeFinset.card + 1 =
          D.edgeFinset.card :=
        mckayWormaldLemma35DeleteEdge_edge_card_add_one D xx.1 xx.2 hDadj
      _ = mckayWormaldDoubleLinkCount p.1.1 := by
        simpa [D] using
          (mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count p.1.1)
      _ = i.2.1.1 := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
  have hdegreeD : mckayWormaldCanonicalDegree D v = s := by
    rw [mckayWormaldCanonicalDegree_eq_simpleGraph_degree,
      mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
    exact (Finset.mem_filter.mp z.1.2).2
  have hdegreeDel :
      mckayWormaldCanonicalDegree
          (mckayWormaldLemma35DeleteEdge D xx.1 xx.2) v = s := by
    exact (mckayWormaldLemma35DeleteEdge_degree_of_not_endpoint
      D xx.1 xx.2 v hne hDadj hvx hvx').trans hdegreeD
  have hdegree :
      mckayWormaldCanonicalDegree
          (mckayWormaldLemma35DeleteEdge D xx.1 xx.2) v + 1 = r := by
    rw [hdegreeDel]
    exact hsr
  let R : mckayWormaldLemma35ResidualGraph i v r :=
    ⟨mckayWormaldLemma35DeleteEdge D xx.1 xx.2, hcard, hdegree⟩
  have hxxno : ¬ R.1.Adj xx.1 xx.2 := by
    intro h
    have h' := (SimpleGraph.deleteEdges_adj.mp h)
    exact h'.2 (by simp)
  have hgraph :
      mckayWormaldDoubleLinkGraph p.1.1 =
        R.1 ⊔ SimpleGraph.edge xx.1 xx.2 := by
    dsimp [R]
    exact (mckayWormaldLemma35DeleteEdge_sup_edge_eq D xx.1 xx.2 hDadj hne).symm
  refine ⟨R, ⟨⟨xx, ?_⟩, ⟨p, ?_⟩⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx.2.1, hxx.2.2.1, hxx.2.2.2.1,
      hxxno⟩
  · exact hgraph

theorem mckayWormaldLemma35ResidualNonincident_inv_mem
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r)
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (xx : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R})
    (q : mckayWormaldDoubleLinkFiber i (R.1 ⊔
      SimpleGraph.edge xx.1.1 xx.1.2)) :
    q.1 ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s := by
  have hxx := Finset.mem_filter.mp xx.2
  have hne : xx.1.1 ≠ xx.1.2 := ne_of_lt hxx.2.1
  have hvx : v ≠ xx.1.1 := hxx.2.2.1.symm
  have hvx' : v ≠ xx.1.2 := hxx.2.2.2.1.symm
  have hdegreeR : mckayWormaldCanonicalDegree R.1 v = s := by
    apply Nat.add_right_cancel (m := 1)
    calc
      mckayWormaldCanonicalDegree R.1 v + 1 = r := R.2.2
      _ = s + 1 := hsr.symm
  have hdegreeTarget :
      mckayWormaldCanonicalDegree
          (R.1 ⊔ SimpleGraph.edge xx.1.1 xx.1.2) v = s := by
    rw [mckayWormaldCanonicalDegree_add_edge R.1 xx.1.1 xx.1.2 hne
      hxx.2.2.2.2 v]
    simp [hvx, hvx']
    exact hdegreeR
  have hdegreeD :
      mckayWormaldCanonicalDegree
          (mckayWormaldDoubleLinkGraph q.1.1.1) v = s := by
    rw [q.2]
    exact hdegreeTarget
  have hcell : mckayWormaldDoubleLinkCellDegree q.1.1.1 v = s := by
    calc
      mckayWormaldDoubleLinkCellDegree q.1.1.1 v =
          (mckayWormaldDoubleLinkGraph q.1.1.1).degree v :=
        (mckayWormaldDoubleLinkGraph_degree_eq_cellDegree q.1.1.1 v).symm
      _ = mckayWormaldCanonicalDegree
          (mckayWormaldDoubleLinkGraph q.1.1.1) v :=
        (mckayWormaldCanonicalDegree_eq_simpleGraph_degree
          (mckayWormaldDoubleLinkGraph q.1.1.1) v).symm
      _ = s := hdegreeD
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcell⟩

theorem mckayWormaldLemma35ResidualNonincident_inv_adj
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (xx : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R})
    (q : mckayWormaldDoubleLinkFiber i (R.1 ⊔
      SimpleGraph.edge xx.1.1 xx.1.2)) :
    (mckayWormaldDoubleLinkGraph q.1.1.1).Adj xx.1.1 xx.1.2 := by
  have hxx := Finset.mem_filter.mp xx.2
  have hne : xx.1.1 ≠ xx.1.2 := ne_of_lt hxx.2.1
  have hedge : (R.1 ⊔ SimpleGraph.edge xx.1.1 xx.1.2).Adj xx.1.1 xx.1.2 := by
    rw [SimpleGraph.sup_adj]
    right
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  rw [q.2]
  exact hedge

/-- Restoration of the deleted edge: the inverse of
`mckayWormaldLemma35MarkedNonincidentToResidual`. -/
noncomputable def mckayWormaldLemma35ResidualNonincidentToMarked
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r) :
    mckayWormaldLemma35ResidualNonincidentType i v r →
      mckayWormaldLemma35MarkedNonincidentType i v s := by
  intro z
  let R := z.1
  let xx := z.2.1
  let q := z.2.2
  let p : {p : mckayWormaldConfigurationClass i //
      p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s} :=
    ⟨q.1, mckayWormaldLemma35ResidualNonincident_inv_mem i v s r hsr R xx q⟩
  have hxx := Finset.mem_filter.mp xx.2
  have hqadj := mckayWormaldLemma35ResidualNonincident_inv_adj i v r R xx q
  have hmark : xx.1 ∈ mckayWormaldLemma35NonincidentEdgeFinset
      (mckayWormaldDoubleLinkGraph q.1.1.1) v := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx.2.1, hxx.2.2.1,
      hxx.2.2.2.1, hqadj⟩
  exact ⟨p, ⟨xx.1, hmark⟩⟩

theorem mckayWormaldLemma35MarkedNonincidentToResidual_graph
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r)
    (z : mckayWormaldLemma35MarkedNonincidentType i v s) :
    (mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr z).1.1 =
      mckayWormaldLemma35DeleteEdge
        (mckayWormaldDoubleLinkGraph z.1.1.1.1) z.2.1.1 z.2.1.2 := by
  rfl

theorem mckayWormaldLemma35MarkedNonincidentToResidual_mark
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r)
    (z : mckayWormaldLemma35MarkedNonincidentType i v s) :
    (mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr z).2.1.1 = z.2.1 := by
  rfl

theorem mckayWormaldLemma35MarkedNonincidentToResidual_fibre
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r)
    (z : mckayWormaldLemma35MarkedNonincidentType i v s) :
    (mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr z).2.2.1 = z.1.1 := by
  rfl

theorem mckayWormaldLemma35ResidualNonincidentToMarked_config
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r)
    (z : mckayWormaldLemma35ResidualNonincidentType i v r) :
    (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr z).1.1 = z.2.2.1 := by
  rfl

theorem mckayWormaldLemma35ResidualNonincidentToMarked_mark
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r)
    (z : mckayWormaldLemma35ResidualNonincidentType i v r) :
    (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr z).2.1 = z.2.1.1 := by
  rfl

theorem mckayWormaldLemma35ResidualNonincident_ext
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    {x y : mckayWormaldLemma35ResidualNonincidentType i v r}
    (hR : x.1 = y.1)
    (hxx : x.2.1.1 = y.2.1.1)
    (hq : x.2.2.1 = y.2.2.1) : x = y := by
  rcases x with ⟨R', xx', q'⟩
  rcases y with ⟨R, xx, q⟩
  cases hR
  have hxxs : xx' = xx := Subtype.ext hxx
  cases hxxs
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      exact hq

set_option linter.constructorNameAsVariable false in
/-- The bijection between marked pairings of degree `s = r - 1` at `v` and residual triples
`(R, xy, q)`, given by deleting and restoring the marked non-incident double link. -/
noncomputable def mckayWormaldLemma35_markedNonincident_equiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r) :
    mckayWormaldLemma35MarkedNonincidentType i v s ≃
      mckayWormaldLemma35ResidualNonincidentType i v r := by
  let e : mckayWormaldLemma35MarkedNonincidentType i v s ≃
      mckayWormaldLemma35ResidualNonincidentType i v r :=
    { toFun := mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr
      invFun := mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr
      left_inv := by
        intro z
        apply Sigma.ext
        · apply Subtype.ext
          calc
            (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr
                (mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr z)).1.1 =
                (mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr z).2.2.1 :=
              mckayWormaldLemma35ResidualNonincidentToMarked_config i v s r hsr
                (mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr z)
            _ = z.1.1 :=
              mckayWormaldLemma35MarkedNonincidentToResidual_fibre i v s r hsr z
        · apply heq_of_eq
          apply Subtype.ext
          rw [mckayWormaldLemma35ResidualNonincidentToMarked_mark,
            mckayWormaldLemma35MarkedNonincidentToResidual_mark]
      right_inv := by
        intro z
        rcases z with ⟨R, xx, q⟩
        have hxx := Finset.mem_filter.mp xx.2
        have hRgraph :
            mckayWormaldLemma35DeleteEdge
                (mckayWormaldDoubleLinkGraph q.1.1.1) xx.1.1 xx.1.2 = R.1 := by
          rw [q.2]
          exact mckayWormaldLemma35DeleteEdge_sup_edge_delete_eq R.1 xx.1.1 xx.1.2
            hxx.2.2.2.2
        let y : mckayWormaldLemma35ResidualNonincidentType i v r := ⟨R, ⟨xx, q⟩⟩
        let x := mckayWormaldLemma35MarkedNonincidentToResidual i v s r hsr
          (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr y)
        have hRsub : x.1 = R := by
          apply Subtype.ext
          rw [mckayWormaldLemma35MarkedNonincidentToResidual_graph]
          change mckayWormaldLemma35DeleteEdge
              (mckayWormaldDoubleLinkGraph q.1.1.1) xx.1.1 xx.1.2 = R.1
          exact hRgraph
        have hxxval : x.2.1.1 = xx.1 := by
          calc
            x.2.1.1 =
                (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr y).2.1 := by
              exact mckayWormaldLemma35MarkedNonincidentToResidual_mark i v s r hsr
                (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr y)
            _ = y.2.1.1 := mckayWormaldLemma35ResidualNonincidentToMarked_mark
              i v s r hsr y
            _ = xx.1 := rfl
        have hqval : x.2.2.1 = q.1 := by
          calc
            x.2.2.1 =
                (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr y).1.1 := by
              exact mckayWormaldLemma35MarkedNonincidentToResidual_fibre i v s r hsr
                (mckayWormaldLemma35ResidualNonincidentToMarked i v s r hsr y)
            _ = y.2.2.1 := mckayWormaldLemma35ResidualNonincidentToMarked_config
              i v s r hsr y
            _ = q.1 := rfl
        exact mckayWormaldLemma35ResidualNonincident_ext hRsub hxxval hqval }
  exact e

/-- In a pairing of the class `i` (with `delta = i.2.1.1` double links) in which `v` has
double-link degree `s = r - 1`, exactly `delta - r + 1` double links avoid `v`. -/
theorem mckayWormaldLemma35_nonincident_marked_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r) (hrd : r ≤ i.2.1.1)
    (p : {p : mckayWormaldConfigurationClass i //
      p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s}) :
    Fintype.card {xx : Fin n × Fin n //
      xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
        (mckayWormaldDoubleLinkGraph p.1.1.1) v} = i.2.1.1 - r + 1 := by
  rw [Fintype.card_coe, mckayWormaldLemma35_nonincident_edge_card,
    SimpleGraph.card_edgeFinset_deleteIncidenceSet]
  have hcardD :
      (mckayWormaldDoubleLinkGraph p.1.1.1).edgeFinset.card = i.2.1.1 := by
    calc
      (mckayWormaldDoubleLinkGraph p.1.1.1).edgeFinset.card =
          mckayWormaldDoubleLinkCount p.1.1.1 :=
        mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count p.1.1.1
      _ = i.2.1.1 := mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
  have hdegreeD :
      (mckayWormaldDoubleLinkGraph p.1.1.1).degree v = s := by
    rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
    exact (Finset.mem_filter.mp p.2).2
  rw [hcardD, hdegreeD]
  omega

theorem mckayWormaldLemma35_markedNonincident_sigma_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ) :
    Nat.card (mckayWormaldLemma35MarkedNonincidentType i v s) =
      ∑ p : mckayWormaldLemma35VertexFiberType i v s,
        Nat.card {xx : Fin n × Fin n //
          xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
            (mckayWormaldDoubleLinkGraph p.1.1.1) v} := by
  exact Nat.card_sigma

theorem mckayWormaldLemma35_vertexFiber_nat_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s : ℕ) :
    Nat.card (mckayWormaldLemma35VertexFiberType i v s) =
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s).card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s)

theorem mckayWormaldLemma35_nonincident_marked_card_nat
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r) (hrd : r ≤ i.2.1.1)
    (p : mckayWormaldLemma35VertexFiberType i v s) :
    Nat.card {xx : Fin n × Fin n //
      xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
        (mckayWormaldDoubleLinkGraph p.1.1.1) v} = i.2.1.1 - r + 1 := by
  rw [Nat.card_eq_fintype_card]
  exact mckayWormaldLemma35_nonincident_marked_card i v s r hsr hrd p

theorem mckayWormaldLemma35_vertexFiber_constant_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s c : ℕ) :
    (∑ _p : mckayWormaldLemma35VertexFiberType i v s, c) =
      Nat.card (mckayWormaldLemma35VertexFiberType i v s) * c := by
  rw [Finset.sum_const, Nat.card_eq_fintype_card]
  simp

/-- The marked non-incident pairings of degree `s = r - 1` number `(delta - r + 1) · n_s`. -/
theorem mckayWormaldLemma35_markedNonincident_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (s r : ℕ)
    (hsr : s + 1 = r) (hrd : r ≤ i.2.1.1) :
    Nat.card (mckayWormaldLemma35MarkedNonincidentType i v s) =
      (i.2.1.1 - r + 1) *
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v s).card := by
  rw [mckayWormaldLemma35_markedNonincident_sigma_card]
  simp_rw [mckayWormaldLemma35_nonincident_marked_card_nat i v s r hsr hrd]
  rw [mckayWormaldLemma35_vertexFiber_constant_sum,
    mckayWormaldLemma35_vertexFiber_nat_card]
  exact Nat.mul_comm _ _

/-- The second exact reindex of Lemma 3.5: `(delta - r + 1) · n_(r-1)` equals the sum over
residual graphs `R` and `xy ∈ X(R)` of the number of class-`i` pairings with double-link graph
`R + xy`. -/
theorem mckayWormaldConfigurationClass_vertexDegreeFiber_pred_card_mul_eq_X_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (hr : 1 ≤ r) (hrd : r ≤ i.2.1.1) :
    (i.2.1.1 - r + 1) *
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card =
      ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ xx ∈ mckayWormaldLemma35X R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) := by
  have hsr : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hleft := mckayWormaldLemma35_markedNonincident_card i v (r - 1) r hsr hrd
  have hcard :
      Nat.card (Σ p : mckayWormaldLemma35VertexFiberType i v (r - 1),
        {xx : Fin n × Fin n //
          xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
            (mckayWormaldDoubleLinkGraph p.1.1.1) v}) =
        Nat.card (Σ R : mckayWormaldLemma35ResidualGraph i v r,
          Σ xx : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R},
            mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge xx.1.1 xx.1.2)) := by
    exact Nat.card_congr
      (mckayWormaldLemma35_markedNonincident_equiv i v (r - 1) r hsr)
  have hright :
      Nat.card (Σ R : mckayWormaldLemma35ResidualGraph i v r,
        Σ xx : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R},
          mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge xx.1.1 xx.1.2)) =
      ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ xx ∈ mckayWormaldLemma35X R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) := by
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro R hR
    rw [Nat.card_sigma]
    simp_rw [Nat.card_eq_fintype_card]
    symm
    exact Finset.sum_subtype (mckayWormaldLemma35X R) (fun xx => Iff.rfl)
      (fun xx => Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)))
  calc
    (i.2.1.1 - r + 1) *
        (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card =
        Nat.card (Σ p : mckayWormaldLemma35VertexFiberType i v (r - 1),
          {xx : Fin n × Fin n //
            xx ∈ mckayWormaldLemma35NonincidentEdgeFinset
              (mckayWormaldDoubleLinkGraph p.1.1.1) v}) := hleft.symm
    _ = Nat.card (Σ R : mckayWormaldLemma35ResidualGraph i v r,
          Σ xx : {xx : Fin n × Fin n // xx ∈ mckayWormaldLemma35X R},
            mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge xx.1.1 xx.1.2)) := hcard
    _ = _ := hright

/-- The exact ratio of adjacent degree fibres in Lemma 3.5: `n_r / n_(r-1)` equals
`(delta - r + 1) / r · A / B`, where `A` and `B` are the residual sums of the two reindex
identities. -/
theorem mckayWormaldLemma35_vertexDegreeFiber_ratio_eq_crossResidualSums
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (v : Fin n) (r : ℕ)
    (hr : 1 ≤ r) (hrd : r ≤ i.2.1.1)
    (hnr : 0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card)
    (hnprev :
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card) :
    let n_r := (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
    let n_prev :=
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card
    let A : ℕ :=
      ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w))
    let B : ℕ :=
      ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ xx ∈ mckayWormaldLemma35X R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge xx.1 xx.2))
    (n_r : ℝ) / n_prev =
      ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
        (A : ℝ) / B := by
  dsimp only
  let n_r := (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
  let n_prev :=
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card
  let A : ℕ :=
    ∑ R : mckayWormaldLemma35ResidualGraph i v r,
      ∑ w ∈ mckayWormaldLemma35W R,
        Fintype.card (mckayWormaldDoubleLinkFiber i
          (R.1 ⊔ SimpleGraph.edge v w))
  let B : ℕ :=
    ∑ R : mckayWormaldLemma35ResidualGraph i v r,
      ∑ xx ∈ mckayWormaldLemma35X R,
        Fintype.card (mckayWormaldDoubleLinkFiber i
          (R.1 ⊔ SimpleGraph.edge xx.1 xx.2))
  change (n_r : ℝ) / n_prev =
    ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
      (A : ℝ) / B
  have hnr' : 0 < n_r := by
    simpa [n_r] using hnr
  have hnprev' : 0 < n_prev := by
    simpa [n_prev] using hnprev
  have hrnat : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hqnat : 0 < i.2.1.1 - r + 1 := by omega
  have hWnat : r * n_r = A := by
    simpa [n_r, A] using
      (mckayWormaldConfigurationClass_vertexDegreeFiber_card_mul_eq_W_sum i v r)
  have hXnat : (i.2.1.1 - r + 1) * n_prev = B := by
    simpa [n_prev, B] using
      (mckayWormaldConfigurationClass_vertexDegreeFiber_pred_card_mul_eq_X_sum
        i v r hr hrd)
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrnat
  have hqreal : (0 : ℝ) < (i.2.1.1 - r + 1 : ℕ) := by exact_mod_cast hqnat
  have hnrreal : (0 : ℝ) < n_r := by exact_mod_cast hnr'
  have hnprevreal : (0 : ℝ) < n_prev := by exact_mod_cast hnprev'
  have hWreal : (r : ℝ) * (n_r : ℝ) = (A : ℝ) := by
    exact_mod_cast hWnat
  have hXreal :
      ((i.2.1.1 - r + 1 : ℕ) : ℝ) * (n_prev : ℝ) = (B : ℝ) := by
    exact_mod_cast hXnat
  have hApos : 0 < (A : ℝ) := by
    rw [← hWreal]
    exact mul_pos hrreal hnrreal
  have hBpos : 0 < (B : ℝ) := by
    rw [← hXreal]
    exact mul_pos hqreal hnprevreal
  have hnr_repr : (n_r : ℝ) = (A : ℝ) / (r : ℝ) := by
    apply (eq_div_iff (ne_of_gt hrreal)).2
    calc
      (n_r : ℝ) * (r : ℝ) = (r : ℝ) * (n_r : ℝ) := by ring
      _ = (A : ℝ) := hWreal
  calc
    (n_r : ℝ) / n_prev =
        ((i.2.1.1 - r + 1 : ℕ) : ℝ) * (n_r : ℝ) /
          (((i.2.1.1 - r + 1 : ℕ) : ℝ) * (n_prev : ℝ)) := by
            field_simp [ne_of_gt hqreal, ne_of_gt hnprevreal]
    _ = ((i.2.1.1 - r + 1 : ℕ) : ℝ) * (n_r : ℝ) / (B : ℝ) := by
      rw [hXreal]
    _ = ((i.2.1.1 - r + 1 : ℕ) : ℝ) * ((A : ℝ) / (r : ℝ)) / (B : ℝ) := by
      rw [hnr_repr]
    _ = ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) * (A : ℝ) / B := by
      field_simp [ne_of_gt hrreal, ne_of_gt hBpos]

end
end
end Games.FeigeKilian
