import Games.FeigeKilian.Configuration.Graph
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Feige--Kilian: the configuration-model fiber over a simple graph

For a labeled `d`-regular graph `G` on `n` vertices, a simple configuration pairing whose projected
graph is `G` is determined by assigning the `d` labeled half-edges at each vertex bijectively to
its neighbors.  This file constructs that equivalence (`pairingFiberEquiv`) and counts the fiber
as `(d!)^n` (`simplePairingFiber_card`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- A port assignment for `G`: at each vertex `v`, a bijection `port v` from the `d` half-edge
labels to the neighbors of `v` in `G`. -/
structure GraphPortAssignment {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) where
  port : Fin n → Fin d → Fin n
  adjacent : ∀ v i, G.Adj v (port v i)
  port_injective : ∀ v, Function.Injective (port v)
  port_surjective : ∀ v {w}, G.Adj v w → ∃ i, port v i = w

/-- Port assignments for `G` as families of bijections `Fin d ≃ G.neighborFinset v`. -/
def graphPortEquivAssignments {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :=
  ∀ v : Fin n, Fin d ≃ ↥(G.neighborFinset v)

/-- The family of bijections underlying a port assignment. -/
noncomputable def graphPortAssignmentToEquivs {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    graphPortEquivAssignments G d :=
  fun v => Equiv.ofBijective (fun i =>
      ⟨A.port v i, (SimpleGraph.mem_neighborFinset G v (A.port v i)).mpr (A.adjacent v i)⟩) (by
    constructor
    · intro i j hij
      exact A.port_injective v (congrArg Subtype.val hij)
    · intro w
      rcases w with ⟨w, hw⟩
      rcases A.port_surjective v ((SimpleGraph.mem_neighborFinset G v w).mp hw) with
        ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩)

/-- The port assignment given by a family of bijections onto neighbor sets. -/
noncomputable def graphPortEquivsToAssignment {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (B : graphPortEquivAssignments G d) :
    GraphPortAssignment G d where
  port v i := (B v i).1
  adjacent v i := (SimpleGraph.mem_neighborFinset G v (B v i).1).mp (B v i).2
  port_injective v i j hij := by
    apply (B v).injective
    exact Subtype.ext hij
  port_surjective v {w} hw := by
    let y : ↥(G.neighborFinset v) :=
      ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hw⟩
    refine ⟨(B v).symm y, ?_⟩
    exact congrArg Subtype.val ((B v).apply_symm_apply y)

lemma graphPortEquivsToAssignment_toEquivs {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (B : graphPortEquivAssignments G d) :
    graphPortAssignmentToEquivs G (graphPortEquivsToAssignment G B) = B := by
  funext v
  apply Equiv.ext
  intro i
  apply Subtype.ext
  rfl

lemma graphPortAssignmentToEquivs_toAssignment {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    graphPortEquivsToAssignment G (graphPortAssignmentToEquivs G A) = A := by
  cases A
  rfl

/-- Port assignments are equivalent to families of bijections onto neighbor sets. -/
noncomputable def graphPortAssignmentEquiv {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) :
    GraphPortAssignment G d ≃ graphPortEquivAssignments G d where
  toFun := graphPortAssignmentToEquivs G
  invFun := graphPortEquivsToAssignment G
  left_inv := graphPortAssignmentToEquivs_toAssignment G
  right_inv := graphPortEquivsToAssignment_toEquivs G

noncomputable instance graphPortEquivAssignmentsFintype {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) : Fintype (graphPortEquivAssignments G d) := by
  unfold graphPortEquivAssignments
  infer_instance

noncomputable instance graphPortAssignmentFintype {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) : Fintype (GraphPortAssignment G d) :=
  Fintype.ofEquiv (graphPortEquivAssignments G d) (graphPortAssignmentEquiv G).symm

/-- Some bijection from `Fin d` to the neighbors of `v` in a `d`-regular graph. -/
noncomputable def graphPortNeighborEquiv {n d : ℕ}
    (G : SimpleGraph (Fin n)) (hreg : G.IsRegularOfDegree d) (v : Fin n) :
    Fin d ≃ ↥(G.neighborFinset v) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq])).symm

/-- A `d`-regular graph on `n` vertices has `(d!)^n` port assignments. -/
theorem graphPortAssignment_card {n d : ℕ}
    (G : SimpleGraph (Fin n)) (hreg : G.IsRegularOfDegree d) :
    Fintype.card (GraphPortAssignment G d) = (Nat.factorial d) ^ n := by
  rw [Fintype.card_congr (graphPortAssignmentEquiv G)]
  change Fintype.card (∀ v : Fin n, Fin d ≃ ↥(G.neighborFinset v)) = _
  rw [Fintype.card_pi]
  calc
    (∏ v : Fin n, Fintype.card (Fin d ≃ ↥(G.neighborFinset v))) =
        ∏ _v : Fin n, Nat.factorial d := by
      apply Finset.prod_congr rfl
      intro v hv
      simpa using Fintype.card_equiv (graphPortNeighborEquiv G hreg v)
    _ = (Nat.factorial d) ^ n := by simp

/-- The return port: the label `j` at `A.port v i` with `A.port (A.port v i) j = v`. -/
noncomputable def portPartner {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d)
    (v : Fin n) (i : Fin d) : Fin d :=
  Classical.choose (A.port_surjective (A.port v i)
    ((G.adj_comm v (A.port v i)).mp (A.adjacent v i)))

lemma portPartner_spec {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d)
    (v : Fin n) (i : Fin d) :
    A.port (A.port v i) (portPartner G A v i) = v :=
  Classical.choose_spec (A.port_surjective (A.port v i)
    ((G.adj_comm v (A.port v i)).mp (A.adjacent v i)))

lemma portPartner_involutive {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d)
    (v : Fin n) (i : Fin d) :
    portPartner G A (A.port v i) (portPartner G A v i) = i := by
  apply A.port_injective v
  have houter := portPartner_spec G A (A.port v i) (portPartner G A v i)
  have hinner := portPartner_spec G A v i
  simpa [hinner] using houter

/-- The half-edge matched to `(v, i)` by a port assignment: the return port at the neighbor
`A.port v i`. -/
noncomputable def portAssignmentPairingMate {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    (Fin n × Fin d) → (Fin n × Fin d) :=
  fun x => (A.port x.1 x.2, portPartner G A x.1 x.2)

lemma portAssignmentPairingMate_involutive {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    Function.Involutive (portAssignmentPairingMate G A) := by
  intro x
  rcases x with ⟨v, i⟩
  apply Prod.ext
  · exact portPartner_spec G A v i
  · exact portPartner_involutive G A v i

lemma portAssignmentPairingMate_fixedFree {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    ∀ x, portAssignmentPairingMate G A x ≠ x := by
  intro x
  rcases x with ⟨v, i⟩
  intro h
  have hv : A.port v i = v := congrArg Prod.fst h
  exact G.irrefl (hv ▸ A.adjacent v i)

/-- The configuration pairing on half-edges `Fin n × Fin d` defined by a port assignment. -/
def portAssignmentPairing {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    FinitePairingOn (Fin n × Fin d) :=
  ⟨portAssignmentPairingMate G A,
    portAssignmentPairingMate_involutive G A,
    portAssignmentPairingMate_fixedFree G A⟩

lemma portAssignmentPairing_isSimple {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    pairingIsSimple (portAssignmentPairing G A) := by
  constructor
  · intro v i
    change A.port v i ≠ v
    intro h
    exact G.irrefl (h ▸ A.adjacent v i)
  · intro v i j hij
    exact A.port_injective v hij

lemma portAssignmentPairing_graph_eq {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    pairingGraph (portAssignmentPairing G A) = G := by
  apply SimpleGraph.ext
  funext v w
  rw [pairingGraph_adj_iff_of_simple (portAssignmentPairing G A)
    (portAssignmentPairing_isSimple G A)]
  simp only [pairingEndpoint, portAssignmentPairing, portAssignmentPairingMate]
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact A.adjacent v i
  · intro h
    exact A.port_surjective v h

/-- The fiber of the configuration model over `G`: simple pairings of `Fin n × Fin d` whose
projected graph is `G`. -/
def simplePairingFiber {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :=
  {p : FinitePairingOn (Fin n × Fin d) //
    pairingIsSimple p ∧ pairingGraph p = G}

/-- The port assignment read off a pairing in the fiber over `G`. -/
noncomputable def pairingPortAssignment {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (p : simplePairingFiber G d) :
    GraphPortAssignment G d where
  port v i := pairingEndpoint p.1 v i
  adjacent v i := by
    have hpair :
        (pairingGraph p.1).Adj v (pairingEndpoint p.1 v i) :=
      (pairingGraph_adj_iff_of_simple p.1 p.2.1 v
        (pairingEndpoint p.1 v i)).mpr ⟨i, rfl⟩
    rw [p.2.2] at hpair
    exact hpair
  port_injective v := p.2.1.2 v
  port_surjective v {w} hw := by
    have hpair : (pairingGraph p.1).Adj v w := by
      rw [p.2.2]
      exact hw
    exact (pairingGraph_adj_iff_of_simple p.1 p.2.1 v w).mp hpair

lemma pairingPortAssignment_portPartner_eq {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (p : simplePairingFiber G d)
    (v : Fin n) (i : Fin d) :
    portPartner G (pairingPortAssignment G p) v i = (p.1.1 (v, i)).2 := by
  apply p.2.1.2 (p.1.1 (v, i)).1
  have hchoose := portPartner_spec G (pairingPortAssignment G p) v i
  have hinv := p.1.property.1 (v, i)
  have hsecond :
      pairingEndpoint p.1 (p.1.1 (v, i)).1 (p.1.1 (v, i)).2 = v := by
    change (p.1.1 (p.1.1 (v, i))).1 = v
    rw [hinv]
  have hchoose' :
      pairingEndpoint p.1 (pairingEndpoint p.1 v i)
        (portPartner G (pairingPortAssignment G p) v i) = v := by
    simpa [pairingPortAssignment] using hchoose
  exact hchoose'.trans hsecond.symm

lemma portAssignmentPairing_recover {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (p : simplePairingFiber G d) :
    portAssignmentPairing G (pairingPortAssignment G p) = p.1 := by
  apply Subtype.ext
  funext x
  rcases x with ⟨v, i⟩
  apply Prod.ext
  · rfl
  · exact pairingPortAssignment_portPartner_eq G p v i

/-- The pairing of a port assignment, as an element of the fiber over `G`. -/
noncomputable def portAssignmentToFiber {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    simplePairingFiber G d :=
  ⟨portAssignmentPairing G A, portAssignmentPairing_isSimple G A,
    portAssignmentPairing_graph_eq G A⟩

lemma pairingPortAssignment_toFiber {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) (A : GraphPortAssignment G d) :
    pairingPortAssignment G (portAssignmentToFiber G A) = A := by
  cases A
  rfl

/-- Port assignments for `G` are in bijection with the configuration-model fiber over `G`. -/
noncomputable def pairingFiberEquiv {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) :
    GraphPortAssignment G d ≃ simplePairingFiber G d where
  toFun := portAssignmentToFiber G
  invFun := pairingPortAssignment G
  left_inv := pairingPortAssignment_toFiber G
  right_inv := by
    intro p
    apply Subtype.ext
    exact portAssignmentPairing_recover G p

noncomputable instance simplePairingFiberFintype {n : ℕ} {d : ℕ}
    (G : SimpleGraph (Fin n)) : Fintype (simplePairingFiber G d) := by
  unfold simplePairingFiber
  infer_instance

/-- The configuration-model fiber over a `d`-regular graph on `n` vertices has `(d!)^n`
elements. -/
theorem simplePairingFiber_card {n d : ℕ}
    (G : SimpleGraph (Fin n)) (hreg : G.IsRegularOfDegree d) :
    Fintype.card (simplePairingFiber G d) = (Nat.factorial d) ^ n := by
  rw [← Fintype.card_congr (pairingFiberEquiv G), graphPortAssignment_card G hreg]

end
end
end Games.FeigeKilian
