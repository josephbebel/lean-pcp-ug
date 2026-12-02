import PCP.Dinur.Unsat
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.GCongr

/-!
# Preprocessing primitives for Dinur gap amplification (Section 4 / Lemma 1.7)

Elementary pieces of Dinur's preprocessing step.  The full preprocessing
`prep = prep₂ ∘ prep₁` makes a constraint graph constant-degree, regular, and an
expander; the *expander* part needs the spectral interface of
`PCP.Dinur.Spectral.ExpanderInterface`.  Here we develop the parts that need no
spectral input:

* the null and equality constraints `fullRel = Σ×Σ` and `eqRel = {(a,a)}`;
* the incidence degree `degreeOn`, and the `IsRegular` / `HasSelfLoops`
  predicates (the output guarantees of preprocessing);
* `addSelfLoops`, the self-loop edge-dilution adding one always-satisfied loop
  per vertex, and the fact that it can only *decrease* the unsat-value
  (`addSelfLoops_UNSAT_le`) — the pure edge-dilution half of Lemma 4.2.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

variable {V S : Type*}

/-! ## Null / equality constraints -/

/-- The null constraint `c(e) = Σ × Σ`, satisfied by every pair.  Used for the
self-loop and expander edges added by preprocessing (they only change the graph
structure, never the satisfiability). -/
def fullRel (S : Type*) [Fintype S] [DecidableEq S] : Finset (S × S) := Finset.univ

/-- The equality constraint `c(e) = {(a,a)}`, used for intra-cloud edges in the
degree-reduction step `prep₁`. -/
def eqRel (S : Type*) [Fintype S] [DecidableEq S] : Finset (S × S) :=
  Finset.univ.filter (fun p => p.1 = p.2)

variable [DecidableEq S] [Fintype S]

@[simp] theorem mem_fullRel (p : S × S) : p ∈ fullRel S := Finset.mem_univ _

@[simp] theorem mem_eqRel {p : S × S} : p ∈ eqRel S ↔ p.1 = p.2 := by
  simp [eqRel]

/-- Any edge carrying the null constraint is satisfied by every assignment. -/
theorem satisfiesEdge_of_rel_fullRel (σ : Assignment V S) (e : ConstraintEdge V S)
    (h : e.rel = fullRel S) : SatisfiesEdge σ e := by
  rw [SatisfiesEdge, h]; exact mem_fullRel _

/-! ## Degree and regularity -/

variable [DecidableEq V]

/-- The incidence degree of `v`: the number of edge-endpoints (with multiplicity)
equal to `v`.  A self-loop at `v` contributes `2` (directed-incidence convention). -/
def degreeOn (G : ConstraintGraph V S) (v : V) : ℕ :=
  (G.edges.filter (fun e => e.fst = v)).card +
    (G.edges.filter (fun e => e.snd = v)).card

/-- `G` is `d`-regular if every vertex has incidence degree `d`. -/
def IsRegular (G : ConstraintGraph V S) (d : ℕ) : Prop := ∀ v, G.degreeOn v = d

/-- `G` has a self-loop at every vertex. -/
def HasSelfLoops (G : ConstraintGraph V S) : Prop :=
  ∀ v : V, ∃ e ∈ G.edges, e.fst = v ∧ e.snd = v

/-! ## Self-loop edge-dilution -/

variable [Fintype V]

/-- Add one always-satisfied self-loop (with the null constraint) at every
vertex.  This is the self-loop half of Dinur's `prep₂`: it does not change which
edges of the original graph are unsatisfied, only dilutes the unsat *fraction*. -/
def addSelfLoops (G : ConstraintGraph V S) : ConstraintGraph V S where
  edges := G.edges +
    (Finset.univ : Finset V).val.map (fun v => { fst := v, snd := v, rel := fullRel S })

omit [DecidableEq V] in
theorem addSelfLoops_numEdges (G : ConstraintGraph V S) :
    (addSelfLoops G).numEdges = G.numEdges + Fintype.card V := by
  unfold numEdges addSelfLoops
  rw [Multiset.card_add, Multiset.card_map]
  rfl

omit [DecidableEq V] in
/-- The added self-loops are never unsatisfied, so the unsatisfied-edge count is
unchanged by `addSelfLoops`. -/
theorem addSelfLoops_unsatCount (G : ConstraintGraph V S) (σ : Assignment V S) :
    (addSelfLoops G).unsatCount σ = G.unsatCount σ := by
  unfold unsatCount unsatEdges addSelfLoops
  rw [Multiset.filter_add]
  have hloops :
      ((Finset.univ : Finset V).val.map
        (fun v => ({ fst := v, snd := v, rel := fullRel S } : ConstraintEdge V S))).filter
        (fun e => ¬ SatisfiesEdge σ e) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro e he
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp he
    exact not_not.mpr (satisfiesEdge_of_rel_fullRel σ _ rfl)
  rw [hloops, add_zero]

omit [DecidableEq V] in
theorem addSelfLoops_hasSelfLoops (G : ConstraintGraph V S) :
    (addSelfLoops G).HasSelfLoops := by
  intro v
  refine ⟨{ fst := v, snd := v, rel := fullRel S }, ?_, rfl, rfl⟩
  unfold addSelfLoops
  rw [Multiset.mem_add]
  exact Or.inr (Multiset.mem_map.mpr ⟨v, Finset.mem_val.mpr (Finset.mem_univ v), rfl⟩)

variable [Nonempty S]

/-- Self-loop dilution can only decrease the unsat-value (the pure edge-dilution
half of Dinur's Lemma 4.2): for every assignment the unsatisfied count is the
same but the edge count is larger, so the fraction — and hence its minimum — does
not increase. -/
theorem addSelfLoops_UNSAT_le (G : ConstraintGraph V S) :
    (addSelfLoops G).UNSAT ≤ G.UNSAT := by
  obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
  calc (addSelfLoops G).UNSAT
      ≤ (addSelfLoops G).unsatFracOn σ := UNSAT_le _ σ
    _ ≤ G.unsatFracOn σ := by
        unfold unsatFracOn
        rw [addSelfLoops_unsatCount]
        rcases Nat.eq_zero_or_pos G.numEdges with hm | hm
        · have hedges : G.edges = 0 := Multiset.card_eq_zero.mp hm
          have huc : G.unsatCount σ = 0 := by
            simp [unsatCount, unsatEdges, hedges]
          rw [huc]; simp
        · have hle : (G.numEdges : ℝ) ≤ ((addSelfLoops G).numEdges : ℝ) := by
            rw [addSelfLoops_numEdges]; push_cast
            exact le_add_of_nonneg_right (Nat.cast_nonneg _)
          have hmpos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hm
          gcongr
          exact Nat.cast_nonneg _
    _ = G.UNSAT := hσ

end ConstraintGraph
end
end PCP.Dinur
