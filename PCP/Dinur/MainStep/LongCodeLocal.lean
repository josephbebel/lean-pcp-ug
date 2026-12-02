import PCP.Dinur.Powering.Multiset
import PCP.Dinur.LongCode.AssignmentTesterConcrete

/-!
# Occurrence-local long-code composition

The global long-code composition of `PCP.Dinur.LongCode.AssignmentTester` (for §7 of Dinur,
*The PCP theorem by gap amplification*) uses `LongCode.GVar V S`, whose `L`, `ZT` and `ZP`
blocks are indexed by all possible labelled constraints `ConstraintEdge V S`.  The size of
that vertex set is not bounded linearly in the size of the graph being composed, as the
iteration of the main step requires.

This file builds the occurrence-local version: the shared `X` variables are
still indexed by source vertices, but edge-local long-code variables are indexed
by the edge occurrences `r : Occ G` of the graph being composed.  The composition
`occLongCodeCompose G` has size linear in `G` (`occLongCodeCompose_size_le_factor`),
preserves satisfiability (`occLongCodeCompose_completeness`), and inherits the §7 per-gadget
rejection bound, which gives `betaS c · UNSAT G ≤ UNSAT (occLongCodeCompose G)`
(`occLongCodeCompose_unsat_lb_of_reject`, and `occLongCodeCompose_concrete_unsat_lb` for the
concrete tester).
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Occurrence-local gadget variables for composing a graph `G`. -/
inductive OccGVar (G : ConstraintGraph V S) where
  /-- Shared per-source-vertex encoding bits. -/
  | X : V → Fin (nS S) → OccGVar G
  /-- Per-edge-occurrence long-code positions. -/
  | L : ConstraintGraph.MultisetPowering.Occ G → LongCodeInput (sE S) → OccGVar G
  /-- Per-edge-occurrence `T`-branch answer variables. -/
  | ZT : ConstraintGraph.MultisetPowering.Occ G → BCoin (sE S) → OccGVar G
  /-- Per-edge-occurrence parity-branch answer variables. -/
  | ZP :
      ConstraintGraph.MultisetPowering.Occ G →
        (Fin (sE S) × LongCodeInput (sE S)) → OccGVar G

/-- A sum of products of finite types equivalent to `OccGVar G`, used for its finite
instances and cardinality bounds. -/
abbrev OccGVarModel (G : ConstraintGraph V S) :=
  (V × Fin (nS S)) ⊕
  ((ConstraintGraph.MultisetPowering.Occ G × LongCodeInput (sE S)) ⊕
  ((ConstraintGraph.MultisetPowering.Occ G × BCoin (sE S)) ⊕
   (ConstraintGraph.MultisetPowering.Occ G ×
      (Fin (sE S) × LongCodeInput (sE S)))))

/-- The equivalence `OccGVar G ≃ OccGVarModel G`. -/
def occGVarEquiv (G : ConstraintGraph V S) : OccGVar G ≃ OccGVarModel G where
  toFun
    | .X w i => Sum.inl (w, i)
    | .L r f => Sum.inr (Sum.inl (r, f))
    | .ZT r c => Sum.inr (Sum.inr (Sum.inl (r, c)))
    | .ZP r p => Sum.inr (Sum.inr (Sum.inr (r, p)))
  invFun
    | Sum.inl (w, i) => .X w i
    | Sum.inr (Sum.inl (r, f)) => .L r f
    | Sum.inr (Sum.inr (Sum.inl (r, c))) => .ZT r c
    | Sum.inr (Sum.inr (Sum.inr (r, p))) => .ZP r p
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

noncomputable instance (G : ConstraintGraph V S) : DecidableEq (OccGVarModel G) :=
  Classical.decEq _

noncomputable instance (G : ConstraintGraph V S) : DecidableEq (OccGVar G) :=
  (occGVarEquiv G).decidableEq

noncomputable instance (G : ConstraintGraph V S) : Fintype (OccGVar G) :=
  Fintype.ofEquiv _ (occGVarEquiv G).symm

/-- The number of `X` variables per source vertex plus the number of `L`, `ZT` and `ZP`
variables per edge occurrence in the occurrence-local gadget.  It depends only on `S`;
`card_occGVar_le_factor_mul_size` bounds `|OccGVar G|` by this factor times `G.size`. -/
def occGVarVertexFactor (S : Type*) [Fintype S] : ℕ :=
  nS S +
    Fintype.card (LongCodeInput (sE S)) +
    Fintype.card (BCoin (sE S)) +
    Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The occurrence index type has one element per edge occurrence of `G`. -/
theorem card_occ (G : ConstraintGraph V S) :
    Fintype.card (ConstraintGraph.MultisetPowering.Occ G) = G.numEdges := by
  unfold ConstraintGraph.MultisetPowering.Occ
  rw [Fintype.card_fin, ConstraintGraph.MultisetPowering.occList_length]

omit [DecidableEq V] [DecidableEq S] in
/-- Exact cardinality of occurrence-local long-code variables. -/
theorem card_occGVar_eq (G : ConstraintGraph V S) :
    Fintype.card (OccGVar G) =
      Fintype.card V * nS S +
        G.numEdges *
          (Fintype.card (LongCodeInput (sE S)) +
            Fintype.card (BCoin (sE S)) +
            Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) := by
  rw [show Fintype.card (OccGVar G) = Fintype.card (OccGVarModel G) from
    Fintype.card_congr (occGVarEquiv G)]
  simp [OccGVarModel, Fintype.card_sum, Fintype.card_prod]
  ring

omit [DecidableEq V] [DecidableEq S] in
/-- The occurrence-local variable set is linear in the current graph size, with
a factor depending only on the current alphabet. -/
theorem card_occGVar_le_factor_mul_size (G : ConstraintGraph V S) :
    Fintype.card (OccGVar G) ≤ occGVarVertexFactor S * G.size := by
  have hV : Fintype.card V ≤ G.size := by
    unfold ConstraintGraph.size
    omega
  have hE : G.numEdges ≤ G.size := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    omega
  rw [card_occGVar_eq, occGVarVertexFactor]
  calc
    Fintype.card V * nS S +
        G.numEdges *
          (Fintype.card (LongCodeInput (sE S)) +
            Fintype.card (BCoin (sE S)) +
            Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)))
        ≤ G.size * nS S +
          G.size *
            (Fintype.card (LongCodeInput (sE S)) +
              Fintype.card (BCoin (sE S)) +
              Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) :=
          Nat.add_le_add
            (Nat.mul_le_mul_right (nS S) hV)
            (Nat.mul_le_mul_right
              (Fintype.card (LongCodeInput (sE S)) +
                Fintype.card (BCoin (sE S)) +
                Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) hE)
    _ = (nS S +
            Fintype.card (LongCodeInput (sE S)) +
            Fintype.card (BCoin (sE S)) +
            Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) *
          G.size := by
          ring

/-! ## Occurrence-local gadget graph -/

/-- The source edge at occurrence `r` of `G`. -/
noncomputable abbrev occEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) : ConstraintEdge V S :=
  ConstraintGraph.MultisetPowering.occAt G r

/-- The occurrence-local representative long-code vertex for location `g`. -/
noncomputable def occLocVar (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (g : LongCodeInput (sE S)) :
    OccGVar G :=
  OccGVar.L r (rep (psiE (occEdge G r).rel) g)

/-- The occurrence-local shared `X` vertex for circuit coordinate `i`. -/
noncomputable def occXVar (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (i : Fin (sE S)) :
    OccGVar G :=
  Sum.elim
    (fun k => OccGVar.X (occEdge G r).fst k)
    (fun k => OccGVar.X (occEdge G r).snd k)
    (finSumFinEquiv.symm i)

/-- The `T`-branch occurrence-local gadget edge. -/
noncomputable def occTEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (c : BCoin (sE S)) (j : Fin 3) :
    ConstraintEdge (OccGVar G) (Fin 8) where
  fst := OccGVar.ZT r c
  snd := occLocVar G r (bLoc c j)
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    bPred c (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    isBit p.2 = true ∧
    triple p.1 j = xor (sgn (psiE (occEdge G r).rel) (bLoc c j)) (bitOfVal p.2))

/-- The parity-branch occurrence-local gadget edge. -/
noncomputable def occPEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) (j : Fin 3) :
    ConstraintEdge (OccGVar G) (Fin 8) where
  fst := OccGVar.ZP r (i, f)
  snd :=
    if j = 0 then occLocVar G r f
    else if j = 1 then occLocVar G r (addBasis i f)
    else occXVar G r i
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    parityPred (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    (if j = 0 then
        isBit p.2 = true ∧
          triple p.1 j = xor (sgn (psiE (occEdge G r).rel) f) (bitOfVal p.2)
      else if j = 1 then
        isBit p.2 = true ∧
          triple p.1 j =
            xor (sgn (psiE (occEdge G r).rel) (addBasis i f)) (bitOfVal p.2)
      else
        triple p.1 j = bitOfVal p.2))

/-- The occurrence-local satisfiability-witness edge. -/
noncomputable def occWEdge [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    ConstraintEdge (OccGVar G) (Fin 8) where
  fst := OccGVar.X (occEdge G r).fst
    ⟨0, by have := Fintype.card_pos (α := S); unfold nS; omega⟩
  snd := OccGVar.X (occEdge G r).fst
    ⟨0, by have := Fintype.card_pos (α := S); unfold nS; omega⟩
  rel := if (occEdge G r).rel.Nonempty then Finset.univ else ∅

/-- All `T`-branch edges for one occurrence-local gadget. -/
noncomputable def occTEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccGVar G) (Fin 8)) :=
  (Finset.univ : Finset (BCoin (sE S) × Fin 3)).val.map
    (fun cj => occTEdge G r cj.1 cj.2)

/-- All parity-branch edges for one occurrence-local gadget. -/
noncomputable def occPEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccGVar G) (Fin 8)) :=
  (Finset.univ : Finset ((Fin (sE S) × LongCodeInput (sE S)) × Fin 3)).val.map
    (fun pj => occPEdge G r pj.1.1 pj.1.2 pj.2)

/-- The occurrence-local long-code gadget graph for the edge occurrence `r`: its `T`-branch,
parity-branch and witness edges. -/
noncomputable def occGadgetGraph [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    ConstraintGraph (OccGVar G) (Fin 8) where
  edges := occTEdges G r + occPEdges G r + {occWEdge G r}

/-! ## Local transport to the global §7 gadget -/

/-- Decode a source assignment from the occurrence-local `X` variables. -/
noncomputable def occDecodeVal [Nonempty S] (G : ConstraintGraph V S)
    (τ : Assignment (OccGVar G) (Fin 8)) : Assignment V S :=
  fun w => dec (fun i => bitOfVal (τ (OccGVar.X w i)))

/-- For one occurrence `r`, view an occurrence-local proof as a global §7 gadget
proof for the single labelled edge `occEdge G r`.  Variables for unrelated
global edge labels are assigned an arbitrary value and are never read by that
single gadget. -/
noncomputable def globalAssignOfOcc [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G)
    (τ : Assignment (OccGVar G) (Fin 8)) : Assignment (GVar V S) (Fin 8)
  | GVar.X w i => τ (OccGVar.X w i)
  | GVar.L e f => if e = occEdge G r then τ (OccGVar.L r f) else 0
  | GVar.ZT e c => if e = occEdge G r then τ (OccGVar.ZT r c) else 0
  | GVar.ZP e p => if e = occEdge G r then τ (OccGVar.ZP r p) else 0

/-- The occurrence-local completeness lift of a source assignment `σ`: the encodings of `σ`
on the `X` variables and, in every occurrence gadget, the encodings and answers of the honest
lift `liftAssign`. -/
noncomputable def occLiftAssign [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) : Assignment (OccGVar G) (Fin 8)
  | OccGVar.X w i => if enc (σ w) i then 7 else 0
  | OccGVar.L r f => if Acode (sigmaHonest (occEdge G r) σ) f then 7 else 0
  | OccGVar.ZT r c => packTriple (fun k => Acode (sigmaHonest (occEdge G r) σ) (bLoc c k))
  | OccGVar.ZP r p =>
      packTriple (fun k =>
        if k = 0 then Acode (sigmaHonest (occEdge G r) σ) p.2
        else if k = 1 then Acode (sigmaHonest (occEdge G r) σ) (addBasis p.1 p.2)
        else sigmaHonest (occEdge G r) σ p.1)

omit [Fintype V] in
@[simp]
theorem globalAssignOfOcc_occLift_X [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (w : V) (i : Fin (nS S)) :
    globalAssignOfOcc G r (occLiftAssign G σ) (GVar.X w i) =
      liftAssign σ (GVar.X w i) := by
  rfl

omit [Fintype V] in
@[simp]
theorem globalAssignOfOcc_occLift_L [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (f : LongCodeInput (sE S)) :
    globalAssignOfOcc G r (occLiftAssign G σ) (GVar.L (occEdge G r) f) =
      liftAssign σ (GVar.L (occEdge G r) f) := by
  simp [globalAssignOfOcc, occLiftAssign, liftAssign]

omit [Fintype V] in
@[simp]
theorem globalAssignOfOcc_occLift_ZT [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (c : BCoin (sE S)) :
    globalAssignOfOcc G r (occLiftAssign G σ) (GVar.ZT (occEdge G r) c) =
      liftAssign σ (GVar.ZT (occEdge G r) c) := by
  simp [globalAssignOfOcc, occLiftAssign, liftAssign]

omit [Fintype V] in
@[simp]
theorem globalAssignOfOcc_occLift_ZP [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (p : Fin (sE S) × LongCodeInput (sE S)) :
    globalAssignOfOcc G r (occLiftAssign G σ) (GVar.ZP (occEdge G r) p) =
      liftAssign σ (GVar.ZP (occEdge G r) p) := by
  simp [globalAssignOfOcc, occLiftAssign, liftAssign]

omit [Fintype V] in
/-- The global single-edge view decodes the same source assignment as the
occurrence-local proof. -/
theorem decodeVal_globalAssignOfOcc [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G)
    (τ : Assignment (OccGVar G) (Fin 8)) :
    decodeVal (globalAssignOfOcc G r τ) = occDecodeVal G τ := by
  rfl

omit [Fintype V] in
/-- Satisfaction of a transported `T`-branch edge is exactly satisfaction of the
corresponding occurrence-local `T` edge. -/
theorem satisfies_tEdge_globalAssignOfOcc_iff [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8))
    (c : BCoin (sE S)) (j : Fin 3) :
    SatisfiesEdge (globalAssignOfOcc G r τ) (tEdge (occEdge G r) c j) ↔
      SatisfiesEdge τ (occTEdge G r c j) := by
  simp [SatisfiesEdge, globalAssignOfOcc, tEdge, occTEdge, locVar, occLocVar]

omit [Fintype V] in
/-- Satisfaction of a transported parity-branch edge is exactly satisfaction of
the corresponding occurrence-local parity edge. -/
theorem satisfies_pEdge_globalAssignOfOcc_iff [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8))
    (i : Fin (sE S)) (f : LongCodeInput (sE S)) (j : Fin 3) :
    SatisfiesEdge (globalAssignOfOcc G r τ) (pEdge (occEdge G r) i f j) ↔
      SatisfiesEdge τ (occPEdge G r i f j) := by
  fin_cases j
  · simp [SatisfiesEdge, globalAssignOfOcc, pEdge, occPEdge, locVar, occLocVar]
  · simp [SatisfiesEdge, globalAssignOfOcc, pEdge, occPEdge, locVar, occLocVar]
  · rcases h : finSumFinEquiv.symm i with k | k <;>
      simp [SatisfiesEdge, globalAssignOfOcc, pEdge, occPEdge, xVar, occXVar, h]

omit [Fintype V] in
/-- Satisfaction of the transported witness edge is exactly satisfaction of the
occurrence-local witness edge. -/
theorem satisfies_wEdge_globalAssignOfOcc_iff [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8)) :
    SatisfiesEdge (globalAssignOfOcc G r τ) (wEdge (occEdge G r)) ↔
      SatisfiesEdge τ (occWEdge G r) := by
  simp [SatisfiesEdge, globalAssignOfOcc, wEdge, occWEdge]

omit [Fintype V] in
/-- Each occurrence-local `T`-branch edge is satisfied by the honest lift when
the source assignment satisfies the selected occurrence edge. -/
theorem occTEdge_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occEdge G r)) (c : BCoin (sE S)) (j : Fin 3) :
    SatisfiesEdge (occLiftAssign G σ) (occTEdge G r c j) := by
  rw [← satisfies_tEdge_globalAssignOfOcc_iff]
  simpa [SatisfiesEdge, globalAssignOfOcc, occLiftAssign, liftAssign, tEdge, locVar] using
    tEdge_sat_lift (occEdge G r) σ hsat c j

omit [Fintype V] in
/-- Each occurrence-local parity-branch edge is satisfied by the honest lift when
the source assignment satisfies the selected occurrence edge. -/
theorem occPEdge_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occEdge G r)) (i : Fin (sE S))
    (f : LongCodeInput (sE S)) (j : Fin 3) :
    SatisfiesEdge (occLiftAssign G σ) (occPEdge G r i f j) := by
  rw [← satisfies_pEdge_globalAssignOfOcc_iff]
  fin_cases j
  · simpa [SatisfiesEdge, globalAssignOfOcc, occLiftAssign, liftAssign, pEdge, locVar] using
      pEdge_sat_lift (occEdge G r) σ hsat i f 0
  · simpa [SatisfiesEdge, globalAssignOfOcc, occLiftAssign, liftAssign, pEdge, locVar] using
      pEdge_sat_lift (occEdge G r) σ hsat i f 1
  · rcases h : finSumFinEquiv.symm i with k | k <;>
      simpa [SatisfiesEdge, globalAssignOfOcc, occLiftAssign, liftAssign, pEdge, xVar, h] using
        pEdge_sat_lift (occEdge G r) σ hsat i f 2

omit [Fintype V] in
/-- The occurrence-local witness edge is satisfied by the honest lift when the
source assignment satisfies the selected occurrence edge. -/
theorem occWEdge_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occEdge G r)) :
    SatisfiesEdge (occLiftAssign G σ) (occWEdge G r) := by
  rw [← satisfies_wEdge_globalAssignOfOcc_iff]
  simpa [SatisfiesEdge, globalAssignOfOcc, occLiftAssign, liftAssign, wEdge] using
    wEdge_sat_lift (occEdge G r) σ hsat

omit [Fintype V] in
/-- The honest lift satisfies the whole occurrence-local gadget whenever the
source assignment satisfies the selected occurrence edge. -/
theorem occGadgetGraph_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occEdge G r)) :
    (occGadgetGraph G r).Satisfies (occLiftAssign G σ) := by
  intro e he
  simp only [occGadgetGraph, Multiset.mem_add] at he
  rcases he with (he | he) | he
  · rw [occTEdges, Multiset.mem_map] at he
    obtain ⟨⟨c, j⟩, _, rfl⟩ := he
    exact occTEdge_sat_lift G σ r hsat c j
  · rw [occPEdges, Multiset.mem_map] at he
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := he
    exact occPEdge_sat_lift G σ r hsat i f j
  · rw [Multiset.mem_singleton] at he
    subst he
    exact occWEdge_sat_lift G σ r hsat

omit [Fintype V] in
/-- The transported and occurrence-local `T` branches have the same number of
unsatisfied edges. -/
theorem occTEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8)) :
    ((occTEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((tEdges (occEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalAssignOfOcc G r τ) e)).card := by
  rw [← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  unfold occTEdges tEdges
  rw [Multiset.countP_map, Multiset.countP_map]
  simp [satisfies_tEdge_globalAssignOfOcc_iff]

omit [Fintype V] in
/-- The transported and occurrence-local parity branches have the same number of
unsatisfied edges. -/
theorem occPEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8)) :
    ((occPEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((pEdges (occEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalAssignOfOcc G r τ) e)).card := by
  rw [← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  unfold occPEdges pEdges
  rw [Multiset.countP_map, Multiset.countP_map]
  simp [satisfies_pEdge_globalAssignOfOcc_iff]

omit [Fintype V] in
/-- The transported and occurrence-local witness edge have the same unsatisfied
edge count. -/
theorem occWEdge_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8)) :
    (({occWEdge G r} : Multiset (ConstraintEdge (OccGVar G) (Fin 8))).filter
        (fun e => ¬ SatisfiesEdge τ e)).card =
      (({wEdge (occEdge G r)} : Multiset (ConstraintEdge (GVar V S) (Fin 8))).filter
        (fun e => ¬ SatisfiesEdge (globalAssignOfOcc G r τ) e)).card := by
  by_cases h : SatisfiesEdge τ (occWEdge G r)
  · have hg : SatisfiesEdge (globalAssignOfOcc G r τ) (wEdge (occEdge G r)) :=
      (satisfies_wEdge_globalAssignOfOcc_iff G r τ).2 h
    rw [Multiset.filter_singleton, Multiset.filter_singleton]
    simp [h, hg]
  · have hg : ¬ SatisfiesEdge (globalAssignOfOcc G r τ) (wEdge (occEdge G r)) := by
      intro hg
      exact h ((satisfies_wEdge_globalAssignOfOcc_iff G r τ).1 hg)
    rw [Multiset.filter_singleton, Multiset.filter_singleton]
    simp [h, hg]

omit [Fintype V] in
/-- The occurrence-local gadget and the corresponding global §7 gadget have the
same unsatisfied-edge count under the translated local proof. -/
theorem occGadgetGraph_unsatCount_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccGVar G) (Fin 8)) :
    (occGadgetGraph G r).unsatCount τ =
      (gadgetGraph (occEdge G r)).unsatCount (globalAssignOfOcc G r τ) := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges occGadgetGraph gadgetGraph
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
    Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_add]
  rw [occTEdges_unsatCard_eq_global, occPEdges_unsatCard_eq_global,
    occWEdge_unsatCard_eq_global]

omit [Fintype V] in
/-- Occurrence-local form of the §7 per-gadget rejection bound `gadget_reject_lb`: under the
Appendix-B soundness hypothesis `hsound`, if the decoded assignment `occDecodeVal G τ`
violates the edge at occurrence `r`, then at least `betaS c · gadgetEdgesCount` edges of that
occurrence gadget are violated by `τ`.  It is `gadget_reject_lb` applied to the
single-occurrence global view `globalAssignOfOcc`. -/
theorem occGadget_reject_lb [Nonempty S] {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool)
      (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A)
    (G : ConstraintGraph V S) (τ : Assignment (OccGVar G) (Fin 8))
    (r : ConstraintGraph.MultisetPowering.Occ G)
    (hfail : ¬ SatisfiesEdge (occDecodeVal G τ) (occEdge G r)) :
    betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ) ≤
      ((occGadgetGraph G r).unsatCount τ : ℝ) := by
  have hfailGlobal :
      ¬ SatisfiesEdge (decodeVal (globalAssignOfOcc G r τ)) (occEdge G r) := by
    rwa [decodeVal_globalAssignOfOcc]
  rw [occGadgetGraph_unsatCount_eq_global]
  exact gadget_reject_lb hsound (globalAssignOfOcc G r τ) (occEdge G r) hfailGlobal

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- The `{0,1}` unsatisfied-edge indicator summed over the edge occurrences of `G`
is the source graph's unsatisfied-edge count. -/
theorem occ_sum_unsat_indicator (G : ConstraintGraph V S) (σ : Assignment V S) :
    (Multiset.map
      (fun r : ConstraintGraph.MultisetPowering.Occ G =>
        if ¬ SatisfiesEdge σ (occEdge G r) then (1 : ℝ) else 0)
      (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val).sum =
      (G.unsatCount σ : ℝ) := by
  classical
  rw [← Finset.sum_eq_multiset_sum]
  have hsum :
      (∑ r : ConstraintGraph.MultisetPowering.Occ G,
        if ¬ SatisfiesEdge σ (occEdge G r) then (1 : ℝ) else 0) =
        ((Finset.univ.filter
          (fun r : ConstraintGraph.MultisetPowering.Occ G =>
            ¬ SatisfiesEdge σ (occEdge G r))).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [hsum]
  have hcard :
      (Finset.univ.filter
          (fun r : ConstraintGraph.MultisetPowering.Occ G =>
            ¬ SatisfiesEdge σ (occEdge G r))).card =
        G.unsatCount σ := by
    rw [← Fintype.card_subtype]
    rw [ConstraintGraph.MultisetPowering.card_occ_subtype G
      (fun e : ConstraintEdge V S => ¬ SatisfiesEdge σ e)]
    rfl
  rw [hcard]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The `T` branch has exactly `3 * |BCoin|` edges. -/
theorem occTEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occTEdges G r) = 3 * Fintype.card (BCoin (sE S)) := by
  rw [occTEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The parity branch has exactly `3 * (sE * |LongCodeInput|)` edges. -/
theorem occPEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occPEdges G r) =
      3 * (Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))) := by
  rw [occPEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod,
    show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Every occurrence-local gadget has the same edge count as the global gadget. -/
theorem occGadgetGraph_numEdges [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    (occGadgetGraph G r).numEdges = gadgetEdgesCount (S := S) := by
  unfold ConstraintGraph.numEdges occGadgetGraph gadgetEdgesCount
  rw [Multiset.card_add, Multiset.card_add, occTEdges_card, occPEdges_card,
    Multiset.card_singleton]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Edge-cardinality form of `occGadgetGraph_numEdges`, for unfolded multiset
bind counts. -/
theorem occGadgetGraph_edges_card [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    (occGadgetGraph G r).edges.card = gadgetEdgesCount (S := S) := by
  change (occGadgetGraph G r).numEdges = gadgetEdgesCount (S := S)
  exact occGadgetGraph_numEdges G r

/-- The occurrence-local long-code composition of `G`: the union of the gadgets
`occGadgetGraph G r` over all edge occurrences `r` of `G`. -/
noncomputable def occLongCodeCompose [Nonempty S] (G : ConstraintGraph V S) :
    ConstraintGraph (OccGVar G) (Fin 8) where
  edges :=
    (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val.bind
      fun r => (occGadgetGraph G r).edges

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Exact edge count for occurrence-local long-code composition. -/
theorem occLongCodeCompose_numEdges [Nonempty S] (G : ConstraintGraph V S) :
    (occLongCodeCompose G).numEdges = G.numEdges * gadgetEdgesCount (S := S) := by
  unfold occLongCodeCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  simp [occGadgetGraph_edges_card, ConstraintGraph.numEdges]

omit [DecidableEq V] [DecidableEq S] in
/-- Occurrence-local long-code composition has size linear in the graph being
composed, with a factor depending only on the current alphabet. -/
theorem occLongCodeCompose_size_le_factor [Nonempty S] (G : ConstraintGraph V S) :
    (occLongCodeCompose G).size ≤
      (occGVarVertexFactor S + gadgetEdgesCount (S := S)) * G.size := by
  have hV := card_occGVar_le_factor_mul_size G
  have hE : G.numEdges ≤ G.size := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    omega
  unfold ConstraintGraph.size
  change Fintype.card (OccGVar G) + (occLongCodeCompose G).numEdges ≤
    (occGVarVertexFactor S + gadgetEdgesCount (S := S)) *
      (Fintype.card V + G.numEdges)
  rw [occLongCodeCompose_numEdges]
  calc
    Fintype.card (OccGVar G) + G.numEdges * gadgetEdgesCount (S := S)
        ≤ occGVarVertexFactor S * G.size + G.size * gadgetEdgesCount (S := S) :=
          Nat.add_le_add hV (Nat.mul_le_mul_right (gadgetEdgesCount (S := S)) hE)
    _ = (occGVarVertexFactor S + gadgetEdgesCount (S := S)) * G.size := by
        ring

omit [Fintype V] in
/-- The honest occurrence-local lift satisfies the full occurrence-local
composition whenever the source assignment satisfies `G`. -/
theorem occLongCodeCompose_satisfies_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (hσ : G.Satisfies σ) :
    (occLongCodeCompose G).Satisfies (occLiftAssign G σ) := by
  intro e he
  unfold occLongCodeCompose at he
  rw [Multiset.mem_bind] at he
  obtain ⟨r, _, her⟩ := he
  exact occGadgetGraph_sat_lift G σ r
    (hσ (occEdge G r) (ConstraintGraph.MultisetPowering.occAt_mem_edges G r)) e her

/-- Occurrence-local long-code composition preserves satisfiability. -/
theorem occLongCodeCompose_completeness [Nonempty S] (G : ConstraintGraph V S)
    (hG : G.UNSAT = 0) :
    (occLongCodeCompose G).UNSAT = 0 := by
  rw [UNSAT_eq_zero_iff_satisfiable] at hG ⊢
  obtain ⟨σ, hσ⟩ := hG
  exact ⟨occLiftAssign G σ, occLongCodeCompose_satisfies_lift G σ hσ⟩

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The unsatisfied-edge count of occurrence-local composition is the sum of the
unsatisfied counts of its occurrence gadgets. -/
theorem occLongCodeCompose_unsatCount_eq_sum [Nonempty S] (G : ConstraintGraph V S)
    (τ : Assignment (OccGVar G) (Fin 8)) :
    ((occLongCodeCompose G).unsatCount τ : ℝ) =
      (Multiset.map
        (fun r : ConstraintGraph.MultisetPowering.Occ G =>
          ((occGadgetGraph G r).unsatCount τ : ℝ))
        (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val).sum := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges occLongCodeCompose
  rw [Multiset.filter_bind, Multiset.card_bind, Nat.cast_multiset_sum, Multiset.map_map]
  rfl

omit [Fintype V] in
/-- Count-level soundness: under the Appendix-B soundness hypothesis `hsound`,
`betaS c · gadgetEdgesCount · unsatCount_G (occDecodeVal G τ)` is at most the number of edges
of the composition violated by `τ`.  It sums `occGadget_reject_lb` over the edge
occurrences. -/
theorem occLongCodeCompose_unsatCount_lb_of_reject [Nonempty S] {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool)
      (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A)
    (G : ConstraintGraph V S) (τ : Assignment (OccGVar G) (Fin 8)) :
    betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ) *
        ((G.unsatCount (occDecodeVal G τ) : ℝ)) ≤
      ((occLongCodeCompose G).unsatCount τ : ℝ) := by
  classical
  rw [occLongCodeCompose_unsatCount_eq_sum]
  have hsum :
      betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ) *
          ((G.unsatCount (occDecodeVal G τ) : ℝ)) =
        (Multiset.map
          (fun r : ConstraintGraph.MultisetPowering.Occ G =>
            betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ) *
              (if ¬ SatisfiesEdge (occDecodeVal G τ) (occEdge G r) then (1 : ℝ) else 0))
          (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val).sum := by
    rw [show (fun r : ConstraintGraph.MultisetPowering.Occ G =>
        betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ) *
          (if ¬ SatisfiesEdge (occDecodeVal G τ) (occEdge G r) then (1 : ℝ) else 0)) =
      (fun r : ConstraintGraph.MultisetPowering.Occ G =>
        (betaS (S := S) c * (gadgetEdgesCount (S := S) : ℝ)) *
          (if ¬ SatisfiesEdge (occDecodeVal G τ) (occEdge G r) then (1 : ℝ) else 0)) from by
        funext r
        ring]
    rw [Multiset.sum_map_mul_left, occ_sum_unsat_indicator]
  rw [hsum]
  exact Multiset.sum_map_le_sum_map _ _ (fun r _ => by
    by_cases hfail : ¬ SatisfiesEdge (occDecodeVal G τ) (occEdge G r)
    · rw [ite_eq_left hfail, mul_one]
      exact occGadget_reject_lb hsound G τ r hfail
    · rw [ite_eq_right hfail, mul_zero]
      exact_mod_cast Nat.zero_le ((occGadgetGraph G r).unsatCount τ))

omit [Fintype V] in
/-- Fraction-level soundness: under `hsound` and `0 < G.numEdges`, the fraction of edges of
the composition violated by `τ` is at least `betaS c` times the fraction of edges of `G`
violated by `occDecodeVal G τ`. -/
theorem occLongCodeCompose_unsatFracOn_lb_of_reject [Nonempty S] {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool)
      (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A)
    (G : ConstraintGraph V S) (τ : Assignment (OccGVar G) (Fin 8))
    (hG : 0 < G.numEdges) :
    betaS (S := S) c * G.unsatFracOn (occDecodeVal G τ) ≤
      (occLongCodeCompose G).unsatFracOn τ := by
  classical
  have hden :
      ((occLongCodeCompose G).numEdges : ℝ) =
        (gadgetEdgesCount (S := S) : ℝ) * (G.numEdges : ℝ) := by
    rw [occLongCodeCompose_numEdges]
    push_cast
    ring
  have hgpos : (0 : ℝ) < (gadgetEdgesCount (S := S) : ℝ) := by
    exact_mod_cast gadgetEdgesCount_pos (S := S)
  have hGpos : (0 : ℝ) < (G.numEdges : ℝ) := by
    exact_mod_cast hG
  unfold ConstraintGraph.unsatFracOn
  rw [hden]
  rw [← mul_div_assoc, div_le_div_iff₀ hGpos (by positivity)]
  have hcount := occLongCodeCompose_unsatCount_lb_of_reject hsound G τ
  have hne : (0 : ℝ) ≤ (G.numEdges : ℝ) := le_of_lt hGpos
  nlinarith [hcount, hne, hgpos.le, mul_nonneg hgpos.le hne]

/-- `UNSAT`-level soundness: for `0 < c` and the Appendix-B soundness hypothesis `hsound`,
`betaS c · UNSAT G ≤ UNSAT (occLongCodeCompose G)`. -/
theorem occLongCodeCompose_unsat_lb_of_reject [Nonempty S] {c : ℝ} (hc : 0 < c)
    (hsound : ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool)
      (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A)
    (G : ConstraintGraph V S) :
    betaS (S := S) c * G.UNSAT ≤ (occLongCodeCompose G).UNSAT := by
  classical
  by_cases hG : 0 < G.numEdges
  · obtain ⟨τ, hτ⟩ := (occLongCodeCompose G).exists_unsatFracOn_eq_UNSAT
    have hstep := occLongCodeCompose_unsatFracOn_lb_of_reject hsound G τ hG
    rw [hτ] at hstep
    have hUG : G.UNSAT ≤ G.unsatFracOn (occDecodeVal G τ) := G.UNSAT_le _
    have hβ : 0 < betaS (S := S) c := betaS_pos (S := S) hc
    calc betaS (S := S) c * G.UNSAT
        ≤ betaS (S := S) c * G.unsatFracOn (occDecodeVal G τ) :=
          mul_le_mul_of_nonneg_left hUG hβ.le
      _ ≤ (occLongCodeCompose G).UNSAT := hstep
  · replace hG := Nat.not_lt.mp hG
    have hG0 : G.numEdges = 0 := Nat.le_zero.mp hG
    have hUG0 : G.UNSAT = 0 := by
      rw [UNSAT_eq_zero_iff_satisfiable]
      refine ⟨Classical.arbitrary _, ?_⟩
      intro e he
      have hz : G.edges = 0 := by
        have : Multiset.card G.edges = 0 := hG0
        exact Multiset.card_eq_zero.mp this
      rw [hz] at he
      exact absurd he (Multiset.notMem_zero e)
    rw [hUG0, mul_zero]
    exact (occLongCodeCompose G).UNSAT_nonneg

/-- `UNSAT`-level soundness with the Appendix-B constant obtained from the
Friedgut–Kalai–Naor theorem: the factor is the `beta` of
`concreteLongCodeAssignmentTester`. -/
theorem occLongCodeCompose_concrete_unsat_lb [Nonempty S] (G : ConstraintGraph V S) :
    (concreteLongCodeAssignmentTester (V := V) (S := S)).beta * G.UNSAT ≤
      (occLongCodeCompose G).UNSAT := by
  let c := appendixBStrongSoundnessConstant fkn_FirstTwoLevels
  have hc : 0 < c := appendixBStrongSoundnessConstant_pos fkn_FirstTwoLevels
  have hsound :
      ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool)
      (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A :=
    concrete_modifiedReject_lb_full_explicit (s := sE S) fkn_FirstTwoLevels
  change betaS (S := S) c * G.UNSAT ≤ (occLongCodeCompose G).UNSAT
  exact occLongCodeCompose_unsat_lb_of_reject hc hsound G

end LongCode
end
end PCP.Dinur
