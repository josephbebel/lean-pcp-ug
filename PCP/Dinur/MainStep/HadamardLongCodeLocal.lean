import PCP.Dinur.Powering.Multiset
import PCP.Dinur.LongCode.Hadamard.BalancedGadget

/-!
# Occurrence-local Hadamard-source long-code composition

`PCP.Dinur.MainStep.LongCodeLocal` gives an occurrence-local long-code composition (the
composition step, Lemma 1.8, of Dinur, *The PCP theorem by gap amplification*) for the
one-hot source block: the graph `G` is replaced by one §7 gadget per edge occurrence
`r : Occ G` of the edge multiset, with gadget variables indexed by occurrences rather than by
all possible edge labels, so the composed graph has size linear in `G`.  Its rejection factor
is the alphabet-dependent `betaS`.

This module gives the same occurrence-local construction with shared Hadamard source
coordinates and the balanced gadget of `PCP.Dinur.LongCode.Hadamard.BalancedGadget`, whose
rejection factor `hadBalancedBeta c` does not depend on the alphabet:

* the variable type `OccHadGVar G`, its cardinality and the composed graph
  `occHadLongCodeCompose G`, with edge count `G.numEdges · hadBalancedGadgetEdgesCount S` and
  linear size bound `occHadLongCodeCompose_size_le_factor`;
* completeness `occHadLongCodeCompose_completeness`;
* the transport of each occurrence gadget to the single-edge gadget of `HadGVar`
  (`globalHadAssignOfOcc`), which gives the per-gadget rejection bound, and its sum over
  occurrences: `occHadLongCodeCompose_unsat_lb_of_reject`
  (`hadBalancedBeta c · UNSAT G ≤ UNSAT (occHadLongCodeCompose G)`), and its instance
  `occHadLongCodeCompose_concrete_unsat_lb` with the Friedgut–Kalai–Naor-derived constant.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Occurrence-local Hadamard-source variables -/

/-- Occurrence-local Hadamard-source gadget variables for a source graph `G`. -/
inductive OccHadGVar (G : ConstraintGraph V S) where
  /-- Shared per-source-vertex Hadamard-coordinate bits. -/
  | X : V → HadCoord S → OccHadGVar G
  /-- Per-edge-occurrence long-code positions. -/
  | L : ConstraintGraph.MultisetPowering.Occ G → LongCodeInput (sHadE S) → OccHadGVar G
  /-- Per-edge-occurrence `T`-branch answer variables. -/
  | ZT : ConstraintGraph.MultisetPowering.Occ G → BCoin (sHadE S) → OccHadGVar G
  /-- Per-edge-occurrence parity-branch answer variables. -/
  | ZP :
      ConstraintGraph.MultisetPowering.Occ G →
        (Fin (sHadE S) × LongCodeInput (sHadE S)) → OccHadGVar G

/-- A sum of products of finite types equivalent to `OccHadGVar G`, used for its finite
instances and cardinality bounds. -/
abbrev OccHadGVarModel (G : ConstraintGraph V S) :=
  (V × HadCoord S) ⊕
  ((ConstraintGraph.MultisetPowering.Occ G × LongCodeInput (sHadE S)) ⊕
  ((ConstraintGraph.MultisetPowering.Occ G × BCoin (sHadE S)) ⊕
   (ConstraintGraph.MultisetPowering.Occ G ×
      (Fin (sHadE S) × LongCodeInput (sHadE S)))))

/-- The equivalence `OccHadGVar G ≃ OccHadGVarModel G`. -/
def occHadGVarEquiv (G : ConstraintGraph V S) :
    OccHadGVar G ≃ OccHadGVarModel G where
  toFun
    | .X w q => Sum.inl (w, q)
    | .L r f => Sum.inr (Sum.inl (r, f))
    | .ZT r c => Sum.inr (Sum.inr (Sum.inl (r, c)))
    | .ZP r p => Sum.inr (Sum.inr (Sum.inr (r, p)))
  invFun
    | Sum.inl (w, q) => .X w q
    | Sum.inr (Sum.inl (r, f)) => .L r f
    | Sum.inr (Sum.inr (Sum.inl (r, c))) => .ZT r c
    | Sum.inr (Sum.inr (Sum.inr (r, p))) => .ZP r p
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

noncomputable instance (G : ConstraintGraph V S) : DecidableEq (OccHadGVarModel G) :=
  Classical.decEq _

noncomputable instance (G : ConstraintGraph V S) : DecidableEq (OccHadGVar G) :=
  (occHadGVarEquiv G).decidableEq

noncomputable instance (G : ConstraintGraph V S) : Fintype (OccHadGVar G) :=
  Fintype.ofEquiv _ (occHadGVarEquiv G).symm

/-- The number of `X` variables per source vertex plus the number of `L`, `ZT` and `ZP`
variables per edge occurrence in the occurrence-local Hadamard-source gadget.  It depends
only on `S`; `card_occHadGVar_le_factor_mul_size` bounds `|OccHadGVar G|` by this factor
times `G.size`. -/
def occHadGVarVertexFactor (S : Type*) [Fintype S] [DecidableEq S] : ℕ :=
  Fintype.card (HadCoord S) +
    Fintype.card (LongCodeInput (sHadE S)) +
    Fintype.card (BCoin (sHadE S)) +
    Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The occurrence index type has one element per edge occurrence of `G`. -/
theorem card_occ_had (G : ConstraintGraph V S) :
    Fintype.card (ConstraintGraph.MultisetPowering.Occ G) = G.numEdges := by
  unfold ConstraintGraph.MultisetPowering.Occ
  rw [Fintype.card_fin, ConstraintGraph.MultisetPowering.occList_length]

omit [DecidableEq V] in
/-- Exact cardinality of occurrence-local Hadamard-source long-code variables. -/
theorem card_occHadGVar_eq (G : ConstraintGraph V S) :
    Fintype.card (OccHadGVar G) =
      Fintype.card V * Fintype.card (HadCoord S) +
        G.numEdges *
          (Fintype.card (LongCodeInput (sHadE S)) +
            Fintype.card (BCoin (sHadE S)) +
            Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) := by
  rw [show Fintype.card (OccHadGVar G) = Fintype.card (OccHadGVarModel G) from
    Fintype.card_congr (occHadGVarEquiv G)]
  simp [OccHadGVarModel, Fintype.card_sum, Fintype.card_prod]
  ring

omit [DecidableEq V] in
/-- The occurrence-local Hadamard-source variable set is linear in the current
graph size, with a factor depending only on the current alphabet. -/
theorem card_occHadGVar_le_factor_mul_size (G : ConstraintGraph V S) :
    Fintype.card (OccHadGVar G) ≤ occHadGVarVertexFactor S * G.size := by
  have hV : Fintype.card V ≤ G.size := by
    unfold ConstraintGraph.size
    omega
  have hE : G.numEdges ≤ G.size := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    omega
  rw [card_occHadGVar_eq, occHadGVarVertexFactor]
  calc
    Fintype.card V * Fintype.card (HadCoord S) +
        G.numEdges *
          (Fintype.card (LongCodeInput (sHadE S)) +
            Fintype.card (BCoin (sHadE S)) +
            Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S)))
        ≤ G.size * Fintype.card (HadCoord S) +
          G.size *
            (Fintype.card (LongCodeInput (sHadE S)) +
              Fintype.card (BCoin (sHadE S)) +
              Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) :=
          Nat.add_le_add
            (Nat.mul_le_mul_right (Fintype.card (HadCoord S)) hV)
            (Nat.mul_le_mul_right
              (Fintype.card (LongCodeInput (sHadE S)) +
                Fintype.card (BCoin (sHadE S)) +
                Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) hE)
    _ = (Fintype.card (HadCoord S) +
            Fintype.card (LongCodeInput (sHadE S)) +
            Fintype.card (BCoin (sHadE S)) +
            Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) *
          G.size := by
          ring

/-! ## Occurrence-local Hadamard-source gadget graph -/

/-- The source edge at occurrence `r` of `G`. -/
noncomputable abbrev occHadEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) : ConstraintEdge V S :=
  ConstraintGraph.MultisetPowering.occAt G r

/-- The occurrence-local representative long-code vertex for Hadamard-source
location `g`. -/
noncomputable def occHadLocVar (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (g : LongCodeInput (sHadE S)) :
    OccHadGVar G :=
  OccHadGVar.L r (rep (hadPsiE (occHadEdge G r).rel) g)

/-- The occurrence-local shared Hadamard `X` vertex for a paired source
coordinate. -/
noncomputable def occHadXVar (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (i : Fin (sHadE S)) :
    OccHadGVar G :=
  match (hadCoordEquiv S).symm i with
  | Sum.inl q => OccHadGVar.X (occHadEdge G r).fst q
  | Sum.inr q => OccHadGVar.X (occHadEdge G r).snd q

/-- The `T`-branch occurrence-local Hadamard-source gadget edge. -/
noncomputable def occHadTEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (c : BCoin (sHadE S)) (j : Fin 3) :
    ConstraintEdge (OccHadGVar G) (Fin 8) where
  fst := OccHadGVar.ZT r c
  snd := occHadLocVar G r (bLoc c j)
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    bPred c (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    isBit p.2 = true ∧
    triple p.1 j = xor (sgn (hadPsiE (occHadEdge G r).rel) (bLoc c j)) (bitOfVal p.2))

/-- The parity-branch occurrence-local Hadamard-source gadget edge. -/
noncomputable def occHadPEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (j : Fin 3) :
    ConstraintEdge (OccHadGVar G) (Fin 8) where
  fst := OccHadGVar.ZP r (i, f)
  snd :=
    if j = 0 then occHadLocVar G r f
    else if j = 1 then occHadLocVar G r (addBasis i f)
    else occHadXVar G r i
  rel := Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
    parityPred (triple p.1 0) (triple p.1 1) (triple p.1 2) = true ∧
    (if j = 0 then
        isBit p.2 = true ∧
          triple p.1 j = xor (sgn (hadPsiE (occHadEdge G r).rel) f) (bitOfVal p.2)
      else if j = 1 then
        isBit p.2 = true ∧
          triple p.1 j =
            xor (sgn (hadPsiE (occHadEdge G r).rel) (addBasis i f)) (bitOfVal p.2)
      else
        triple p.1 j = bitOfVal p.2))

/-- The occurrence-local Hadamard-source satisfiability-witness edge. -/
noncomputable def occHadWEdge (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    ConstraintEdge (OccHadGVar G) (Fin 8) where
  fst := OccHadGVar.X (occHadEdge G r).fst (Classical.arbitrary (HadCoord S))
  snd := OccHadGVar.X (occHadEdge G r).fst (Classical.arbitrary (HadCoord S))
  rel := if (occHadEdge G r).rel.Nonempty then Finset.univ else ∅

/-- All `T`-branch edges for one occurrence-local Hadamard-source gadget. -/
noncomputable def occHadTEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccHadGVar G) (Fin 8)) :=
  (Finset.univ : Finset (BCoin (sHadE S) × Fin 3)).val.map
    (fun cj => occHadTEdge G r cj.1 cj.2)

/-- All parity-branch edges for one occurrence-local Hadamard-source gadget. -/
noncomputable def occHadPEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccHadGVar G) (Fin 8)) :=
  (Finset.univ : Finset ((Fin (sHadE S) × LongCodeInput (sHadE S)) × Fin 3)).val.map
    (fun pj => occHadPEdge G r pj.1.1 pj.1.2 pj.2)

/-- Balanced occurrence-local Hadamard-source `T`-branch edges. -/
noncomputable def occHadBalancedTEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccHadGVar G) (Fin 8)) :=
  replicateMultiset (hadBranchDenP S) (occHadTEdges G r)

/-- Balanced occurrence-local Hadamard-source parity-branch edges. -/
noncomputable def occHadBalancedPEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccHadGVar G) (Fin 8)) :=
  replicateMultiset (hadBranchDenT S) (occHadPEdges G r)

/-- Balanced occurrence-local Hadamard-source witness edges. -/
noncomputable def occHadBalancedWEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset (ConstraintEdge (OccHadGVar G) (Fin 8)) :=
  Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (occHadWEdge G r)

/-- The balanced occurrence-local Hadamard-source gadget graph for the edge occurrence
`r`: replicated `T`-branch, parity-branch and witness edges, as in
`hadBalancedGadgetGraph`. -/
noncomputable def occHadBalancedGadgetGraph (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    ConstraintGraph (OccHadGVar G) (Fin 8) where
  edges := occHadBalancedTEdges G r + occHadBalancedPEdges G r + occHadBalancedWEdges G r

omit [Fintype V] [DecidableEq V] in
/-- The local Hadamard-source `T` branch has exactly `3 * |BCoin|` edges. -/
theorem occHadTEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occHadTEdges G r) = 3 * Fintype.card (BCoin (sHadE S)) := by
  rw [occHadTEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] in
/-- The local Hadamard-source parity branch has exactly
`3 * (sHadE * |LongCodeInput|)` edges. -/
theorem occHadPEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occHadPEdges G r) =
      3 * (Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))) := by
  rw [occHadPEdges, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod,
    show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
  ring

omit [Fintype V] [DecidableEq V] in
theorem occHadBalancedTEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occHadBalancedTEdges G r) =
      3 * hadBranchDenT S * hadBranchDenP S := by
  rw [occHadBalancedTEdges, replicateMultiset_card, occHadTEdges_card]
  unfold hadBranchDenT
  ring

omit [Fintype V] [DecidableEq V] in
theorem occHadBalancedPEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occHadBalancedPEdges G r) =
      3 * hadBranchDenT S * hadBranchDenP S := by
  rw [occHadBalancedPEdges, replicateMultiset_card, occHadPEdges_card]
  unfold hadBranchDenT hadBranchDenP
  ring

omit [Fintype V] [DecidableEq V] in
theorem occHadBalancedWEdges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    Multiset.card (occHadBalancedWEdges G r) = 2 * hadBranchDenT S * hadBranchDenP S := by
  rw [occHadBalancedWEdges, Multiset.card_replicate]

omit [Fintype V] [DecidableEq V] in
/-- Every occurrence-local balanced Hadamard-source gadget has the constant
balanced edge count. -/
theorem occHadBalancedGadgetGraph_numEdges (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    (occHadBalancedGadgetGraph G r).numEdges = hadBalancedGadgetEdgesCount S := by
  unfold ConstraintGraph.numEdges occHadBalancedGadgetGraph hadBalancedGadgetEdgesCount
  rw [Multiset.card_add, Multiset.card_add, occHadBalancedTEdges_card,
    occHadBalancedPEdges_card, occHadBalancedWEdges_card]
  ring

omit [Fintype V] [DecidableEq V] in
/-- Edge-cardinality form of `occHadBalancedGadgetGraph_numEdges`, for unfolded
multiset bind counts. -/
theorem occHadBalancedGadgetGraph_edges_card (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) :
    (occHadBalancedGadgetGraph G r).edges.card = hadBalancedGadgetEdgesCount S := by
  change (occHadBalancedGadgetGraph G r).numEdges = hadBalancedGadgetEdgesCount S
  exact occHadBalancedGadgetGraph_numEdges G r

/-- The occurrence-local Hadamard-source long-code composition of `G`: the union of the
balanced gadgets `occHadBalancedGadgetGraph G r` over all edge occurrences `r` of `G`. -/
noncomputable def occHadLongCodeCompose (G : ConstraintGraph V S) :
    ConstraintGraph (OccHadGVar G) (Fin 8) where
  edges :=
    (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val.bind
      fun r => (occHadBalancedGadgetGraph G r).edges

omit [Fintype V] [DecidableEq V] in
/-- Exact edge count for occurrence-local Hadamard-source long-code
composition. -/
theorem occHadLongCodeCompose_numEdges (G : ConstraintGraph V S) :
    (occHadLongCodeCompose G).numEdges = G.numEdges * hadBalancedGadgetEdgesCount S := by
  unfold occHadLongCodeCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  simp [occHadBalancedGadgetGraph_edges_card, ConstraintGraph.numEdges]

omit [DecidableEq V] in
/-- Occurrence-local Hadamard-source long-code composition has size linear in
the graph being composed, with a factor depending only on the current alphabet. -/
theorem occHadLongCodeCompose_size_le_factor (G : ConstraintGraph V S) :
    (occHadLongCodeCompose G).size ≤
      (occHadGVarVertexFactor S + hadBalancedGadgetEdgesCount S) * G.size := by
  have hV := card_occHadGVar_le_factor_mul_size G
  have hE : G.numEdges ≤ G.size := by
    unfold ConstraintGraph.size ConstraintGraph.numEdges
    omega
  unfold ConstraintGraph.size
  change Fintype.card (OccHadGVar G) + (occHadLongCodeCompose G).numEdges ≤
    (occHadGVarVertexFactor S + hadBalancedGadgetEdgesCount S) *
      (Fintype.card V + G.numEdges)
  rw [occHadLongCodeCompose_numEdges]
  calc
    Fintype.card (OccHadGVar G) + G.numEdges * hadBalancedGadgetEdgesCount S
        ≤ occHadGVarVertexFactor S * G.size + G.size * hadBalancedGadgetEdgesCount S :=
          Nat.add_le_add hV (Nat.mul_le_mul_right (hadBalancedGadgetEdgesCount S) hE)
    _ = (occHadGVarVertexFactor S + hadBalancedGadgetEdgesCount S) * G.size := by
        ring

/-! ## Local transport to the global balanced Hadamard-source gadget -/

/-- Decode a source assignment from the occurrence-local Hadamard `X`
variables. -/
noncomputable def occHadDecodeVal [Nonempty S] (G : ConstraintGraph V S)
    (τ : Assignment (OccHadGVar G) (Fin 8)) : Assignment V S :=
  fun w => nearestHad (fun q : HadCoord S => bitOfVal (τ (OccHadGVar.X w q)))

/-- For one occurrence `r`, view an occurrence-local Hadamard proof as a global
Hadamard-source gadget proof for the single labelled edge `occHadEdge G r`.
Variables for unrelated global edge labels are assigned an arbitrary value and
are never read by that single gadget. -/
noncomputable def globalHadAssignOfOcc (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G)
    (τ : Assignment (OccHadGVar G) (Fin 8)) : Assignment (HadGVar V S) (Fin 8)
  | HadGVar.X w q => τ (OccHadGVar.X w q)
  | HadGVar.L e f => if e = occHadEdge G r then τ (OccHadGVar.L r f) else 0
  | HadGVar.ZT e c => if e = occHadEdge G r then τ (OccHadGVar.ZT r c) else 0
  | HadGVar.ZP e p => if e = occHadEdge G r then τ (OccHadGVar.ZP r p) else 0

/-- The occurrence-local completeness lift of a source assignment `σ`: Hadamard codewords
on the `X` variables and, in every occurrence gadget, the encodings and answers of the honest
lift `hadLiftAssign`. -/
noncomputable def occHadLiftAssign [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) : Assignment (OccHadGVar G) (Fin 8)
  | OccHadGVar.X w q => if hadEnc (σ w) q then 7 else 0
  | OccHadGVar.L r f => if Acode (hadSigmaHonest (occHadEdge G r) σ) f then 7 else 0
  | OccHadGVar.ZT r c => packTriple (fun k => Acode (hadSigmaHonest (occHadEdge G r) σ) (bLoc c k))
  | OccHadGVar.ZP r p =>
      packTriple (fun k =>
        if k = 0 then Acode (hadSigmaHonest (occHadEdge G r) σ) p.2
        else if k = 1 then Acode (hadSigmaHonest (occHadEdge G r) σ) (addBasis p.1 p.2)
        else hadSigmaHonest (occHadEdge G r) σ p.1)

omit [Fintype V] in
@[simp]
theorem globalHadAssignOfOcc_occHadLift_X [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (w : V) (q : HadCoord S) :
    globalHadAssignOfOcc G r (occHadLiftAssign G σ) (HadGVar.X w q) =
      hadLiftAssign σ (HadGVar.X w q) := by
  rfl

omit [Fintype V] in
@[simp]
theorem globalHadAssignOfOcc_occHadLift_L [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (f : LongCodeInput (sHadE S)) :
    globalHadAssignOfOcc G r (occHadLiftAssign G σ) (HadGVar.L (occHadEdge G r) f) =
      hadLiftAssign σ (HadGVar.L (occHadEdge G r) f) := by
  simp [globalHadAssignOfOcc, occHadLiftAssign, hadLiftAssign]

omit [Fintype V] in
@[simp]
theorem globalHadAssignOfOcc_occHadLift_ZT [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (c : BCoin (sHadE S)) :
    globalHadAssignOfOcc G r (occHadLiftAssign G σ) (HadGVar.ZT (occHadEdge G r) c) =
      hadLiftAssign σ (HadGVar.ZT (occHadEdge G r) c) := by
  simp [globalHadAssignOfOcc, occHadLiftAssign, hadLiftAssign]

omit [Fintype V] in
@[simp]
theorem globalHadAssignOfOcc_occHadLift_ZP [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (σ : Assignment V S)
    (p : Fin (sHadE S) × LongCodeInput (sHadE S)) :
    globalHadAssignOfOcc G r (occHadLiftAssign G σ) (HadGVar.ZP (occHadEdge G r) p) =
      hadLiftAssign σ (HadGVar.ZP (occHadEdge G r) p) := by
  simp [globalHadAssignOfOcc, occHadLiftAssign, hadLiftAssign]

omit [Fintype V] in
/-- The global single-edge Hadamard view decodes the same source assignment as
the occurrence-local proof. -/
theorem hadDecodeVal_globalHadAssignOfOcc [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G)
    (τ : Assignment (OccHadGVar G) (Fin 8)) :
    hadDecodeVal (globalHadAssignOfOcc G r τ) = occHadDecodeVal G τ := by
  rfl

omit [Fintype V] in
/-- Satisfaction of a transported Hadamard-source `T` edge is exactly
satisfaction of the corresponding occurrence-local `T` edge. -/
theorem satisfies_hadTEdge_globalHadAssignOfOcc_iff [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8))
    (c : BCoin (sHadE S)) (j : Fin 3) :
    SatisfiesEdge (globalHadAssignOfOcc G r τ) (hadTEdge (occHadEdge G r) c j) ↔
      SatisfiesEdge τ (occHadTEdge G r c j) := by
  simp [SatisfiesEdge, globalHadAssignOfOcc, hadTEdge, occHadTEdge, hadLocVar,
    occHadLocVar]

omit [Fintype V] in
/-- Satisfaction of a transported Hadamard-source parity edge is exactly
satisfaction of the corresponding occurrence-local parity edge. -/
theorem satisfies_hadPEdge_globalHadAssignOfOcc_iff [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8))
    (i : Fin (sHadE S)) (f : LongCodeInput (sHadE S)) (j : Fin 3) :
    SatisfiesEdge (globalHadAssignOfOcc G r τ) (hadPEdge (occHadEdge G r) i f j) ↔
      SatisfiesEdge τ (occHadPEdge G r i f j) := by
  fin_cases j
  · simp [SatisfiesEdge, globalHadAssignOfOcc, hadPEdge, occHadPEdge, hadLocVar,
      occHadLocVar]
  · simp [SatisfiesEdge, globalHadAssignOfOcc, hadPEdge, occHadPEdge, hadLocVar,
      occHadLocVar]
  · rcases h : (hadCoordEquiv S).symm i with q | q <;>
      simp [SatisfiesEdge, globalHadAssignOfOcc, hadPEdge, occHadPEdge, hadXVar,
        occHadXVar, h]

omit [Fintype V] in
/-- Satisfaction of the transported Hadamard-source witness edge is exactly
satisfaction of the occurrence-local witness edge. -/
theorem satisfies_hadWEdge_globalHadAssignOfOcc_iff [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    SatisfiesEdge (globalHadAssignOfOcc G r τ) (hadWEdge (occHadEdge G r)) ↔
      SatisfiesEdge τ (occHadWEdge G r) := by
  simp [SatisfiesEdge, globalHadAssignOfOcc, hadWEdge, occHadWEdge]

omit [Fintype V] in
/-- Each occurrence-local Hadamard-source `T` branch is satisfied by the honest
lift when the source assignment satisfies the selected occurrence edge. -/
theorem occHadTEdge_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occHadEdge G r)) (c : BCoin (sHadE S)) (j : Fin 3) :
    SatisfiesEdge (occHadLiftAssign G σ) (occHadTEdge G r c j) := by
  rw [← satisfies_hadTEdge_globalHadAssignOfOcc_iff]
  simpa [SatisfiesEdge, hadTEdge, hadLocVar] using
    hadTEdge_sat_lift (occHadEdge G r) σ hsat c j

omit [Fintype V] in
/-- Each occurrence-local Hadamard-source parity branch is satisfied by the
honest lift when the source assignment satisfies the selected occurrence edge. -/
theorem occHadPEdge_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occHadEdge G r)) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (j : Fin 3) :
    SatisfiesEdge (occHadLiftAssign G σ) (occHadPEdge G r i f j) := by
  rw [← satisfies_hadPEdge_globalHadAssignOfOcc_iff]
  fin_cases j
  · simpa [SatisfiesEdge, hadPEdge, hadLocVar] using
      hadPEdge_sat_lift (occHadEdge G r) σ hsat i f 0
  · simpa [SatisfiesEdge, hadPEdge, hadLocVar] using
      hadPEdge_sat_lift (occHadEdge G r) σ hsat i f 1
  · rcases h : (hadCoordEquiv S).symm i with q | q <;>
      simpa [SatisfiesEdge, hadPEdge, hadXVar, h] using
        hadPEdge_sat_lift (occHadEdge G r) σ hsat i f 2

omit [Fintype V] in
/-- The occurrence-local Hadamard-source witness edge is satisfied by the honest
lift when the source assignment satisfies the selected occurrence edge. -/
theorem occHadWEdge_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occHadEdge G r)) :
    SatisfiesEdge (occHadLiftAssign G σ) (occHadWEdge G r) := by
  rw [← satisfies_hadWEdge_globalHadAssignOfOcc_iff]
  simpa [SatisfiesEdge, hadWEdge] using
    hadWEdge_sat_lift (occHadEdge G r) σ hsat

omit [Fintype V] in
/-- The honest occurrence-local lift satisfies the whole balanced Hadamard
gadget whenever the source assignment satisfies the selected occurrence edge. -/
theorem occHadBalancedGadgetGraph_sat_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (hsat : SatisfiesEdge σ (occHadEdge G r)) :
    (occHadBalancedGadgetGraph G r).Satisfies (occHadLiftAssign G σ) := by
  intro e he
  simp only [occHadBalancedGadgetGraph, Multiset.mem_add] at he
  rcases he with (he | he) | he
  · rw [occHadBalancedTEdges] at he
    have hbase : e ∈ occHadTEdges G r := mem_of_mem_replicateMultiset he
    rw [occHadTEdges, Multiset.mem_map] at hbase
    obtain ⟨⟨c, j⟩, _, rfl⟩ := hbase
    exact occHadTEdge_sat_lift G σ r hsat c j
  · rw [occHadBalancedPEdges] at he
    have hbase : e ∈ occHadPEdges G r := mem_of_mem_replicateMultiset he
    rw [occHadPEdges, Multiset.mem_map] at hbase
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := hbase
    exact occHadPEdge_sat_lift G σ r hsat i f j
  · rw [occHadBalancedWEdges] at he
    have hw : e = occHadWEdge G r := Multiset.eq_of_mem_replicate he
    subst hw
    exact occHadWEdge_sat_lift G σ r hsat

omit [Fintype V] in
/-- The honest occurrence-local lift satisfies the full occurrence-local
Hadamard composition whenever the source assignment satisfies `G`. -/
theorem occHadLongCodeCompose_satisfies_lift [Nonempty S] (G : ConstraintGraph V S)
    (σ : Assignment V S) (hσ : G.Satisfies σ) :
    (occHadLongCodeCompose G).Satisfies (occHadLiftAssign G σ) := by
  intro e he
  unfold occHadLongCodeCompose at he
  rw [Multiset.mem_bind] at he
  obtain ⟨r, _, her⟩ := he
  exact occHadBalancedGadgetGraph_sat_lift G σ r
    (hσ (occHadEdge G r) (ConstraintGraph.MultisetPowering.occAt_mem_edges G r)) e her

/-- Occurrence-local Hadamard-source long-code composition preserves
satisfiability. -/
theorem occHadLongCodeCompose_completeness [Nonempty S] (G : ConstraintGraph V S)
    (hG : G.UNSAT = 0) :
    (occHadLongCodeCompose G).UNSAT = 0 := by
  rw [UNSAT_eq_zero_iff_satisfiable] at hG ⊢
  obtain ⟨σ, hσ⟩ := hG
  exact ⟨occHadLiftAssign G σ, occHadLongCodeCompose_satisfies_lift G σ hσ⟩

omit [Fintype V] [DecidableEq V] in
/-- Occurrence-local Hadamard-source long-code composition preserves positive
edge count. -/
theorem occHadLongCodeCompose_numEdges_pos (G : ConstraintGraph V S)
    (hG : 0 < G.numEdges) : 0 < (occHadLongCodeCompose G).numEdges := by
  rw [occHadLongCodeCompose_numEdges]
  exact Nat.mul_pos hG hadBalancedGadgetEdgesCount_pos

omit [Fintype V] in
/-- The transported and occurrence-local Hadamard-source `T` branches have the
same number of unsatisfied edges. -/
theorem occHadTEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    ((occHadTEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((hadTEdges (occHadEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e)).card := by
  rw [← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  unfold occHadTEdges hadTEdges
  rw [Multiset.countP_map, Multiset.countP_map]
  simp [satisfies_hadTEdge_globalHadAssignOfOcc_iff]

omit [Fintype V] in
/-- The transported and occurrence-local Hadamard-source parity branches have
the same number of unsatisfied edges. -/
theorem occHadPEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    ((occHadPEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((hadPEdges (occHadEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e)).card := by
  rw [← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  unfold occHadPEdges hadPEdges
  rw [Multiset.countP_map, Multiset.countP_map]
  simp [satisfies_hadPEdge_globalHadAssignOfOcc_iff]

omit [Fintype V] in
/-- The transported and occurrence-local balanced Hadamard-source `T` branches
have the same unsatisfied-edge count. -/
theorem occHadBalancedTEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    ((occHadBalancedTEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((hadBalancedTEdges (occHadEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e)).card := by
  rw [occHadBalancedTEdges, hadBalancedTEdges, replicateMultiset_filter_card,
    replicateMultiset_filter_card, occHadTEdges_unsatCard_eq_global]

omit [Fintype V] in
/-- The transported and occurrence-local balanced Hadamard-source parity
branches have the same unsatisfied-edge count. -/
theorem occHadBalancedPEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    ((occHadBalancedPEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((hadBalancedPEdges (occHadEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e)).card := by
  rw [occHadBalancedPEdges, hadBalancedPEdges, replicateMultiset_filter_card,
    replicateMultiset_filter_card, occHadPEdges_unsatCard_eq_global]

omit [Fintype V] in
/-- The transported and occurrence-local balanced witness blocks have the same
unsatisfied-edge count. -/
theorem occHadBalancedWEdges_unsatCard_eq_global [Nonempty S] (G : ConstraintGraph V S)
    (r : ConstraintGraph.MultisetPowering.Occ G) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    ((occHadBalancedWEdges G r).filter (fun e => ¬ SatisfiesEdge τ e)).card =
      ((hadBalancedWEdges (occHadEdge G r)).filter
        (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e)).card := by
  by_cases h : SatisfiesEdge τ (occHadWEdge G r)
  · have hg : SatisfiesEdge (globalHadAssignOfOcc G r τ) (hadWEdge (occHadEdge G r)) :=
      (satisfies_hadWEdge_globalHadAssignOfOcc_iff G r τ).2 h
    unfold occHadBalancedWEdges hadBalancedWEdges
    have hlocal :
        (Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (occHadWEdge G r)).filter
            (fun e => ¬ SatisfiesEdge τ e) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro e he
      rw [Multiset.eq_of_mem_replicate he]
      exact not_not.mpr h
    have hglobal :
        (Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (hadWEdge (occHadEdge G r))).filter
            (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro e he
      rw [Multiset.eq_of_mem_replicate he]
      exact not_not.mpr hg
    rw [hlocal, hglobal]
    simp
  · have hg : ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) (hadWEdge (occHadEdge G r)) := by
      intro hg
      exact h ((satisfies_hadWEdge_globalHadAssignOfOcc_iff G r τ).1 hg)
    unfold occHadBalancedWEdges hadBalancedWEdges
    have hlocal :
        (Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (occHadWEdge G r)).filter
            (fun e => ¬ SatisfiesEdge τ e) =
          Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (occHadWEdge G r) := by
      apply Multiset.filter_eq_self.mpr
      intro e he
      rw [Multiset.eq_of_mem_replicate he]
      exact h
    have hglobal :
        (Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (hadWEdge (occHadEdge G r))).filter
            (fun e => ¬ SatisfiesEdge (globalHadAssignOfOcc G r τ) e) =
          Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (hadWEdge (occHadEdge G r)) := by
      apply Multiset.filter_eq_self.mpr
      intro e he
      rw [Multiset.eq_of_mem_replicate he]
      exact hg
    rw [hlocal, hglobal, Multiset.card_replicate, Multiset.card_replicate]

omit [Fintype V] in
/-- The occurrence-local balanced Hadamard-source gadget and the corresponding
global balanced gadget have the same unsatisfied-edge count under the translated
local proof. -/
theorem occHadBalancedGadgetGraph_unsatCount_eq_global [Nonempty S]
    (G : ConstraintGraph V S) (r : ConstraintGraph.MultisetPowering.Occ G)
    (τ : Assignment (OccHadGVar G) (Fin 8)) :
    (occHadBalancedGadgetGraph G r).unsatCount τ =
      (hadBalancedGadgetGraph (occHadEdge G r)).unsatCount (globalHadAssignOfOcc G r τ) := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges
    occHadBalancedGadgetGraph hadBalancedGadgetGraph
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
    Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_add]
  rw [occHadBalancedTEdges_unsatCard_eq_global, occHadBalancedPEdges_unsatCard_eq_global,
    occHadBalancedWEdges_unsatCard_eq_global]

omit [Fintype V] in
/-- Occurrence-local form of `hadBalancedGadget_reject_lb`: under the Appendix-B soundness
hypothesis `hsound`, if the decoded assignment `occHadDecodeVal G τ` violates the edge at
occurrence `r`, then at least `hadBalancedBeta c · hadBalancedGadgetEdgesCount S` edges of
that occurrence gadget are violated by `τ`. -/
theorem occHadBalancedGadget_reject_lb [Nonempty S] {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sHadE S)) (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sHadE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) σ A)
    (G : ConstraintGraph V S) (τ : Assignment (OccHadGVar G) (Fin 8))
    (r : ConstraintGraph.MultisetPowering.Occ G)
    (hfail : ¬ SatisfiesEdge (occHadDecodeVal G τ) (occHadEdge G r)) :
    hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) ≤
      ((occHadBalancedGadgetGraph G r).unsatCount τ : ℝ) := by
  have hfailGlobal :
      ¬ SatisfiesEdge (hadDecodeVal (globalHadAssignOfOcc G r τ)) (occHadEdge G r) := by
    rwa [hadDecodeVal_globalHadAssignOfOcc]
  rw [occHadBalancedGadgetGraph_unsatCount_eq_global]
  exact hadBalancedGadget_reject_lb hsound (globalHadAssignOfOcc G r τ)
    (occHadEdge G r) hfailGlobal

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- The `{0,1}` unsatisfied-edge indicator summed over the edge occurrences of `G`
is the source graph's unsatisfied-edge count. -/
theorem occHad_sum_unsat_indicator (G : ConstraintGraph V S) (σ : Assignment V S) :
    (Multiset.map
      (fun r : ConstraintGraph.MultisetPowering.Occ G =>
        if ¬ SatisfiesEdge σ (occHadEdge G r) then (1 : ℝ) else 0)
      (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val).sum =
      (G.unsatCount σ : ℝ) := by
  classical
  rw [← Finset.sum_eq_multiset_sum]
  have hsum :
      (∑ r : ConstraintGraph.MultisetPowering.Occ G,
        if ¬ SatisfiesEdge σ (occHadEdge G r) then (1 : ℝ) else 0) =
        ((Finset.univ.filter
          (fun r : ConstraintGraph.MultisetPowering.Occ G =>
            ¬ SatisfiesEdge σ (occHadEdge G r))).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [hsum]
  have hcard :
      (Finset.univ.filter
          (fun r : ConstraintGraph.MultisetPowering.Occ G =>
            ¬ SatisfiesEdge σ (occHadEdge G r))).card =
        G.unsatCount σ := by
    rw [← Fintype.card_subtype]
    rw [ConstraintGraph.MultisetPowering.card_occ_subtype G
      (fun e : ConstraintEdge V S => ¬ SatisfiesEdge σ e)]
    rfl
  rw [hcard]

omit [Fintype V] [DecidableEq V] in
/-- The unsatisfied-edge count of occurrence-local Hadamard-source composition
is the sum of the unsatisfied counts of its occurrence gadgets. -/
theorem occHadLongCodeCompose_unsatCount_eq_sum (G : ConstraintGraph V S)
    (τ : Assignment (OccHadGVar G) (Fin 8)) :
    ((occHadLongCodeCompose G).unsatCount τ : ℝ) =
      (Multiset.map
        (fun r : ConstraintGraph.MultisetPowering.Occ G =>
          ((occHadBalancedGadgetGraph G r).unsatCount τ : ℝ))
        (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val).sum := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges occHadLongCodeCompose
  rw [Multiset.filter_bind, Multiset.card_bind, Nat.cast_multiset_sum, Multiset.map_map]
  rfl

omit [Fintype V] in
/-- Count-level soundness: under the Appendix-B soundness hypothesis `hsound`,
`hadBalancedBeta c · hadBalancedGadgetEdgesCount S · unsatCount_G (occHadDecodeVal G τ)` is
at most the number of edges of the composition violated by `τ`.  It sums
`occHadBalancedGadget_reject_lb` over the edge occurrences. -/
theorem occHadLongCodeCompose_unsatCount_lb_of_reject [Nonempty S] {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sHadE S)) (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sHadE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) σ A)
    (G : ConstraintGraph V S) (τ : Assignment (OccHadGVar G) (Fin 8)) :
    hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) *
        ((G.unsatCount (occHadDecodeVal G τ) : ℝ)) ≤
      ((occHadLongCodeCompose G).unsatCount τ : ℝ) := by
  classical
  rw [occHadLongCodeCompose_unsatCount_eq_sum]
  have hsum :
      hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) *
          ((G.unsatCount (occHadDecodeVal G τ) : ℝ)) =
        (Multiset.map
          (fun r : ConstraintGraph.MultisetPowering.Occ G =>
            hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) *
              (if ¬ SatisfiesEdge (occHadDecodeVal G τ) (occHadEdge G r) then (1 : ℝ) else 0))
          (Finset.univ : Finset (ConstraintGraph.MultisetPowering.Occ G)).val).sum := by
    rw [show (fun r : ConstraintGraph.MultisetPowering.Occ G =>
        hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) *
          (if ¬ SatisfiesEdge (occHadDecodeVal G τ) (occHadEdge G r) then (1 : ℝ) else 0)) =
      (fun r : ConstraintGraph.MultisetPowering.Occ G =>
        (hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ)) *
          (if ¬ SatisfiesEdge (occHadDecodeVal G τ) (occHadEdge G r) then (1 : ℝ) else 0)) from by
        funext r
        ring]
    rw [Multiset.sum_map_mul_left, occHad_sum_unsat_indicator]
  rw [hsum]
  exact Multiset.sum_map_le_sum_map _ _ (fun r _ => by
    by_cases hfail : ¬ SatisfiesEdge (occHadDecodeVal G τ) (occHadEdge G r)
    · rw [ite_eq_left hfail, mul_one]
      exact occHadBalancedGadget_reject_lb hsound G τ r hfail
    · rw [ite_eq_right hfail, mul_zero]
      exact_mod_cast Nat.zero_le ((occHadBalancedGadgetGraph G r).unsatCount τ))

omit [Fintype V] in
/-- Fraction-level soundness: under `hsound` and `0 < G.numEdges`, the fraction of edges of
the composition violated by `τ` is at least `hadBalancedBeta c` times the fraction of edges
of `G` violated by the decoded assignment `occHadDecodeVal G τ`. -/
theorem occHadLongCodeCompose_unsatFracOn_lb_of_reject [Nonempty S] {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sHadE S)) (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sHadE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) σ A)
    (G : ConstraintGraph V S) (τ : Assignment (OccHadGVar G) (Fin 8))
    (hG : 0 < G.numEdges) :
    hadBalancedBeta c * G.unsatFracOn (occHadDecodeVal G τ) ≤
      (occHadLongCodeCompose G).unsatFracOn τ := by
  classical
  have hden :
      ((occHadLongCodeCompose G).numEdges : ℝ) =
        (hadBalancedGadgetEdgesCount S : ℝ) * (G.numEdges : ℝ) := by
    rw [occHadLongCodeCompose_numEdges]
    push_cast
    ring
  have hgpos : (0 : ℝ) < (hadBalancedGadgetEdgesCount S : ℝ) := by
    exact_mod_cast hadBalancedGadgetEdgesCount_pos (S := S)
  have hGpos : (0 : ℝ) < (G.numEdges : ℝ) := by
    exact_mod_cast hG
  unfold ConstraintGraph.unsatFracOn
  rw [hden]
  rw [← mul_div_assoc, div_le_div_iff₀ hGpos (by positivity)]
  have hcount := occHadLongCodeCompose_unsatCount_lb_of_reject hsound G τ
  have hne : (0 : ℝ) ≤ (G.numEdges : ℝ) := le_of_lt hGpos
  nlinarith [hcount, hne, hgpos.le, mul_nonneg hgpos.le hne]

/-- `UNSAT`-level soundness: for `0 < c` and the Appendix-B soundness hypothesis `hsound`,
`hadBalancedBeta c · UNSAT G ≤ UNSAT (occHadLongCodeCompose G)`. -/
theorem occHadLongCodeCompose_unsat_lb_of_reject [Nonempty S] {c : ℝ} (hc : 0 < c)
    (hsound : ∀ (ψ : LongCodeInput (sHadE S)) (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sHadE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) σ A)
    (G : ConstraintGraph V S) :
    hadBalancedBeta c * G.UNSAT ≤ (occHadLongCodeCompose G).UNSAT := by
  classical
  by_cases hG : 0 < G.numEdges
  · obtain ⟨τ, hτ⟩ := (occHadLongCodeCompose G).exists_unsatFracOn_eq_UNSAT
    have hstep := occHadLongCodeCompose_unsatFracOn_lb_of_reject hsound G τ hG
    rw [hτ] at hstep
    have hUG : G.UNSAT ≤ G.unsatFracOn (occHadDecodeVal G τ) := G.UNSAT_le _
    have hβ : 0 < hadBalancedBeta c := hadBalancedBeta_pos hc
    calc hadBalancedBeta c * G.UNSAT
        ≤ hadBalancedBeta c * G.unsatFracOn (occHadDecodeVal G τ) :=
          mul_le_mul_of_nonneg_left hUG hβ.le
      _ ≤ (occHadLongCodeCompose G).UNSAT := hstep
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
    exact (occHadLongCodeCompose G).UNSAT_nonneg

/-- `UNSAT`-level soundness with the Appendix-B constant obtained from the
Friedgut–Kalai–Naor theorem `fkn_FirstTwoLevels`: the factor is the `beta` of
`hadamardSourceLongCodeListDecoderTester`, independent of the alphabet (unlike the one-hot
factor `betaS`). -/
theorem occHadLongCodeCompose_concrete_unsat_lb [Nonempty S] (G : ConstraintGraph V S) :
    (hadamardSourceLongCodeListDecoderTester (V := V) (S := S) fkn_FirstTwoLevels).beta *
        G.UNSAT ≤
      (occHadLongCodeCompose G).UNSAT := by
  let c := appendixBStrongSoundnessConstant fkn_FirstTwoLevels
  have hc : 0 < c := appendixBStrongSoundnessConstant_pos fkn_FirstTwoLevels
  have hsound :
      ∀ (ψ : LongCodeInput (sHadE S)) (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sHadE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) σ A :=
    concrete_modifiedReject_lb_full_explicit (s := sHadE S) fkn_FirstTwoLevels
  change hadBalancedBeta c * G.UNSAT ≤ (occHadLongCodeCompose G).UNSAT
  exact occHadLongCodeCompose_unsat_lb_of_reject hc hsound G

end LongCode
end
end PCP.Dinur
