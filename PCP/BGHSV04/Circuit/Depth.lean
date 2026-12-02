import Mathlib.Data.Finset.Card
import Mathlib.Order.WellFounded
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Basic

/-!
# Depth of a node in a circuit

Two dual depth measures on the circuit DAG, each defined by well-founded recursion:

* `outDepth C g`: the distance from the *output* side, the length of a longest path from `g` along
  fanout edges (`OUT_C`) to a node with no fanout. It strictly decreases along an edge
  (`outDepth_lt_of_out`), every node with fanout has a fanout node `u` with
  `outDepth g = outDepth u + 1` (`exists_outDepth_pred`), and some gate has maximal depth
  (`exists_max_depth_gate`).
* `inDepth C g`: the distance from the *inputs*, `0` at variable- and constant-nodes and one more
  than the deeper argument at a gate. It strictly increases along an edge (`inDepth_lt_of_edgeTo`)
  and hence along any path (`inDepth_lt_of_Ancestor`), so it can serve as a termination measure.

The reverse-direction well-foundedness needed by `outDepth` is `circuit_well_founded_rev`.
-/

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical

namespace PCP.BGHSV04.TwoIndex

variable {nNodes nVars : ℕ}

open PCP.BGHSV04.TwoIndex.Circuit

/-- Reverse-direction well-foundedness for the circuit edge relation. -/
lemma circuit_well_founded_rev (C : Circuit nNodes nVars) :
    WellFounded (Relation.TransGen (Function.swap C.edgeTo)) := by
  have h_irrefl : Std.Irrefl (Relation.TransGen (Function.swap C.edgeTo)) := ⟨by
    intro g hgg
    have h' : Relation.TransGen (Function.swap (Function.swap C.edgeTo)) g g :=
      Relation.TransGen.swap _ _ hgg
    have h'' : Relation.TransGen C.edgeTo g g := by
      simpa using h'
    exact (PCP.BGHSV04.TwoIndex.Circuit.circuit_acyclic (C := C) g) h''
  ⟩
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (Function.swap C.edgeTo))

/-- Depth from the output: `0` at a node with no fanout, and otherwise one more than the largest
`outDepth` of a node in `OUT_C g`. Larger values are farther from the output. -/
noncomputable def outDepth (C : Circuit nNodes nVars) : Fin nNodes → ℕ :=
  WellFounded.fix (circuit_well_founded_rev (C := C)) (fun g rec =>
    if _h : (C.OUT_C g).Nonempty then
      1 + (C.OUT_C g).sup (fun u =>
        if hu : u ∈ C.OUT_C g then
          rec u (Relation.TransGen.single (by
            have h_edge : C.edgeTo g u := (C.mem_OUT_C_iff (u := u) (v := g)).1 hu |>.2
            simpa [Function.swap] using h_edge))
        else 0)
    else 0)

lemma outDepth_eq (C : Circuit nNodes nVars) (g : Fin nNodes) :
    outDepth (C := C) g =
      if _ : (C.OUT_C g).Nonempty then
        1 + (C.OUT_C g).sup (fun u =>
          if _ : u ∈ C.OUT_C g then outDepth (C := C) u else 0)
      else 0 := by
  classical
  unfold outDepth
  rw [WellFounded.fix_eq]

lemma outDepth_lt_of_out {C : Circuit nNodes nVars} {g u : Fin nNodes} (hu : u ∈ C.OUT_C g) :
    outDepth (C := C) u < outDepth (C := C) g := by
  classical
  have hnon : (C.OUT_C g).Nonempty := ⟨u, hu⟩
  have h_eq :
      outDepth (C := C) g =
        1 + (C.OUT_C g).sup (fun v =>
          if hv : v ∈ C.OUT_C g then outDepth (C := C) v else 0) := by
    simpa [hnon] using (outDepth_eq (C := C) g)
  have hle :
      outDepth (C := C) u ≤ (C.OUT_C g).sup (fun v =>
        if hv : v ∈ C.OUT_C g then outDepth (C := C) v else 0) := by
    simpa [hu] using
      (Finset.le_sup (s := C.OUT_C g)
        (f := fun v => if hv : v ∈ C.OUT_C g then outDepth (C := C) v else 0) (b := u) hu)
  have hlt : outDepth (C := C) u < 1 + (C.OUT_C g).sup (fun v =>
        if hv : v ∈ C.OUT_C g then outDepth (C := C) v else 0) := by
    simpa [Nat.add_comm] using (Nat.lt_succ_of_le hle)
  simpa [h_eq] using hlt

lemma edgeTo_target_isGate {C : Circuit nNodes nVars} {u v : Fin nNodes} (h : C.edgeTo u v) :
    isGate C.node v := by
  classical
  unfold isGate
  cases hv : C.node v with
  | var i =>
      have : False := by
        simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hv] at h
      exact this
  | const b =>
      have : False := by
        simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hv] at h
      exact this
  | gate label l r =>
      simp []

lemma exists_outDepth_pred {C : Circuit nNodes nVars} {v : Fin nNodes}
    (h_out : (C.OUT_C v).Nonempty) :
    ∃ u ∈ C.OUT_C v, outDepth (C := C) v = outDepth (C := C) u + 1 := by
  classical
  have h_eq :
      outDepth (C := C) v =
        1 + (C.OUT_C v).sup (fun u =>
          if hu : u ∈ C.OUT_C v then outDepth (C := C) u else 0) := by
    simpa [h_out] using (outDepth_eq (C := C) v)
  obtain ⟨u, hu, hsup⟩ :=
    Finset.exists_mem_eq_sup (s := C.OUT_C v) h_out
      (f := fun u => if hu : u ∈ C.OUT_C v then outDepth (C := C) u else 0)
  have hsup' :
      (C.OUT_C v).sup (fun u =>
        if hu : u ∈ C.OUT_C v then outDepth (C := C) u else 0) = outDepth (C := C) u := by
    simpa [hu] using hsup
  refine ⟨u, hu, ?_⟩
  have h_eq' : outDepth (C := C) v = 1 + outDepth (C := C) u := by
    rw [h_eq, hsup']
  simpa [Nat.add_comm] using h_eq'

lemma exists_max_depth_gate (C : Circuit nNodes nVars) :
    ∃ v ∈ C.gates, ∀ g ∈ C.gates, outDepth (C := C) g ≤ outDepth (C := C) v := by
  classical
  have h_nonempty : C.gates.Nonempty := ⟨C.output, C.output_in_gates⟩
  obtain ⟨v, hv, hsup⟩ :=
    Finset.exists_mem_eq_sup (s := C.gates) h_nonempty (f := fun g => outDepth (C := C) g)
  refine ⟨v, hv, ?_⟩
  intro g hg
  have hle : outDepth (C := C) g ≤ C.gates.sup (fun g => outDepth (C := C) g) := by
    exact Finset.le_sup (s := C.gates) (f := fun g => outDepth (C := C) g) (b := g) hg
  have hsup' : C.gates.sup (fun g => outDepth (C := C) g) = outDepth (C := C) v := by
    simpa using hsup
  simpa [hsup'] using hle

/-- Depth from the inputs: `0` at input- and constant-nodes, one more than the deeper input at a
gate. Dual to `outDepth`. -/
noncomputable def inDepth (C : Circuit nNodes nVars) : Fin nNodes → ℕ :=
  WellFounded.fix (PCP.BGHSV04.TwoIndex.Circuit.circuit_well_founded (C := C))
    (fun g rec =>
      match hg : C.node g with
      | NodeKind.var _ => 0
      | NodeKind.const _ => 0
      | NodeKind.gate _ u v =>
          let hu : C.Ancestor u g :=
            Relation.TransGen.single (by simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hg])
          let hv : C.Ancestor v g :=
            Relation.TransGen.single (by simp [PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hg])
          1 + max (rec u hu) (rec v hv))

lemma inDepth_eq (C : Circuit nNodes nVars) (g : Fin nNodes) :
    inDepth (C := C) g =
      match C.node g with
      | NodeKind.var _ => 0
      | NodeKind.const _ => 0
      | NodeKind.gate _ u v => 1 + max (inDepth (C := C) u) (inDepth (C := C) v) := by
  unfold inDepth
  rw [WellFounded.fix_eq]
  split <;> simp_all []

/-- Depth strictly increases along an edge. This is the fact that makes `inDepth` a measure. -/
lemma inDepth_lt_of_edgeTo {C : Circuit nNodes nVars} {u v : Fin nNodes} (h : C.edgeTo u v) :
    inDepth (C := C) u < inDepth (C := C) v := by
  rw [inDepth_eq (C := C) v]
  unfold PCP.BGHSV04.TwoIndex.Circuit.edgeTo at h
  cases hnode : C.node v with
  | var i => rw [hnode] at h; exact h.elim
  | const b => rw [hnode] at h; exact h.elim
  | gate lab l r =>
      rw [hnode] at h
      simp only []
      rcases h with hl | hr
      · subst hl; omega
      · subst hr; omega

/-- Depth strictly increases along any path. -/
lemma inDepth_lt_of_Ancestor {C : Circuit nNodes nVars} {a b : Fin nNodes} (h : C.Ancestor a b) :
    inDepth (C := C) a < inDepth (C := C) b := by
  induction h with
  | single hab => exact inDepth_lt_of_edgeTo (C := C) hab
  | tail _ hbc ih => exact lt_trans ih (inDepth_lt_of_edgeTo (C := C) hbc)

end PCP.BGHSV04.TwoIndex
