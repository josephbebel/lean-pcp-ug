import PCP.BGHSV04.Circuit.Basic
import PCP.BGHSV04.Routing.DeBruijn.Wrapped

/-!
# Edge capacity of the wrapped de Bruijn graph (§6.1)

The routing argument in Proposition 6.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan
(*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) treats an edge as a source
vertex together with one of its two branch choices. This is a directed multigraph: the two
branches remain distinct even when they have the same endpoint. The first quantitative fact
needed for packet routing is that this graph has at least as many edges as there are input
incidences of the circuit's gates (two per gate).

This file proves that counting fact (`card_circuitInputIncidence_le_card_wrappedDeBruijnEdge`),
together with the in- and out-degree counts of input incidences. It does not construct
edge-disjoint paths.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- Vertices of the wrapped graph, with the layer and bit-string coordinates visible. -/
abbrev WrappedDeBruijnVertex (N l : ℕ) := Fin l × (Fin N → ZMod 2)

/-- Directed graph edges are source vertices together with their zero/one branch. -/
abbrev WrappedDeBruijnEdge (N l : ℕ) := WrappedDeBruijnVertex N l × Bool

/-- The two input incidences of each gate node of a two-index circuit: a gate together with an
input position `0` or `1`. -/
abbrev CircuitInputIncidence {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) :=
  {g : Fin nNodes // g ∈ C.gates} × Fin 2

/-- The gate endpoint of a circuit input incidence. -/
def incidenceTarget {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (e : CircuitInputIncidence C) : Fin nNodes := e.1.1

/-- The selected parent endpoint of a circuit input incidence: the left input of the gate for
position `0`, the right input for position `1`.

The default case is unreachable for an incidence, because its target belongs to `C.gates` and
`PCP.BGHSV04.TwoIndex.Circuit.gates_are_gates` makes that node a binary gate. -/
def incidenceSource {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (e : CircuitInputIncidence C) : Fin nNodes :=
  match C.node e.1.1 with
  | PCP.BGHSV04.TwoIndex.NodeKind.gate _ l r => if e.2 = 0 then l else r
  | _ => e.1.1

/-- The source of every input incidence is an input of its target gate. -/
theorem incidenceSource_edgeTo {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (e : CircuitInputIncidence C) :
    C.edgeTo (incidenceSource C e) (incidenceTarget C e) := by
  rcases e with ⟨⟨g, hg⟩, j⟩
  have hgate : PCP.BGHSV04.TwoIndex.isGate C.node g := C.gates_are_gates g hg
  cases hnode : C.node g with
  | var i => simp [PCP.BGHSV04.TwoIndex.isGate, hnode] at hgate
  | const b => simp [PCP.BGHSV04.TwoIndex.isGate, hnode] at hgate
  | gate label l r =>
      fin_cases j <;>
        simp [incidenceSource, incidenceTarget, PCP.BGHSV04.TwoIndex.Circuit.edgeTo, hnode]

/-- The number of labeled input-wire occurrences emitted by a node.

Unlike `Circuit.outDegree`, this counts input slots rather than distinct gates reading the node.
The distinction matters when a gate uses the same parent in both input positions. -/
noncomputable def wireOutDegree {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) (v : Fin nNodes) : ℕ :=
  (Finset.univ.filter (fun e : CircuitInputIncidence C => incidenceSource C e = v)).card

/-- The number of labeled input slots consumed at a node. -/
noncomputable def wireInDegree {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) (v : Fin nNodes) : ℕ :=
  (Finset.univ.filter (fun e : CircuitInputIncidence C => incidenceTarget C e = v)).card

/-- The wire out-degrees sum to `2 * |gates|`, one for each input slot of each gate. -/
theorem sum_wireOutDegree {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) :
    ∑ v : Fin nNodes, wireOutDegree C v = 2 * C.gates.card := by
  let fiber : Fin nNodes → ℕ := fun v => wireOutDegree C v
  have hcard :
      (Finset.univ : Finset (CircuitInputIncidence C)).card =
        ∑ v ∈ (Finset.univ : Finset (Fin nNodes)), fiber v := by
    apply Finset.card_eq_sum_card_fiberwise
    intro e he
    simp
  have hcard' := hcard
  have hinc :
      (Finset.univ : Finset (CircuitInputIncidence C)).card = 2 * C.gates.card := by
    simp [CircuitInputIncidence, Nat.mul_comm]
  rw [hinc] at hcard'
  simpa [fiber, wireOutDegree] using hcard'.symm

theorem wireInDegree_eq_two_of_mem_gates {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) {v : Fin nNodes} (hv : v ∈ C.gates) :
    wireInDegree C v = 2 := by
  apply Finset.card_bij
    (s := Finset.univ.filter
      (fun e : CircuitInputIncidence C => incidenceTarget C e = v))
    (t := (Finset.univ : Finset (Fin 2)))
    (fun e _ => e.2)
  · intro e he
    exact Finset.mem_univ _
  · intro e₁ he₁ e₂ he₂ h
    apply Prod.ext
    · apply Subtype.ext
      have htarget₁ := (Finset.mem_filter.mp he₁).2
      have htarget₂ := (Finset.mem_filter.mp he₂).2
      exact htarget₁.trans htarget₂.symm
    · exact h
  · intro j hj
    refine ⟨(⟨v, hv⟩, j), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, rfl⟩
    · rfl

theorem wireInDegree_eq_zero_of_not_mem_gates {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) {v : Fin nNodes} (hv : v ∉ C.gates) :
    wireInDegree C v = 0 := by
  unfold wireInDegree
  apply Finset.card_eq_zero.mpr
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro htarget
    have hv' : v ∈ C.gates := by
      rw [← htarget]
      exact e.1.2
    exact (hv hv').elim
  · intro he
    simp at he

/-- Each gate consumes exactly two input slots, and every other node consumes none. -/
theorem wireInDegree_eq_two_or_zero {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) (v : Fin nNodes) :
    wireInDegree C v = if v ∈ C.gates then 2 else 0 := by
  by_cases hv : v ∈ C.gates
  · simp [hv, wireInDegree_eq_two_of_mem_gates C hv]
  · simp [hv, wireInDegree_eq_zero_of_not_mem_gates C hv]

theorem card_wrappedDeBruijnVertex (N l : ℕ) :
    Fintype.card (WrappedDeBruijnVertex N l) = l * 2 ^ N := by
  simp

theorem card_wrappedDeBruijnEdge (N l : ℕ) :
    Fintype.card (WrappedDeBruijnEdge N l) = l * 2 ^ (N + 1) := by
  simp [pow_succ, Nat.mul_left_comm, Nat.mul_comm]

theorem card_circuitInputIncidence {nNodes nVars : ℕ}
    (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars) :
    Fintype.card (CircuitInputIncidence C) = 2 * C.gates.card := by
  simp [Nat.mul_comm]

/-- The wrapped graph has enough directed edge slots for all two-input gate incidences
when its layer count is `5 * clog 2 n`, where `n` is the number of gate nodes. -/
theorem card_circuitInputIncidence_le_card_wrappedDeBruijnEdge
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    (hsize : 2 ≤ C.gates.card) :
    Fintype.card (CircuitInputIncidence C) ≤
      Fintype.card (WrappedDeBruijnEdge (Nat.clog 2 C.gates.card)
        (5 * Nat.clog 2 C.gates.card)) := by
  have hN : 0 < Nat.clog 2 C.gates.card := by
    exact Nat.clog_pos (by omega) (by omega)
  have hgate : C.gates.card ≤ 2 ^ Nat.clog 2 C.gates.card :=
    Nat.le_pow_clog (by omega) C.gates.card
  rw [card_circuitInputIncidence, card_wrappedDeBruijnEdge]
  have hbase : 2 * C.gates.card ≤ 2 * 2 ^ Nat.clog 2 C.gates.card :=
    Nat.mul_le_mul_left 2 hgate
  have hscale :
      2 * 2 ^ Nat.clog 2 C.gates.card ≤
        (5 * Nat.clog 2 C.gates.card) *
          2 ^ (Nat.clog 2 C.gates.card + 1) := by
    rw [pow_succ]
    have hcoef : 1 ≤ 5 * Nat.clog 2 C.gates.card := by omega
    have hmul :
        1 * (2 * 2 ^ Nat.clog 2 C.gates.card) ≤
          (5 * Nat.clog 2 C.gates.card) * (2 * 2 ^ Nat.clog 2 C.gates.card) :=
      Nat.mul_le_mul_right (2 * 2 ^ Nat.clog 2 C.gates.card) hcoef
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  exact hbase.trans hscale

end

end
end PCP.BGHSV04
