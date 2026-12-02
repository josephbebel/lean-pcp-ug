import PCP.BGHSV04.Routing.PacketPath
import PCP.BGHSV04.Routing.Carriers

/-!
# Directed edges of a packet path in the wrapped de Bruijn graph (§6.1)

The single-packet construction is a walk, while the packet-routing statement is about directed
edges. This file turns each step of the walk `wrappedDeBruijnWalk` into the corresponding
source-and-label edge, proves that its target is the next vertex of the walk, and shows that one
packet uses `5 * N` distinct edges (`card_wrappedDeBruijnPacketEdges`). This is the
within-packet part of edge-disjoint routing; collisions between different packets are not
treated here. The last section identifies the two incoming edges of each vertex.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The target vertex of a wrapped de Bruijn edge `((i, v), b)`: the neighbor of `v` in layer `i`
along label `b`. -/
def wrappedDeBruijnEdgeTarget {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (e : WrappedDeBruijnEdge N l) : WrappedDeBruijnVertex N l :=
  wrappedDeBruijnNeighbor hN hl e.1.1 e.2 e.1.2

/-- The `s`-th edge of the wrapped de Bruijn walk from `(0, source)` that takes label `branch t`
at step `t`: the vertex reached after `s` steps, with label `branch s`. The label schedule is an
arbitrary function; `wrappedDeBruijnPacketEdge` is the instance with the single-packet schedule
`packetBranch`. -/
def wrappedDeBruijnRouteEdge {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool) (s : Fin l) :
    WrappedDeBruijnEdge N l :=
  (wrappedDeBruijnWalk (N := N) (l := l) hN hl
      (⟨0, by omega⟩, source) branch s.1,
    branch s.1)

theorem wrappedDeBruijnRouteEdge_target {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool) (s : Fin l) :
    wrappedDeBruijnEdgeTarget hN hl
        (wrappedDeBruijnRouteEdge hN hl source branch s) =
      wrappedDeBruijnWalk (N := N) (l := l) hN hl
        (⟨0, by omega⟩, source) branch (s.1 + 1) := by
  simp [wrappedDeBruijnEdgeTarget, wrappedDeBruijnRouteEdge, wrappedDeBruijnWalk]

theorem wrappedDeBruijnRouteEdge_injective {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool) :
    Function.Injective (wrappedDeBruijnRouteEdge hN hl source branch) := by
  intro s t hst
  have hlayer :
      (wrappedDeBruijnWalk (N := N) (l := l) hN hl
          (⟨0, by omega⟩, source) branch s.1).1.1 =
        (wrappedDeBruijnWalk (N := N) (l := l) hN hl
          (⟨0, by omega⟩, source) branch t.1).1.1 :=
    congrArg (fun e : WrappedDeBruijnEdge N l => e.1.1.1) hst
  rw [wrappedDeBruijnWalk_layer, wrappedDeBruijnWalk_layer] at hlayer
  simp only [Nat.zero_add] at hlayer
  apply Fin.ext
  simpa [Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using hlayer

/-- The `s`-th edge of the single-packet path from `source` to `target`: for `s < N` it flips bit
`s` exactly when `source` and `target` differ there, and after that it takes the label-`false`
edge (`packetBranch`). -/
def wrappedDeBruijnPacketEdge {N : ℕ} (hN : 0 < N)
    (source target : Fin N → ZMod 2) (s : Fin (5 * N)) :
    WrappedDeBruijnEdge N (5 * N) :=
  wrappedDeBruijnRouteEdge hN (by omega) source (packetBranch source target) s

theorem wrappedDeBruijnPacketEdge_target {N : ℕ} (hN : 0 < N)
    (source target : Fin N → ZMod 2) (s : Fin (5 * N)) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (wrappedDeBruijnPacketEdge hN source target s) =
      wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
        (⟨0, by omega⟩, source) (packetBranch source target) (s.1 + 1) := by
  simpa [wrappedDeBruijnPacketEdge] using
    (wrappedDeBruijnRouteEdge_target hN (by omega) source
      (packetBranch source target) s)

theorem wrappedDeBruijnPacketEdge_injective {N : ℕ} (hN : 0 < N)
    (source target : Fin N → ZMod 2) :
    Function.Injective (wrappedDeBruijnPacketEdge hN source target) := by
  intro s t hst
  apply wrappedDeBruijnRouteEdge_injective hN (by omega) source
    (packetBranch source target)
  change wrappedDeBruijnRouteEdge hN (by omega) source
      (packetBranch source target) s =
    wrappedDeBruijnRouteEdge hN (by omega) source
      (packetBranch source target) t at hst
  exact hst

/-- The set of the `5 * N` edges used by the packet path from `source` to `target`. -/
def wrappedDeBruijnPacketEdges {N : ℕ} (hN : 0 < N)
    (source target : Fin N → ZMod 2) : Finset (WrappedDeBruijnEdge N (5 * N)) :=
  Finset.univ.image (wrappedDeBruijnPacketEdge hN source target)

theorem card_wrappedDeBruijnPacketEdges {N : ℕ} (hN : 0 < N)
    (source target : Fin N → ZMod 2) :
    (wrappedDeBruijnPacketEdges hN source target).card = 5 * N := by
  rw [wrappedDeBruijnPacketEdges, Finset.card_image_of_injective]
  · simp
  · exact wrappedDeBruijnPacketEdge_injective hN source target

/-! ### Incoming edge slots

For switch-table realization, each vertex needs its two incoming edge slots
identified explicitly.  The predecessor layer is the inverse of the wrapped
layer successor, and the branch-one predecessor toggles the bit selected by
that predecessor layer. -/

/-- The previous layer of the wrapped de Bruijn graph: `i - 1`, or `l - 1` for `i = 0`. -/
def wrappedDeBruijnLayerPredecessor {l : ℕ} (hl : 0 < l) (i : Fin l) : Fin l :=
  ⟨if i.1 = 0 then l - 1 else i.1 - 1, by
    split_ifs with hi
    · omega
    · omega⟩

/-- The source of the incoming edge with label `branch` into vertex `(i, v)`: the previous layer
`p`, with node `v` (label `false`) or `v` with bit `p % N` flipped (label `true`). -/
def wrappedDeBruijnIncomingVertex {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (i : Fin l) (v : Fin N → ZMod 2) (branch : Bool) :
    WrappedDeBruijnVertex N l :=
  let p := wrappedDeBruijnLayerPredecessor hl i
  (p, if branch then
      Function.update v ⟨p.1 % N, Nat.mod_lt _ hN⟩
        (v ⟨p.1 % N, Nat.mod_lt _ hN⟩ + 1)
    else v)

/-- The incoming edge with label `branch` into vertex `(i, v)`. -/
def wrappedDeBruijnIncomingEdge {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (i : Fin l) (v : Fin N → ZMod 2) (branch : Bool) :
    WrappedDeBruijnEdge N l :=
  (wrappedDeBruijnIncomingVertex hN hl i v branch, branch)

theorem wrappedDeBruijnLayerPredecessor_successor {l : ℕ} (hl : 0 < l)
    (i : Fin l) :
    wrappedDeBruijnLayerSuccessor hl (wrappedDeBruijnLayerPredecessor hl i) = i := by
  apply Fin.ext
  by_cases hi : i.1 = 0
  · have hl1 : 1 ≤ l := by omega
    simp only [wrappedDeBruijnLayerPredecessor, wrappedDeBruijnLayerSuccessor,
      Fin.val_mk]
    rw [ite_eq_left hi, Nat.sub_add_cancel hl1, Nat.mod_self]
    exact hi.symm
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi
    have hi_lt : i.1 < l := i.isLt
    simp [wrappedDeBruijnLayerPredecessor, hi, wrappedDeBruijnLayerSuccessor,
      Nat.sub_add_cancel hi_pos, Nat.mod_eq_of_lt hi_lt]

/-- The incoming edge with label `branch` into `(i, v)` has target `(i, v)`. -/
theorem wrappedDeBruijnIncomingEdge_target {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (i : Fin l) (v : Fin N → ZMod 2) (branch : Bool) :
    wrappedDeBruijnEdgeTarget hN hl
      (wrappedDeBruijnIncomingEdge hN hl i v branch) = (i, v) := by
  cases branch
  · simp only [wrappedDeBruijnIncomingEdge, wrappedDeBruijnIncomingVertex,
      wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor]
    apply Prod.ext
    · exact wrappedDeBruijnLayerPredecessor_successor hl i
    · rfl
  · simp only [wrappedDeBruijnIncomingEdge, wrappedDeBruijnIncomingVertex,
      wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor, ↓reduceIte]
    apply Prod.ext
    · exact wrappedDeBruijnLayerPredecessor_successor hl i
    · unfold wrappedDeBruijnNeighborOne
      funext q
      simp only []
      by_cases hq : q =
          ⟨(wrappedDeBruijnLayerPredecessor hl i).1 % N, Nat.mod_lt _ hN⟩
      · subst q
        simp only [Function.update_self]
        have htwo : (1 : ZMod 2) + 1 = 0 := CharP.cast_eq_zero (ZMod 2) 2
        calc
          (v (⟨(wrappedDeBruijnLayerPredecessor hl i).1 % N,
              Nat.mod_lt _ hN⟩) + 1) + 1 =
              v (⟨(wrappedDeBruijnLayerPredecessor hl i).1 % N,
                Nat.mod_lt _ hN⟩) + (1 + 1) := by ac_rfl
          _ = v (⟨(wrappedDeBruijnLayerPredecessor hl i).1 % N,
              Nat.mod_lt _ hN⟩) := by
            rw [htwo, add_zero]
      · rw [Function.update_of_ne hq]
        rw [Function.update_of_ne hq]

end

end
end PCP.BGHSV04
