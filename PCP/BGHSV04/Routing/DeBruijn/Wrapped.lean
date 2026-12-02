import PCP.BGHSV04.Structured.Neighbor

/-!
# The wrapped de Bruijn graph (§6.1) and its affine neighbor (§6.2)

The wrapped de Bruijn graph of §6.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (BGHSV04) has
`l` layers of binary nodes with `N = m * h` bits. Its two outgoing edges advance the layer modulo
`l` and either keep the node or flip the bit whose flattened index is the current layer modulo
`N`. This file defines the graph and proves that, on the structured binary carrier, the flip edge
is the affine neighbor `Γ̃_{i,1}` of §6.2 (`structuredNeighborOneAt_wrappedDeBruijn`).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The `0`-neighbor of a wrapped de Bruijn node: the node itself. -/
def wrappedDeBruijnNeighborZero {N : ℕ} (v : Fin N → ZMod 2) : Fin N → ZMod 2 := v

/-- The `1`-neighbor of a wrapped de Bruijn node `v` out of layer `i`: `v` with bit `i % N`
flipped. -/
def wrappedDeBruijnNeighborOne {N : ℕ} (hN : 0 < N) (i : ℕ)
    (v : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  Function.update v ⟨i % N, Nat.mod_lt _ hN⟩
    (v ⟨i % N, Nat.mod_lt _ hN⟩ + 1)

/-- The next layer `(i + 1) % l` of the wrapped de Bruijn graph. -/
def wrappedDeBruijnLayerSuccessor {l : ℕ} (hl : 0 < l) (i : Fin l) : Fin l :=
  ⟨(i.1 + 1) % l, Nat.mod_lt _ hl⟩

/-- The wrapped de Bruijn neighbor of node `v` in layer `i` along the edge labelled `branch`: the
next layer, with `v` itself (label `false`) or `v` with bit `i % N` flipped (label `true`). -/
def wrappedDeBruijnNeighbor {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (i : Fin l) (branch : Bool) (v : Fin N → ZMod 2) :
    Fin l × (Fin N → ZMod 2) :=
  (wrappedDeBruijnLayerSuccessor hl i,
    if branch then wrappedDeBruijnNeighborOne hN i.1 v else wrappedDeBruijnNeighborZero v)

/-- With `N = m * h`, flipping bit `i % N` is the structured toggle `structuredBitToggleAt`, which
flips bit `i % h` of block `(i / h) % m`. -/
theorem wrappedDeBruijnNeighborOne_eq_structuredBitToggleAt
    {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (i : ℕ)
    (v : Fin (m * h) → ZMod 2) :
    wrappedDeBruijnNeighborOne (Nat.mul_pos hm hh) i v =
      structuredBitToggleAt hm hh i v := by
  have hmod : i % (m * h) = i % h + h * (i / h % m) := by
    calc
      i % (m * h) = i % (h * m) := by rw [Nat.mul_comm m h]
      _ = i % h + h * (i / h % m) := Nat.mod_mul
  have hidx :
      (⟨i % (m * h), Nat.mod_lt _ (Nat.mul_pos hm hh)⟩ : Fin (m * h)) =
        finProdFinEquiv
          (⟨(i / h) % m, Nat.mod_lt _ hm⟩,
            ⟨i % h, Nat.mod_lt _ hh⟩) := by
    apply Fin.ext
    simp only [finProdFinEquiv]
    exact hmod
  simp [wrappedDeBruijnNeighborOne, structuredBitToggleAt, structuredBitToggle, hidx]

/-- The affine neighbor `Γ̃_{i,1}` (`structuredNeighborOneAt`) of the embedded binary node is the
embedding of the wrapped de Bruijn `1`-neighbor. -/
theorem structuredNeighborOneAt_wrappedDeBruijn
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f m h : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ) (v : Fin (m * h) → ZMod 2) :
    structuredNeighborOneAt b hhf hm hhh i
        (structuredBinaryBlockEmbedding b hhf v) =
      structuredBinaryBlockEmbedding b hhf
        (wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i v) := by
  rw [structuredNeighborOneAt_structuredBinaryBlockEmbedding]
  exact congrArg (structuredBinaryBlockEmbedding b hhf)
    (wrappedDeBruijnNeighborOne_eq_structuredBitToggleAt hm hhh i v).symm

end

end
end PCP.BGHSV04
