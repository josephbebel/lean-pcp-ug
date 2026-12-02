import PCP.BGHSV05.CSP.AffineEmbedding
import PCP.BenSassonSudan.DeBruijn.Embedding

/-!
# Fixed affine maps for the extended de Bruijn graph

The elementary coordinate embedding in `ExtendedAffineEmbedding` is injective, but its edge
translations are indexed by the current layer.  That does not fit `UniAlgCSP`, whose
neighborhood family has a fixed finite arity.  This file defines the affine maps of the next step
of the Ben-Sasson–Sudan [BS05] embedding: the eight affine maps of the wrapped de Bruijn
construction, together with one extra bit selecting the single finite-layer wrap map.  Thus the
resulting family has sixteen maps, independent of `k`, the number of layers, and the coloring
instance.

The change of word frame is described by the predicate `FrameLaws` on a frame. It is the part that
turns the extended graph's layer-dependent flipped coordinate (Definition 4.1) into the wrapped
graph's fixed first coordinate. The definitions here take the frame as a parameter; the concrete
frame of `PCP.BGHSV05.CSP.ConcreteFrame` satisfies `FrameLaws` (`concreteFrameLaws`).
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace FixedAffineEmbedding

open PCP.BenSassonSudan
open PCP.BGHSV05.ExtendedAffineEmbedding

variable {s k l m : ℕ}

section Maps

variable {S q : Polynomial (ZMod 2)}

/-- The correction needed at the last layer: the wrapped affine construction naturally advances
the remainder from `S`-remainder `l - 1` to `l`, whereas the finite extended graph returns to
layer `0`. -/
def layerWrapCorrection (S : Polynomial (ZMod 2)) (q : Polynomial (ZMod 2)) (l : ℕ) :
    AdjoinRoot q :=
  AdjoinRoot.mk q (wordRemainder S 0 + wordRemainder S l)

/-- The affine map `x ↦ α x + offset` of the [BS05] wrapped de Bruijn embedding (`α` the root of
`q`) selected by the bits `b1 b2 b3`, with the fourth Boolean `wrap` adding the finite-layer wrap
correction `layerWrapCorrection`. -/
def affineMap (S q : Polynomial (ZMod 2)) (b1 b2 b3 wrap : Bool) :
    AffineMap (AdjoinRoot q) :=
  { slope := AdjoinRoot.root q
    offset := deBruijnAffineOffset (s := s) (k := k) S q b1 b2 b3 +
      if wrap then layerWrapCorrection S q l else 0 }

/-- The sixteen affine maps, indexed by the binary digits of `j` (bits `b1`, `b2`, `b3`, `wrap` from
least to most significant). -/
def affineMaps (S q : Polynomial (ZMod 2)) : Fin 16 → AffineMap (AdjoinRoot q) :=
  fun j =>
    affineMap (s := s) (k := k) (l := l) S q
      (decide (j.val % 2 = 1))
      (decide (j.val % 4 ≥ 2))
      (decide (j.val % 8 ≥ 4))
      (decide (j.val ≥ 8))

/-- The index in `Fin 16` of the map with bits `b1 b2 b3 wrap`, inverse to the digit reading in
`affineMaps`. -/
def affineIndex (b1 b2 b3 wrap : Bool) : Fin 16 :=
  ⟨(if b1 then 1 else 0) +
      2 * (if b2 then 1 else 0) +
      4 * (if b3 then 1 else 0) +
      8 * (if wrap then 1 else 0), by
        cases b1 <;> cases b2 <;> cases b3 <;> cases wrap <;> simp⟩

@[simp] theorem affineMaps_affineIndex
    (S q : Polynomial (ZMod 2)) (b1 b2 b3 wrap : Bool) :
    affineMaps (s := s) (k := k) (l := l) S q
        (affineIndex b1 b2 b3 wrap) =
      affineMap (s := s) (k := k) (l := l) S q b1 b2 b3 wrap := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases wrap <;>
    rfl

end Maps

section Embedding

variable {S q : Polynomial (ZMod 2)}

/-- Embed an extended de Bruijn vertex after changing to the wrapped word frame.  The layer index
is read as a position in the primitive remainder cycle, whose period is `2 ^ s - 1`, so
`deBruijnFieldEmbedding_injective` gives injectivity when `l ≤ 2 ^ s - 1` and each layer's frame
is injective. -/
def vertexEmbed
    (frame : Fin l → (Fin k → Bool) → (Fin k → Bool))
    (S q : Polynomial (ZMod 2)) (v : DeBruijnVertex k l) : AdjoinRoot q :=
  deBruijnFieldEmbedding (s := s) S q (frame v.1 v.2) v.1.val

/-- The index of the affine map realizing the edge `branch` out of vertex `(i, w)`, computed from
the remainder carry bit at layer `i`, the last bit of the framed word, the branch, and whether `i`
is the last layer. -/
def affineNeighborIndex
    [NeZero k]
    (frame : Fin l → (Fin k → Bool) → (Fin k → Bool))
    (S : Polynomial (ZMod 2))
    (i : Fin l) (w : Fin k → Bool) (branch : Bool) : Fin 16 :=
  affineIndex
    (remainderCarryBit S i.val)
    (deBruijnAffineSecondBit (frame i w (lastBit : Fin k)) branch)
    (frame i w (lastBit : Fin k))
    (decide (i.val + 1 = l))

/-- The affine map realizing the edge `branch` out of vertex `(i, w)`. -/
def affineNeighborMap
    [NeZero k]
    (frame : Fin l → (Fin k → Bool) → (Fin k → Bool))
    (S q : Polynomial (ZMod 2))
    (i : Fin l) (w : Fin k → Bool) (branch : Bool) :
    AffineMap (AdjoinRoot q) :=
  affineMaps (s := s) (k := k) (l := l) S q
    (affineNeighborIndex frame S i w branch)

end Embedding

section Covariance

variable {S q : Polynomial (ZMod 2)}

/-- A frame changes the extended graph into the wrapped graph: the straight edge becomes a cyclic
shift and the flipped edge becomes a first-bit toggle after that shift. -/
structure FrameLaws [NeZero k] [NeZero l]
    (frame : Fin l → (Fin k → Bool) → (Fin k → Bool)) : Prop where
  straight : ∀ (i : Fin l) (w : Fin k → Bool),
    frame (nextLayer i) w = cyclicShift (frame i w)
  flipped : ∀ (i : Fin l) (w : Fin k → Bool),
    frame (nextLayer i) (flipBit w (deBruijnFlipIndex i)) =
      toggleFirst (cyclicShift (frame i w))

/-! The finite word-frame laws are the combinatorial input to the wrapped affine
construction.  The covariance theorem itself is
`PCP.BenSassonSudan.deBruijnAffine_neighbor_covariance`, where the primitive period and
quotient-wrap hypotheses are stated in their original form; the module
`PCP.BGHSV05.CSP.AffineCovariance` applies it to the concrete frame. -/

end Covariance

end FixedAffineEmbedding

end
end
end PCP.BGHSV05
