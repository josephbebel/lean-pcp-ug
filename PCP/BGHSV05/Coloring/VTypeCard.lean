import PCP.BGHSV05.Coloring.DeBruijnEmbedding

/-!
# A cardinality check for the Lemma 4.7 vertex types

A kernel-checked computation that the vertex-type set `L47VType` of the Lemma 4.7 coloring has at
most `2 ^ 14` elements, so a vertex type fits in `14` bits.
-/

open PCP PCP.BGHSV05

example : Fintype.card L47VType ≤ 2 ^ 14 := by
  decide +kernel
