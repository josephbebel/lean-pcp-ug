import Hardness.IndependentSet
import UniqueGames.DKKMS.GameEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace Hardness

open UniqueGames.DKKMS

noncomputable section

namespace BundledGraph

/-- The `n * n`-bit incidence table of the edge set, laid out along
`finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)`. -/
def edgeBits (G : BundledGraph) : List Bool :=
  List.ofFn fun i : Fin (G.n * G.n) => decide (finProdFinEquiv.symm i ∈ G.edges)

/-- The bit-string encoding of a bundled graph: the vertex count in unary, then the incidence
table, separated by the self-delimiting wire pair. -/
def encode (G : BundledGraph) : List Bool :=
  wirePair (UniqueGames.DKKMS.unary G.n) (edgeBits G)

open Turing.MultiTapeTM in
/-- Assemble the graph encoding from its computed vertex count and incidence table. -/
theorem encode_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {graph : α → BundledGraph}
    (hcount : ComputableInPolyTime (fun x => (graph x).n) input encUnary)
    (hedges : ComputableInPolyTime (fun x => edgeBits (graph x)) input encBits) :
    ComputableInPolyTime (fun x => encode (graph x)) input encBits :=
  wirePair_computableInPolyTime.comp
    (((ComputableInPolyTime.bitsReplicate true).comp hcount).pair hedges)

/-- Write a row-major adjacency table from its vertex count and cell function. -/
def writeAdjacency (n : ℕ) (adj : ℕ → ℕ → Bool) : List Bool :=
  wirePair (UniqueGames.DKKMS.unary n) ((List.range (n * n)).map fun i => adj (i / n) (i % n))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem writeAdjacency_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hadj : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => adj p.1 p.2.1 p.2.2)
      (encPair input (encPair encUnary encUnary)) encBool) :
    ComputableInPolyTime (fun x => writeAdjacency (n x) (adj x)) input encBits := by
  have hsrc := fst input encUnary
  have hi := snd input encUnary
  have hsize := hn.comp hsrc
  have hcell := hadj.comp (hsrc.prod ((unary_div' hi hsize).prod (unary_mod' hi hsize)))
  have htable := mapToBitsWithInput (f := fun x i => adj x (i / n x) (i % n x))
    (range.comp (unary_mul' hn hn)) hcell
  exact wirePair_computableInPolyTime.comp (((bitsReplicate true).comp hn).prod htable)

theorem writeAdjacency_eq (G : BundledGraph) (adj : ℕ → ℕ → Bool)
    (hcorrect : ∀ u v : Fin G.n, adj u v = decide ((u, v) ∈ G.edges)) :
    writeAdjacency G.n adj = encode G := by
  unfold writeAdjacency encode
  apply congrArg (wirePair (UniqueGames.DKKMS.unary G.n))
  let cell := fun i : ℕ => adj (i / G.n) (i % G.n)
  have tableEq :
      ((List.range (G.n * G.n)).map cell) =
        (List.ofFn fun i : Fin (G.n * G.n) => cell i.val) := by
    apply List.ext_getElem <;> simp
  change ((List.range (G.n * G.n)).map cell) = edgeBits G
  rw [tableEq]
  unfold edgeBits
  apply congrArg List.ofFn
  funext i
  exact hcorrect (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- A polynomial-time adjacency test and unary vertex count suffice to write the graph. -/
theorem encode_computableInPolyTime_of_adjacency {α : Type} {input : α ↪ List Bool}
    {graph : α → BundledGraph} {adj : α → ℕ → ℕ → Bool}
    (hcount : ComputableInPolyTime (fun x => (graph x).n) input encUnary)
    (hadj : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => adj p.1 p.2.1 p.2.2)
      (encPair input (encPair encUnary encUnary)) encBool)
    (hcorrect : ∀ (x : α) (u v : Fin (graph x).n),
      adj x u v = decide ((u, v) ∈ (graph x).edges)) :
    ComputableInPolyTime (fun x => encode (graph x)) input encBits := by
  apply (writeAdjacency_computableInPolyTime hcount hadj).of_enc_eq
  intro x
  exact (writeAdjacency_eq (graph x) (adj x) (hcorrect x)).symm

/-- The edge set read back out of a bit table. -/
def decodeEdges (n : ℕ) (eb : List Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => UniqueGames.DKKMS.bitAt eb (finProdFinEquiv p) = true

/-- Reassemble a graph from a decoded vertex count and table.  Fails when the decoded edge set is
empty: `BundledGraph` requires a nonempty edge set, so the empty table is not the encoding of any
instance. -/
def build (n : ℕ) (eb : List Bool) : Option BundledGraph :=
  if h : (decodeEdges n eb).Nonempty then
    some { n := n, edges := decodeEdges n eb, edges_nonempty := h }
  else none

/-- The decoder: parse the `pair`, then `build`. -/
def decode? (l : List Bool) : Option BundledGraph :=
  match decodeWirePair? l with
  | none => none
  | some (a, eb) => build a.length eb

theorem decodeEdges_edgeBits (G : BundledGraph) :
    decodeEdges G.n (edgeBits G) = G.edges := by
  ext p
  simp only [decodeEdges, edgeBits, Finset.mem_filter, Finset.mem_univ, true_and,
    UniqueGames.DKKMS.bitAt_ofFn, Equiv.symm_apply_apply, decide_eq_true_eq]

/-- Two bundled graphs with the same vertex count and the same edge set are equal: the third
field is a proof.  Stated with `HEq` on the edges because their type depends on the count. -/
theorem ext' {G₁ G₂ : BundledGraph} (hn : G₁.n = G₂.n) (he : HEq G₁.edges G₂.edges) :
    G₁ = G₂ := by
  obtain ⟨n₁, e₁, h₁⟩ := G₁
  obtain ⟨n₂, e₂, h₂⟩ := G₂
  simp only at hn he
  subst hn
  simp only [heq_eq_eq] at he
  subst he
  rfl

theorem build_edgeBits (G : BundledGraph) : build G.n (edgeBits G) = some G := by
  have hedges := decodeEdges_edgeBits G
  have hne : (decodeEdges G.n (edgeBits G)).Nonempty := by
    rw [hedges]; exact G.edges_nonempty
  simp only [build, hne, ↓reduceDIte, Option.some_inj]
  exact ext' rfl (heq_of_eq hedges)

/-- **Round trip.**  Decoding the encoding of a bundled graph returns it. -/
theorem decode?_encode (G : BundledGraph) : decode? (encode G) = some G := by
  have h : decode? (encode G) = build G.n (edgeBits G) := by
    simp [decode?, encode]
  rw [h, build_edgeBits]

end BundledGraph

/-- The instance encoding of `BundledGraph` used by the statements below. -/
def bundledGraphEncoding : InstanceEncoding BundledGraph where
  encode := BundledGraph.encode
  decode? := BundledGraph.decode?
  decode?_encode := BundledGraph.decode?_encode

/-- A single self-loop-free edge on two vertices.  Recorded so that `BundledGraph` is known to be
nonempty, which is what `GapReducesPoly.gapReduces` needs to produce a total map into it. -/
def trivialGraph : BundledGraph where
  n := 2
  edges := {(0, 1)}
  edges_nonempty := ⟨(0, 1), Finset.mem_singleton_self _⟩

instance : Nonempty BundledGraph := ⟨trivialGraph⟩

end

end Hardness
