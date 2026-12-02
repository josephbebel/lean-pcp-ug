import PCP.SlidingScale.Conjectures
import Mathlib.Logic.Relation

/-!
# Directed cut instances and their objective values
-/

namespace PCP.SlidingScale

noncomputable section

/-- Reachability from `u` to `v` using only the directed edges in `E`: the
reflexive-transitive closure of "there is a surviving edge `(x, y) ∈ E`". -/
def Reaches {n : ℕ} (E : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => (x, y) ∈ E) u v

/-- Every vertex reaches itself. -/
theorem Reaches.refl {n : ℕ} (E : Finset (Fin n × Fin n)) (u : Fin n) : Reaches E u u :=
  Relation.ReflTransGen.refl

/-- Extending a reachable path by one surviving edge. -/
theorem Reaches.tail {n : ℕ} {E : Finset (Fin n × Fin n)} {u v w : Fin n}
    (h : Reaches E u v) (h' : (v, w) ∈ E) : Reaches E u w :=
  Relation.ReflTransGen.tail h h'

/-- With no surviving edges at all, the only vertex reachable from `u` is `u` itself. -/
theorem reaches_empty {n : ℕ} {u v : Fin n} (h : Reaches (∅ : Finset (Fin n × Fin n)) u v) :
    u = v := by
  induction h with
  | refl => rfl
  | tail _ h' => exact absurd h' (by simp)

/-- A finite directed graph on `Fin nVertices`, together with a set of source-sink pairs to
separate. This is the input format of both Directed Multicut and Directed Sparsest Cut. -/
structure DirectedCutInstance where
  /-- number of vertices -/
  nVertices : ℕ
  /-- the directed edges -/
  edges : Finset (Fin nVertices × Fin nVertices)
  /-- the source-sink pairs to separate -/
  pairs : Finset (Fin nVertices × Fin nVertices)

namespace DirectedCutInstance

variable (I : DirectedCutInstance)

/-- The number of edges. -/
def nEdges : ℕ := I.edges.card

/-- The number of source-sink pairs. -/
def nPairs : ℕ := I.pairs.card

/-- The instance size, in the shape of `PCP.SlidingScale.BundledProjectionGame.size`: vertices,
edges, and pairs together. -/
def size : ℕ := I.nVertices + I.nEdges + I.nPairs

/-- The edges surviving the deletion of `D`. -/
def survivors (D : Finset (Fin I.nVertices × Fin I.nVertices)) :
    Finset (Fin I.nVertices × Fin I.nVertices) :=
  I.edges \ D

/-- `D` separates every source-sink pair: after deleting `D`, no pair is reachable. -/
def Separates (D : Finset (Fin I.nVertices × Fin I.nVertices)) : Prop :=
  ∀ p ∈ I.pairs, ¬ Reaches (I.survivors D) p.1 p.2

open Classical in
/-- The source-sink pairs of `I` that deleting `D` separates. -/
def SeparatedPairs (D : Finset (Fin I.nVertices × Fin I.nVertices)) :
    Finset (Fin I.nVertices × Fin I.nVertices) :=
  I.pairs.filter fun p => ¬ Reaches (I.survivors D) p.1 p.2

/-- No source-sink pair is trivial (a vertex paired with itself). Every pair of a `Proper`
instance can in principle be separated, e.g. by deleting every edge
(`separates_edges_of_proper`). -/
def Proper : Prop := ∀ p ∈ I.pairs, p.1 ≠ p.2

/-- Deleting every edge separates every pair, provided no pair is trivial: with no surviving
edges, every reachability claim collapses to equality of endpoints (`reaches_empty`), which
`Proper` rules out. -/
theorem separates_edges_of_proper (hP : I.Proper) : I.Separates I.edges := by
  intro p hp hr
  rw [survivors, Finset.sdiff_self] at hr
  exact hP p hp (reaches_empty hr)

/-- **Directed Multicut** (§5 item 3): the minimum cardinality of a set of edges whose deletion
separates every source-sink pair.

`0` is the junk value of `sInf` on the empty set, which occurs exactly when no deletion
separates every pair, e.g. when some pair is trivial (`p.1 = p.2`).  Under `Proper` the set is
nonempty (deleting every edge separates every pair), so the value is a true minimum, at most
the number of edges (`multicutValue_le_nEdges`). -/
def multicutValue : ℕ :=
  sInf {k : ℕ | ∃ D ⊆ I.edges, D.card = k ∧ I.Separates D}

/-- Multicut never needs more than every edge, provided the instance is `Proper` (so that
deleting every edge is a valid witness). -/
theorem multicutValue_le_nEdges (hP : I.Proper) : I.multicutValue ≤ I.nEdges :=
  Nat.sInf_le ⟨I.edges, Finset.Subset.refl _, rfl, I.separates_edges_of_proper hP⟩

/-- **Directed Sparsest Cut** (§5 item 4): the minimum ratio of deleted edges to separated
pairs, over deletions that separate at least one pair.

`0` is the junk value of `sInf` on the empty set, which occurs exactly when no deletion
separates any pair at all (e.g. `I.pairs = ∅`). -/
def sparsestCutValue : ℝ :=
  sInf {r : ℝ | ∃ D ⊆ I.edges, (I.SeparatedPairs D).Nonempty ∧
    r = (D.card : ℝ) / ((I.SeparatedPairs D).card : ℝ)}

/-- `sparsestCutValue` is always nonnegative: every element of its defining set is a ratio of
naturals, and `Real.sInf_nonneg` handles the (otherwise junk-valued) empty case uniformly. -/
theorem sparsestCutValue_nonneg : 0 ≤ I.sparsestCutValue :=
  Real.sInf_nonneg (by rintro r ⟨D, -, -, rfl⟩; positivity)

end DirectedCutInstance

/-- The YES side of a Directed Multicut gap: the instance has a separating edge set of size at
most `t`. -/
def DirectedMulticutYes (t : ℝ) (I : DirectedCutInstance) : Prop :=
  (I.multicutValue : ℝ) ≤ t

/-- The NO side of a Directed Multicut gap: every separating edge set has size at least `t`. -/
def DirectedMulticutNo (t : ℝ) (I : DirectedCutInstance) : Prop :=
  t ≤ (I.multicutValue : ℝ)

/-- The YES side of a Directed Sparsest Cut gap: the instance has a deletion of ratio at most
`t`. -/
def DirectedSparsestCutYes (t : ℝ) (I : DirectedCutInstance) : Prop :=
  I.sparsestCutValue ≤ t

/-- The NO side of a Directed Sparsest Cut gap: every deletion has ratio at least `t`. -/
def DirectedSparsestCutNo (t : ℝ) (I : DirectedCutInstance) : Prop :=
  t ≤ I.sparsestCutValue

/--
**Hardness up to polynomial factors** for a minimisation problem on `DirectedCutInstance`,
in the shape §5 items 3–4 assert.

Both Directed Multicut and Directed Sparsest Cut are minimisation problems: a solver tries to
make the produced instance's optimum (`multicutValue` or `sparsestCutValue`) small.
"Hardness up to polynomial factors" is a size-aware gap-preserving reduction
(`SizedGapReduction`) from `P` to `Yes`/`No` at threshold `t`, where:

* YES instances of `P` map to instances of value at most a fixed constant `V > 0`;
* NO instances of `P` map to instances of value at least `N ^ c * V`, where `N` is the size of
  the produced instance and `c > 0` is an exponent independent of the input.

Distinguishing optimum `≤ V` from optimum `≥ N ^ c * V` rules out any `N ^ c`-approximation
algorithm.  `bound` additionally keeps the produced instance polynomially sized in the input
size `n` (`PolyInN`), as in `PCP.SlidingScale.LabelCoverReduction`. -/
def DirectedCutHardness (P : SizedPromiseProblem)
    (Yes No : ℝ → DirectedCutInstance → Prop) : Prop :=
  ∃ (c V : ℝ) (bound : ℕ → ℕ), 0 < c ∧ 0 < V ∧ PolyInN (fun n => (bound n : ℝ)) ∧
    Nonempty (SizedGapReduction (fun s : Σ n : ℕ, P.Inst n => s.1) DirectedCutInstance.size
      (fun s : Σ n : ℕ, P.Inst n => P.Yes s.2) (fun s : Σ n : ℕ, P.Inst n => P.No s.2)
      (fun I => Yes V I) (fun I => No ((DirectedCutInstance.size I : ℝ) ^ c * V) I)
      bound)

end

end PCP.SlidingScale
