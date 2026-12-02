import UniqueGames.DKKMS.Statements

/-!
# Headline statements of Khot–Minzer–Safra

Reference: Subhash Khot, Dor Minzer, Muli Safra, *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, ECCC TR16-124 (Revision 1).

This file states the paper's headline consequences for Independent Set and Vertex Cover, and the
elementary complementation that carries the first to the second.  The reduction itself is
formalized in the component `UniqueGames.KMS`; its NO case is conditional on the paper's
Grassmann hypothesis (`UniqueGames.KMS.OuterPoints.GrassmannMain2`).

`GapReduces` and `BundledGraph` are from `UniqueGames.DKKMS.Statements`.  `GapReduces` asks only
for a map of instances, with no efficiency requirement; the polynomial-time form of the
Independent Set statement is `Hardness.IndependentSetStatementPoly`.
-/

namespace Hardness

open UniqueGames.DKKMS
open scoped BigOperators

noncomputable section

/-- A set of vertices is **independent** when no edge has both endpoints inside it. -/
def IsIndependent (G : BundledGraph) (S : Finset (Fin G.n)) : Prop :=
  ∀ e ∈ G.edges, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

/-- A set of vertices is a **vertex cover** when every edge has an endpoint inside it. -/
def IsVertexCover (G : BundledGraph) (C : Finset (Fin G.n)) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ C ∨ e.2 ∈ C

/-- The complement of an independent set is a vertex cover, and conversely.

This is the elementary duality that turns Independent Set hardness into Vertex Cover hardness. -/
theorem isVertexCover_compl_iff (G : BundledGraph) (S : Finset (Fin G.n)) :
    IsVertexCover G Sᶜ ↔ IsIndependent G S := by
  classical
  constructor
  · intro h e he hmem
    rcases h e he with hc | hc
    · exact (Finset.mem_compl.mp hc) hmem.1
    · exact (Finset.mem_compl.mp hc) hmem.2
  · intro h e he
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact h e he ⟨by simpa using h1, by simpa using h2⟩

/-- The YES side of `GapIS(α, β)`: some independent set has density at least `α`. -/
def GapISYes (α : ℝ) (G : BundledGraph) : Prop :=
  ∃ S : Finset (Fin G.n), IsIndependent G S ∧ α * (G.n : ℝ) ≤ (S.card : ℝ)

/-- The NO side of `GapIS(α, β)`: every independent set has density at most `β`. -/
def GapISNo (β : ℝ) (G : BundledGraph) : Prop :=
  ∀ S : Finset (Fin G.n), IsIndependent G S → (S.card : ℝ) ≤ β * (G.n : ℝ)

/-- **`GapIS(α, β)` hardness relative to a source promise problem**: a map of instances
(`GapReduces`, with no efficiency requirement) sending YES instances of the source to graphs with
an independent set of density at least `α`, and NO instances to graphs all of whose independent
sets have density at most `β`. -/
def GapISHardness {S : Type*} (srcYes srcNo : S → Prop) (α β : ℝ) : Prop :=
  GapReduces srcYes srcNo (GapISYes α) (GapISNo β)

/-- **The paper's Independent Set consequence**, relative to a source promise problem: for every
`ε > 0`, `GapIS(1 − 1/√2 − ε, ε)` hardness from `srcYes`/`srcNo`.

In the paper this is NP-hardness.  `GapISHardness` asks only for a map of instances, and for a
promise problem such a map exists as soon as the target has one YES and one NO instance (send YES
instances to the first and everything else to the second; `Hardness.gapISHardness_of_degenerate`).
The statement with a polynomial-time reduction, as in the paper, is
`Hardness.IndependentSetStatementPoly`. -/
def IndependentSetStatement {S : Type*} (srcYes srcNo : S → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → GapISHardness srcYes srcNo (1 - 1 / Real.sqrt 2 - ε) ε

/-- The Vertex Cover inapproximability ratio `(1 − β)/(1 − α)` implied by `GapIS(α, β)`: a graph
with an independent set of density `α` has a vertex cover of density `1 − α`, while in the NO case
every vertex cover has density at least `1 − β`.  The paper's Vertex Cover consequence is the
ratio `√2 − o(1)` (`vertexCoverRatio_at_zero`). -/
def VertexCoverRatio (α β : ℝ) : ℝ := (1 - β) / (1 - α)

/-- At `α = 1 − 1/√2` and `β = 0` the Vertex Cover ratio is exactly `√2`, the limit of the ratio for
`α = 1 − 1/√2 − ε`, `β = ε` as `ε → 0`; this is the numerical content of the paper's abstract. -/
theorem vertexCoverRatio_at_zero :
    VertexCoverRatio (1 - 1 / Real.sqrt 2) 0 = Real.sqrt 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold VertexCoverRatio
  rw [sub_zero, sub_sub_cancel]
  field_simp

end

end Hardness
