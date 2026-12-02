import UniqueGames.DKKMS.Reduction.Weight
import Games.LabelCover.Basic

/-!
# Weighted bipartite constraint graphs

The instances built in Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of
the 2-to-1 Games Conjecture?", are bipartite constraint graphs with a weighted edge distribution:
an edge is drawn by picking `U ∈ 𝒰` uniformly, then restricting each of its `k` equations
independently with a `β`-biased coin, then picking two nested subspaces uniformly. The `β`-biased
step gives different edges different masses, so the value of an assignment is a weighted, not a
uniform, fraction of satisfied constraints.

`Games.LabelCover.value` (in `Games.LabelCover.Basic`) is a uniform edge average
(`numSatisfied / edges.card`). This file therefore introduces a structure with the features
Section 4.2 needs, together with the transport of games along equivalences of vertices, edges and
alphabets.

## How `WeightedGame` differs from `Games.LabelCover.Basic`

| | `Games.LabelCover.Basic` | `UniqueGames.DKKMS.WeightedGame` |
|---|---|---|
| edge distribution | uniform on `edges : Finset (A × B)` | an explicit `weight : Ed → ℝ` summing to `1` |
| edge type | a *pair* of endpoints | an abstract index `Ed` with `left`/`right` maps |
| alphabets | two fixed types `Σ_A`, `Σ_B` | *dependent* families `LA : A → Type`, `LB : B → Type` |
| constraint | `Finset (Σ_A × Σ_B)` per edge | a `Prop`-valued relation per edge |

The last two differences come from the construction:

* the same pair `(𝒞, (V,L'))` of endpoints can be reached along different random choices (the
  `β`-biased restriction is part of the edge, not of its endpoints), so the edge set is not a set
  of pairs;
* the alphabet at a left vertex is the space of linear functions on that vertex's subspace, which
  is a different type for each vertex. The paper writes both alphabets as `{0,1}^ℓ` and suppresses
  the identification; the dependent family avoids choosing bases.

`value_uniform` shows that with uniform weights the value is `(#satisfied)/(#edges)`, which is
`Games.LabelCover.value`.

## Main definitions

* `UniqueGames.DKKMS.WeightedGame`: the structure.
* `UniqueGames.DKKMS.WeightedGame.value`: the weighted fraction of satisfied constraints.
* `UniqueGames.DKKMS.WeightedGame.IsDTo1`: every edge constraint is the graph of a map from the
  left alphabet to the right alphabet all of whose fibres have exactly `d` elements.
* `UniqueGames.DKKMS.WeightedGame.constAlphabet`, `reindexVertices`: the two transports along
  equivalences, with `value_toConstAssignment`, `value_reindexVertices` and the corresponding
  `IsDTo1` lemmas.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-- A **weighted bipartite constraint graph**: vertex sets `A`, `B` with dependent alphabets
`LA`, `LB`, an abstract edge index `Ed` carrying a probability weight, and a `Prop`-valued
constraint per edge. -/
structure WeightedGame (A B Ed : Type*) (LA : A → Type*) (LB : B → Type*) where
  /-- The edges, on which the distribution lives (edges of weight `0` may also be listed). -/
  edges : Finset Ed
  /-- The probability of drawing an edge. -/
  weight : Ed → ℝ
  /-- The left endpoint of an edge. -/
  left : Ed → A
  /-- The right endpoint of an edge. -/
  right : Ed → B
  /-- The constraint on an edge, relating a label of its left endpoint to one of its right. -/
  accepts : ∀ e : Ed, LA (left e) → LB (right e) → Prop
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ e ∈ edges, 0 ≤ weight e
  /-- Weights sum to one: the edge distribution is a probability distribution. -/
  weight_total : ∑ e ∈ edges, weight e = 1

namespace WeightedGame

variable {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
variable {LA' : A → Type*} {LB' : B → Type*}

/-- An assignment labels every vertex on both sides. -/
structure Assignment (G : WeightedGame A B Ed LA LB) where
  /-- The labels of the left vertices. -/
  labelA : ∀ a, LA a
  /-- The labels of the right vertices. -/
  labelB : ∀ b, LB b

variable (G : WeightedGame A B Ed LA LB)

/-- The edge weight is a probability weight in the sense of `IsProbWeight`
(`UniqueGames.DKKMS.Reduction.Weight`). -/
theorem isProbWeight_weight : IsProbWeight G.edges G.weight :=
  ⟨G.weight_nonneg, G.weight_total⟩

/-- An assignment satisfies an edge when the constraint accepts the two labels. -/
def Satisfies (c : G.Assignment) (e : Ed) : Prop :=
  G.accepts e (c.labelA (G.left e)) (c.labelB (G.right e))

open Classical in
/-- **The value of an assignment**: the weighted fraction of satisfied constraints. -/
def value (c : G.Assignment) : ℝ :=
  wexp G.edges G.weight fun e => if G.Satisfies c e then (1 : ℝ) else 0

theorem value_nonneg (c : G.Assignment) : 0 ≤ G.value c := by
  classical
  refine G.isProbWeight_weight.wexp_nonneg fun e _ => ?_
  split <;> norm_num

theorem value_le_one (c : G.Assignment) : G.value c ≤ 1 := by
  classical
  refine G.isProbWeight_weight.wexp_le fun e _ => ?_
  split <;> norm_num

/-- An assignment satisfying every edge has value `1`. -/
theorem value_eq_one_of_forall {c : G.Assignment} (h : ∀ e ∈ G.edges, G.Satisfies c e) :
    G.value c = 1 := by
  classical
  rw [value, wexp, Finset.sum_congr rfl (fun e he => by rw [ite_eq_left (h e he), mul_one] :
      ∀ e ∈ G.edges, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0) = G.weight e),
    G.weight_total]

/-- **The weighted analogue of `value_ge_of_removal`.** If an assignment satisfies every edge
outside a set `R ⊆ edges` of total weight at most `δ`, its value is at least `1 - δ`.

Compare `UniqueGames.DKKMS.value_ge_of_removal` in `UniqueGames.DKKMS.Statements`, the unweighted
`LabelCover` version, which likewise needs the fraction of edges removed rather than the fraction
of vertices. -/
theorem value_ge_of_bad_weight {c : G.Assignment} {R : Finset Ed} {δ : ℝ}
    (hR : R ⊆ G.edges) (h : ∀ e ∈ G.edges, e ∉ R → G.Satisfies c e)
    (hδ : ∑ e ∈ R, G.weight e ≤ δ) :
    1 - δ ≤ G.value c := by
  classical
  have hsplit : ∑ e ∈ G.edges, G.weight e
      = ∑ e ∈ R, G.weight e + ∑ e ∈ G.edges \ R, G.weight e := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hR]
  have hstep : ∑ e ∈ G.edges \ R, G.weight e
      = ∑ e ∈ G.edges \ R, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_sdiff] at he
    rw [ite_eq_left (h e he.1 he.2), mul_one]
  have hmono : ∑ e ∈ G.edges \ R, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0)
      ≤ ∑ e ∈ G.edges, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun e he _ => ?_
    have hpos : (0 : ℝ) ≤ if G.Satisfies c e then (1 : ℝ) else 0 := by split <;> norm_num
    exact mul_nonneg (G.weight_nonneg e he) hpos
  have hge : ∑ e ∈ G.edges \ R, G.weight e ≤ G.value c := by
    rw [value, wexp, hstep]; exact hmono
  have := G.weight_total
  linarith

/-! ## The `d`-to-`1` property -/

/-- **`d`-to-`1`**: every edge constraint is the graph of a total map from the left alphabet to
the right alphabet, and every fibre of that map has exactly `d` elements.

This is the dependent-alphabet version of `Games.LabelCover.IsDTo1Constraint` and matches the
paper's definition. The graph clause is needed: fibre counts for an arbitrary relation do not give
the projection map that the squaring step uses. -/
def IsDTo1 (d : ℕ) : Prop :=
  ∀ e ∈ G.edges, ∃ f : LA (G.left e) → LB (G.right e),
    (∀ σ σ', G.accepts e σ σ' ↔ f σ = σ') ∧
      ∀ σ' : LB (G.right e), Nat.card {σ : LA (G.left e) // f σ = σ'} = d

/-- A Unique Game is the `1`-to-`1` case. -/
def IsUniqueGame : Prop := G.IsDTo1 1

/-! ## Uniform weights recover `Games.LabelCover.value` -/

open Classical in
/-- **With uniform weights, `value` is the unweighted satisfied fraction**, as in
`Games.LabelCover.value`. -/
theorem value_uniform [DecidableEq Ed] (c : G.Assignment)
    (hu : ∀ e ∈ G.edges, G.weight e = ((G.edges.card : ℝ))⁻¹) :
    G.value c = ((G.edges.filter fun e => G.Satisfies c e).card : ℝ) / (G.edges.card : ℝ) := by
  classical
  have hcard : G.edges.Nonempty := by
    rw [← Finset.card_pos]
    by_contra hc
    have h0 : G.edges = ∅ := Finset.card_eq_zero.1 (by omega)
    have := G.weight_total
    rw [h0] at this
    simp at this
  have hne : ((G.edges.card : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hcard)
  rw [value, wexp, Finset.sum_congr rfl (fun e he =>
      by rw [hu e he] : ∀ e ∈ G.edges, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0)
        = ((G.edges.card : ℝ))⁻¹ * (if G.Satisfies c e then (1 : ℝ) else 0)),
    ← Finset.mul_sum, Finset.sum_boole]
  rw [div_eq_inv_mul]

/-! ## Transport along equivalences

`BundledGame` has vertex sets `Fin nA`/`Fin nB` and constant alphabets `Fin sA`/`Fin sB`, while the
games built in the reduction have abstract vertices and dependent alphabets. The transport between
the two is done in two steps, alphabets first, so that every later cast is non-dependent.

* `constAlphabet` replaces `LA a` by a fixed `Fin sA`, leaving the vertices alone. A dependent
  family is involved, but no vertex is moved, so no transport over a vertex equality arises.
* `reindexVertices` then moves the vertices and the edge index, with the alphabets already
  constant, so an assignment is an ordinary function and reindexing is composition.

Doing both at once would require transporting a label along `eA (eA.symm a) = a`, a propositional
equality between types.
-/

/-- **Normalize the alphabets.**  Relabel each vertex's alphabet by a fixed `Fin sA` / `Fin sB`. -/
def constAlphabet (G : WeightedGame A B Ed LA LB) {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) :
    WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB) where
  edges := G.edges
  weight := G.weight
  left := G.left
  right := G.right
  accepts e x y := G.accepts e ((eLA (G.left e)).symm x) ((eLB (G.right e)).symm y)
  weight_nonneg := G.weight_nonneg
  weight_total := G.weight_total

@[simp] theorem constAlphabet_edges (G : WeightedGame A B Ed LA LB) {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) :
    (G.constAlphabet eLA eLB).edges = G.edges := rfl

@[simp] theorem constAlphabet_weight (G : WeightedGame A B Ed LA LB) {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) :
    (G.constAlphabet eLA eLB).weight = G.weight := rfl

@[simp] theorem constAlphabet_left (G : WeightedGame A B Ed LA LB) {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) :
    (G.constAlphabet eLA eLB).left = G.left := rfl

/-- An assignment, relabelled forward. -/
def toConstAssignment {G : WeightedGame A B Ed LA LB} {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) (c : G.Assignment) :
    (G.constAlphabet eLA eLB).Assignment where
  labelA a := eLA a (c.labelA a)
  labelB b := eLB b (c.labelB b)

/-- An assignment, relabelled back. Completeness uses the forward direction and soundness the
backward one. -/
def ofConstAssignment {G : WeightedGame A B Ed LA LB} {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB)
    (c : (G.constAlphabet eLA eLB).Assignment) : G.Assignment where
  labelA a := (eLA a).symm (c.labelA a)
  labelB b := (eLB b).symm (c.labelB b)

theorem satisfies_toConstAssignment {G : WeightedGame A B Ed LA LB} {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) (c : G.Assignment) (e : Ed) :
    (G.constAlphabet eLA eLB).Satisfies (toConstAssignment eLA eLB c) e ↔ G.Satisfies c e := by
  show G.accepts e ((eLA (G.left e)).symm (eLA (G.left e) (c.labelA (G.left e))))
      ((eLB (G.right e)).symm (eLB (G.right e) (c.labelB (G.right e)))) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem satisfies_ofConstAssignment {G : WeightedGame A B Ed LA LB} {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB)
    (c : (G.constAlphabet eLA eLB).Assignment) (e : Ed) :
    G.Satisfies (ofConstAssignment eLA eLB c) e
      ↔ (G.constAlphabet eLA eLB).Satisfies c e := Iff.rfl

open Classical in
/-- Values agree whenever the satisfied edges do. -/
theorem value_congr_of_satisfies {G : WeightedGame A B Ed LA LB} {G' : WeightedGame A B Ed LA' LB'}
    (hedges : G'.edges = G.edges) (hweight : G'.weight = G.weight)
    {c : G.Assignment} {c' : G'.Assignment}
    (h : ∀ e ∈ G.edges, (G'.Satisfies c' e ↔ G.Satisfies c e)) :
    G'.value c' = G.value c := by
  classical
  rw [value, value, wexp, wexp, hedges, hweight]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hs : G.Satisfies c e
  · rw [ite_eq_left hs, ite_eq_left ((h e he).2 hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun hc => hs ((h e he).1 hc))]

open Classical in
/-- **Normalizing the alphabets preserves the value**, in both directions. -/
theorem value_toConstAssignment (G : WeightedGame A B Ed LA LB) {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) (c : G.Assignment) :
    (G.constAlphabet eLA eLB).value (toConstAssignment eLA eLB c) = G.value c :=
  value_congr_of_satisfies (G := G) (G' := G.constAlphabet eLA eLB) rfl rfl
    fun e _ => satisfies_toConstAssignment eLA eLB c e

open Classical in
theorem value_ofConstAssignment (G : WeightedGame A B Ed LA LB) {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB)
    (c : (G.constAlphabet eLA eLB).Assignment) :
    G.value (ofConstAssignment eLA eLB c) = (G.constAlphabet eLA eLB).value c :=
  (value_congr_of_satisfies (G := G.constAlphabet eLA eLB) (G' := G) rfl rfl
    fun e _ => satisfies_ofConstAssignment eLA eLB c e)

/-! ## Step two: moving the vertices

With the alphabets already constant, an assignment is an ordinary function and reindexing is
composition; no transport over a type equality is needed.
-/

/-- **Reindex the vertices and the edge index** along equivalences `eA`, `eB`, `eE`: edge `e'` of
the new game is edge `eE e'` of `G`, with endpoints pulled back along `eA`, `eB`. -/
def reindexVertices {sA sB : ℕ} (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB))
    {A' B' Ed' : Type*} (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed) :
    WeightedGame A' B' Ed' (fun _ => Fin sA) (fun _ => Fin sB) where
  edges := G.edges.map eE.symm.toEmbedding
  weight e' := G.weight (eE e')
  left e' := eA.symm (G.left (eE e'))
  right e' := eB.symm (G.right (eE e'))
  accepts e' x y := G.accepts (eE e') x y
  weight_nonneg e' he' := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he'
    rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact G.weight_nonneg e he
  weight_total := by
    rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans G.weight_total
    rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

/-- An assignment, reindexed forward. -/
def toReindexAssignment {sA sB : ℕ} {G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)}
    {A' B' Ed' : Type*} (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed) (c : G.Assignment) :
    (G.reindexVertices eA eB eE).Assignment where
  labelA a' := c.labelA (eA a')
  labelB b' := c.labelB (eB b')

/-- An assignment, reindexed back. -/
def ofReindexAssignment {sA sB : ℕ} {G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)}
    {A' B' Ed' : Type*} (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (c : (G.reindexVertices eA eB eE).Assignment) : G.Assignment where
  labelA a := c.labelA (eA.symm a)
  labelB b := c.labelB (eB.symm b)

theorem satisfies_toReindexAssignment {sA sB : ℕ}
    {G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)} {A' B' Ed' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed) (c : G.Assignment) (e' : Ed') :
    (G.reindexVertices eA eB eE).Satisfies (toReindexAssignment eA eB eE c) e'
      ↔ G.Satisfies c (eE e') := by
  show G.accepts (eE e') (c.labelA (eA (eA.symm (G.left (eE e')))))
      (c.labelB (eB (eB.symm (G.right (eE e'))))) ↔ _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem satisfies_ofReindexAssignment {sA sB : ℕ}
    {G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)} {A' B' Ed' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (c : (G.reindexVertices eA eB eE).Assignment) (e' : Ed') :
    G.Satisfies (ofReindexAssignment eA eB eE c) (eE e')
      ↔ (G.reindexVertices eA eB eE).Satisfies c e' := by
  show G.accepts (eE e') (c.labelA (eA.symm (G.left (eE e'))))
      (c.labelB (eB.symm (G.right (eE e')))) ↔ _
  rfl

open Classical in
/-- **Reindexing preserves the value.**  The edge sum transports along `eE`. -/
theorem value_reindexVertices {sA sB : ℕ}
    (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)) {A' B' Ed' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (c : G.Assignment) (c' : (G.reindexVertices eA eB eE).Assignment)
    (h : ∀ e' : Ed', (G.reindexVertices eA eB eE).Satisfies c' e' ↔ G.Satisfies c (eE e')) :
    (G.reindexVertices eA eB eE).value c' = G.value c := by
  classical
  rw [value, value, wexp, wexp]
  show ∑ e' ∈ G.edges.map eE.symm.toEmbedding,
      G.weight (eE e') * (if (G.reindexVertices eA eB eE).Satisfies c' e' then (1 : ℝ) else 0)
    = _
  rw [Finset.sum_map]
  have key : ∀ e : Ed, (G.reindexVertices eA eB eE).Satisfies c' (eE.symm e) ↔ G.Satisfies c e := by
    intro e
    have hkey := h (eE.symm e)
    rwa [Equiv.apply_symm_apply] at hkey
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  by_cases hs : G.Satisfies c e
  · rw [ite_eq_left ((key e).2 hs), ite_eq_left hs]
  · rw [ite_eq_right (fun hc => hs ((key e).1 hc)), ite_eq_right hs]


/-! ## The constraint degree survives both steps -/

/-- Normalizing the alphabets does not change the fibre count: the fibres correspond under the
relabelling. -/
theorem isDTo1_constAlphabet {G : WeightedGame A B Ed LA LB} {sA sB : ℕ}
    (eLA : ∀ a, LA a ≃ Fin sA) (eLB : ∀ b, LB b ≃ Fin sB) {d : ℕ} (h : G.IsDTo1 d) :
    (G.constAlphabet eLA eLB).IsDTo1 d := by
  intro e he
  obtain ⟨f, hf, hcard⟩ := h e he
  refine ⟨fun σ => eLB (G.right e) (f ((eLA (G.left e)).symm σ)), ?_, ?_⟩
  · intro σ σ'
    constructor
    · intro hacc
      have heq := (hf _ _).1 hacc
      simpa using congrArg (eLB (G.right e)) heq
    · intro heq
      apply (hf _ _).2
      apply (eLB (G.right e)).injective
      simpa using heq
  · intro σ'
    rw [← hcard ((eLB (G.right e)).symm σ')]
    exact Nat.card_congr
      (Equiv.subtypeEquiv (eLA (G.left e)).symm fun σ => by
        constructor
        · intro heq
          simpa using congrArg (eLB (G.right e)).symm heq
        · intro heq
          simpa using congrArg (eLB (G.right e)) heq)

/-- Reindexing does not change the fibre count: the constraint at `e'` is the constraint at `eE e'`,
and the alphabets are already constant. -/
theorem isDTo1_reindexVertices {sA sB : ℕ}
    {G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)} {A' B' Ed' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed) {d : ℕ} (h : G.IsDTo1 d) :
    (G.reindexVertices eA eB eE).IsDTo1 d := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he'
  simpa [reindexVertices] using h e he

/-- **A filtered sum of weights transports along the reindexing.** Used for the mass of the deleted
vertices in the `AlmostPerfect` clause, where the filter is a condition on the endpoints. -/
theorem sum_weight_filter_reindexVertices {sA sB : ℕ}
    (G : WeightedGame A B Ed (fun _ => Fin sA) (fun _ => Fin sB)) {A' B' Ed' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) (eE : Ed' ≃ Ed)
    (P : Ed' → Prop) [DecidablePred P] (Q : Ed → Prop) [DecidablePred Q]
    (hPQ : ∀ y : Ed, P (eE.symm y) ↔ Q y) :
    ∑ x ∈ (G.reindexVertices eA eB eE).edges.filter P,
        (G.reindexVertices eA eB eE).weight x
      = ∑ y ∈ G.edges.filter Q, G.weight y := by
  rw [Finset.sum_filter, Finset.sum_filter]
  show ∑ x ∈ G.edges.map eE.symm.toEmbedding, (if P x then G.weight (eE x) else 0) = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Equiv.coe_toEmbedding]
  by_cases h : Q y
  · rw [ite_eq_left ((hPQ y).2 h), ite_eq_left h, Equiv.apply_symm_apply]
  · rw [ite_eq_right (fun hc => h ((hPQ y).1 hc)), ite_eq_right h]

end WeightedGame

end UniqueGames.DKKMS
