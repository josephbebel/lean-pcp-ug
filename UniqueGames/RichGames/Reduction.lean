import UniqueGames.RichGames.Basic
import Games.LabelCover.Basic

/-!
# Appendix B: the reduction from Unique Games to Rich 2-to-1 Games

Reference: M. Braverman, S. Khot and D. Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141, Appendix B.

This is the **easy** direction of the paper's Theorem 1.8 ("The reduction from Unique Games to
Rich 2-to-1 Games is straightforward, and is given in Appendix B for completeness").

Given a Unique Game `Φ = (L ∪ R, E, Σ_L, Σ_R, Φ)` with `|Σ_R| = 2|Σ_V|`, the reduction builds

* `U := L`, `Σ_U := Σ_L`;
* `V := R × S`, where `S` is the set of **all** 2-to-1 maps `Σ_R → Σ_V` (the paper's `S_{2k,k}`);
* an edge `(u, (v, π))` for every edge `(u,v) ∈ E` and every `π ∈ S`;
* the constraint `Ψ(u,(v,π)) = {(i,j) | ∃ σ ∈ π⁻¹(j), (i,σ) ∈ Φ(u,v)}`, which is exactly the
  **image** of `Φ(u,v)` under `(i,σ) ↦ (i, π σ)`.

Since `Φ(u,v)` is the graph of a bijection `f_{uv}`, the new constraint is the graph of
`π ∘ f_{uv}`, which is 2-to-1; and as `π` ranges uniformly over `S` and `f_{uv}` is a bijection,
`π ∘ f_{uv}` ranges uniformly over the 2-to-1 maps `Σ_L → Σ_V`.  That is exactly Definition 1.5's
richness — in the *strong* form, uniformity over maps rather than over the induced partitions.

## Contents

* `TwoToOne` — the paper's `S_{2n,n}`, with its `Fintype` structure;
* `richify` — the reduction;
* `richify_isDTo1`, `richify_isRich` — the two structural properties;
* `richify_completeness` — the completeness half;
* `richify_soundness` — the soundness bound: any assignment of the reduced game yields an
  assignment of the unique game with at least half the value.

The construction uses arbitrary finite vertex and alphabet types. Reindexing onto
`UniqueGames.DKKMS.BundledGame`, whose vertex sets and alphabets are `Fin` types, and the
alphabet-doubling of Appendix B footnote 3 are in the modules `UniqueGames.RichGames.Transport`,
`UniqueGames.RichGames.Double` and `UniqueGames.RichGames.Conjectures`.
-/

namespace UniqueGames.RichGames
open Games

open Finset
open scoped BigOperators

noncomputable section

/-! ## `S_{2n,n}`: the set of all 2-to-1 maps -/

instance decidableIsDToOne {LabL LabR : Type*} [Fintype LabL] [Fintype LabR] [DecidableEq LabR]
    (d : ℕ) (π : LabL → LabR) : Decidable (IsDToOne d π) := by
  unfold IsDToOne; infer_instance

/-- **`S_{2n,n}`** (TR19-141 §2.2): the set of all 2-to-1 maps `LB → LC`.

`TwoToOne LB LC` is nonempty exactly when `|LB| = 2 |LC|` (`nonempty_twoToOne_of_prodEquiv`,
`card_eq_two_mul_of_nonempty_twoToOne`). -/
abbrev TwoToOne (LB LC : Type*) [Fintype LB] [DecidableEq LB] [Fintype LC] [DecidableEq LC] :=
  {π : LB → LC // IsDToOne 2 π}

section TwoToOneBasic

variable {LB LC : Type*} [Fintype LB] [DecidableEq LB] [Fintype LC] [DecidableEq LC]

omit [Fintype LC] in
/-- Any splitting `LB ≃ LC × Bool` gives a 2-to-1 map, namely the first projection. -/
theorem isDToOne_two_of_prodEquiv (e : LB ≃ LC × Bool) : IsDToOne 2 (fun a => (e a).1) := by
  classical
  intro c
  have hset : (univ.filter fun a : LB => (e a).1 = c)
      = ({e.symm (c, false), e.symm (c, true)} : Finset LB) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro ha
      rcases Bool.eq_false_or_eq_true (e a).2 with h | h
      · right
        rw [← ha, ← h, Prod.mk.eta, Equiv.symm_apply_apply]
      · left
        rw [← ha, ← h, Prod.mk.eta, Equiv.symm_apply_apply]
    · rintro (rfl | rfl) <;> simp
  rw [hset, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp

/-- If `LB` splits as `LC × Bool` then there is a 2-to-1 map `LB → LC`. -/
theorem nonempty_twoToOne_of_prodEquiv (e : LB ≃ LC × Bool) : Nonempty (TwoToOne LB LC) :=
  ⟨⟨fun a => (e a).1, isDToOne_two_of_prodEquiv e⟩⟩

/-- The cardinality condition `|Σ_R| = 2|Σ_V|` that richness needs, read off from any 2-to-1
map. -/
theorem card_eq_two_mul_of_nonempty_twoToOne (h : Nonempty (TwoToOne LB LC)) :
    Fintype.card LB = 2 * Fintype.card LC :=
  card_eq_of_isDToOne h.some.2

end TwoToOneBasic

/-! ## Composing a 2-to-1 map with a bijection -/

section Comp

variable {LA LB LC : Type*} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
  [Fintype LC] [DecidableEq LC]

omit [DecidableEq LA] [DecidableEq LB] [Fintype LC] in
/-- **Precomposing a `d`-to-1 map with a bijection keeps it `d`-to-1.**

This is what makes the reduction's constraints 2-to-1: the unique game's constraint map is a
bijection, and `π` is 2-to-1. -/
theorem isDToOne_comp {d : ℕ} {f : LA → LB} {π : LB → LC} (hf : Function.Bijective f)
    (hπ : IsDToOne d π) : IsDToOne d (π ∘ f) := by
  classical
  intro c
  rw [← hπ c]
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    exact hf.1 h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨a, by simp only [mem_filter, mem_univ, true_and]; exact hb, rfl⟩

/-- The image of the graph of `f` under `(a, b) ↦ (a, π b)` is the graph of `π ∘ f`.

This is the paper's `Ψ(u,(v,π)) = {(i,j) | ∃ σ ∈ π⁻¹(j), (i,σ) ∈ Φ(u,v)}`, in the case where
`Φ(u,v)` is a projection constraint. -/
theorem image_graphOf (f : LA → LB) (π : LB → LC) :
    (graphOf f).image (fun ab : LA × LB => (ab.1, π ab.2)) = graphOf (π ∘ f) := by
  classical
  ext ac
  constructor
  · intro h
    rw [Finset.mem_image] at h
    obtain ⟨ab, hab, heq⟩ := h
    rw [mem_graphOf] at hab
    rw [mem_graphOf, ← heq]
    simp [Function.comp_apply, hab]
  · intro h
    rw [mem_graphOf, Function.comp_apply] at h
    rw [Finset.mem_image]
    exact ⟨(ac.1, f ac.1), by simp, by simp [h]⟩

end Comp

/-! ## The reduction -/

section Reduction

variable {A B LA LB LC : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] [Fintype LC] [DecidableEq LC]

/-- The edge set of the reduced game: every original edge, paired with every 2-to-1 map. -/
def richEdges (E : Finset (A × B)) : Finset (A × (B × TwoToOne LB LC)) :=
  (E ×ˢ (univ : Finset (TwoToOne LB LC))).map
    (Equiv.prodAssoc A B (TwoToOne LB LC)).toEmbedding

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
@[simp]
theorem mem_richEdges {E : Finset (A × B)} {e : A × (B × TwoToOne LB LC)} :
    e ∈ richEdges (LB := LB) (LC := LC) E ↔ (e.1, e.2.1) ∈ E := by
  simp [richEdges, Finset.mem_map_equiv, Equiv.prodAssoc]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem card_richEdges (E : Finset (A × B)) :
    (richEdges (LB := LB) (LC := LC) E).card = E.card * Fintype.card (TwoToOne LB LC) := by
  simp [richEdges, Finset.card_map, Finset.card_product]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem richEdges_nonempty {E : Finset (A × B)} (hE : E.Nonempty)
    [Nonempty (TwoToOne LB LC)] : (richEdges (LB := LB) (LC := LC) E).Nonempty := by
  obtain ⟨e, he⟩ := hE
  exact ⟨(e.1, (e.2, Classical.arbitrary _)), by simpa using he⟩

/-- **The Appendix B reduction.**  `U := L`, `V := R × S_{2k,k}`, `Σ_U := Σ_L`, `Σ_V := LC`, and
`Ψ(u,(v,π))` is the image of `Φ(u,v)` under `(i,σ) ↦ (i, π σ)`. -/
def richify [Nonempty (TwoToOne LB LC)] (G : LabelCover A B LA LB) :
    LabelCover A (B × TwoToOne LB LC) LA LC where
  edges := richEdges G.edges
  constraint := fun e => (G.constraint (e.1, e.2.1)).image (fun ab : LA × LB => (ab.1, e.2.2.1 ab.2))
  edges_nonempty := richEdges_nonempty G.edges_nonempty

variable [Nonempty (TwoToOne LB LC)]

@[simp]
theorem richify_edges (G : LabelCover A B LA LB) :
    (richify (LC := LC) G).edges = richEdges G.edges := rfl

@[simp]
theorem richify_constraint (G : LabelCover A B LA LB) (e : A × (B × TwoToOne LB LC)) :
    (richify (LC := LC) G).constraint e
      = (G.constraint (e.1, e.2.1)).image (fun ab : LA × LB => (ab.1, e.2.2.1 ab.2)) := rfl

/-- The reduced constraint on `(u,(v,π))` is the graph of `π ∘ f_{uv}`. -/
theorem richify_constraint_eq_graphOf {G : LabelCover A B LA LB}
    {e : A × (B × TwoToOne LB LC)} {f : LA → LB} (hf : G.constraint (e.1, e.2.1) = graphOf f) :
    (richify (LC := LC) G).constraint e = graphOf (e.2.2.1 ∘ f) := by
  rw [richify_constraint, hf]
  exact image_graphOf f e.2.2.1

/-! ## The constraint maps of a unique game -/

/-- **The constraint bijections of a Unique Game.**  There is one family `F` of maps with
`F e` bijective and `G.constraint e = graphOf (F e)` for every edge `e`. -/
theorem exists_constraintMap (G : LabelCover A B LA LB) (h : G.IsUniqueGame) :
    ∃ F : A × B → (LA → LB), ∀ e ∈ G.edges,
      Function.Bijective (F e) ∧ G.constraint e = graphOf (F e) := by
  classical
  obtain ⟨e₀, he₀⟩ := G.edges_nonempty
  obtain ⟨f₀, -, -⟩ := h.bijective he₀
  refine ⟨fun e => if he : e ∈ G.edges then (h.bijective he).choose else f₀, ?_⟩
  intro e he
  simp only [he, dite_true]
  obtain ⟨hb, hg⟩ := (h.bijective he).choose_spec
  exact ⟨hb, eq_graphOf_iff.mpr hg⟩

/-! ## The reduced game is 2-to-1 -/

/-- **The reduction produces a 2-to-1 game** (TR19-141 Appendix B).

Each constraint is the graph of `π ∘ f_{uv}` with `f_{uv}` a bijection and `π` 2-to-1. -/
theorem richify_isDTo1 (G : LabelCover A B LA LB) (h : G.IsUniqueGame) :
    (richify (LC := LC) G).IsDTo1 2 := by
  classical
  obtain ⟨F, hF⟩ := exists_constraintMap G h
  intro e he
  rw [richify_edges, mem_richEdges] at he
  obtain ⟨hbij, hgraph⟩ := hF _ he
  have hc : (richify (LC := LC) G).constraint e = graphOf (e.2.2.1 ∘ F (e.1, e.2.1)) :=
    richify_constraint_eq_graphOf hgraph
  refine ⟨e.2.2.1 ∘ F (e.1, e.2.1), ?_, ?_⟩
  · intro a c
    rw [hc, mem_graphOf]
  · exact isDToOne_comp hbij e.2.2.2

/-! ## The reduced game is rich -/

/-- **Richness of a `LabelCover`** (TR19-141 Definition 1.5), in the strong form: at every
left vertex the constraint map induced by a random incident edge is uniform over all 2-to-1
maps `Σ_L → Σ_R`, i.e. any two 2-to-1 maps are realized by equally many incident edges.

The paper asks only for uniformity over the induced partitions of `Σ_L`; uniformity over maps
is strictly stronger (each partition is induced by `|Σ_R|!` maps), and is what the Appendix B
construction delivers.  Stating the stronger form makes this direction of Theorem 1.8
harder, not easier. -/
def IsRich (G : LabelCover A B LA LB) : Prop :=
  ∀ u : A, ∀ π₁ π₂ : LA → LB, IsDToOne 2 π₁ → IsDToOne 2 π₂ →
    (G.edges.filter fun e => e.1 = u ∧ G.constraint e = graphOf π₁).card =
      (G.edges.filter fun e => e.1 = u ∧ G.constraint e = graphOf π₂).card

/-- **The count that makes the reduced game rich.**  For every left vertex `u` and every 2-to-1
map `ρ : Σ_L → Σ_V`, the number of edges at `u` in the reduced game realizing `ρ` equals the
degree of `u` in the original game — in particular it does not depend on `ρ`.

The bijection is `(u,(v,π)) ↦ (u,v)`: given `(u,v)`, the unique `π` realizing `ρ` is
`ρ ∘ f_{uv}⁻¹`. -/
theorem richify_rich_count (G : LabelCover A B LA LB) (h : G.IsUniqueGame) (u : A)
    (ρ : LA → LC) (hρ : IsDToOne 2 ρ) :
    ((richify (LC := LC) G).edges.filter
        fun e => e.1 = u ∧ (richify (LC := LC) G).constraint e = graphOf ρ).card
      = (G.edges.filter fun e => e.1 = u).card := by
  classical
  obtain ⟨F, hF⟩ := exists_constraintMap G h
  refine Finset.card_bij (fun e _ => (e.1, e.2.1)) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter, richify_edges, mem_richEdges] at he
    exact Finset.mem_filter.mpr ⟨he.1, he.2.1⟩
  · intro e₁ h₁ e₂ h₂ heq
    rw [Finset.mem_filter, richify_edges, mem_richEdges] at h₁ h₂
    have hv : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := heq
    have hvv : e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 := by simpa [Prod.ext_iff] using hv
    have hv1 : e₁.1 = e₂.1 := hvv.1
    have hv2 : e₁.2.1 = e₂.2.1 := hvv.2
    obtain ⟨hbij, hgraph⟩ := hF _ h₁.1
    have hc₁ : e₁.2.2.1 ∘ F (e₁.1, e₁.2.1) = ρ :=
      graphOf_injective (by rw [← richify_constraint_eq_graphOf hgraph]; exact h₁.2.2)
    have hgraph₂ : G.constraint (e₂.1, e₂.2.1) = graphOf (F (e₁.1, e₁.2.1)) := by
      rw [← hv1, ← hv2]; exact hgraph
    have hc₂ : e₂.2.2.1 ∘ F (e₁.1, e₁.2.1) = ρ :=
      graphOf_injective (by rw [← richify_constraint_eq_graphOf hgraph₂]; exact h₂.2.2)
    have hpi : e₁.2.2 = e₂.2.2 := by
      apply Subtype.ext
      funext b
      obtain ⟨a, rfl⟩ := hbij.2 b
      exact congrFun (hc₁.trans hc₂.symm) a
    exact Prod.ext hv1 (Prod.ext hv2 hpi)
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hbij, hgraph⟩ := hF _ he.1
    set g : LB → LA := fun b => (Equiv.ofBijective (F e) hbij).symm b with hg
    have hgbij : Function.Bijective g := (Equiv.ofBijective (F e) hbij).symm.bijective
    have hgF : ∀ a, g (F e a) = a := fun a =>
      (Equiv.ofBijective (F e) hbij).symm_apply_apply a
    refine ⟨(e.1, (e.2, ⟨ρ ∘ g, isDToOne_comp hgbij hρ⟩)), ?_, rfl⟩
    rw [Finset.mem_filter, richify_edges, mem_richEdges]
    refine ⟨he.1, he.2, ?_⟩
    have hgraph' : G.constraint ((e.1, (e.2, (⟨ρ ∘ g, isDToOne_comp hgbij hρ⟩ :
        TwoToOne LB LC))).1, (e.1, (e.2, (⟨ρ ∘ g, isDToOne_comp hgbij hρ⟩ :
        TwoToOne LB LC))).2.1) = graphOf (F e) := hgraph
    rw [richify_constraint_eq_graphOf hgraph']
    congr 1
    funext a
    simp [Function.comp_apply, hgF a]

/-- **The reduced game is rich** (TR19-141 Definition 1.5, Appendix B). -/
theorem richify_isRich (G : LabelCover A B LA LB) (h : G.IsUniqueGame) :
    IsRich (richify (LC := LC) G) := by
  intro u ρ₁ ρ₂ hρ₁ hρ₂
  rw [richify_rich_count G h u ρ₁ hρ₁, richify_rich_count G h u ρ₂ hρ₂]

/-! ## Completeness

TR19-141 Appendix B: "The completeness of the reduction … is easy to see."  Concretely: a
labelling `(A, B)` of the unique game is lifted by `A' := A`, `B'(v,π) := π(B(v))`, and every
constraint the original labelling satisfies is then satisfied by *all* `|S_{2k,k}|` reduced
constraints above it. -/

/-- The arithmetic step of completeness: the reduced game has `T` times as many edges and at
least `T` times as many satisfied edges. -/
theorem value_le_of_scaled {n m N T : ℕ} (hm : 0 < m) (hT : 0 < T) (hN : n * T ≤ N) :
    (n : ℝ) / m ≤ (N : ℝ) / (m * T) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hT' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hN' : (n : ℝ) * (T : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_le_div_iff₀ hm' (by positivity)]
  nlinarith [hm'.le, hT'.le]

/-- The lift of an assignment along the reduction: `B'(v,π) := π (B v)`. -/
def richAssignment (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    LabelCover.Assignment (richify (LC := LC) G) where
  labelA := c.labelA
  labelB := fun w => w.2.1 (c.labelB w.1)

/-- Every reduced edge above a satisfied edge is satisfied by the lifted assignment. -/
theorem richify_satisfies (G : LabelCover A B LA LB) (c : LabelCover.Assignment G)
    {e : A × (B × TwoToOne LB LC)} (he : G.satisfies c (e.1, e.2.1)) :
    (richify (LC := LC) G).satisfies (richAssignment (LC := LC) G c) e := by
  classical
  rw [LabelCover.satisfies, richify_constraint, Finset.mem_image]
  exact ⟨(c.labelA e.1, c.labelB e.2.1), he, rfl⟩

/-- The satisfied edges of the reduced game include all reduced edges above satisfied edges. -/
theorem richEdges_filter_subset (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    richEdges (LB := LB) (LC := LC) (G.edges.filter fun e => G.satisfies c e)
      ⊆ (richify (LC := LC) G).edges.filter
          fun e => (richify (LC := LC) G).satisfies (richAssignment (LC := LC) G c) e := by
  classical
  intro x hx
  rw [mem_richEdges, Finset.mem_filter] at hx
  rw [Finset.mem_filter, richify_edges, mem_richEdges]
  exact ⟨hx.1, richify_satisfies G c hx.2⟩

/-- **Completeness of the Appendix B reduction** (TR19-141 Appendix B).

Every assignment of the unique game lifts to an assignment of the reduced game of at least the
same value.  In particular a `(1-δ)`-satisfying assignment stays `(1-δ)`-satisfying. -/
theorem richify_completeness (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    G.value c ≤ (richify (LC := LC) G).value (richAssignment (LC := LC) G c) := by
  classical
  have hT : 0 < Fintype.card (TwoToOne LB LC) := Fintype.card_pos
  have hm : 0 < G.edges.card := Finset.card_pos.mpr G.edges_nonempty
  have hcard : (richify (LC := LC) G).edges.card
      = G.edges.card * Fintype.card (TwoToOne LB LC) := by
    rw [richify_edges]; exact card_richEdges _
  have hsub := richEdges_filter_subset (LC := LC) G c
  have hN : (G.edges.filter fun e => G.satisfies c e).card * Fintype.card (TwoToOne LB LC)
      ≤ (richify (LC := LC) G).numSatisfied (richAssignment (LC := LC) G c) := by
    rw [LabelCover.numSatisfied, ← card_richEdges (LB := LB) (LC := LC)]
    exact Finset.card_le_card hsub
  rw [LabelCover.value, LabelCover.value, LabelCover.numSatisfied, hcard]
  exact_mod_cast value_le_of_scaled hm hT hN

/-- The `Yes` half of the reduction, in the form used by `GapReduces`: if `G` has an assignment of
value at least `t`, so does the reduced game. -/
theorem richify_yes (G : LabelCover A B LA LB) {t : ℝ}
    (h : ∃ c : LabelCover.Assignment G, t ≤ G.value c) :
    ∃ c' : LabelCover.Assignment (richify (LC := LC) G), t ≤ (richify (LC := LC) G).value c' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨richAssignment (LC := LC) G c, le_trans hc (richify_completeness G c)⟩

end Reduction

/-! ## Soundness

TR19-141 Appendix B: from an assignment of the reduced game satisfying a `δ` fraction of the
constraints one recovers an assignment of the unique game satisfying at least `δ/2`.

The paper argues by a randomized decoding (`B'(v) := ` a uniform element of `π⁻¹(B(v,π))` for a
uniform `π`).  Formalized here without any product probability space: the value of the unique
game splits as a sum over right vertices `v`, each summand depending only on the label of `v`,
so each `v` may be optimized *independently*.  The averaging then happens one vertex at a time.

The factor 2 is exactly the fibre size: a label `σ ∈ Σ_R` is one of the two elements of
`π⁻¹(π σ)`.
-/

section Soundness

variable {A B LA LB LC : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB] [Fintype LC] [DecidableEq LC]

variable (F : A × B → (LA → LB)) (α : A → LA) (β : B × TwoToOne LB LC → LC)

/-- The `Σ_R`-label that the edge `e` forces on its right endpoint, given the left labelling. -/
def edgeLabel (e : A × B) : LB := F e (α e.1)

/-- `satMapCount β v σ`: the number of 2-to-1 maps `π` for which the reduced edge `(u,(v,π))` is
satisfied by the labelling `β`, when the left endpoint forces the `Σ_R`-label `σ`. -/
def satMapCount (v : B) (σ : LB) : ℕ :=
  (univ.filter fun π : TwoToOne LB LC => π.1 σ = β (v, π)).card

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype LA] [DecidableEq LA] in
/-- **The `2 |S_{2n,n}|` count.**  Summing `satMapCount` over all `Σ_R`-labels counts the pairs
`(π, σ)` with `π σ = β(v,π)`; each of the `|S_{2n,n}|` maps `π` contributes its fibre over
`β(v,π)`, of size exactly 2.

This is the only place the 2-to-1 structure enters the soundness analysis, and it is where the
paper's factor `1/2` comes from. -/
theorem sum_satMapCount (v : B) :
    ∑ σ : LB, satMapCount β v σ = 2 * Fintype.card (TwoToOne LB LC) := by
  classical
  have hexp : ∀ σ : LB, satMapCount β v σ
      = ∑ π : TwoToOne LB LC, if π.1 σ = β (v, π) then 1 else 0 := by
    intro σ; rw [satMapCount, Finset.card_filter]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h2 : ∀ π : TwoToOne LB LC, (∑ σ : LB, if π.1 σ = β (v, π) then 1 else 0) = 2 := by
    intro π
    rw [← Finset.card_filter]
    exact π.2 (β (v, π))
  rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

/-- `rightFiberCount E v σ`: the number of edges at the right vertex `v` whose left endpoint
forces the `Σ_R`-label `σ`. -/
def rightFiberCount (E : Finset (A × B)) (v : B) (σ : LB) : ℕ :=
  (E.filter fun e => e.2 = v ∧ edgeLabel F α e = σ).card

omit [Fintype A] [DecidableEq A] [Fintype LA] [DecidableEq LA] in
/-- **Regrouping the reduced satisfied-edge count by right vertex and forced label.** -/
theorem sum_edge_satMapCount (E : Finset (A × B)) :
    ∑ e ∈ E, satMapCount β e.2 (edgeLabel F α e)
      = ∑ v : B, ∑ σ : LB, rightFiberCount F α E v σ * satMapCount β v σ := by
  classical
  rw [← Finset.sum_fiberwise E (fun e => e.2) fun e => satMapCount β e.2 (edgeLabel F α e)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : ∑ e ∈ E.filter fun e => e.2 = v, satMapCount β e.2 (edgeLabel F α e)
      = ∑ e ∈ E.filter fun e => e.2 = v, satMapCount β v (edgeLabel F α e) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hv, ← Finset.sum_fiberwise (E.filter fun e => e.2 = v) (fun e => edgeLabel F α e)
    fun e => satMapCount β v (edgeLabel F α e)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hinner : ∀ e ∈ (E.filter fun e => e.2 = v).filter fun e => edgeLabel F α e = σ,
      satMapCount β v (edgeLabel F α e) = satMapCount β v σ := by
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.filter_filter,
    rightFiberCount]

omit [Fintype A] [DecidableEq A] [Fintype LA] [DecidableEq LA] in
/-- **The per-vertex averaging step.**  If `b v` maximizes the number of edges at `v` that force a
label, then the reduced satisfied-edge count is at most `2 |S_{2n,n}|` times the number of edges
whose forced label agrees with `b`. -/
theorem sum_edge_satMapCount_le (E : Finset (A × B)) (b : B → LB)
    (hb : ∀ v σ, rightFiberCount F α E v σ ≤ rightFiberCount F α E v (b v)) :
    ∑ e ∈ E, satMapCount β e.2 (edgeLabel F α e)
      ≤ 2 * Fintype.card (TwoToOne LB LC) * ∑ v : B, rightFiberCount F α E v (b v) := by
  classical
  rw [sum_edge_satMapCount, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  calc ∑ σ : LB, rightFiberCount F α E v σ * satMapCount β v σ
      ≤ ∑ σ : LB, rightFiberCount F α E v (b v) * satMapCount β v σ :=
        Finset.sum_le_sum fun σ _ => Nat.mul_le_mul_right _ (hb v σ)
    _ = rightFiberCount F α E v (b v) * (2 * Fintype.card (TwoToOne LB LC)) := by
        rw [← Finset.mul_sum, sum_satMapCount]
    _ = 2 * Fintype.card (TwoToOne LB LC) * rightFiberCount F α E v (b v) := by ring


variable [Nonempty (TwoToOne LB LC)]

/-- Satisfaction in a projection game, in terms of the label the edge forces on its right
endpoint. -/
theorem satisfies_iff_edgeLabel {G : LabelCover A B LA LB} {c : LabelCover.Assignment G}
    {e : A × B} (hF : G.constraint e = graphOf (F e)) :
    G.satisfies c e ↔ edgeLabel F c.labelA e = c.labelB e.2 := by
  rw [LabelCover.satisfies, hF, mem_graphOf]
  rfl

/-- **The value of a projection game, split over right vertices.**  Each summand depends only on
the label of that one vertex — this is what lets the soundness argument optimize each right
vertex independently, with no product probability space. -/
theorem numSatisfied_eq_sum_rightFiberCount {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment G) (hF : ∀ e ∈ G.edges, G.constraint e = graphOf (F e)) :
    G.numSatisfied c = ∑ v : B, rightFiberCount F c.labelA G.edges v (c.labelB v) := by
  classical
  rw [LabelCover.numSatisfied,
    Finset.card_eq_sum_card_fiberwise (f := fun e : A × B => e.2) (t := (univ : Finset B))
      fun e _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rightFiberCount]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, hs⟩, hv⟩
    exact ⟨he, hv, by rw [← hv]; exact (satisfies_iff_edgeLabel F (hF e he)).mp hs⟩
  · rintro ⟨he, hv, hl⟩
    exact ⟨⟨he, (satisfies_iff_edgeLabel F (hF e he)).mpr (by rw [hv]; exact hl)⟩, hv⟩

/-- Satisfaction of a reduced edge, in terms of the label the original edge forces. -/
theorem richify_satisfies_iff {G : LabelCover A B LA LB}
    (c' : LabelCover.Assignment (richify (LC := LC) G)) {x : A × (B × TwoToOne LB LC)}
    (hF : G.constraint (x.1, x.2.1) = graphOf (F (x.1, x.2.1))) :
    (richify (LC := LC) G).satisfies c' x
      ↔ x.2.2.1 (edgeLabel F c'.labelA (x.1, x.2.1)) = c'.labelB x.2 := by
  rw [LabelCover.satisfies, richify_constraint_eq_graphOf hF, mem_graphOf]
  rfl

/-- **The value of the reduced game, as a sum over the original edges** of the number of 2-to-1
maps that make the reduced edge satisfied. -/
theorem numSatisfied_richify_eq {G : LabelCover A B LA LB}
    (c' : LabelCover.Assignment (richify (LC := LC) G))
    (hF : ∀ e ∈ G.edges, G.constraint e = graphOf (F e)) :
    (richify (LC := LC) G).numSatisfied c'
      = ∑ e ∈ G.edges, satMapCount c'.labelB e.2 (edgeLabel F c'.labelA e) := by
  classical
  rw [LabelCover.numSatisfied, Finset.card_filter, richify_edges, richEdges, Finset.sum_map,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [satMapCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hx : (richify (LC := LC) G).satisfies c'
      ((Equiv.prodAssoc A B (TwoToOne LB LC)).toEmbedding (e, π))
      ↔ π.1 (edgeLabel F c'.labelA e) = c'.labelB (e.2, π) :=
    richify_satisfies_iff F c' (x := (e.1, (e.2, π))) (hF e he)
  simp only [hx]

omit [Fintype A] [DecidableEq A] [Fintype B] [Fintype LA] [DecidableEq LA] in
/-- A label maximizing the number of edges that force it, at every right vertex. -/
theorem exists_max_rightFiberCount [Nonempty LB] (E : Finset (A × B)) :
    ∃ b : B → LB, ∀ v σ, rightFiberCount F α E v σ ≤ rightFiberCount F α E v (b v) := by
  classical
  have h : ∀ v : B, ∃ σ₀ : LB,
      ∀ σ : LB, rightFiberCount F α E v σ ≤ rightFiberCount F α E v σ₀ := by
    intro v
    obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_max_image (univ : Finset LB)
      (fun σ => rightFiberCount F α E v σ) Finset.univ_nonempty
    exact ⟨σ₀, fun σ => hσ₀ σ (Finset.mem_univ σ)⟩
  choose b hb using h
  exact ⟨b, hb⟩

/-- The arithmetic step of soundness. -/
theorem value_le_two_mul_of_scaled {N n m T : ℕ} (hm : 0 < m) (hT : 0 < T)
    (hN : N ≤ 2 * T * n) : (N : ℝ) / (m * T) ≤ 2 * ((n : ℝ) / m) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hT' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hN' : (N : ℝ) ≤ 2 * (T : ℝ) * (n : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  have hrw : 2 * ((n : ℝ) / m) * ((m : ℝ) * T) = 2 * (n : ℝ) * T := by
    field_simp
  rw [hrw]
  nlinarith

/-- **Soundness of the Appendix B reduction** (TR19-141 Appendix B).

From any assignment of the reduced game one recovers an assignment of the unique game with at
least half the value.  The paper's randomized decoding is replaced by an exact per-vertex
maximization: `value` splits as a sum over right vertices, each summand depending on that
vertex's label alone, and `sum_satMapCount` says the total weight at each vertex is exactly
`2 |S_{2n,n}|`. -/
theorem richify_soundness {G : LabelCover A B LA LB} (h : G.IsUniqueGame)
    (c' : LabelCover.Assignment (richify (LC := LC) G)) :
    ∃ c : LabelCover.Assignment G, (richify (LC := LC) G).value c' ≤ 2 * G.value c := by
  classical
  obtain ⟨F, hFall⟩ := exists_constraintMap G h
  have hF : ∀ e ∈ G.edges, G.constraint e = graphOf (F e) := fun e he => (hFall e he).2
  obtain ⟨e₀, he₀⟩ := G.edges_nonempty
  have : Nonempty LB := ⟨F e₀ (c'.labelA e₀.1)⟩
  obtain ⟨b, hb⟩ := exists_max_rightFiberCount F c'.labelA G.edges
  refine ⟨⟨c'.labelA, b⟩, ?_⟩
  have hchain : (richify (LC := LC) G).numSatisfied c'
      ≤ 2 * Fintype.card (TwoToOne LB LC) * G.numSatisfied (⟨c'.labelA, b⟩ :
        LabelCover.Assignment G) := by
    rw [numSatisfied_richify_eq F c' hF,
      numSatisfied_eq_sum_rightFiberCount F (⟨c'.labelA, b⟩ : LabelCover.Assignment G) hF]
    exact sum_edge_satMapCount_le F c'.labelA c'.labelB G.edges b hb
  have hm : 0 < G.edges.card := Finset.card_pos.mpr G.edges_nonempty
  have hT : 0 < Fintype.card (TwoToOne LB LC) := Fintype.card_pos
  have hcard : (richify (LC := LC) G).edges.card
      = G.edges.card * Fintype.card (TwoToOne LB LC) := by
    rw [richify_edges]; exact card_richEdges _
  rw [LabelCover.value, LabelCover.value, hcard]
  exact_mod_cast value_le_two_mul_of_scaled hm hT hchain

/-- The `No` half of the reduction, in the form used by `GapReduces`: if every assignment of the
unique game has value at most `t`, every assignment of the reduced game has value at most `2t`. -/
theorem richify_no {G : LabelCover A B LA LB} (h : G.IsUniqueGame) {t : ℝ}
    (ht : ∀ c : LabelCover.Assignment G, G.value c ≤ t) :
    ∀ c' : LabelCover.Assignment (richify (LC := LC) G), (richify (LC := LC) G).value c' ≤ 2 * t := by
  intro c'
  obtain ⟨c, hc⟩ := richify_soundness h c'
  exact le_trans hc (by linarith [ht c])

end Soundness

end

end UniqueGames.RichGames
