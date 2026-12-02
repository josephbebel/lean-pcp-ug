import Mathlib
import Hardness.DRS.Kneser
import Hardness.FourToOne.AppendixA.HypergraphWire
import Hardness.FourToOne.AppendixA.Numbering
import Hardness.FourToOne.AppendixA.FrontierLabelCover

/-!
# Approximate colouring of 3-uniform hypergraphs (TR26-179, §3.2.1 and Appendix A)

This file contains the construction and mathematical analysis used by Theorem 3.1 of
TR26-179 ("On the Hardness of 4-to-1 Games with Perfect Completeness").  The module
`HypergraphColoring` combines it with the polynomial-time encoder into the hardness theorem.

> **Theorem 3.1.** For every fixed positive integer `c` there exists a constant
> `ε ≥ exp(-exp(O(c³)))` such that, given a 3-uniform hypergraph `H`, it is NP-hard to
> distinguish between
> 1. *Yes case*: `H` is 2-colourable; and
> 2. *No case*: in every `c`-colouring of `H`, at least an `ε` fraction of the edges are
>    monochromatic.

## The hypergraph encoding

The encoding of hypergraphs used throughout `Hardness/FourToOne/` is fixed here:

* a 3-uniform hypergraph on a vertex type `V` is `Hardness.FourToOne.Hypergraph3 V`, a
  `Finset (Finset V)` of edges together with the proof field
  `card_eq_three : ∀ e ∈ edges, e.card = 3`;
* no nonemptiness or nondegeneracy is imposed: `monochromaticFraction` divides by `edges.card`
  and is therefore `0` on the empty hypergraph, which is harmless because every statement below
  that cares uses the fraction only through an inequality on a nonempty instance.

The alternative `Sym3 V` is not used: a `Finset V` of cardinality `3` carries the 3-uniformity
as a proof obligation rather than in the type, which makes `IsMonochromatic` a plain
`∀ x ∈ e, ∀ y ∈ e, …` and keeps the colouring predicates free of `Sym3` induction.

## Contents

* `Hypergraph3`, `IsMonochromatic`, `IsColoring`, `monochromaticFraction`, `IsTwoColorable`;
* `NoCase` / `NoCaseOn`: the two spellings of the No side (a `c`-colouring, resp. a colouring
  by an arbitrary finite palette such as the paper's `2^r` or `4^r` colours);
* `BundledHypergraph3` and `hypergraph3Encoding`: a concrete `UniqueGames.DKKMS.InstanceEncoding`
  (unary vertex count, then the `n³`-bit table of ordered triples);
* Appendix A: Definition A.1, Theorem A.2, Lemma A.3 with its sub-lemmas, and the eight steps of
  the proof of Theorem 3.1 as named statements.

Theorem 3.1 itself (`theorem3_1`, stated as a `UniqueGames.DKKMS.GapReducesPoly` from encoded
3SAT) and its NP-hardness form `theorem3_1_npHard` are in `HypergraphColoring`.

## Errata in Appendix A

Four places where Appendix A does not transcribe literally.  None of them affects the truth of
Theorem 3.1; all four are recorded at the declaration concerned.

1. **Equation (A.1)'s ratio is inverted.**  The display uses "`|V₁|/|V₀| = 5^u/3^u`", but
   Definition A.1(2) gives every `V₀`-vertex degree `d₀ = 3^u` and every `V₁`-vertex degree
   `d₁ = 5^u`, so `|E| = |V₀|·3^u = |V₁|·5^u` and `|V₁|/|V₀| = (3/5)^u`.  `card_layerEdges_eq`
   states the corrected `(3/5)^{u(i-1)}`.  Equation (A.2), the only place it is used, needs only
   `|ℰ_{i,j}| ≤ 3^{u(ℓ-1)}|V₀|^{ℓ-1}`, which the corrected form gives more easily.
2. **Lemma A.3's containment bound needs `r ≤ |R|`.**  Without it `binom(R,r)` is empty and the
   "probability" is `0/0 = 0`; see `subsetFraction_supset_ge`.  Lemma A.3 itself supplies it from
   `r ≤ 2|R|/3`.
3. **Steps 4-8 need a nondegeneracy hypothesis.**  On an instance with no constraints the
   statement is false; `not_steps4to8_soundness_of_degenerate` refutes the hypothesis-free form,
   and `steps4to8_soundness` therefore assumes `Ψ.edges.Nonempty`.
4. **Step 6's bound on `ε` is too weak as printed**, for the same reason as erratum 1.  The
   paper passes from Equation (A.2) to `|ℰ_{i,j}|` using `|V₀|^{ℓ-1} ≤ |ℰ_{i,j}|`, which holds
   only for the printed ratio.  With the corrected ratio `card_layerEdges_ge` gives
   `|V₀|^{ℓ-1} ≤ (5/3)^{u(ℓ-1)} |ℰ_{i,j}|`, so `StepSixEpsilonBound` carries `5^{u(ℓ-1)}`
   where the paper writes `3^{u(ℓ-1)}`.  The shape `ε = exp(-exp(O(c³)))` is unaffected.

## Choice of reduction notion

`UniqueGames.DKKMS.GapReduces` is vacuous (`UniqueGames.DKKMS.gapReduces_of_degenerate`), so
Theorem 3.1 is stated against `UniqueGames.DKKMS.GapReducesPoly` with the concrete encodings
`bitsEncoding` (the source, encoded 3SAT bit strings) and `hypergraph3Encoding` (the target).
Quantifying over an arbitrary `InstanceEncoding` would make the statement false.
-/

namespace Hardness.FourToOne

open scoped BigOperators

noncomputable section

/-! ## 3-uniform hypergraphs -/

/-- A finite 3-uniform hypergraph on the vertex type `V`: a finite family of edges, each of which
is a 3-element subset of `V`.  This is the encoding of "3-uniform hypergraph" used throughout
TR26-179 (§3.2.1, Appendix A). -/
@[ext]
structure Hypergraph3 (V : Type*) where
  /-- the hyperedges -/
  edges : Finset (Finset V)
  /-- 3-uniformity -/
  card_eq_three : ∀ e ∈ edges, e.card = 3

variable {V W C D : Type*}

/-- An edge is *monochromatic* under a colouring when all of its vertices receive the same
colour (TR26-179, §3.2.1). -/
def IsMonochromatic (f : V → C) (e : Finset V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, f x = f y

/-- A map `f : V → C` is a **(proper) colouring** of `H` when no hyperedge of `H` is
monochromatic under `f`.  This is the sense in which the Yes case of Theorem 3.1 asks for a
2-colouring. -/
def IsColoring (H : Hypergraph3 V) (f : V → C) : Prop :=
  ∀ e ∈ H.edges, ¬ IsMonochromatic f e

/-- The fraction of hyperedges of `H` that are monochromatic under `f` (TR26-179, §3.2.1).  On a
hypergraph with no edges this is `0`. -/
def monochromaticFraction (H : Hypergraph3 V) (f : V → C) : ℝ :=
  letI := Classical.decPred (IsMonochromatic f)
  ((H.edges.filter (IsMonochromatic f)).card : ℝ) / (H.edges.card : ℝ)

/-- **Yes case of Theorem 3.1.** `H` is 2-colourable: some colouring by `Bool` leaves no
hyperedge monochromatic. -/
def IsTwoColorable (H : Hypergraph3 V) : Prop :=
  ∃ f : V → Bool, IsColoring H f

/-- **No case of Theorem 3.1, palette form.** Every colouring of `H` by the palette `C` makes at
least an `ε` fraction of the hyperedges monochromatic.  The paper phrases the No case both as
"in every `c`-colouring" and as "in every `2^r`-colouring (resp. `4^r`-colouring)"; taking the
palette as a parameter covers all of these, and `noCaseOn_congr` below transports between
palettes of equal size. -/
def NoCaseOn (H : Hypergraph3 V) (C : Type*) (ε : ℝ) : Prop :=
  ∀ f : V → C, ε ≤ monochromaticFraction H f

/-- **No case of Theorem 3.1, `c`-colouring form.** In every `c`-colouring of `H` at least an `ε`
fraction of the hyperedges are monochromatic. -/
def NoCase (H : Hypergraph3 V) (c : ℕ) (ε : ℝ) : Prop :=
  NoCaseOn H (Fin c) ε

/-- **No case of Theorem 3.1, `k^r`-colouring form.** The spelling the paper uses in
Sections 4-6: "in every `2^r`-colouring (resp. `4^r`-colouring) of `H`, at least an `ε` fraction
of the edges are monochromatic", with the palette presented as the set of `r`-tuples over `k`
symbols. -/
def NoCasePow (H : Hypergraph3 V) (k r : ℕ) (ε : ℝ) : Prop :=
  NoCaseOn H (Fin r → Fin k) ε

/-! ### Basic properties of the colouring predicates -/

/-- A singleton or empty edge is monochromatic; 3-uniform edges are the interesting case. -/
theorem isMonochromatic_of_subsingleton {f : V → C} {e : Finset V}
    (h : ∀ x ∈ e, ∀ y ∈ e, x = y) : IsMonochromatic f e :=
  fun x hx y hy => congrArg f (h x hx y hy)

/-- Monochromaticity only depends on the colouring through the induced partition: composing a
colouring with any map preserves monochromatic edges. -/
theorem IsMonochromatic.comp {f : V → C} {e : Finset V} (h : IsMonochromatic f e) (g : C → D) :
    IsMonochromatic (g ∘ f) e :=
  fun x hx y hy => congrArg g (h x hx y hy)

/-- Precomposing a colouring with an injective recolouring does not change monochromaticity. -/
theorem isMonochromatic_equiv (φ : C ≃ D) {f : V → C} {e : Finset V} :
    IsMonochromatic (fun v => φ (f v)) e ↔ IsMonochromatic f e := by
  constructor
  · intro h x hx y hy
    exact φ.injective (h x hx y hy)
  · intro h x hx y hy
    exact congrArg φ (h x hx y hy)

/-- `monochromaticFraction` is invariant under a bijective renaming of the palette. -/
theorem monochromaticFraction_equiv (H : Hypergraph3 V) (φ : C ≃ D) (f : V → C) :
    monochromaticFraction H (fun v => φ (f v)) = monochromaticFraction H f := by
  classical
  unfold monochromaticFraction
  congr 3
  refine Finset.filter_congr ?_
  intro e _
  simpa using isMonochromatic_equiv (V := V) φ (f := f) (e := e)

/-- The monochromatic fraction is nonnegative. -/
theorem monochromaticFraction_nonneg (H : Hypergraph3 V) (f : V → C) :
    0 ≤ monochromaticFraction H f := by
  classical
  unfold monochromaticFraction
  positivity

/-- The monochromatic fraction is at most `1`. -/
theorem monochromaticFraction_le_one (H : Hypergraph3 V) (f : V → C) :
    monochromaticFraction H f ≤ 1 := by
  classical
  unfold monochromaticFraction
  rcases Nat.eq_zero_or_pos H.edges.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

/-- A proper colouring is exactly one with monochromatic fraction `0` (on a hypergraph with at
least one edge; in general `IsColoring` implies the fraction is `0`). -/
theorem monochromaticFraction_eq_zero_of_isColoring {H : Hypergraph3 V} {f : V → C}
    (h : IsColoring H f) : monochromaticFraction H f = 0 := by
  classical
  unfold monochromaticFraction
  have : H.edges.filter (IsMonochromatic f) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 ?_
    intro e he
    exact h e he
  simp [this]

/-- The No case only depends on the *size* of the palette: it transports along any bijection of
palettes.  This is what makes the paper's "`2^r`-colouring" and "`c`-colouring" spellings
interchangeable. -/
theorem noCaseOn_congr (H : Hypergraph3 V) (φ : C ≃ D) (ε : ℝ) :
    NoCaseOn H C ε ↔ NoCaseOn H D ε := by
  constructor
  · intro h g
    have := h (fun v => φ.symm (g v))
    rwa [← monochromaticFraction_equiv H φ (fun v => φ.symm (g v)), show
      (fun v => φ (φ.symm (g v))) = g from funext fun v => φ.apply_symm_apply (g v)] at this
  · intro h g
    have := h (fun v => φ (g v))
    rwa [monochromaticFraction_equiv H φ g] at this

/-- The paper's `k^r`-colouring spelling of the No case is the `c`-colouring spelling with
`c = k^r`. -/
theorem noCasePow_iff_noCase (H : Hypergraph3 V) (k r : ℕ) (ε : ℝ) :
    NoCasePow H k r ε ↔ NoCase H (k ^ r) ε :=
  noCaseOn_congr H (finFunctionFinEquiv : (Fin r → Fin k) ≃ Fin (k ^ r)) ε

/-! ### Transport along a relabelling of the vertex type

Appendix A builds its hypergraph on the abstract vertex type
`AppendixA.Layered.HVertex V₀ V₁ L₀ L₁ ℓ`, while the instance type `BundledHypergraph3` that the
encoding needs is presented on `Fin n`.  The two are joined by the explicit numbering
`AppendixA.hVertexNumbering`, so both sides of the promise have to travel along a bijection of
vertex types.  Nothing here is specific to that application: relabelling the vertices of a
hypergraph changes neither 2-colourability nor the monochromatic fraction of any colouring. -/

/-- Relabelling the vertex type of a 3-uniform hypergraph along a bijection. -/
def Hypergraph3.map [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) : Hypergraph3 W where
  edges := H.edges.image (Finset.image e)
  card_eq_three := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.card_image_of_injective _ e.injective]
    exact H.card_eq_three t ht

@[simp] theorem Hypergraph3.map_edges [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) :
    (H.map e).edges = H.edges.image (Finset.image e) := rfl

/-- Monochromaticity travels along a relabelling. -/
theorem isMonochromatic_image [DecidableEq W] (e : V ≃ W) (f : W → C) (s : Finset V) :
    IsMonochromatic f (s.image e) ↔ IsMonochromatic (f ∘ e) s := by
  constructor
  · intro h x hx y hy
    exact h (e x) (Finset.mem_image_of_mem _ hx) (e y) (Finset.mem_image_of_mem _ hy)
  · intro h x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    exact h x' hx' y' hy'

/-- The monochromatic edges of a relabelled hypergraph are the relabellings of the monochromatic
edges. -/
theorem filter_map_edges [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) (f : W → C)
    [DecidablePred (IsMonochromatic f)] [DecidablePred (IsMonochromatic (f ∘ e))] :
    (H.map e).edges.filter (IsMonochromatic f)
      = (H.edges.filter (IsMonochromatic (f ∘ e))).image (Finset.image e) := by
  ext s
  simp only [Hypergraph3.map_edges, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hmono⟩
    exact ⟨t, ⟨ht, (isMonochromatic_image e f t).1 hmono⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hmono⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, (isMonochromatic_image e f t).2 hmono⟩

/-- Relabelling the vertices does not change the monochromatic fraction of a colouring. -/
theorem monochromaticFraction_map [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) (f : W → C) :
    monochromaticFraction (H.map e) f = monochromaticFraction H (f ∘ e) := by
  classical
  have hinj : Function.Injective (Finset.image (e : V → W)) :=
    Finset.image_injective e.injective
  unfold monochromaticFraction
  rw [filter_map_edges H e f, Finset.card_image_of_injective _ hinj, Hypergraph3.map_edges,
    Finset.card_image_of_injective _ hinj]

/-- Proper colourings travel along a relabelling. -/
theorem isColoring_map [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) (f : W → C) :
    IsColoring (H.map e) f ↔ IsColoring H (f ∘ e) := by
  constructor
  · intro h t ht hmono
    exact h (t.image e) (Finset.mem_image_of_mem _ ht) ((isMonochromatic_image e f t).2 hmono)
  · intro h s hs hmono
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact h t ht ((isMonochromatic_image e f t).1 hmono)

/-- **Yes side transport.**  A relabelled hypergraph is 2-colourable exactly when the original
is. -/
theorem isTwoColorable_map [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) :
    IsTwoColorable (H.map e) ↔ IsTwoColorable H := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ e, (isColoring_map H e f).1 hf⟩
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ e.symm, (isColoring_map H e _).2 ?_⟩
    have : (g ∘ (e.symm : W → V)) ∘ (e : V → W) = g := by
      funext v; simp
    rw [this]
    exact hg

/-- **No side transport.**  The gap No case is invariant under a relabelling. -/
theorem noCaseOn_map [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) (ε : ℝ) :
    NoCaseOn (H.map e) C ε ↔ NoCaseOn H C ε := by
  constructor
  · intro h g
    have hg := h (g ∘ (e.symm : W → V))
    rw [monochromaticFraction_map] at hg
    have : (g ∘ (e.symm : W → V)) ∘ (e : V → W) = g := by funext v; simp
    rwa [this] at hg
  · intro h f
    rw [monochromaticFraction_map]
    exact h _

/-- `NoCase` version of `noCaseOn_map`. -/
theorem noCase_map [DecidableEq W] (H : Hypergraph3 V) (e : V ≃ W) (c : ℕ) (ε : ℝ) :
    NoCase (H.map e) c ε ↔ NoCase H c ε :=
  noCaseOn_map H e ε

/-! ## A concrete instance encoding of 3-uniform hypergraphs

`UniqueGames.DKKMS.GapReducesPoly` speaks about bit strings, so the target of Theorem 3.1 needs a
concrete `UniqueGames.DKKMS.InstanceEncoding`.  We fix the layout

```
encode B = pair (unary B.n) (tripleTable B)
```

where `tripleTable B` is the `n³`-bit table of *ordered* triples of vertices, bit `(a, b, c)`
recording whether `{a, b, c}` is a hyperedge.  The table is polynomially large in the number of
vertices and computable, so this is an effective encoding; the decoder is supplied by
`UniqueGames.DKKMS.InstanceEncoding.ofInjective`, which needs only an injective bit layout. -/

/-- A 3-uniform hypergraph presented on the concrete vertex set `Fin n`: the instance type of
Theorem 3.1. -/
structure BundledHypergraph3 where
  /-- number of vertices -/
  n : ℕ
  /-- the hypergraph itself -/
  H : Hypergraph3 (Fin n)

/-- The edge determined by an ordered triple of vertices. -/
def edgeOfTriple {n : ℕ} (p : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {p.1, p.2.1, p.2.2}

/-- **A three-element set determines its enumerations up to the six permutations.**  If
`{v₀, v₁, v₂}` and `{x, y, z}` have the same members and `x, y, z` are pairwise distinct, then
`(x, y, z)` is one of the six orderings of `(v₀, v₁, v₂)`.  This is what turns the *unordered*
hyperedge test into a bounded disjunction a machine can evaluate.

The hypothesis is stated as a membership equivalence rather than as a `Finset` equation, and the
statement carries no `DecidableEq`: where it is applied, the two triples come from `hEdges`,
whose `open Classical` gives them `Classical.propDecidable` instances, and a `DecidableEq α`
argument here would be synthesized to the structural instance instead and then fail to unify
against them.  That mismatch prints as two identical-looking `insert` terms. -/
theorem eq_triple_cases {α : Type*} {v₀ v₁ v₂ x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ w : α, (w = v₀ ∨ w = v₁ ∨ w = v₂) ↔ (w = x ∨ w = y ∨ w = z)) :
    (x = v₀ ∧ y = v₁ ∧ z = v₂) ∨ (x = v₀ ∧ y = v₂ ∧ z = v₁) ∨
      (x = v₁ ∧ y = v₀ ∧ z = v₂) ∨ (x = v₁ ∧ y = v₂ ∧ z = v₀) ∨
      (x = v₂ ∧ y = v₀ ∧ z = v₁) ∨ (x = v₂ ∧ y = v₁ ∧ z = v₀) := by
  have hx : x = v₀ ∨ x = v₁ ∨ x = v₂ := (h x).2 (Or.inl rfl)
  have hy : y = v₀ ∨ y = v₁ ∨ y = v₂ := (h y).2 (Or.inr (Or.inl rfl))
  have hz : z = v₀ ∨ z = v₁ ∨ z = v₂ := (h z).2 (Or.inr (Or.inr rfl))
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

/-- **Membership in a relabelled hypergraph**, read on the original vertex type. -/
theorem mem_map_edges_iff {V W : Type*} [DecidableEq V] [DecidableEq W] (H : Hypergraph3 V)
    (e : V ≃ W) (s : Finset W) : s ∈ (H.map e).edges ↔ s.image e.symm ∈ H.edges := by
  constructor
  · rintro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    rwa [Finset.image_image, show (e.symm ∘ e) = id from funext e.symm_apply_apply,
      Finset.image_id]
  · intro hs
    refine Finset.mem_image.2 ⟨s.image e.symm, hs, ?_⟩
    rw [Finset.image_image, show (e ∘ e.symm) = id from funext e.apply_symm_apply,
      Finset.image_id]

/-- Flattening of ordered triples of vertices into a single index, used to lay the incidence
table out as a bit string. -/
def tripleEquiv (n : ℕ) : Fin n × Fin n × Fin n ≃ Fin (n * (n * n)) :=
  ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The `n³`-bit incidence table of a bundled hypergraph. -/
def tripleTable (B : BundledHypergraph3) : Fin (B.n * (B.n * B.n)) → Bool :=
  fun i => decide (edgeOfTriple ((tripleEquiv B.n).symm i) ∈ B.H.edges)

@[simp] theorem tripleTable_apply (B : BundledHypergraph3) (p : Fin B.n × Fin B.n × Fin B.n) :
    tripleTable B (tripleEquiv B.n p) = decide (edgeOfTriple p ∈ B.H.edges) := by
  simp [tripleTable]

/-- The concrete bit layout of a bundled 3-uniform hypergraph. -/
def encodeBits (B : BundledHypergraph3) : List Bool :=
  UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.unary B.n) (List.ofFn (tripleTable B))

/-- A 3-uniform hypergraph is determined by which *ordered* triples of vertices span an edge:
every edge has three elements, hence is `edgeOfTriple` of some triple. -/
theorem hypergraph3_eq_of_triples {n : ℕ} {H₁ H₂ : Hypergraph3 (Fin n)}
    (h : ∀ p : Fin n × Fin n × Fin n, edgeOfTriple p ∈ H₁.edges ↔ edgeOfTriple p ∈ H₂.edges) :
    H₁ = H₂ := by
  have key : ∀ (K₁ K₂ : Hypergraph3 (Fin n)),
      (∀ p : Fin n × Fin n × Fin n, edgeOfTriple p ∈ K₁.edges → edgeOfTriple p ∈ K₂.edges) →
      ∀ e ∈ K₁.edges, e ∈ K₂.edges := by
    intro K₁ K₂ hsub e he
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.1 (K₁.card_eq_three e he)
    exact hsub (a, b, c) he
  ext e
  exact ⟨fun he => key H₁ H₂ (fun p => (h p).1) e he,
    fun he => key H₂ H₁ (fun p => (h p).2) e he⟩

/-- The bit layout is injective, which is what makes it an `InstanceEncoding`. -/
theorem encodeBits_injective : Function.Injective encodeBits := by
  rintro ⟨n₁, H₁⟩ ⟨n₂, H₂⟩ hEq
  obtain ⟨hu, ht⟩ := UniqueGames.DKKMS.wirePair_inj hEq
  have hn : n₁ = n₂ := by
    have := congrArg List.length hu
    simpa [UniqueGames.DKKMS.unary] using this
  subst hn
  have hfun := List.ofFn_inj.1 ht
  have hedges : H₁ = H₂ := by
    refine hypergraph3_eq_of_triples ?_
    intro p
    have h2 := congrFun hfun (tripleEquiv n₁ p)
    simp only [tripleTable, Equiv.symm_apply_apply, decide_eq_decide] at h2
    exact h2
  subst hedges
  rfl

/-- The instance encoding of 3-uniform hypergraphs used by Theorem 3.1. -/
def hypergraph3Encoding : UniqueGames.DKKMS.InstanceEncoding BundledHypergraph3 :=
  UniqueGames.DKKMS.InstanceEncoding.ofInjective encodeBits encodeBits_injective

@[simp] theorem hypergraph3Encoding_encode (B : BundledHypergraph3) :
    hypergraph3Encoding.encode B = encodeBits B := rfl

/-- The identity encoding of bit strings: a source instance of the reduction of Theorem 3.1 is
literally a bit string, the input of the NP-hard source language. -/
def bitsEncoding : UniqueGames.DKKMS.InstanceEncoding (List Bool) where
  encode := id
  decode? := some
  decode?_encode := fun _ => rfl

@[simp] theorem bitsEncoding_encode (x : List Bool) : bitsEncoding.encode x = x := rfl

/-!
# Appendix A — the proof of Theorem 3.1

The paper proves Theorem 3.1 by a reduction from a biregular projection label cover instance
(Theorem A.2), composed with the multi-layered parallel repetition of [DGKR05, DRS05] and a
Kneser-graph inner gadget.  The argument is split into eight steps, which we mirror below.
-/

namespace AppendixA
open Games

/-! ## Definition A.1 — biregular projection label cover -/

/-- **Definition A.1 of TR26-179.**  A projection label cover instance: a bipartite edge set
between `V₀` and `V₁`, two alphabets `L₀`, `L₁`, and one projection map `π_e : L₀ → L₁` per
edge.

`L₀` and `L₁` are the paper's `Σ₀` and `Σ₁`; `Σ` is reserved notation in Lean (sigma types), so
it cannot be used as an identifier.

Unlike `LabelCover` (whose constraints are `Finset (L₀ × L₁)`), the projection map is *data*
here, exactly as in Definition A.1(4).  That is what lets the multi-layered construction of
Step 1 define `π_{(v, v')}` coordinatewise without a choice. -/
structure ProjLabelCover (V₀ V₁ L₀ L₁ : Type*) where
  /-- the bipartite edge set -/
  edges : Finset (V₀ × V₁)
  /-- the projection constraint attached to each edge -/
  proj : V₀ × V₁ → L₀ → L₁

namespace ProjLabelCover

variable {V₀ V₁ L₀ L₁ : Type*}

/-- **Definition A.1(2).**  `Ψ` is `(d₀, d₁)`-biregular: every vertex of `V₀` has degree `d₀` and
every vertex of `V₁` has degree `d₁`. -/
def IsBiregular [DecidableEq V₀] [DecidableEq V₁] (Ψ : ProjLabelCover V₀ V₁ L₀ L₁)
    (d₀ d₁ : ℕ) : Prop :=
  (∀ a : V₀, (Ψ.edges.filter fun e => e.1 = a).card = d₀) ∧
  (∀ b : V₁, (Ψ.edges.filter fun e => e.2 = b).card = d₁)

/-- **Definition A.1(2), double counting.**  A `(d₀, d₁)`-biregular instance has
`|E| = |V₀| · d₀`. -/
theorem card_edges_eq_mul_left [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ} (hbi : Ψ.IsBiregular d₀ d₁) :
    Ψ.edges.card = Fintype.card V₀ * d₀ := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset V₀))
    (fun _ _ => Finset.mem_univ _)]
  simp only [hbi.1, Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- **Definition A.1(2), double counting.**  A `(d₀, d₁)`-biregular instance has
`|E| = |V₁| · d₁`. -/
theorem card_edges_eq_mul_right [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ} (hbi : Ψ.IsBiregular d₀ d₁) :
    Ψ.edges.card = Fintype.card V₁ * d₁ := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Finset.univ : Finset V₁))
    (fun _ _ => Finset.mem_univ _)]
  simp only [hbi.2, Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- **Definition A.1(2).**  `|V₀| · d₀ = |V₁| · d₁`.  For `(d₀, d₁) = (3^u, 5^u)` this gives
`|V₁| / |V₀| = (3/5)^u`, *not* the `5^u / 3^u` printed under Equation (A.1). -/
theorem card_mul_left_eq_card_mul_right [Fintype V₀] [Fintype V₁] [DecidableEq V₀]
    [DecidableEq V₁] (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ} (hbi : Ψ.IsBiregular d₀ d₁) :
    Fintype.card V₀ * d₀ = Fintype.card V₁ * d₁ :=
  (Ψ.card_edges_eq_mul_left hbi).symm.trans (Ψ.card_edges_eq_mul_right hbi)

/-- **Definition A.1.**  The fraction of constraints of `Ψ` satisfied by the assignment pair
`(A₀, A₁)`. -/
def value [DecidableEq L₁] (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) : ℝ :=
  ((Ψ.edges.filter fun e => Ψ.proj e (A₀ e.1) = A₁ e.2).card : ℝ) / (Ψ.edges.card : ℝ)

/-- **Definition A.1.**  `val(Ψ)`, the maximum over assignment pairs of `value`. -/
def optValue [DecidableEq L₁] [Fintype V₀] [Fintype V₁] [Fintype L₀] [Fintype L₁]
    [Nonempty L₀] [Nonempty L₁] (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) : ℝ :=
  ⨆ p : (V₀ → L₀) × (V₁ → L₁), Ψ.value p.1 p.2

variable [DecidableEq L₁]

theorem value_nonneg (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) :
    0 ≤ Ψ.value A₀ A₁ := by
  unfold value; positivity

theorem value_le_one (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) :
    Ψ.value A₀ A₁ ≤ 1 := by
  unfold value
  rcases Nat.eq_zero_or_pos Ψ.edges.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

variable [Fintype V₀] [Fintype V₁] [Fintype L₀] [Fintype L₁] [Nonempty L₀] [Nonempty L₁]

theorem value_le_optValue (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) :
    Ψ.value A₀ A₁ ≤ Ψ.optValue :=
  le_ciSup (f := fun p : (V₀ → L₀) × (V₁ → L₁) => Ψ.value p.1 p.2)
    (Finite.bddAbove_range _) (A₀, A₁)

theorem optValue_le_of_forall {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {t : ℝ}
    (h : ∀ A₀ A₁, Ψ.value A₀ A₁ ≤ t) : Ψ.optValue ≤ t :=
  ciSup_le fun p => h p.1 p.2

end ProjLabelCover

open Hardness.FourToOne.TheoremA2Slice Probability RepeatBundledBridge

/-! ## Lemma A.3 — a hitting element for a family of small sets

Lemma A.3 is the purely combinatorial heart of Step 7.  We state it, and its four ingredients,
separately. -/

section LemmaA3

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The uniform distribution over `r`-element subsets of `R`, presented as a `Finset`: the
probabilities of Lemma A.3 are cardinality ratios over this set. -/
def rSubsets (R : Type*) [Fintype R] [DecidableEq R] (r : ℕ) : Finset (Finset R) :=
  (Finset.univ : Finset R).powersetCard r

/-- The fraction of `r`-element subsets of `R` satisfying `P`. -/
def subsetFraction (R : Type*) [Fintype R] [DecidableEq R] (r : ℕ) (P : Finset R → Prop) : ℝ :=
  letI := Classical.decPred P
  (((rSubsets R r).filter P).card : ℝ) / ((rSubsets R r).card : ℝ)

/-- The fraction of indices `i` for which `a ∈ B i`. -/
def hitFraction {m : ℕ} (B : Fin m → Finset R) (a : R) : ℝ :=
  ((Finset.univ.filter fun i : Fin m => a ∈ B i).card : ℝ) / (m : ℝ)

/-- `subsetFraction` is monotone in the event. -/
theorem subsetFraction_mono (r : ℕ) {P Q : Finset R → Prop} (h : ∀ S, P S → Q S) :
    subsetFraction R r P ≤ subsetFraction R r Q := by
  unfold subsetFraction
  gcongr
  exact h _

/-- An event of positive `subsetFraction` is realised by some `r`-element subset. -/
theorem exists_of_subsetFraction_pos (r : ℕ) {P : Finset R → Prop}
    (h : 0 < subsetFraction R r P) : ∃ S ∈ rSubsets R r, P S := by
  classical
  unfold subsetFraction at h
  by_contra hcon
  push_neg at hcon
  have hempty : (@Finset.filter _ P (Classical.decPred P) (rSubsets R r)) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun S hS => hcon S hS)
  rw [hempty] at h
  simp at h

/-- **Lemma A.3, first ingredient.**  A maximal pairwise-disjoint subfamily exists, and by
maximality every member of the family meets its union.  (Nonemptiness of each `B i` is forced in
the application: an empty `B i` is contained in every `S`.) -/
theorem exists_maximal_disjoint_subfamily {m : ℕ} (B : Fin m → Finset R)
    (hne : ∀ i, (B i).Nonempty) :
    ∃ J : Finset (Fin m), (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i : Fin m, ∃ j ∈ J, ¬ Disjoint (B i) (B j) := by
  classical
  set S : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j) with hSdef
  have hSne : S.Nonempty := ⟨∅, by simp [hSdef]⟩
  obtain ⟨J, hJ, hJmax⟩ := S.exists_max_image Finset.card hSne
  have hJP : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j) := by
    have := hJ
    rw [hSdef, Finset.mem_filter] at this
    exact this.2
  refine ⟨J, hJP, fun i => ?_⟩
  have hself : ¬ Disjoint (B i) (B i) := by
    rw [Finset.disjoint_self_iff_empty]
    exact fun h => (hne i).ne_empty h
  by_cases hi : i ∈ J
  · exact ⟨i, hi, hself⟩
  · by_contra hcon
    push_neg at hcon
    have hins : insert i J ∈ S := by
      rw [hSdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact hcon b hb'
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact (hcon a ha').symm
        · exact hJP a ha' b hb' hab
    have := hJmax _ hins
    rw [Finset.card_insert_of_notMem hi] at this
    omega

/-- **Lemma A.3, second ingredient** (the displayed chain `m ≤ ∑_{a ∈ U} … ≤ cq·ηm`).  If every
`B i` meets `U = ⋃_{j ∈ J} B j` and every `B j` has at most `c` elements, then some element of
`U` lies in at least a `1 / (c |J|)` fraction of the `B i`. -/
theorem exists_hitFraction_ge {m : ℕ} (hm : 0 < m) (B : Fin m → Finset R) (c : ℕ)
    (hcard : ∀ i, (B i).card ≤ c) (J : Finset (Fin m))
    (hJ : ∀ i : Fin m, ∃ j ∈ J, ¬ Disjoint (B i) (B j)) :
    ∃ a : R, 1 / ((c : ℝ) * J.card) ≤ hitFraction B a := by
  classical
  set U : Finset R := J.biUnion B with hUdef
  set cnt : R → ℕ := fun a => (Finset.univ.filter fun i : Fin m => a ∈ B i).card with hcnt
  -- every `B i` meets `U`
  have hmeet : ∀ i : Fin m, (U.filter fun a => a ∈ B i).Nonempty := by
    intro i
    obtain ⟨j, hjJ, hj⟩ := hJ i
    rw [Finset.not_disjoint_iff] at hj
    obtain ⟨a, haI, haJ⟩ := hj
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨j, hjJ, haJ⟩, haI⟩⟩
  have hUne : U.Nonempty := by
    obtain ⟨a, ha⟩ := hmeet ⟨0, hm⟩
    exact ⟨a, (Finset.mem_filter.1 ha).1⟩
  -- `|U| ≤ c |J|`
  have hUcard : U.card ≤ c * J.card := by
    calc U.card ≤ ∑ j ∈ J, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, c := Finset.sum_le_sum fun j _ => hcard j
      _ = c * J.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  -- double counting
  have hswap : ∑ a ∈ U, cnt a = ∑ i : Fin m, (U.filter fun a => a ∈ B i).card := by
    simp only [hcnt, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : m ≤ ∑ a ∈ U, cnt a := by
    rw [hswap]
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, (U.filter fun a => a ∈ B i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_pos.2 (hmeet i)
  -- averaging
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hUne
  have hsumR : ∑ a ∈ U, ((m : ℝ) / (U.card : ℝ)) ≤ ∑ a ∈ U, (cnt a : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hUpos)]
    exact_mod_cast hsum
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le hUne hsumR
  refine ⟨a, ?_⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hUle : (U.card : ℝ) ≤ (c : ℝ) * (J.card : ℝ) := by exact_mod_cast hUcard
  have hstep : 1 / ((c : ℝ) * (J.card : ℝ)) ≤ 1 / (U.card : ℝ) :=
    one_div_le_one_div_of_le hUpos hUle
  refine hstep.trans ?_
  have hA : (m : ℝ) / (U.card : ℝ) ≤ (cnt a : ℝ) := ha
  rw [div_le_iff₀ hUpos] at hA
  rw [hitFraction, div_le_div_iff₀ hUpos hmpos, one_mul]
  simpa [hcnt] using hA

/-- **Lemma A.3, third ingredient** (arithmetic step).  One peeling step of the binomial
comparison: if `M + 1 ≤ 6 * (S + 1)` then `(M+1).choose (S+1) ≤ 6 * M.choose S`.  Proved from the
absorption identity `(M+1) * M.choose S = (M+1).choose (S+1) * (S+1)`. -/
theorem choose_succ_le_six_mul (M S : ℕ) (h : M + 1 ≤ 6 * (S + 1)) :
    (M + 1).choose (S + 1) ≤ 6 * M.choose S := by
  have key := Nat.add_one_mul_choose_eq M S
  have h2 : (M + 1).choose (S + 1) * (S + 1) ≤ (6 * M.choose S) * (S + 1) := by
    rw [← key]
    calc (M + 1) * M.choose S ≤ (6 * (S + 1)) * M.choose S := Nat.mul_le_mul_right _ h
      _ = (6 * M.choose S) * (S + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos S)

/-- **Lemma A.3, third ingredient** (arithmetic core).  In the regime `n ≤ 3r` of Lemma A.3,
deleting `k` elements from both `n` and `r` costs at most a factor `6 ^ k` in the binomial
coefficient, provided `6k ≤ n`.  This is the `∏_{t < |B|} (r-t)/(|R|-t) ≥ 6^{-|B|}` estimate of
the paper, in `ℕ`-friendly cross-multiplied form. -/
theorem choose_le_pow_six_mul_choose_sub {n r : ℕ} (hnr : n ≤ 3 * r) :
    ∀ k : ℕ, 6 * k ≤ n → n.choose r ≤ 6 ^ k * (n - k).choose (r - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    obtain ⟨M, hM⟩ : ∃ M, n - k = M + 1 := ⟨n - k - 1, by omega⟩
    obtain ⟨S, hS⟩ : ∃ S, r - k = S + 1 := ⟨r - k - 1, by omega⟩
    have hstep := choose_succ_le_six_mul M S (by omega)
    have hnk : n - (k + 1) = M := by omega
    have hrk : r - (k + 1) = S := by omega
    rw [hnk, hrk]
    calc n.choose r ≤ 6 ^ k * (n - k).choose (r - k) := ih'
      _ = 6 ^ k * ((M + 1).choose (S + 1)) := by rw [hM, hS]
      _ ≤ 6 ^ k * (6 * M.choose S) := Nat.mul_le_mul_left _ hstep
      _ = 6 ^ (k + 1) * M.choose S := by ring

/-- **Lemma A.3, third ingredient** (counting step).  The `r`-subsets of `R` containing a fixed
`b` are in bijection with the `(r - |b|)`-subsets of the complement of `b`, via `S ↦ S \ b`; so
there are `binom(|R| - |b|, r - |b|)` of them. -/
theorem card_filter_supset {r : ℕ} (b : Finset R) (hbr : b.card ≤ r)
    [DecidablePred (fun S : Finset R => b ⊆ S)] :
    ((rSubsets R r).filter (fun S => b ⊆ S)).card
      = (Fintype.card R - b.card).choose (r - b.card) := by
  classical
  have hcard : ((Finset.univ \ b : Finset R)).card = Fintype.card R - b.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ b), Finset.card_univ]
  rw [← hcard, ← Finset.card_powersetCard (r - b.card) (Finset.univ \ b)]
  refine Finset.card_nbij' (fun S => S \ b) (fun T => T ∪ b) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, rSubsets,
      Finset.mem_powersetCard] at hS ⊢
    obtain ⟨⟨_, hScard⟩, hbS⟩ := hS
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (le_refl b), ?_⟩
    rw [Finset.card_sdiff_of_subset hbS, hScard]
  · intro T hT
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, rSubsets,
      Finset.mem_powersetCard] at hT ⊢
    obtain ⟨hTsub, hTcard⟩ := hT
    have hdisj : Disjoint T b := by
      rw [Finset.disjoint_right]
      intro x hxb hxT
      have hx := hTsub hxT
      simp only [Finset.mem_sdiff] at hx
      exact hx.2 hxb
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS
    exact Finset.sdiff_union_of_subset hS.2
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T b := by
      rw [Finset.disjoint_right]
      intro x hxb hxT
      have hx := hT.1 hxT
      simp only [Finset.mem_sdiff] at hx
      exact hx.2 hxb
    show (T ∪ b) \ b = T
    rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hdisj]

/-- **Lemma A.3, third ingredient.**  For `|R| / 3 ≤ r ≤ |R|` and `|B| ≤ c ≤ |R| / 6`, a uniformly
random `r`-element subset contains `B` with probability
`∏_{t < |B|} (r - t)/(|R| - t) ≥ 6^{-|B|} ≥ 6^{-c}`.

The hypothesis `hrle : r ≤ |R|` is **not** in the paper's display, but it is needed: without it
`rSubsets R r` is empty and `subsetFraction` is `0/0 = 0`.  Lemma A.3 supplies it from
`r ≤ 2|R|/3`. -/
theorem subsetFraction_supset_ge {r c : ℕ} (b : Finset R) (hb : b.card ≤ c)
    (hc6 : 6 * c ≤ Fintype.card R) (hrle : r ≤ Fintype.card R)
    (hr : (Fintype.card R : ℝ) / 3 ≤ (r : ℝ)) :
    ((6 : ℝ) ^ c)⁻¹ ≤ subsetFraction R r (fun S => b ⊆ S) := by
  have hnr : Fintype.card R ≤ 3 * r := by
    have h : ((Fintype.card R : ℕ) : ℝ) ≤ ((3 * r : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have hβr : b.card ≤ r := by omega
  have hβn : 6 * b.card ≤ Fintype.card R := by omega
  have htot : (rSubsets R r).card = (Fintype.card R).choose r := by
    rw [rSubsets, Finset.card_powersetCard, Finset.card_univ]
  have hnum := @card_filter_supset R _ _ r b hβr (Classical.decPred fun S => b ⊆ S)
  have hkey : (Fintype.card R).choose r
      ≤ 6 ^ b.card * (Fintype.card R - b.card).choose (r - b.card) :=
    choose_le_pow_six_mul_choose_sub hnr b.card hβn
  have hBpos : (0 : ℝ) < (((Fintype.card R).choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hrle
  have hkeyR : ((((Fintype.card R).choose r : ℕ)) : ℝ)
      ≤ (6 : ℝ) ^ b.card * ((((Fintype.card R - b.card).choose (r - b.card) : ℕ)) : ℝ) := by
    exact_mod_cast hkey
  have hpowle : (6 : ℝ) ^ b.card ≤ (6 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hb
  simp only [subsetFraction]
  rw [hnum, htot, le_div_iff₀ hBpos]
  calc ((6:ℝ) ^ c)⁻¹ * ((((Fintype.card R).choose r : ℕ)) : ℝ)
      ≤ ((6:ℝ) ^ b.card)⁻¹ * ((((Fintype.card R).choose r : ℕ)) : ℝ) := by gcongr
    _ ≤ ((6:ℝ) ^ b.card)⁻¹
          * ((6:ℝ) ^ b.card * ((((Fintype.card R - b.card).choose (r - b.card) : ℕ)) : ℝ)) :=
        mul_le_mul_of_nonneg_left hkeyR (by positivity)
    _ = ((((Fintype.card R - b.card).choose (r - b.card) : ℕ)) : ℝ) := by field_simp

/-! ### Lemma A.3's fourth ingredient: negative correlation

This is the one probabilistic step of Lemma A.3.  The paper asserts negative correlation without
proof; the argument here is:

* split an `r`-subset `S` as `(S ∩ U, S \ U)` for `U = ⋃ J'` (`card_powersetCard_filter_split`);
* the slice densities of a downward-closed family are non-increasing, and those of an
  upward-closed one non-decreasing (`downward_slice_antitone`, `upward_slice_monotone`, the
  latter obtained from the former by complementing inside `W`);
* Chebyshev's sum inequality in cross-multiplied form (`cheby_real`) then gives the conditional
  containment bound `P[E' ∧ b₀ ⊆ S] ≥ P[E'] · P[b₀ ⊆ S]`, and the induction on `J` follows.

Neither mathlib's Harris-Kleitman nor the four-functions theorem applies: the fixed-size slice
measure `[|S| = r]` is not log-supermodular. -/

/-- `subsetFraction` computed with any decidability instance for `P`. -/
theorem subsetFraction_eq (r : ℕ) (P : Finset R → Prop) [DecidablePred P] :
    subsetFraction R r P = (((rSubsets R r).filter P).card : ℝ) / ((rSubsets R r).card : ℝ) := by
  unfold subsetFraction
  simp only [Finset.filter_congr_decidable (rSubsets R r) P (Classical.decPred P)]

/-- A subset fraction is nonnegative. -/
theorem subsetFraction_nonneg (r : ℕ) (P : Finset R → Prop) : 0 ≤ subsetFraction R r P := by
  classical
  rw [subsetFraction_eq (P := P)]
  positivity

/-- A subset fraction is at most `1`. -/
theorem subsetFraction_le_one (r : ℕ) (P : Finset R → Prop) : subsetFraction R r P ≤ 1 := by
  classical
  rw [subsetFraction_eq (P := P)]
  rcases Nat.eq_zero_or_pos (rSubsets R r).card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

/-- If there are no `r`-subsets at all, every subset fraction is `0`. -/
theorem subsetFraction_eq_zero_of_card_eq_zero (r : ℕ) (P : Finset R → Prop)
    (h : (rSubsets R r).card = 0) : subsetFraction R r P = 0 := by
  classical
  rw [subsetFraction_eq (P := P), h]
  simp

/-- **Chebyshev's sum inequality, cross-multiplied.**  If the sequences `d/c` and `a/b` are
similarly ordered (stated without division, as `d l * c k ≤ d k * c l` for `k ≤ l`), then the
weighted sums are positively correlated. -/
theorem cheby_real {n : ℕ} (d c a b : ℕ → ℝ)
    (hdc : ∀ k ∈ Finset.range n, ∀ l ∈ Finset.range n, k ≤ l → d l * c k ≤ d k * c l)
    (hab : ∀ k ∈ Finset.range n, ∀ l ∈ Finset.range n, k ≤ l → a l * b k ≤ a k * b l) :
    (∑ k ∈ Finset.range n, d k * b k) * (∑ k ∈ Finset.range n, c k * a k)
      ≤ (∑ k ∈ Finset.range n, d k * a k) * (∑ k ∈ Finset.range n, c k * b k) := by
  set s := Finset.range n with hs
  have key : ∀ k ∈ s, ∀ l ∈ s,
      0 ≤ (d k * c l - d l * c k) * (a k * b l - a l * b k) := by
    intro k hk l hl
    rcases le_total k l with h | h
    · have h1 := hdc k hk l hl h
      have h2 := hab k hk l hl h
      nlinarith
    · have h1 := hdc l hl k hk h
      have h2 := hab l hl k hk h
      nlinarith
  have hnn : 0 ≤ ∑ k ∈ s, ∑ l ∈ s, (d k * c l - d l * c k) * (a k * b l - a l * b k) :=
    Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => key k hk l hl
  have split : ∑ k ∈ s, ∑ l ∈ s, (d k * c l - d l * c k) * (a k * b l - a l * b k)
      = (∑ k ∈ s, ∑ l ∈ s, ((d k * a k) * (c l * b l) - (d k * b k) * (c l * a l)))
      + (∑ k ∈ s, ∑ l ∈ s, ((d l * a l) * (c k * b k) - (d l * b l) * (c k * a k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have swap : (∑ k ∈ s, ∑ l ∈ s, ((d l * a l) * (c k * b k) - (d l * b l) * (c k * a k)))
      = (∑ k ∈ s, ∑ l ∈ s, ((d k * a k) * (c l * b l) - (d k * b k) * (c l * a l))) :=
    Finset.sum_comm
  have eval : (∑ k ∈ s, ∑ l ∈ s, ((d k * a k) * (c l * b l) - (d k * b k) * (c l * a l)))
      = (∑ k ∈ s, d k * a k) * (∑ l ∈ s, c l * b l)
        - (∑ k ∈ s, d k * b k) * (∑ l ∈ s, c l * a l) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [split, swap, eval] at hnn
  linarith

/-- Recovering the two halves of a set split along `U`. -/
theorem union_split_of_subset_compl {U T V : Finset R} (hTU : T ⊆ U) (hVU : V ⊆ Uᶜ) :
    (T ∪ V) ∩ U = T ∧ (T ∪ V) \ U = V ∧ Disjoint T V := by
  have hVU' : ∀ x ∈ V, x ∉ U := fun x hx => Finset.mem_compl.mp (hVU hx)
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hU⟩
      · exact h
      · exact absurd hU (hVU' x h)
    · intro h; exact ⟨Or.inl h, hTU h⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hU⟩
      · exact absurd (hTU h) hU
      · exact h
    · intro h; exact ⟨Or.inr h, hVU' x h⟩
  · rw [Finset.disjoint_left]
    intro x hxT hxV
    exact hVU' x hxV (hTU hxT)

/-- **Fibre decomposition.**  Counting `r`-subsets `S` of `R` by the pair `(S ∩ U, S \ U)`: if the
condition on `S` splits as a condition `Q` on `S ∩ U` and a condition `P` on `S \ U`, the count is
the convolution of the two slice counts.  Instantiating `Q`, `P` at `True` also delivers the two
Vandermonde identities, so no separate Vandermonde step is needed. -/
theorem card_powersetCard_filter_split
    (U : Finset R) (r : ℕ) (Q P : Finset R → Prop) [DecidablePred Q] [DecidablePred P] :
    ((Finset.univ.powersetCard r).filter (fun S => Q (S ∩ U) ∧ P (S \ U))).card
      = ∑ k ∈ Finset.range (r + 1),
          ((U.powersetCard k).filter Q).card * ((Uᶜ.powersetCard (r - k)).filter P).card := by
  have hmaps : Set.MapsTo (fun S => (S ∩ U).card)
      ((Finset.univ.powersetCard r).filter (fun S => Q (S ∩ U) ∧ P (S \ U)) : Finset (Finset R))
      (Finset.range (r + 1) : Finset ℕ) := by
    intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.mem_range] at hS ⊢
    have : (S ∩ U).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.card_product]
  apply Finset.card_nbij' (fun S => ((S ∩ U), (S \ U))) (fun TV => TV.1 ∪ TV.2)
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.mem_product, Finset.mem_filter] at hS ⊢
    obtain ⟨⟨⟨hsub, hcard⟩, hQ, hP⟩, hk'⟩ := hS
    have hsplit : (S \ U).card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
    refine ⟨⟨⟨Finset.inter_subset_right, hk'⟩, hQ⟩, ⟨?_, ?_⟩, hP⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx
      simpa using hx.2
    · omega
  · rintro ⟨T, V⟩ hTV
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.mem_product, Finset.mem_filter] at hTV ⊢
    obtain ⟨⟨⟨hTU, hTc⟩, hQ⟩, ⟨hVU, hVc⟩, hP⟩ := hTV
    obtain ⟨h1, h2, hdisj⟩ := union_split_of_subset_compl hTU hVU
    rw [h1, h2]
    refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, hQ, hP⟩, hTc⟩
    rw [Finset.card_union_of_disjoint hdisj, hTc, hVc]
    omega
  · intro S _
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · rintro ⟨T, V⟩ hTV
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_product,
      Finset.mem_filter] at hTV
    obtain ⟨⟨⟨hTU, hTc⟩, hQ⟩, ⟨hVU, hVc⟩, hP⟩ := hTV
    obtain ⟨h1, h2, _⟩ := union_split_of_subset_compl hTU hVU
    simp [h1, h2]

omit [Fintype R] in
/-- There are at most `|W| - |T|` sets of size `|T| + 1` between `T` and `W`. -/
theorem card_filter_superset_le {W T : Finset R} (hTW : T ⊆ W) {j : ℕ} (hT : T.card = j) :
    ((W.powersetCard (j + 1)).filter (fun T' => T ⊆ T')).card ≤ W.card - j := by
  have hcard : ((W \ T).powersetCard 1).card = W.card - j := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTW, hT, Nat.choose_one_right]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun T' => T' \ T)
  · intro T' hT'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT'
    obtain ⟨⟨hsub, hc⟩, hTsub⟩ := hT'
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hsub (le_refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset hTsub, hc, hT]
    omega
  · intro T1 h1 T2 h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
    have heq' : T1 \ T = T2 \ T := heq
    have e1 : T1 \ T ∪ T = T1 := Finset.sdiff_union_of_subset h1.2
    have e2 : T2 \ T ∪ T = T2 := Finset.sdiff_union_of_subset h2.2
    rw [← e1, ← e2, heq']

omit [Fintype R] in
/-- One step of local LYM for a downward-closed family inside `W`:
`D (j+1) * (j+1) ≤ D j * (|W| - j)`. -/
theorem downward_one_step (W : Finset R) (𝒟 : Finset R → Prop) [DecidablePred 𝒟]
    (hmono : ∀ {T T' : Finset R}, T ⊆ T' → 𝒟 T' → 𝒟 T) (j : ℕ) :
    ((W.powersetCard (j + 1)).filter 𝒟).card * (j + 1)
      ≤ ((W.powersetCard j).filter 𝒟).card * (W.card - j) := by
  classical
  set 𝒜' := (W.powersetCard (j + 1)).filter 𝒟 with h𝒜'
  have hL : ∑ T' ∈ 𝒜', ((W.powersetCard j).filter (fun T => T ⊆ T')).card
      = 𝒜'.card * (j + 1) := by
    have hconst : ∀ T' ∈ 𝒜', ((W.powersetCard j).filter (fun T => T ⊆ T')).card = j + 1 := by
      intro T' hT'
      simp only [h𝒜', Finset.mem_filter, Finset.mem_powersetCard] at hT'
      obtain ⟨⟨hsub, hc⟩, hD⟩ := hT'
      have hrw : (W.powersetCard j).filter (fun T => T ⊆ T') = T'.powersetCard j := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, hcT⟩, hTT'⟩; exact ⟨hTT', hcT⟩
        · rintro ⟨hTT', hcT⟩; exact ⟨⟨hTT'.trans hsub, hcT⟩, hTT'⟩
      rw [hrw, Finset.card_powersetCard, hc, Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcomm : ∑ T' ∈ 𝒜', ((W.powersetCard j).filter (fun T => T ⊆ T')).card
      = ∑ T ∈ W.powersetCard j, (𝒜'.filter (fun T' => T ⊆ T')).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hR : ∀ T ∈ W.powersetCard j, (𝒜'.filter (fun T' => T ⊆ T')).card
      ≤ if 𝒟 T then (W.card - j) else 0 := by
    intro T hT
    simp only [Finset.mem_powersetCard] at hT
    by_cases hD : 𝒟 T
    · simp only [hD, ite_true]
      refine le_trans (Finset.card_le_card ?_) (card_filter_superset_le hT.1 hT.2)
      intro T' hT'
      simp only [h𝒜', Finset.mem_filter] at hT' ⊢
      exact ⟨hT'.1.1, hT'.2⟩
    · simp only [hD, ite_false, Nat.le_zero, Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro T' hT' hsub
      simp only [h𝒜', Finset.mem_filter] at hT'
      exact hD (hmono hsub hT'.2)
  have hfin := Finset.sum_le_sum hR
  rw [← hcomm, hL] at hfin
  refine hfin.trans ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  simp

omit [Fintype R] in
/-- **Slice densities of a downward-closed family are non-increasing**, cross-multiplied: for
`j ≤ j'`, `D j' * C j ≤ D j * C j'` where `C k = (|W|).choose k`. -/
theorem downward_slice_antitone (W : Finset R) (𝒟 : Finset R → Prop) [DecidablePred 𝒟]
    (hmono : ∀ {T T' : Finset R}, T ⊆ T' → 𝒟 T' → 𝒟 T) {j j' : ℕ} (h : j ≤ j') :
    ((W.powersetCard j').filter 𝒟).card * (W.card.choose j)
      ≤ ((W.powersetCard j).filter 𝒟).card * (W.card.choose j') := by
  induction j', h using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
    set x := ((W.powersetCard (n + 1)).filter 𝒟).card
    set y := ((W.powersetCard n).filter 𝒟).card
    set z := ((W.powersetCard j).filter 𝒟).card
    have h1 : x * (n + 1) ≤ y * (W.card - n) := downward_one_step W 𝒟 hmono n
    have h2 : W.card.choose (n + 1) * (n + 1) = W.card.choose n * (W.card - n) :=
      Nat.choose_succ_right_eq W.card n
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
    calc x * W.card.choose j * (n + 1) = (x * (n + 1)) * W.card.choose j := by ring
      _ ≤ (y * (W.card - n)) * W.card.choose j := Nat.mul_le_mul_right _ h1
      _ = (y * W.card.choose j) * (W.card - n) := by ring
      _ ≤ (z * W.card.choose n) * (W.card - n) := Nat.mul_le_mul_right _ ih
      _ = z * (W.card.choose n * (W.card - n)) := by ring
      _ = z * (W.card.choose (n + 1) * (n + 1)) := by rw [h2]
      _ = z * W.card.choose (n + 1) * (n + 1) := by ring

omit [Fintype R] in
/-- Complementation inside `W` matches the `j`-slice with the `(|W| - j)`-slice. -/
theorem card_filter_powersetCard_compl (W : Finset R) (𝒰 : Finset R → Prop) [DecidablePred 𝒰]
    {j : ℕ} (hj : j ≤ W.card) :
    ((W.powersetCard j).filter 𝒰).card
      = ((W.powersetCard (W.card - j)).filter (fun T => 𝒰 (W \ T))).card := by
  apply Finset.card_nbij' (fun T => W \ T) (fun T => W \ T)
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hsub, hc⟩, hU⟩ := hT
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hsub, hc]
    · rwa [Finset.sdiff_sdiff_eq_self hsub]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hsub, hc⟩, hU⟩ := hT
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, hU⟩
    rw [Finset.card_sdiff_of_subset hsub, hc]
    omega
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact Finset.sdiff_sdiff_eq_self hT.1.1
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact Finset.sdiff_sdiff_eq_self hT.1.1

omit [Fintype R] in
/-- **Slice densities of an upward-closed family inside `W` are non-decreasing**,
cross-multiplied: for `j ≤ j'`, `A j * C j' ≤ A j' * C j`.  Obtained from the downward statement
by complementing inside `W`; a closed form is not available, since `(|W|-β).choose (j-β)` is
not `A j` when `j < β`. -/
theorem upward_slice_monotone (W : Finset R) (𝒰 : Finset R → Prop) [DecidablePred 𝒰]
    (hmono : ∀ {T T' : Finset R}, T ⊆ T' → T' ⊆ W → 𝒰 T → 𝒰 T') {j j' : ℕ} (h : j ≤ j') :
    ((W.powersetCard j).filter 𝒰).card * (W.card.choose j')
      ≤ ((W.powersetCard j').filter 𝒰).card * (W.card.choose j) := by
  classical
  by_cases hj' : j' ≤ W.card
  · have hj : j ≤ W.card := h.trans hj'
    have hD : ∀ {T T' : Finset R}, T ⊆ T' → (fun X => 𝒰 (W \ X)) T' → (fun X => 𝒰 (W \ X)) T := by
      intro T T' hTT' hT'
      exact hmono (Finset.sdiff_subset_sdiff (le_refl W) hTT') Finset.sdiff_subset hT'
    have key := downward_slice_antitone W (fun X => 𝒰 (W \ X)) hD
      (j := W.card - j') (j' := W.card - j) (by omega)
    rw [card_filter_powersetCard_compl W 𝒰 hj, card_filter_powersetCard_compl W 𝒰 hj']
    rw [← Nat.choose_symm hj, ← Nat.choose_symm hj']
    exact key
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **The conditional containment bound.**  If `b₀` is disjoint from every member of `J'`, then
conditioning on "no member of `J'` is contained in `S`" can only *increase* the chance that
`b₀ ⊆ S`.  This is the negative correlation the paper asserts, in cross-multiplied form. -/
theorem card_filter_mul_card_le_of_disjoint (r : ℕ) (J' : Finset (Finset R)) (b₀ : Finset R)
    (hdisj : Disjoint b₀ (J'.biUnion id)) :
    ((rSubsets R r).filter (fun S => ∀ b ∈ J', ¬ b ⊆ S)).card
        * ((rSubsets R r).filter (fun S => b₀ ⊆ S)).card
      ≤ ((rSubsets R r).filter (fun S => (∀ b ∈ J', ¬ b ⊆ S) ∧ b₀ ⊆ S)).card
        * (rSubsets R r).card := by
  classical
  set U := J'.biUnion id with hU
  have hbU : ∀ b ∈ J', b ⊆ U := fun b hb => Finset.subset_biUnion_of_mem id hb
  have hEint : ∀ S : Finset R, (∀ b ∈ J', ¬ b ⊆ S) ↔ (∀ b ∈ J', ¬ b ⊆ (S ∩ U)) := by
    intro S; constructor
    · intro h b hb hsub; exact h b hb (hsub.trans Finset.inter_subset_left)
    · intro h b hb hsub; exact h b hb (Finset.subset_inter hsub (hbU b hb))
  have hb0 : ∀ S : Finset R, b₀ ⊆ S ↔ b₀ ⊆ S \ U := by
    intro S; rw [Finset.subset_sdiff]; exact ⟨fun h => ⟨h, hdisj⟩, fun h => h.1⟩
  set Dn : ℕ → ℕ := fun k => ((U.powersetCard k).filter (fun T => ∀ b ∈ J', ¬ b ⊆ T)).card
    with hDn
  set Cn : ℕ → ℕ := fun k => ((U.powersetCard k).filter (fun _ => True)).card with hCn
  set An : ℕ → ℕ := fun k => ((Uᶜ.powersetCard (r - k)).filter (fun V => b₀ ⊆ V)).card with hAn
  set Bn : ℕ → ℕ := fun k => ((Uᶜ.powersetCard (r - k)).filter (fun _ => True)).card with hBn
  have R1 : ((rSubsets R r).filter (fun S => ∀ b ∈ J', ¬ b ⊆ S)).card
      = ∑ k ∈ Finset.range (r + 1), Dn k * Bn k := by
    rw [hDn, hBn,
      ← card_powersetCard_filter_split U r (fun T => ∀ b ∈ J', ¬ b ⊆ T) (fun _ => True)]
    congr 1
    exact Finset.filter_congr (fun S _ => by simp only [and_true]; exact hEint S)
  have R2 : ((rSubsets R r).filter (fun S => b₀ ⊆ S)).card
      = ∑ k ∈ Finset.range (r + 1), Cn k * An k := by
    rw [hCn, hAn, ← card_powersetCard_filter_split U r (fun _ => True) (fun V => b₀ ⊆ V)]
    congr 1
    exact Finset.filter_congr (fun S _ => by simp only [true_and]; exact hb0 S)
  have R3 : ((rSubsets R r).filter (fun S => (∀ b ∈ J', ¬ b ⊆ S) ∧ b₀ ⊆ S)).card
      = ∑ k ∈ Finset.range (r + 1), Dn k * An k := by
    rw [hDn, hAn, ← card_powersetCard_filter_split U r (fun T => ∀ b ∈ J', ¬ b ⊆ T)
      (fun V => b₀ ⊆ V)]
    congr 1
    exact Finset.filter_congr (fun S _ => and_congr (hEint S) (hb0 S))
  have R4 : (rSubsets R r).card = ∑ k ∈ Finset.range (r + 1), Cn k * Bn k := by
    rw [hCn, hBn, ← card_powersetCard_filter_split U r (fun _ => True) (fun _ => True)]
    congr 1
    simp [rSubsets]
  have hCn' : ∀ k, Cn k = U.card.choose k := by
    intro k; rw [hCn]; simp only; rw [Finset.filter_true, Finset.card_powersetCard]
  have hBn' : ∀ k, Bn k = Uᶜ.card.choose (r - k) := by
    intro k; rw [hBn]; simp only; rw [Finset.filter_true, Finset.card_powersetCard]
  have hdc : ∀ k l : ℕ, k ≤ l → Dn l * Cn k ≤ Dn k * Cn l := by
    intro k l hkl
    rw [hCn' k, hCn' l, hDn]
    exact downward_slice_antitone U (fun T => ∀ b ∈ J', ¬ b ⊆ T)
      (fun {T T'} hTT' hT' b hb hsub => hT' b hb (hsub.trans hTT')) hkl
  have hab : ∀ k l : ℕ, k ≤ l → An l * Bn k ≤ An k * Bn l := by
    intro k l hkl
    rw [hBn' k, hBn' l, hAn]
    exact upward_slice_monotone Uᶜ (fun V => b₀ ⊆ V)
      (fun {T T'} hTT' _ hT => hT.trans hTT') (by omega)
  rw [R1, R2, R3, R4, ← Nat.cast_le (α := ℝ)]
  push_cast
  exact cheby_real (fun k => (Dn k : ℝ)) (fun k => (Cn k : ℝ)) (fun k => (An k : ℝ))
    (fun k => (Bn k : ℝ))
    (fun k _ l _ hkl => by exact_mod_cast hdc k l hkl)
    (fun k _ l _ hkl => by exact_mod_cast hab k l hkl)

/-- The induction behind `subsetFraction_forall_not_supset_le`, with the degenerate cases
(`p ≤ 0`, `p > 1`, no `r`-subsets at all) already excluded. -/
theorem subsetFraction_forall_not_supset_le_aux {r : ℕ} (p : ℝ) (hp1 : p ≤ 1)
    (hN : 0 < (rSubsets R r).card) (J : Finset (Finset R))
    (hdisj : ∀ b ∈ J, ∀ b' ∈ J, b ≠ b' → Disjoint b b')
    (hp : ∀ b ∈ J, p ≤ subsetFraction R r (fun S => b ⊆ S)) :
    subsetFraction R r (fun S => ∀ b ∈ J, ¬ b ⊆ S) ≤ (1 - p) ^ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simpa using subsetFraction_le_one r (R := R)
      (fun S => ∀ b ∈ (∅ : Finset (Finset R)), ¬ b ⊆ S)
  | insert b₀ J' hb₀ ih =>
    have hdisj' : ∀ b ∈ J', ∀ b' ∈ J', b ≠ b' → Disjoint b b' := fun b hb b' hb' h =>
      hdisj b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb') h
    have hp' : ∀ b ∈ J', p ≤ subsetFraction R r (fun S => b ⊆ S) := fun b hb =>
      hp b (Finset.mem_insert_of_mem hb)
    have hIH := ih hdisj' hp'
    have hb₀U : Disjoint b₀ (J'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj b₀ (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        (fun h => hb₀ (h ▸ hb))
    set N : ℝ := ((rSubsets R r).card : ℝ) with hNdef
    have hNR : (0:ℝ) < N := by rw [hNdef]; exact_mod_cast hN
    set e' := ((rSubsets R r).filter (fun S => ∀ b ∈ J', ¬ b ⊆ S)).card with he'
    set x := ((rSubsets R r).filter (fun S => (∀ b ∈ J', ¬ b ⊆ S) ∧ b₀ ⊆ S)).card with hx
    set g := ((rSubsets R r).filter (fun S => b₀ ⊆ S)).card with hg
    set e := ((rSubsets R r).filter (fun S => ∀ b ∈ insert b₀ J', ¬ b ⊆ S)).card with he
    have hsum : e + x = e' := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (rSubsets R r).filter (fun S => ∀ b ∈ J', ¬ b ⊆ S)) (fun S => b₀ ⊆ S)
      rw [Finset.filter_filter, Finset.filter_filter] at h1
      rw [he, hx, he']
      rw [show ((rSubsets R r).filter (fun S => ∀ b ∈ insert b₀ J', ¬ b ⊆ S))
          = (rSubsets R r).filter (fun S => (∀ b ∈ J', ¬ b ⊆ S) ∧ ¬ b₀ ⊆ S) from
        Finset.filter_congr (fun S _ => by rw [Finset.forall_mem_insert]; exact and_comm)]
      omega
    have hstar : e' * g ≤ x * (rSubsets R r).card :=
      card_filter_mul_card_le_of_disjoint r J' b₀ hb₀U
    rw [subsetFraction_eq] at hIH ⊢
    have hpg : p ≤ (g:ℝ) / N := by
      have h := hp b₀ (Finset.mem_insert_self _ _)
      rwa [subsetFraction_eq] at h
    have he'nn : (0:ℝ) ≤ (e' : ℝ) := Nat.cast_nonneg _
    have hstarR : (e':ℝ) * (g:ℝ) ≤ (x:ℝ) * N := by rw [hNdef]; exact_mod_cast hstar
    have hsumR : (e:ℝ) + (x:ℝ) = (e':ℝ) := by exact_mod_cast hsum
    have hpgR : p * N ≤ (g:ℝ) := by rw [le_div_iff₀ hNR] at hpg; linarith
    have h2 : (e':ℝ) * (p * N) ≤ (e':ℝ) * (g:ℝ) := mul_le_mul_of_nonneg_left hpgR he'nn
    have h3 : (e':ℝ) * (p * N) ≤ (x:ℝ) * N := h2.trans hstarR
    have h4 : ((e':ℝ) * p) * N ≤ (x:ℝ) * N := by rw [mul_assoc]; exact h3
    have hkey : (e':ℝ) * p ≤ (x:ℝ) := le_of_mul_le_mul_right h4 hNR
    have hstep : (e:ℝ) ≤ (e':ℝ) * (1 - p) := by nlinarith
    rw [Finset.card_insert_of_notMem hb₀]
    calc (e:ℝ) / N ≤ ((e':ℝ) * (1 - p)) / N := by gcongr
      _ = ((e':ℝ) / N) * (1 - p) := by ring
      _ ≤ (1 - p) ^ J'.card * (1 - p) := mul_le_mul_of_nonneg_right hIH (by linarith)
      _ = (1 - p) ^ (J'.card + 1) := (pow_succ _ _).symm

/-- **Lemma A.3, fourth ingredient** (negative correlation).  For *pairwise disjoint* sets the
containment events `{B_j ⊆ S}` are negatively correlated under the uniform distribution on
`r`-element subsets, so the probability that none of them occurs is at most the product of the
individual probabilities. -/
theorem subsetFraction_forall_not_supset_le {r : ℕ} (J : Finset (Finset R))
    (hdisj : ∀ b ∈ J, ∀ b' ∈ J, b ≠ b' → Disjoint b b') (p : ℝ)
    (hp : ∀ b ∈ J, p ≤ subsetFraction R r (fun S => b ⊆ S)) :
    subsetFraction R r (fun S => ∀ b ∈ J, ¬ b ⊆ S) ≤ (1 - p) ^ J.card := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simpa using subsetFraction_le_one r (R := R)
      (fun S => ∀ b ∈ (∅ : Finset (Finset R)), ¬ b ⊆ S)
  · by_cases hp0 : p ≤ 0
    · exact (subsetFraction_le_one r _).trans (one_le_pow₀ (by linarith))
    · have hp1 : p ≤ 1 := (hp b hb).trans (subsetFraction_le_one r _)
      have hN : 0 < (rSubsets R r).card := by
        rcases Nat.eq_zero_or_pos (rSubsets R r).card with h | h
        · exact absurd ((hp b hb).trans_eq
            (subsetFraction_eq_zero_of_card_eq_zero r _ h)) (by simpa using hp0)
        · exact h
      exact subsetFraction_forall_not_supset_le_aux p hp1 hN J hdisj hp

/-- **Lemma A.3, the logarithmic step.**  If `|R|^{-(c+1)} ≤ (1 - 6^{-c})^q` then
`q ≤ 6^c (c+1) ln |R|`.  Uses only `log y ≤ y - 1`. -/
theorem card_disjoint_le_of_pow_le {N c q : ℕ} (hN : 1 ≤ N)
    (h : ((N : ℝ) ^ (c + 1))⁻¹ ≤ (1 - ((6 : ℝ) ^ c)⁻¹) ^ q) :
    (q : ℝ) ≤ (6 : ℝ) ^ c * (c + 1) * Real.log N := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNR
  have h6 : (0 : ℝ) < (6 : ℝ) ^ c := by positivity
  have h6one : (1 : ℝ) ≤ (6 : ℝ) ^ c := one_le_pow₀ (by norm_num)
  set x : ℝ := ((6 : ℝ) ^ c)⁻¹ with hxdef
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hxle : x ≤ 1 := by
    rw [hxdef, inv_le_one_iff₀]
    exact Or.inr h6one
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ c * ((c : ℝ) + 1)) hlogN
  -- `q ≥ 1`, so the right-hand side is positive and `1 - x > 0`
  have hlhs : (0 : ℝ) < ((N : ℝ) ^ (c + 1))⁻¹ := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le one_pos hNR
    positivity
  have hypow : (0 : ℝ) < (1 - x) ^ q := lt_of_lt_of_le hlhs h
  have hy : 0 < 1 - x := by
    rcases lt_or_eq_of_le (by linarith : (0 : ℝ) ≤ 1 - x) with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, zero_pow (by omega : q ≠ 0)] at hypow
      exact lt_irrefl 0 hypow
  -- take logarithms
  have hlog : Real.log (((N : ℝ) ^ (c + 1))⁻¹) ≤ Real.log ((1 - x) ^ q) :=
    Real.log_le_log hlhs h
  rw [Real.log_inv, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  -- `log (1 - x) ≤ -x`
  have hly : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos hy
    linarith
  have hmul : (q : ℝ) * Real.log (1 - x) ≤ (q : ℝ) * (-x) :=
    mul_le_mul_of_nonneg_left hly (by positivity)
  have hqx : (q : ℝ) * x ≤ ((c : ℝ) + 1) * Real.log N := by linarith
  have h2 : (6 : ℝ) ^ c * ((q : ℝ) * x) ≤ (6 : ℝ) ^ c * (((c : ℝ) + 1) * Real.log N) :=
    mul_le_mul_of_nonneg_left hqx (le_of_lt h6)
  rw [hxdef, show (6 : ℝ) ^ c * ((q : ℝ) * ((6 : ℝ) ^ c)⁻¹) = (q : ℝ) by
    field_simp] at h2
  rw [mul_assoc]
  exact h2

/-- **Lemma A.3 of TR26-179.**  Let `|R| ≥ 6c` and `|R|/3 ≤ r ≤ 2|R|/3`, and let
`B₁, …, B_m ⊆ R` have `|B_i| ≤ c`.  If at least an `|R|^{-(c+1)}` fraction of the `r`-element
subsets of `R` contain none of the `B_i`, then some `a ∈ R` lies in at least a
`6^{-c} / (c (c+1) ln |R|)` fraction of the `B_i`. -/
theorem lemmaA3 {c m r : ℕ} (hc : 0 < c) (hm : 0 < m)
    (hR : 6 * c ≤ Fintype.card R)
    (hr₁ : (Fintype.card R : ℝ) / 3 ≤ (r : ℝ)) (hr₂ : (r : ℝ) ≤ 2 * Fintype.card R / 3)
    (B : Fin m → Finset R) (hB : ∀ i, (B i).card ≤ c)
    (hfrac : ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ ≤
      subsetFraction R r (fun S => ∀ i, ¬ B i ⊆ S)) :
    ∃ a : R, ((6 : ℝ) ^ c)⁻¹ / ((c : ℝ) * (c + 1) * Real.log (Fintype.card R)) ≤
      hitFraction B a := by
  classical
  have hN6 : 6 ≤ Fintype.card R := le_trans (by omega) hR
  have hNR : (6:ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast hN6
  have hNpos : (0:ℝ) < (Fintype.card R : ℝ) := by linarith
  have hlogpos : 0 < Real.log (Fintype.card R) := Real.log_pos (by linarith)
  have hcR : (0:ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hrle : r ≤ Fintype.card R := by
    have hrR : (r:ℝ) ≤ (Fintype.card R : ℝ) := by linarith
    exact_mod_cast hrR
  -- the hypothesis is a *positive* lower bound, so some `r`-subset avoids every `B i`;
  -- in particular no `B i` is empty
  have hfracpos : 0 < subsetFraction R r (fun S => ∀ i, ¬ B i ⊆ S) := by
    have hpos : (0:ℝ) < ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ := by positivity
    linarith
  obtain ⟨S₀, -, hS₀⟩ := exists_of_subsetFraction_pos r hfracpos
  have hne : ∀ i, (B i).Nonempty := by
    intro i
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact hS₀ i (by rw [hempty]; exact Finset.empty_subset _)
  -- a maximal pairwise-disjoint subfamily, and the element it hits often
  obtain ⟨J, hJdisj, hJhit⟩ := exists_maximal_disjoint_subfamily B hne
  obtain ⟨a, ha⟩ := exists_hitFraction_ge hm B c hB J hJhit
  refine ⟨a, le_trans ?_ ha⟩
  have hJne : J.Nonempty := by
    obtain ⟨j, hj, -⟩ := hJhit ⟨0, hm⟩
    exact ⟨j, hj⟩
  have hqpos : 0 < J.card := Finset.card_pos.2 hJne
  -- the family `{B j : j ∈ J}` as a `Finset` of pairwise disjoint sets
  set 𝒥 : Finset (Finset R) := J.image B with h𝒥
  have hinj : Set.InjOn B J := by
    intro i hi j hj hij
    by_contra hij'
    have hd := hJdisj i hi j hj hij'
    rw [hij, Finset.disjoint_self_iff_empty] at hd
    exact (hne j).ne_empty hd
  have hcard𝒥 : 𝒥.card = J.card := Finset.card_image_of_injOn hinj
  have hdisj𝒥 : ∀ b ∈ 𝒥, ∀ b' ∈ 𝒥, b ≠ b' → Disjoint b b' := by
    intro b hb b' hb' hbb'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb'
    exact hJdisj i hi j hj fun h => hbb' (by rw [h])
  have hp : ∀ b ∈ 𝒥, ((6:ℝ)^c)⁻¹ ≤ subsetFraction R r (fun S => b ⊆ S) := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact subsetFraction_supset_ge (B i) (hB i) hR hrle hr₁
  have hle := subsetFraction_forall_not_supset_le 𝒥 hdisj𝒥 _ hp
  have hmono : subsetFraction R r (fun S => ∀ i, ¬ B i ⊆ S)
      ≤ subsetFraction R r (fun S => ∀ b ∈ 𝒥, ¬ b ⊆ S) := by
    refine subsetFraction_mono r ?_
    intro S hS b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact hS i
  have hchain : ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ ≤ (1 - ((6:ℝ)^c)⁻¹) ^ J.card := by
    rw [← hcard𝒥]
    exact le_trans hfrac (le_trans hmono hle)
  -- the logarithmic bound on the size of the disjoint subfamily
  have hq := card_disjoint_le_of_pow_le (N := Fintype.card R) (c := c) (q := J.card)
    (by omega) hchain
  -- and the final arithmetic
  have hqposR : (0:ℝ) < (J.card : ℝ) := by exact_mod_cast hqpos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((6:ℝ)^c)⁻¹ * ((c:ℝ) * (J.card : ℝ))
      ≤ ((6:ℝ)^c)⁻¹ * ((c:ℝ) * ((6:ℝ)^c * ((c:ℝ) + 1) * Real.log (Fintype.card R))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hq (le_of_lt hcR)
  refine le_trans h1 (le_of_eq ?_)
  field_simp

/-- The fraction of `r`-element subsets of the `Finset` `W` satisfying `P`. -/
def finsetFraction (W : Finset R) (r : ℕ) (P : Finset R → Prop) : ℝ :=
  letI := Classical.decPred P
  (((W.powersetCard r).filter P).card : ℝ) / ((W.powersetCard r).card : ℝ)

theorem map_powersetCard_univ_subtype (W : Finset R) (r : ℕ) :
    ((Finset.univ : Finset {x // x ∈ W}).powersetCard r).map
        (Finset.mapEmbedding (Function.Embedding.subtype (fun x => x ∈ W))).toEmbedding
      = W.powersetCard r := by
  rw [← Finset.powersetCard_map]
  congr 1
  rw [Finset.univ_eq_attach, Finset.attach_map_val]

theorem subsetFraction_subtype (W : Finset R) (r : ℕ) (P : Finset R → Prop) :
    subsetFraction {x // x ∈ W} r
        (fun S => P (S.map (Function.Embedding.subtype (fun x => x ∈ W))))
      = finsetFraction W r P := by
  classical
  unfold subsetFraction finsetFraction rSubsets
  have hmap := map_powersetCard_univ_subtype W r
  have hcard : ((Finset.univ : Finset {x // x ∈ W}).powersetCard r).card
      = (W.powersetCard r).card := by
    rw [← hmap, Finset.card_map]
  have hfil : (((Finset.univ : Finset {x // x ∈ W}).powersetCard r).filter
        (fun S => P (S.map (Function.Embedding.subtype (fun x => x ∈ W))))).card
      = ((W.powersetCard r).filter P).card := by
    rw [← hmap, Finset.filter_map, Finset.card_map]
    rfl
  rw [hcard, hfil]

theorem finsetFraction_mono {R : Type*} [Fintype R] [DecidableEq R] (W : Finset R) (r : ℕ)
    {P Q : Finset R → Prop} (h : ∀ S ∈ W.powersetCard r, P S → Q S) :
    finsetFraction W r P ≤ finsetFraction W r Q := by
  classical
  have hcard : ((((W.powersetCard r).filter P)).card : ℝ)
      ≤ (((W.powersetCard r).filter Q).card : ℝ) := by
    refine Nat.cast_le.2 (Finset.card_le_card fun S hS => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
    exact Finset.mem_filter.2 ⟨h1, h S h1 h2⟩
  unfold finsetFraction
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem map_subtype_mem_powersetCard {W : Finset R} {r : ℕ} {S : Finset {x // x ∈ W}}
    (hS : S ∈ rSubsets {x // x ∈ W} r) :
    S.map (Function.Embedding.subtype (fun x => x ∈ W)) ∈ W.powersetCard r := by
  unfold rSubsets at hS
  rw [Finset.mem_powersetCard]
  refine ⟨?_, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.1 hS).2⟩
  intro a ha
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 ha
  exact x.2

theorem subtype_subset_iff {W b : Finset R} (hb : b ⊆ W) (S : Finset {x // x ∈ W}) :
    b.subtype (fun x => x ∈ W) ⊆ S ↔ b ⊆ S.map (Function.Embedding.subtype (fun x => x ∈ W)) := by
  constructor
  · intro h a ha
    have hmem : (⟨a, hb ha⟩ : {x // x ∈ W}) ∈ b.subtype (fun x => x ∈ W) := by
      rw [Finset.mem_subtype]; exact ha
    exact Finset.mem_map.2 ⟨⟨a, hb ha⟩, h hmem, rfl⟩
  · intro h x hx
    rw [Finset.mem_subtype] at hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.1 (h hx)
    have hyx : y = x := Subtype.ext hxy
    exact hyx ▸ hy

/-- **Lemma A.3** over the `r`-subsets of a `Finset` `W`, the shape Step 7 of Appendix A uses. -/
theorem lemmaA3_finset (W : Finset R) {c m r : ℕ} (hc : 0 < c) (hm : 0 < m)
    (hR : 6 * c ≤ W.card)
    (hr₁ : (W.card : ℝ) / 3 ≤ (r : ℝ)) (hr₂ : (r : ℝ) ≤ 2 * W.card / 3)
    (B : Fin m → Finset R) (hBW : ∀ i, B i ⊆ W) (hB : ∀ i, (B i).card ≤ c)
    (hfrac : ((W.card : ℝ) ^ (c + 1))⁻¹ ≤ finsetFraction W r (fun S => ∀ i, ¬ B i ⊆ S)) :
    ∃ a ∈ W, ((6 : ℝ) ^ c)⁻¹ / ((c : ℝ) * ((c : ℝ) + 1) * Real.log W.card) ≤ hitFraction B a := by
  classical
  have hcardW : Fintype.card {x // x ∈ W} = W.card := Fintype.card_coe W
  set B' : Fin m → Finset {x // x ∈ W} := fun i => (B i).subtype (fun x => x ∈ W) with hB'
  have hcardB' : ∀ i, (B' i).card = (B i).card := by
    intro i
    rw [hB', Finset.card_subtype, Finset.filter_true_of_mem (fun a ha => hBW i ha)]
  have hpred : (fun S : Finset {x // x ∈ W} => ∀ i, ¬ B' i ⊆ S)
      = fun S : Finset {x // x ∈ W} =>
          ∀ i, ¬ B i ⊆ S.map (Function.Embedding.subtype (fun x => x ∈ W)) := by
    funext S
    exact propext (forall_congr' fun i => not_congr (subtype_subset_iff (hBW i) S))
  have hfrac' : ((Fintype.card {x // x ∈ W} : ℝ) ^ (c + 1))⁻¹ ≤
      subsetFraction {x // x ∈ W} r (fun S => ∀ i, ¬ B' i ⊆ S) := by
    rw [hcardW, hpred, subsetFraction_subtype W r (fun S => ∀ i, ¬ B i ⊆ S)]
    exact hfrac
  obtain ⟨a, ha⟩ := lemmaA3 (R := {x // x ∈ W}) hc hm (by rw [hcardW]; exact hR)
    (by rw [hcardW]; exact hr₁) (by rw [hcardW]; exact hr₂) B' (fun i => by
      rw [hcardB' i]; exact hB i) hfrac'
  refine ⟨(a : R), a.2, ?_⟩
  have hhit : hitFraction B' a = hitFraction B (a : R) := by
    have hfil : (Finset.univ.filter fun i : Fin m => a ∈ B' i)
        = (Finset.univ.filter fun i : Fin m => (a : R) ∈ B i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB', Finset.mem_subtype]
    unfold hitFraction
    rw [hfil]
  rw [hhit, hcardW] at ha
  exact ha

end LemmaA3

/-! ## Steps 1 and 2 — the multi-layered label cover and the hypergraph `H`

Step 1 performs the multi-layered parallel repetition of [DGKR05, DRS05]: for `i ∈ [ℓ]` the
`i`-th layer has vertex set `𝒱ᵢ = V₁^{i-1} × V₀^{ℓ-i}` and alphabet `Rᵢ = Σ₁^{i-1} × Σ₀^{ℓ-i}`.

As in `Hardness.FourToOne.Prelim.Ambient`, we keep a single **non-dependent** ambient type
for all layers — `Fin (ℓ-1) → V₀ ⊕ V₁` — and record "lies in layer `i`" as the predicate `InLayer`.
The paper's coordinate `s ∈ {1, …, ℓ-1}` is `(s : Fin (ℓ-1))` with `s + 1` as its paper index. -/

namespace Layered

variable {V₀ V₁ L₀ L₁ : Type*}

/-- Step 1: the ambient type of blown-up vertices, `Fin (ℓ-1) → V₀ ⊕ V₁`.  The `i`-th layer
`𝒱ᵢ` is cut out of it by `InLayer ℓ i`. -/
abbrev Vec (V₀ V₁ : Type*) (ℓ : ℕ) : Type _ := Fin (ℓ - 1) → V₀ ⊕ V₁

/-- Step 1: the ambient type of labels, `Fin (ℓ-1) → L₀ ⊕ L₁`.  The `i`-th alphabet `Rᵢ` is cut
out of it by `InLayer ℓ i`. -/
abbrev LabelVec (L₀ L₁ : Type*) (ℓ : ℕ) : Type _ := Fin (ℓ - 1) → L₀ ⊕ L₁

/-- **Step 1.**  `InLayer ℓ i v` says that `v` lies in the `i`-th layer: coordinate `s` (the
paper's coordinate `s+1`) is a right (`V₁`/`L₁`) entry exactly when `s + 1 < i`, i.e. the first
`i-1` coordinates are `V₁`-entries and the remaining `ℓ-i` are `V₀`-entries. -/
def InLayer {X Y : Type*} (ℓ i : ℕ) (v : Fin (ℓ - 1) → X ⊕ Y) : Prop :=
  ∀ s : Fin (ℓ - 1), if (s : ℕ) + 1 < i then (v s).isRight = true else (v s).isLeft = true

instance {X Y : Type*} (ℓ i : ℕ) (v : Fin (ℓ - 1) → X ⊕ Y) : Decidable (InLayer ℓ i v) :=
  inferInstanceAs (Decidable (∀ _, _))

variable [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁]

/-- **Step 1.**  `Rᵢ`, the alphabet of the `i`-th layer, as a `Finset` of the ambient label
type. -/
def layerLabels (L₀ L₁ : Type*) [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁]
    (ℓ i : ℕ) : Finset (LabelVec L₀ L₁ ℓ) :=
  Finset.univ.filter (InLayer ℓ i)

/-- The number of coordinates `s : Fin n` with `s < k`, for `k ≤ n`.  Used to split the
coordinates of a layer at `i - 1`. -/
theorem card_filter_val_lt (n k : ℕ) (h : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun s : Fin n => (s : ℕ) < k)).card = k := by
  classical
  have himg : ((Finset.univ : Finset (Fin n)).filter (fun s : Fin n => (s : ℕ) < k)).image
      (fun s : Fin n => (s : ℕ)) = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm h⟩, hm, rfl⟩
  have hc := Finset.card_image_of_injective
    ((Finset.univ : Finset (Fin n)).filter (fun s : Fin n => (s : ℕ) < k)) Fin.val_injective
  rw [himg, Finset.card_range] at hc
  exact hc.symm

/-- The number of coordinates `s : Fin n` with `a ≤ s < b`, for `b ≤ n`. -/
theorem card_filter_fin_Ico (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun s : Fin n => a ≤ (s : ℕ) ∧ (s : ℕ) < b).card = b - a := by
  rw [← Finset.card_image_of_injective (f := (Fin.val : Fin n → ℕ)) _ Fin.val_injective]
  have himg : (Finset.univ.filter fun s : Fin n => a ≤ (s : ℕ) ∧ (s : ℕ) < b).image Fin.val
      = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [himg, Nat.card_Ico]

/-- **Step 1, the layer count.**  There are `|Y|^{i-1} |X|^{ℓ-i}` vectors in the `i`-th layer:
the first `i-1` coordinates are `Y`-entries and the remaining `ℓ-i` are `X`-entries.  Stated
generically because Step 1 uses it twice, for the alphabets (`Rᵢ`) and for the vertices
(`𝒱ᵢ`). -/
theorem card_filter_inLayer {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ℓ i : ℕ) (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    ((Finset.univ : Finset (Fin (ℓ-1) → X ⊕ Y)).filter (InLayer ℓ i)).card
      = Fintype.card Y ^ (i - 1) * Fintype.card X ^ (ℓ - i) := by
  classical
  have hset : ((Finset.univ : Finset (Fin (ℓ-1) → X ⊕ Y)).filter (InLayer ℓ i))
      = Fintype.piFinset (fun _s : Fin (ℓ-1) =>
          if (_s : ℕ) + 1 < i then (Finset.univ : Finset Y).image (Sum.inr : Y → X ⊕ Y)
          else (Finset.univ : Finset X).image (Sum.inl : X → X ⊕ Y)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, InLayer]
    refine forall_congr' fun s => ?_
    by_cases h : (s : ℕ) + 1 < i
    · rw [if_pos h, if_pos h]
      constructor
      · intro hv
        obtain ⟨y, hy⟩ := Sum.isRight_iff.1 hv
        exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, hy.symm⟩
      · intro hv
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hv
        rw [← hy]
        rfl
    · rw [if_neg h, if_neg h]
      constructor
      · intro hv
        obtain ⟨x, hx⟩ := Sum.isLeft_iff.1 hv
        exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx.symm⟩
      · intro hv
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hv
        rw [← hx]
        rfl
  have himgR : ((Finset.univ : Finset Y).image (Sum.inr : Y → X ⊕ Y)).card = Fintype.card Y := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
  have himgL : ((Finset.univ : Finset X).image (Sum.inl : X → X ⊕ Y)).card = Fintype.card X := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  rw [hset, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, himgR, himgL]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcount1 : ((Finset.univ : Finset (Fin (ℓ-1))).filter
      (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < i)).card = i - 1 := by
    have heq : ((Finset.univ : Finset (Fin (ℓ-1))).filter (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < i))
        = ((Finset.univ : Finset (Fin (ℓ-1))).filter (fun s : Fin (ℓ-1) => (s : ℕ) < i - 1)) := by
      apply Finset.filter_congr
      intro s _
      omega
    rw [heq, card_filter_val_lt (ℓ-1) (i-1) (by omega)]
  have hcount2 : ((Finset.univ : Finset (Fin (ℓ-1))).filter
      (fun s : Fin (ℓ-1) => ¬ ((s : ℕ) + 1 < i))).card = ℓ - i := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (ℓ-1)))) (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < i)
    rw [hcount1, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [hcount1, hcount2]

/-- **Step 1.**  `|Rᵢ| = |Σ₁|^{i-1} · |Σ₀|^{ℓ-i}`. -/
theorem card_layerLabels (ℓ i : ℕ) (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (layerLabels L₀ L₁ ℓ i).card = Fintype.card L₁ ^ (i - 1) * Fintype.card L₀ ^ (ℓ - i) :=
  card_filter_inLayer ℓ i hi hiℓ

/-- **Step 1.**  `ℰ_{i,j}`: `v` lies in layer `i`, `v'` in layer `j`, the pair agrees outside the
window `{i, …, j-1}`, and its window coordinates are edges of `Ψ`. -/
def LayerEdge (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) (v v' : Vec V₀ V₁ ℓ) : Prop :=
  InLayer ℓ i v ∧ InLayer ℓ j v' ∧
    (∀ s : Fin (ℓ - 1), ((s : ℕ) + 1 < i ∨ j ≤ (s : ℕ) + 1) → v s = v' s) ∧
    (∀ s : Fin (ℓ - 1), i ≤ (s : ℕ) + 1 → (s : ℕ) + 1 < j →
      ∀ a b, v s = Sum.inl a → v' s = Sum.inr b → (a, b) ∈ Ψ.edges)

/-- **Step 1.**  The projection `π_{(v,v')} : Rᵢ → R_j`, applied coordinatewise: inside the
window `{i, …, j-1}` it is `π_{(v_s, v'_s)}`, and outside it is the identity. -/
def layerProj (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) (v v' : Vec V₀ V₁ ℓ)
    (σ : LabelVec L₀ L₁ ℓ) : LabelVec L₀ L₁ ℓ :=
  fun s =>
    if i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j then
      match v s, v' s, σ s with
      | Sum.inl a, Sum.inr b, Sum.inl α => Sum.inr (Ψ.proj (a, b) α)
      | _, _, x => x
    else σ s

/-- **Step 3.**  The lifted assignment `Ãᵢ` of a pair of assignments of `Ψ`: apply `A₀` to the
`V₀`-coordinates and `A₁` to the `V₁`-coordinates. -/
def lift (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) {ℓ : ℕ} (v : Vec V₀ V₁ ℓ) : LabelVec L₀ L₁ ℓ :=
  fun s => Sum.map A₀ A₁ (v s)

/-- The lift of a layer-`i` vertex is a layer-`i` label. -/
theorem inLayer_lift {A₀ : V₀ → L₀} {A₁ : V₁ → L₁} {ℓ i : ℕ} {v : Vec V₀ V₁ ℓ}
    (h : InLayer ℓ i v) : InLayer ℓ i (lift A₀ A₁ v) := by
  intro s
  simpa only [lift, Sum.isRight_map, Sum.isLeft_map] using h s

/-- **Step 3, the key identity.**  `π_{(v,v')}(Ãᵢ(v)) = Ã_j(v')` whenever `(A₀, A₁)` satisfies
every constraint of `Ψ` and `(v, v') ∈ ℰ_{i,j}`. -/
theorem layerProj_lift {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {A₀ : V₀ → L₀} {A₁ : V₁ → L₁}
    (hA : ∀ e ∈ Ψ.edges, Ψ.proj e (A₀ e.1) = A₁ e.2) {ℓ i j : ℕ} {v v' : Vec V₀ V₁ ℓ}
    (h : LayerEdge Ψ ℓ i j v v') :
    layerProj Ψ ℓ i j v v' (lift A₀ A₁ v) = lift A₀ A₁ v' := by
  obtain ⟨hv, hv', hagree, hwin⟩ := h
  funext s
  by_cases hc : i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j
  · obtain ⟨hc₁, hc₂⟩ := hc
    have hl : (v s).isLeft = true := by
      have h1 := hv s
      rwa [if_neg (by omega : ¬ ((s : ℕ) + 1 < i))] at h1
    have hr : (v' s).isRight = true := by
      have h1 := hv' s
      rwa [if_pos hc₂] at h1
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hl
    obtain ⟨b, hb⟩ := Sum.isRight_iff.1 hr
    have hedge : (a, b) ∈ Ψ.edges := hwin s hc₁ hc₂ a b ha hb
    have hproj : Ψ.proj (a, b) (A₀ a) = A₁ b := hA (a, b) hedge
    simp [layerProj, hc₁, hc₂, lift, ha, hb, hproj]
  · have : ((s : ℕ) + 1 < i ∨ j ≤ (s : ℕ) + 1) := by omega
    simp [layerProj, hc, lift, hagree s this]

/-! ### Step 2 — the hypergraph `H` -/

variable [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

/-- **Step 2.**  A vertex of `H`: a layer index `i-1 : Fin ℓ`, a blown-up vertex, and a subset of
the layer alphabet. -/
abbrev HVertex (V₀ V₁ L₀ L₁ : Type*) (ℓ : ℕ) : Type _ :=
  Fin ℓ × Vec V₀ V₁ ℓ × Finset (LabelVec L₀ L₁ ℓ)

/-- The paper's layer index `i ∈ [ℓ]` of a vertex of `H`. -/
def HVertex.layer {ℓ : ℕ} (x : HVertex V₀ V₁ L₀ L₁ ℓ) : ℕ := (x.1 : ℕ) + 1

/-- **Step 2.**  `rᵢ = ⌈(|Rᵢ| - c)/2⌉`. -/
def rSize (c N : ℕ) : ℕ := (N - c + 1) / 2

/-- **Step 2.**  `rᵢ` for the `i`-th layer. -/
def rAt (L₀ L₁ : Type*) [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁]
    (c ℓ i : ℕ) : ℕ :=
  rSize c (layerLabels L₀ L₁ ℓ i).card

/-- **Step 2.**  `x` is one of the vertices `⨆ᵢ (𝒱ᵢ × binom(Rᵢ, rᵢ))` of `H`. -/
def IsHVertex (c ℓ : ℕ) (x : HVertex V₀ V₁ L₀ L₁ ℓ) : Prop :=
  InLayer ℓ x.layer x.2.1 ∧ x.2.2 ⊆ layerLabels L₀ L₁ ℓ x.layer ∧
    x.2.2.card = rAt L₀ L₁ c ℓ x.layer

/-- **Step 2.**  The four conditions defining a hyperedge `{(v, S₁), (v, S₂), (v', S₃)}` of `H`.

The paper writes the hyperedge as an unordered *triple*, so its three vertices are distinct; the
only way two of them can coincide is `S₁ = S₂`, which we therefore exclude explicitly (it can
only happen in the degenerate regime `rᵢ = 0`). -/
def IsHEdge (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ)
    (x y z : HVertex V₀ V₁ L₀ L₁ ℓ) : Prop :=
  IsHVertex c ℓ x ∧ IsHVertex c ℓ y ∧ IsHVertex c ℓ z ∧
    x.1 = y.1 ∧ (x.1 : ℕ) < (z.1 : ℕ) ∧ x.2.1 = y.2.1 ∧
    LayerEdge Ψ ℓ x.layer z.layer x.2.1 z.2.1 ∧
    Disjoint x.2.2 y.2.2 ∧ x.2.2 ≠ y.2.2 ∧
    (∀ σ ∈ layerLabels L₀ L₁ ℓ x.layer, σ ∉ x.2.2 → σ ∉ y.2.2 →
      layerProj Ψ ℓ x.layer z.layer x.2.1 z.2.1 σ ∈ z.2.2)

open Classical in
/-- **Step 2.**  The hyperedges of `H`. -/
def hEdges (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ) :
    Finset (Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) :=
  ((Finset.univ : Finset
      (HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ)).filter
        (fun t => IsHEdge Ψ c ℓ t.1 t.2.1 t.2.2)).image (fun t => {t.1, t.2.1, t.2.2})

open Classical in
theorem mem_hEdges {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ : ℕ}
    {e : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)} :
    e ∈ hEdges Ψ c ℓ ↔ ∃ x y z, IsHEdge Ψ c ℓ x y z ∧ e = {x, y, z} := by
  classical
  simp only [hEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.1, t.2.1, t.2.2, ht, rfl⟩
  · rintro ⟨x, y, z, h, rfl⟩
    exact ⟨(x, y, z), h, rfl⟩

/-- The three vertices of a hyperedge are pairwise distinct: `S₁ ≠ S₂` is imposed, and the third
vertex sits in a strictly later layer. -/
theorem IsHEdge.pairwise_ne {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ : ℕ}
    {x y z : HVertex V₀ V₁ L₀ L₁ ℓ} (h : IsHEdge Ψ c ℓ x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨-, -, -, hxy, hxz, -, -, -, hne, -⟩ := h
  refine ⟨fun hc => hne (by rw [hc]), fun hc => ?_, fun hc => ?_⟩
  · exact absurd (congrArg (fun w => (w.1 : ℕ)) hc) (by omega)
  · have : (x.1 : ℕ) = (z.1 : ℕ) := by rw [hxy]; exact congrArg (fun w => (w.1 : ℕ)) hc
    omega

/-- **Step 2.**  The hypergraph `H` built from `Ψ`, the number of colours `c` and the number of
layers `ℓ`. -/
def hypergraph (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ) :
    Hypergraph3 (HVertex V₀ V₁ L₀ L₁ ℓ) where
  edges := hEdges Ψ c ℓ
  card_eq_three := by
    classical
    intro e he
    obtain ⟨x, y, z, h, rfl⟩ := mem_hEdges.1 he
    obtain ⟨hxy, hxz, hyz⟩ := h.pairwise_ne
    exact Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩

set_option synthInstance.maxSize 4000 in
/-- **The incidence test the machine runs.**  The unordered triple `{v₀, v₁, v₂}` is a hyperedge
exactly when one of its six orderings satisfies `IsHEdge`.

`IsHEdge` is not symmetric — its first two arguments share a layer and a blown-up vertex and its
third sits in a strictly later layer — so all six orderings have to be tried; and six is enough
because a hyperedge's three vertices are *distinct* (`IsHEdge.pairwise_ne`), which is what
`eq_triple_cases` turns into the six cases.  This is the whole content of the per-cell body of
the reduction's machine: a bounded disjunction of a decidable predicate. -/
theorem mem_hEdges_triple {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ : ℕ}
    (v₀ v₁ v₂ : HVertex V₀ V₁ L₀ L₁ ℓ) :
    ({v₀, v₁, v₂} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) ∈ hEdges Ψ c ℓ ↔
      IsHEdge Ψ c ℓ v₀ v₁ v₂ ∨ IsHEdge Ψ c ℓ v₀ v₂ v₁ ∨ IsHEdge Ψ c ℓ v₁ v₀ v₂ ∨
        IsHEdge Ψ c ℓ v₁ v₂ v₀ ∨ IsHEdge Ψ c ℓ v₂ v₀ v₁ ∨ IsHEdge Ψ c ℓ v₂ v₁ v₀ := by
  classical
  constructor
  · intro hmem
    obtain ⟨x, y, z, hedge, hset⟩ := mem_hEdges.1 hmem
    obtain ⟨hxy, hxz, hyz⟩ := hedge.pairwise_ne
    have hw : ∀ w : HVertex V₀ V₁ L₀ L₁ ℓ,
        (w = v₀ ∨ w = v₁ ∨ w = v₂) ↔ (w = x ∨ w = y ∨ w = z) := by
      intro w
      simpa using Finset.ext_iff.1 hset w
    rcases eq_triple_cases hxy hxz hyz hw with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · intro h
    rcases h with h | h | h | h | h | h <;>
      refine mem_hEdges.2 ⟨_, _, _, h, Finset.ext fun w => ?_⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

set_option synthInstance.maxSize 4000 in
/-- **The bit the per-cell body must produce.**  Cell `tripleEquiv N p` of the incidence table of
the hypergraph relabelled along `e` is set exactly when one of the six orderings of the triple's
`e`-preimages satisfies `IsHEdge`.

This is the specification of `Hardness.FourToOne.TableFill.BodyContract`'s `val` for
Theorem 3.1: decode the flat index into three vertices (`tripleEquiv`, then `e.symm`, both
explicit mixed-radix divisions), then evaluate a bounded disjunction of a decidable predicate.
Stated at `Fin N` rather than at a general relabelled type: a generic codomain makes the
`Finset`/`HVertex` instance search diverge even at `synthInstance.maxSize 4000`. -/
theorem tripleTable_map_eq_true {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ N : ℕ}
    (e : HVertex V₀ V₁ L₀ L₁ ℓ ≃ Fin N) (p : Fin N × Fin N × Fin N) :
    tripleTable ⟨N, (hypergraph Ψ c ℓ).map e⟩ (tripleEquiv N p) = true ↔
      IsHEdge Ψ c ℓ (e.symm p.1) (e.symm p.2.1) (e.symm p.2.2) ∨
        IsHEdge Ψ c ℓ (e.symm p.1) (e.symm p.2.2) (e.symm p.2.1) ∨
        IsHEdge Ψ c ℓ (e.symm p.2.1) (e.symm p.1) (e.symm p.2.2) ∨
        IsHEdge Ψ c ℓ (e.symm p.2.1) (e.symm p.2.2) (e.symm p.1) ∨
        IsHEdge Ψ c ℓ (e.symm p.2.2) (e.symm p.1) (e.symm p.2.1) ∨
        IsHEdge Ψ c ℓ (e.symm p.2.2) (e.symm p.2.1) (e.symm p.1) := by
  have himg : ({p.1, p.2.1, p.2.2} : Finset (Fin N)).image e.symm
      = ({e.symm p.1, e.symm p.2.1, e.symm p.2.2} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  rw [tripleTable_apply, decide_eq_true_eq, edgeOfTriple, mem_map_edges_iff, himg]
  exact mem_hEdges_triple _ _ _

/-! ### Equation (A.1) -/

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
/-- **Step 1.**  `|𝒱ᵢ| = |V₁|^{i-1} · |V₀|^{ℓ-i}`. -/
theorem card_layerVertices (ℓ i : ℕ) (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (Finset.univ.filter (InLayer (X := V₀) (Y := V₁) ℓ i)).card
      = Fintype.card V₁ ^ (i - 1) * Fintype.card V₀ ^ (ℓ - i) :=
  card_filter_inLayer ℓ i hi hiℓ

/-- **Step 1.**  The admissible values of `v' s` for a fixed layer-`i` vertex `v`: inside the
window `{i, …, j-1}` the `Ψ`-neighbours of `v s`, outside it the single value `v s`. -/
def windowSet (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) (v : Vec V₀ V₁ ℓ)
    (s : Fin (ℓ - 1)) : Finset (V₀ ⊕ V₁) :=
  if i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j then
    (Ψ.edges.filter fun e => Sum.inl e.1 = v s).image (fun e => (Sum.inr e.2 : V₀ ⊕ V₁))
  else {v s}

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
open Classical in
/-- **Step 1.**  For a fixed layer-`i` vertex `v`, the partners `v'` with `(v, v') ∈ ℰ_{i,j}` are
exactly the coordinatewise choices out of `windowSet`. -/
theorem filter_layerEdge_eq (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ)
    (hij : i ≤ j) {v : Vec V₀ V₁ ℓ} (hv : InLayer ℓ i v) :
    (Finset.univ.filter fun v' : Vec V₀ V₁ ℓ => LayerEdge Ψ ℓ i j v v')
      = Fintype.piFinset (windowSet Ψ ℓ i j v) := by
  classical
  ext v'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, hv', hagree, hwin⟩ s
    unfold windowSet
    by_cases hc : i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j
    · rw [if_pos hc]
      obtain ⟨hc₁, hc₂⟩ := hc
      have hl : (v s).isLeft = true := by
        have h1 := hv s; rwa [if_neg (by omega : ¬ ((s : ℕ) + 1 < i))] at h1
      have hr : (v' s).isRight = true := by
        have h1 := hv' s; rwa [if_pos hc₂] at h1
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hl
      obtain ⟨b, hb⟩ := Sum.isRight_iff.1 hr
      exact Finset.mem_image.2 ⟨(a, b),
        Finset.mem_filter.2 ⟨hwin s hc₁ hc₂ a b ha hb, ha.symm⟩, hb.symm⟩
    · rw [if_neg hc]
      have hout : ((s : ℕ) + 1 < i ∨ j ≤ (s : ℕ) + 1) := by omega
      simpa using (hagree s hout).symm
  · intro h
    have hval : ∀ s : Fin (ℓ - 1), ¬ (i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j) → v' s = v s := by
      intro s hc
      have hs := h s
      unfold windowSet at hs
      rw [if_neg hc] at hs
      simpa using hs
    have hwinmem : ∀ s : Fin (ℓ - 1), i ≤ (s : ℕ) + 1 → (s : ℕ) + 1 < j →
        ∃ e ∈ Ψ.edges, Sum.inl e.1 = v s ∧ (Sum.inr e.2 : V₀ ⊕ V₁) = v' s := by
      intro s h1 h2
      have hs := h s
      unfold windowSet at hs
      rw [if_pos ⟨h1, h2⟩] at hs
      obtain ⟨e, he, hee⟩ := Finset.mem_image.1 hs
      exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2, hee⟩
    refine ⟨hv, ?_, ?_, ?_⟩
    · intro s
      by_cases hc : (s : ℕ) + 1 < j
      · rw [if_pos hc]
        by_cases hc' : i ≤ (s : ℕ) + 1
        · obtain ⟨e, -, -, he⟩ := hwinmem s hc' hc
          rw [← he]; rfl
        · rw [hval s (by omega)]
          have h1 := hv s; rwa [if_pos (by omega : (s : ℕ) + 1 < i)] at h1
      · rw [if_neg hc, hval s (by omega)]
        have h1 := hv s; rwa [if_neg (by omega : ¬ ((s : ℕ) + 1 < i))] at h1
    · intro s hs
      exact (hval s (by omega)).symm
    · intro s h1 h2 a b hva hvb
      obtain ⟨e, he, he1, he2⟩ := hwinmem s h1 h2
      have ha : e.1 = a := Sum.inl_injective (by rw [he1, hva])
      have hb : e.2 = b := Sum.inr_injective (by rw [he2, hvb])
      have hE : e = (a, b) := Prod.ext ha hb
      rwa [hE] at he

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] [Fintype V₀] [Fintype V₁] in
open Classical in
/-- **Step 1.**  Each window coordinate offers `d₀` choices (biregularity), each non-window
coordinate exactly one. -/
theorem card_windowSet (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (ℓ i j : ℕ) {v : Vec V₀ V₁ ℓ}
    (hv : InLayer ℓ i v) (s : Fin (ℓ - 1)) :
    (windowSet Ψ ℓ i j v s).card = if i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j then d₀ else 1 := by
  classical
  unfold windowSet
  by_cases hc : i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j
  · rw [if_pos hc, if_pos hc]
    have hl : (v s).isLeft = true := by
      have h1 := hv s; rwa [if_neg (by omega : ¬ ((s : ℕ) + 1 < i))] at h1
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hl
    rw [Finset.card_image_of_injOn]
    · have hfe : (Ψ.edges.filter fun e => Sum.inl e.1 = v s)
          = (Ψ.edges.filter fun e => e.1 = a) := by
        refine Finset.filter_congr fun e _ => ?_
        rw [ha]
        exact ⟨fun h => Sum.inl_injective h, fun h => congrArg Sum.inl h⟩
      rw [hfe, hbi.1 a]
    · intro e he e' he' hee
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at he he'
      exact Prod.ext (Sum.inl_injective (he.2.trans he'.2.symm)) (Sum.inr_injective hee)
  · rw [if_neg hc, if_neg hc, Finset.card_singleton]

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
open Classical in
/-- **Step 1.**  A layer-`i` vertex has exactly `d₀^{j-i}` partners in layer `j`: the window
`{s : i ≤ s+1 < j}` has `j - i` coordinates. -/
theorem card_filter_layerEdge (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (ℓ i j : ℕ) (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ ℓ)
    {v : Vec V₀ V₁ ℓ} (hv : InLayer ℓ i v) :
    (Finset.univ.filter fun v' : Vec V₀ V₁ ℓ => LayerEdge Ψ ℓ i j v v').card
      = d₀ ^ (j - i) := by
  classical
  rw [filter_layerEdge_eq Ψ ℓ i j (le_of_lt hij) hv, Fintype.card_piFinset,
    Finset.prod_congr rfl (fun s _ => card_windowSet Ψ hbi ℓ i j hv s),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  congr 1
  have h := card_filter_fin_Ico (ℓ - 1) (i - 1) (j - 1) (by omega)
  have heq : (Finset.univ.filter fun s : Fin (ℓ - 1) => i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j)
      = (Finset.univ.filter fun s : Fin (ℓ - 1) => i - 1 ≤ (s : ℕ) ∧ (s : ℕ) < j - 1) :=
    Finset.filter_congr fun s _ => by omega
  rw [heq, h]
  omega

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
open Classical in
/-- **Equation (A.1), first equality.**  `|ℰ_{i,j}| = |𝒱ᵢ| · d₀^{j-i}`. -/
theorem card_layerEdges_nat (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (ℓ i j : ℕ) (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ ℓ) :
    (Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
        LayerEdge Ψ ℓ i j p.1 p.2).card
      = Fintype.card V₁ ^ (i - 1) * Fintype.card V₀ ^ (ℓ - i) * d₀ ^ (j - i) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := Finset.univ.filter (InLayer (X := V₀) (Y := V₁) ℓ i))
    (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩)]
  have key : ∀ v ∈ Finset.univ.filter (InLayer (X := V₀) (Y := V₁) ℓ i),
      ((Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
        LayerEdge Ψ ℓ i j p.1 p.2).filter fun p => p.1 = v).card = d₀ ^ (j - i) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have himg : ((Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
          LayerEdge Ψ ℓ i j p.1 p.2).filter fun p => p.1 = v)
        = (Finset.univ.filter fun v' : Vec V₀ V₁ ℓ => LayerEdge Ψ ℓ i j v v').image
            (fun v' => (v, v')) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, rfl⟩
        exact ⟨b, hab, rfl, rfl⟩
      · rintro ⟨v', hv', rfl, rfl⟩
        exact ⟨hv', rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      card_filter_layerEdge Ψ hbi ℓ i j hij hi hj hv.2]
  rw [Finset.sum_congr rfl key, Finset.sum_const, smul_eq_mul,
    card_layerVertices ℓ i hi ((lt_of_lt_of_le hij hj).le)]

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
open Classical in
/-- **Equation (A.1).**  `|ℰ_{i,j}| = 3^{u(j-i)} (3/5)^{u(i-1)} |V₀|^{ℓ-1}` for a
`(3^u, 5^u)`-biregular instance.

**Erratum.**  The paper prints `(5/3)^{u(i-1)}`, quoting "`|V₁|/|V₀| = 5^u/3^u`".  That ratio is
backwards: Definition A.1(2) gives every `V₀`-vertex degree `3^u` and every `V₁`-vertex degree
`5^u`, so `|E| = |V₀|·3^u = |V₁|·5^u` and `|V₁|/|V₀| = (3/5)^u`
(`ProjLabelCover.card_mul_left_eq_card_mul_right`).  Equation (A.2), the only place it is used,
needs only `|ℰ_{i,j}| ≤ 3^{u(ℓ-1)}|V₀|^{ℓ-1}`, which the corrected form gives (see
`card_layerEdges_le_nat`, where the correction is what makes the bound work: it is
`|V₁| ≤ |V₀|` that absorbs the `|V₁|^{i-1}` factor). -/
theorem card_layerEdges_eq (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (u ℓ i j : ℕ)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u)) (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ ℓ) :
    ((Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
        LayerEdge Ψ ℓ i j p.1 p.2).card : ℝ)
      = 3 ^ (u * (j - i)) * (3 / 5 : ℝ) ^ (u * (i - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1) := by
  classical
  have hiℓ : i ≤ ℓ := (lt_of_lt_of_le hij hj).le
  rw [card_layerEdges_nat Ψ hbi ℓ i j hij hi hj]
  push_cast
  have hdeg : (Fintype.card V₀ : ℝ) * 3 ^ u = (Fintype.card V₁ : ℝ) * 5 ^ u := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) (Ψ.card_mul_left_eq_card_mul_right hbi)
  have hV1 : (Fintype.card V₁ : ℝ) = (Fintype.card V₀ : ℝ) * (3 / 5 : ℝ) ^ u := by
    have h5 : ((5 : ℝ) ^ u) ≠ 0 := by positivity
    rw [div_pow]; field_simp; linarith [hdeg]
  rw [hV1, mul_pow, ← pow_mul, ← pow_mul]
  have hexp : ℓ - 1 = (i - 1) + (ℓ - i) := by omega
  rw [hexp, pow_add]
  ring

/-! ### Equation (A.2) -/

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
open Classical in
/-- **Equation (A.1), crude form.**  `|ℰ_{i,j}| ≤ 3^{u(ℓ-1)} |V₀|^{ℓ-1}`.  This is where the
`(3/5)` erratum bites: biregularity gives `|V₁| ≤ |V₀|` (because `3^u ≤ 5^u`), which is what
absorbs the `|V₁|^{i-1}` factor into `|V₀|^{ℓ-1}`. -/
theorem card_layerEdges_le_nat (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (u ℓ i j : ℕ)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u)) (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ ℓ) :
    (Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
        LayerEdge Ψ ℓ i j p.1 p.2).card
      ≤ 3 ^ (u * (ℓ - 1)) * Fintype.card V₀ ^ (ℓ - 1) := by
  classical
  rw [card_layerEdges_nat Ψ hbi ℓ i j hij hi hj]
  have hV1 : Fintype.card V₁ ≤ Fintype.card V₀ := by
    have h := Ψ.card_mul_left_eq_card_mul_right hbi
    have h35 : (3 : ℕ) ^ u ≤ 5 ^ u := Nat.pow_le_pow_left (by norm_num) u
    have h5 : 0 < (5 : ℕ) ^ u := Nat.pow_pos (by norm_num)
    have hle : Fintype.card V₁ * 5 ^ u ≤ Fintype.card V₀ * 5 ^ u := by
      rw [← h]; exact Nat.mul_le_mul_left _ h35
    exact Nat.le_of_mul_le_mul_right hle h5
  have e1 : Fintype.card V₁ ^ (i - 1) ≤ Fintype.card V₀ ^ (i - 1) := Nat.pow_le_pow_left hV1 _
  have e2 : ((3 : ℕ) ^ u) ^ (j - i) ≤ 3 ^ (u * (ℓ - 1)) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc Fintype.card V₁ ^ (i - 1) * Fintype.card V₀ ^ (ℓ - i) * (3 ^ u) ^ (j - i)
      ≤ Fintype.card V₀ ^ (i - 1) * Fintype.card V₀ ^ (ℓ - i) * 3 ^ (u * (ℓ - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ e1) e2
    _ = 3 ^ (u * (ℓ - 1)) * Fintype.card V₀ ^ (ℓ - 1) := by
        rw [← pow_add, show (i - 1) + (ℓ - i) = ℓ - 1 from by omega]; ring

omit [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁] in
/-- **Step 2.**  `|Rᵢ| = 2^{u(i-1)} 7^{u(ℓ-i)} ≤ 7^{u(ℓ-1)}`. -/
theorem card_layerLabels_le (u ℓ i : ℕ) (hL₀ : Fintype.card L₀ = 7 ^ u)
    (hL₁ : Fintype.card L₁ = 2 ^ u) (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (layerLabels L₀ L₁ ℓ i).card ≤ 7 ^ (u * (ℓ - 1)) := by
  rw [card_layerLabels ℓ i hi hiℓ, hL₀, hL₁]
  calc ((2 : ℕ) ^ u) ^ (i - 1) * (7 ^ u) ^ (ℓ - i)
      ≤ ((7 : ℕ) ^ u) ^ (i - 1) * (7 ^ u) ^ (ℓ - i) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by norm_num) u) _)
    _ = 7 ^ (u * (ℓ - 1)) := by
        rw [← pow_add, ← pow_mul, show (i - 1) + (ℓ - i) = ℓ - 1 from by omega]

omit [DecidableEq V₀] [DecidableEq V₁] in
open Classical in
/-- **Equation (A.2), the fibre injection.**  An ordered `IsHEdge` triple with `x` in layer `a+1`
and `z` in layer `b+1` is determined by `(v, v') ∈ ℰ_{a+1,b+1}` together with `S₁, S₂ ⊆ R_{a+1}`
and `S₃ ⊆ R_{b+1}` — `y` shares `x`'s layer index and blown-up vertex. -/
theorem card_hEdge_fiber_le (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ) (a b : Fin ℓ) :
    ((Finset.univ.filter fun t : HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ ×
        HVertex V₀ V₁ L₀ L₁ ℓ => IsHEdge Ψ c ℓ t.1 t.2.1 t.2.2).filter
          fun t => (t.1.1, t.2.2.1) = (a, b)).card
      ≤ (Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
            LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) p.1 p.2).card
        * (2 ^ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card
          * (2 ^ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card
            * 2 ^ (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)) := by
  classical
  have hcard : ((Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
            LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) p.1 p.2) ×ˢ
          ((layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).powerset ×ˢ
            ((layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).powerset ×ˢ
              (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).powerset))).card
      = (Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
            LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) p.1 p.2).card
        * (2 ^ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card
          * (2 ^ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card
            * 2 ^ (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)) := by
    simp [Finset.card_product, Finset.card_powerset]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun t => ((t.1.2.1, t.2.2.2.1), (t.1.2.2, t.2.1.2.2, t.2.2.2.2))) ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Prod.mk.injEq] at ht
    obtain ⟨⟨-, hE⟩, hxa, hzb⟩ := ht
    obtain ⟨hx, hy, hz, hxy, -, -, hle, -⟩ := hE
    have hxl : x.layer = (a : ℕ) + 1 := by rw [HVertex.layer, hxa]
    have hyl : y.layer = (a : ℕ) + 1 := by rw [HVertex.layer, ← hxy, hxa]
    have hzl : z.layer = (b : ℕ) + 1 := by rw [HVertex.layer, hzb]
    rw [Finset.mem_coe]
    refine Finset.mem_product.2 ⟨?_, Finset.mem_product.2 ⟨?_, Finset.mem_product.2 ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hxl, hzl] at hle⟩
    · exact Finset.mem_powerset.2 (by rw [← hxl]; exact hx.2.1)
    · exact Finset.mem_powerset.2 (by rw [← hyl]; exact hy.2.1)
    · exact Finset.mem_powerset.2 (by rw [← hzl]; exact hz.2.1)
  · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Prod.mk.injEq] at ht ht'
    obtain ⟨⟨-, hE⟩, hxa, hzb⟩ := ht
    obtain ⟨⟨-, hE'⟩, hxa', hzb'⟩ := ht'
    obtain ⟨-, -, -, hxy, -, hv, -⟩ := hE
    obtain ⟨-, -, -, hxy', -, hv', -⟩ := hE'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := heq
    have hx : x = x' := Prod.ext (hxa.trans hxa'.symm) (Prod.ext h1 h3)
    have hz : z = z' := Prod.ext (hzb.trans hzb'.symm) (Prod.ext h2 h5)
    have hy : y = y' := by
      refine Prod.ext (by rw [← hxy, ← hxy', hxa, hxa']) (Prod.ext ?_ h4)
      rw [← hv, ← hv', h1]
    rw [hx, hy, hz]

open Classical in
/-- **Equation (A.2).**  The hypergraph `H` has at most
`3^{u(ℓ-1)} 8^{7^{u(ℓ-1)}} ℓ² |V₀|^{ℓ-1}` hyperedges.

`hEdges` is an image of the set of ordered triples, so `Finset.card_image_le` reduces to counting
ordered triples; those are split into the `ℓ²` fibres over `(x.1, z.1)`, each fibre injects
(`card_hEdge_fiber_le`) into `ℰ_{i,j} × 2^{Rᵢ} × 2^{Rᵢ} × 2^{R_j}`, and
`2·|Rᵢ| + |R_j| ≤ 3·7^{u(ℓ-1)}` turns the alphabet factor into `8^{7^{u(ℓ-1)}}`. -/
theorem card_hEdges_le (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c u ℓ : ℕ)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u)) (hL₀ : Fintype.card L₀ = 7 ^ u)
    (hL₁ : Fintype.card L₁ = 2 ^ u) :
    ((hEdges Ψ c ℓ).card : ℝ) ≤
      3 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 *
        (Fintype.card V₀ : ℝ) ^ (ℓ - 1) := by
  classical
  set K : ℕ := 3 ^ (u * (ℓ - 1)) * Fintype.card V₀ ^ (ℓ - 1) * 8 ^ (7 ^ (u * (ℓ - 1)))
    with hKdef
  have hfib : ∀ a b : Fin ℓ,
      ((Finset.univ.filter fun t : HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ ×
          HVertex V₀ V₁ L₀ L₁ ℓ => IsHEdge Ψ c ℓ t.1 t.2.1 t.2.2).filter
            fun t => (t.1.1, t.2.2.1) = (a, b)).card ≤ K := by
    intro a b
    by_cases hab : (a : ℕ) < (b : ℕ)
    · refine (card_hEdge_fiber_le Ψ c ℓ a b).trans ?_
      have hEb := card_layerEdges_le_nat Ψ u ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) hbi
        (by omega) (by omega) (by omega)
      have hRa := card_layerLabels_le (L₀ := L₀) (L₁ := L₁) u ℓ ((a : ℕ) + 1) hL₀ hL₁
        (by omega) (by omega)
      have hRb := card_layerLabels_le (L₀ := L₀) (L₁ := L₁) u ℓ ((b : ℕ) + 1) hL₀ hL₁
        (by omega) (by omega)
      have halph : 2 ^ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card
            * (2 ^ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card
              * 2 ^ (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
          ≤ 8 ^ (7 ^ (u * (ℓ - 1))) := by
        have h8 : ∀ M : ℕ, (8 : ℕ) ^ M = 2 ^ (3 * M) := fun M => by rw [pow_mul]; norm_num
        rw [h8, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hKdef]
      exact Nat.mul_le_mul hEb halph
    · have hempty : ((Finset.univ.filter fun t : HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ ×
            HVertex V₀ V₁ L₀ L₁ ℓ => IsHEdge Ψ c ℓ t.1 t.2.1 t.2.2).filter
              fun t => (t.1.1, t.2.2.1) = (a, b)) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem ?_
        rintro ⟨x, y, z⟩ ht
        rw [Finset.mem_filter, Finset.mem_filter, Prod.mk.injEq] at ht
        obtain ⟨⟨-, hE⟩, hxa, hzb⟩ := ht
        obtain ⟨-, -, -, -, hlt, -⟩ := hE
        rw [hxa, hzb] at hlt
        exact hab hlt
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hmain : (hEdges Ψ c ℓ).card ≤ ℓ ^ 2 * K := by
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : HVertex V₀ V₁ L₀ L₁ ℓ ×
        HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ => (t.1.1, t.2.2.1))
      (t := (Finset.univ : Finset (Fin ℓ × Fin ℓ))) (fun _ _ => Finset.mem_univ _)]
    calc ∑ ab : Fin ℓ × Fin ℓ,
          ((Finset.univ.filter fun t : HVertex V₀ V₁ L₀ L₁ ℓ × HVertex V₀ V₁ L₀ L₁ ℓ ×
            HVertex V₀ V₁ L₀ L₁ ℓ => IsHEdge Ψ c ℓ t.1 t.2.1 t.2.2).filter
              fun t => (t.1.1, t.2.2.1) = ab).card
        ≤ ∑ _ab : Fin ℓ × Fin ℓ, K :=
          Finset.sum_le_sum (fun ab _ => by obtain ⟨a, b⟩ := ab; exact hfib a b)
      _ = ℓ ^ 2 * K := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, sq]
  calc ((hEdges Ψ c ℓ).card : ℝ) ≤ ((ℓ ^ 2 * K : ℕ) : ℝ) := by exact_mod_cast hmain
    _ = 3 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 *
          (Fintype.card V₀ : ℝ) ^ (ℓ - 1) := by
        rw [hKdef]; push_cast; ring

/-! ### Step 3 — completeness -/

/-- **Step 3.**  The 2-colouring of `H` induced by a satisfying assignment of `Ψ`: the vertex
`(v, S)` of layer `i` is coloured *red* (`true`) when `Ãᵢ(v) ∈ S`, and *blue* otherwise. -/
def stepThreeColoring (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) {ℓ : ℕ}
    (x : HVertex V₀ V₁ L₀ L₁ ℓ) : Bool :=
  decide (lift A₀ A₁ x.2.1 ∈ x.2.2)

/-- **Step 3 (completeness) of the proof of Theorem 3.1.**  If `(A₀, A₁)` satisfies every
constraint of `Ψ` then `stepThreeColoring` is a proper 2-colouring of `H`, so `val(Ψ) = 1`
implies that `H` is 2-colourable.

The two cases are the paper's: `(v, S₁)` and `(v, S₂)` cannot both be red because `S₁ ∩ S₂ = ∅`;
and if both are blue then `Ãᵢ(v) ∈ Rᵢ \ (S₁ ∪ S₂)`, whence
`Ã_j(v') = π_{(v,v')}(Ãᵢ(v)) ∈ S₃` and `(v', S₃)` is red. -/
theorem stepThree_isColoring {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {A₀ : V₀ → L₀} {A₁ : V₁ → L₁}
    (hA : ∀ e ∈ Ψ.edges, Ψ.proj e (A₀ e.1) = A₁ e.2) (c ℓ : ℕ) :
    IsColoring (hypergraph Ψ c ℓ) (stepThreeColoring A₀ A₁) := by
  classical
  intro e he hmono
  obtain ⟨x, y, z, hedge, rfl⟩ := mem_hEdges.1 he
  obtain ⟨hx, hy, hz, hlayer, hlt, hvv, hLE, hdisj, hSne, hcover⟩ := hedge
  have hmem : ∀ w ∈ ({x, y, z} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)),
      stepThreeColoring A₀ A₁ w = stepThreeColoring A₀ A₁ x := by
    intro w hw; exact hmono w hw x (by simp)
  have hyx := hmem y (by simp)
  have hzx := hmem z (by simp)
  by_cases hred : stepThreeColoring A₀ A₁ x = true
  · -- both `(v, S₁)` and `(v, S₂)` are red, contradicting `S₁ ∩ S₂ = ∅`
    have hx' : lift A₀ A₁ x.2.1 ∈ x.2.2 := by
      simpa [stepThreeColoring] using hred
    have hy' : lift A₀ A₁ y.2.1 ∈ y.2.2 := by
      have : stepThreeColoring A₀ A₁ y = true := by rw [hyx, hred]
      simpa [stepThreeColoring] using this
    rw [← hvv] at hy'
    exact (Finset.disjoint_left.1 hdisj hx') hy'
  · -- both are blue, so the third vertex must be red
    have hx' : lift A₀ A₁ x.2.1 ∉ x.2.2 := by
      simpa [stepThreeColoring] using hred
    have hy' : lift A₀ A₁ x.2.1 ∉ y.2.2 := by
      have hyb : stepThreeColoring A₀ A₁ y ≠ true := by rw [hyx]; exact hred
      rw [hvv]
      simpa [stepThreeColoring] using hyb
    have hinL : lift A₀ A₁ x.2.1 ∈ layerLabels L₀ L₁ ℓ x.layer := by
      simp only [layerLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      exact inLayer_lift hx.1
    have hz' := hcover _ hinL hx' hy'
    rw [layerProj_lift hA hLE] at hz'
    have : stepThreeColoring A₀ A₁ z = true := by
      simpa [stepThreeColoring] using hz'
    rw [hzx] at this
    exact hred this

/-- **Completeness of the reduction of Theorem 3.1.**  `val(Ψ) = 1` implies that `H` is
2-colourable. -/
theorem twoColorable_of_satisfiable {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} (c ℓ : ℕ)
    (h : ∃ (A₀ : V₀ → L₀) (A₁ : V₁ → L₁), ∀ e ∈ Ψ.edges, Ψ.proj e (A₀ e.1) = A₁ e.2) :
    IsTwoColorable (hypergraph Ψ c ℓ) := by
  obtain ⟨A₀, A₁, hA⟩ := h
  exact ⟨stepThreeColoring A₀ A₁, stepThree_isColoring hA c ℓ⟩

/-! ### Steps 4 to 8 — soundness -/

/-- **[DRS05, Corollary 2.3]** (proved there from Lemma 2.2), used in Step 4.  In any
`c`-colouring of the `r`-element subsets of `R` there is a colour `γ` used on at least an
`|R|^{-(c+1)}` fraction of the subsets and moreover used on two *disjoint* subsets.

**The hypothesis `hcr` is essential.**  The `r`-subsets of `R` under disjointness are the Kneser
graph `KG(|R|, r)`, whose chromatic number is `|R| - 2r + 2` (Lovász); DRS state Lemma 2.2 for a
palette of `|R| - 2r + 1` colours, i.e. *strictly below* that chromatic number, which is exactly
`hcr`.  Without it the conclusion is false: a palette of `χ(KG)` colours admits a proper
colouring, which by definition has no monochromatic edge.  See
`not_drs05_lemma2_2_of_large_palette` below for the counterexample at `R = Fin 4`, `c = r = 2`.

Step 4 satisfies `hcr` on the nose: it uses `r = rSize c |R| = (|R| - c + 1) / 2`, so
`c + 2r ≤ |R| + 1` by `omega`. -/
theorem drs05_lemma2_2 {R : Type*} [Fintype R] [DecidableEq R] (c r : ℕ) (hc : 0 < c)
    (hr : 2 * r ≤ Fintype.card R) (hR : 0 < Fintype.card R)
    (hcr : c + 2 * r ≤ Fintype.card R + 1) (f : Finset R → Fin c) :
    ∃ γ : Fin c,
      ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ ≤ subsetFraction R r (fun S => f S = γ) ∧
      ∃ S₁ ∈ rSubsets R r, ∃ S₂ ∈ rSubsets R r,
        Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
  -- `Hardness.DRS.drs05_corollary2_3` is a windowed generalisation of DRS's Corollary 2.3, not a
  -- direct instance: the printed corollary's fraction `2/((n-2s+1)·C(n,s)_stab)` is weaker than
  -- `|R|^{-(c+1)}` unless the palette is critical.  Its classical input is Schrijver's theorem
  -- `Hardness.DRS.schrijver_lower_bound` (`χ(SG(k,r,π)) > k - 2r + 1`), which needs Borsuk-Ulam.
  exact DRS.drs05_corollary2_3 c r hc hr hR hcr f

/-- The colouring of `KG(4,2)` by "does this 2-subset contain `0`?".  Two *disjoint* 2-subsets
of a 4-element set can neither both contain `0` nor both avoid it, so this is a proper
2-colouring — witnessing `χ(KG(4,2)) = 4 - 2·2 + 2 = 2`. -/
def kg42Coloring : Finset (Fin 4) → Fin 2 := fun S => if (0 : Fin 4) ∈ S then 0 else 1

theorem kg42Coloring_proper : ∀ S₁ ∈ rSubsets (Fin 4) 2, ∀ S₂ ∈ rSubsets (Fin 4) 2,
    Disjoint S₁ S₂ → kg42Coloring S₁ ≠ kg42Coloring S₂ := by decide

/-- **`drs05_lemma2_2`'s palette bound `hcr` cannot be dropped.**

Keeping only `2r ≤ |R|`, the statement is false: at `R = Fin 4`, `c = r = 2` every remaining
hypothesis holds, yet `kg42Coloring` is a *proper* colouring of `KG(4,2)`, so no colour occurs on
two disjoint 2-subsets.  The point is that `KG(4,2)` has chromatic number `2`, so a palette of
`c = 2` is not below it; DRS colour `KG(n,s)` with `n - 2s + 1` colours precisely to stay
below. -/
theorem not_drs05_lemma2_2_of_large_palette :
    ¬ (∀ (R : Type) [Fintype R] [DecidableEq R] (c r : ℕ), 0 < c →
        2 * r ≤ Fintype.card R → 0 < Fintype.card R → ∀ f : Finset R → Fin c,
        ∃ γ : Fin c,
          ((Fintype.card R : ℝ) ^ (c + 1))⁻¹ ≤ subsetFraction R r (fun S => f S = γ) ∧
          ∃ S₁ ∈ rSubsets R r, ∃ S₂ ∈ rSubsets R r,
            Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ) := by
  intro h
  obtain ⟨γ, -, S₁, hS₁, S₂, hS₂, hdisj, h1, h2⟩ :=
    h (Fin 4) 2 2 (by norm_num) (by simp) (by simp) kg42Coloring
  exact kg42Coloring_proper S₁ hS₁ S₂ hS₂ hdisj (h1.trans h2.symm)

/-- **Step 5, inclusion-exclusion core.**  If `2c` events each have probability at least `1/c`
then two of them intersect in probability at least `1/(2c²)`.

This is the abstract content of Step 5: apply it to the events `Γᵢ = {c_{v^{(i)}} = c^{(i)}}` of
the layer-to-layer random walk, whose pair marginals are uniform on `ℰ_{i,j}`. -/
theorem exists_two_events_inter_ge {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (c : ℕ) (hc : 0 < c)
    (hΩ : 0 < Fintype.card Ω) (I : Finset ℕ) (hI : I.card = 2 * c) (Γ : ℕ → Finset Ω)
    (hΓ : ∀ i ∈ I, (1 : ℝ) / c ≤ ((Γ i).card : ℝ) / (Fintype.card Ω : ℝ)) :
    ∃ i ∈ I, ∃ j ∈ I, i < j ∧
      (1 : ℝ) / (2 * (c : ℝ) ^ 2) ≤ (((Γ i) ∩ (Γ j)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  have hΩR : (0:ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  have hcR : (0:ℝ) < (c:ℝ) := by exact_mod_cast hc
  -- `d ω` is the number of events of the family containing `ω`
  set d : Ω → ℕ := fun ω => (I.filter fun i => ω ∈ Γ i).card with hd
  have hdI : ∀ ω, d ω = (I.filter fun i => ω ∈ Γ i).card := fun _ => rfl
  -- first double count: `∑ᵢ |Γᵢ| = ∑_ω d ω`
  have e1 : ∑ i ∈ I, (Γ i).card = ∑ ω : Ω, d ω := by
    have h1 : ∀ i : ℕ, (Γ i).card = ∑ ω : Ω, if ω ∈ Γ i then 1 else 0 := by
      intro i
      rw [← Finset.card_filter]
      congr 1
      ext ω
      simp
    simp only [h1, hd, Finset.card_filter]
    exact Finset.sum_comm
  -- second double count: `∑_{i ≠ j} |Γᵢ ∩ Γⱼ| = ∑_ω d ω (d ω - 1)`
  have e2 : ∑ p ∈ I.offDiag, (Γ p.1 ∩ Γ p.2).card
      = ∑ ω : Ω, ((I.filter fun i => ω ∈ Γ i).offDiag).card := by
    have h1 : ∀ p : ℕ × ℕ, (Γ p.1 ∩ Γ p.2).card
        = ∑ ω : Ω, if ω ∈ Γ p.1 ∧ ω ∈ Γ p.2 then 1 else 0 := by
      intro p
      rw [← Finset.card_filter]
      congr 1
      ext ω
      simp [Finset.mem_inter]
    have h2 : ∀ ω : Ω, ((I.filter fun i => ω ∈ Γ i).offDiag).card
        = ∑ p ∈ I.offDiag, if ω ∈ Γ p.1 ∧ ω ∈ Γ p.2 then 1 else 0 := by
      intro ω
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      tauto
    simp only [h1, h2]
    exact Finset.sum_comm
  -- `∑ᵢ |Γᵢ| ≥ 2|Ω|`
  have hbig : (2:ℝ) * (Fintype.card Ω : ℝ) ≤ ∑ i ∈ I, ((Γ i).card : ℝ) := by
    have hstep : ∀ i ∈ I, (Fintype.card Ω : ℝ) / c ≤ ((Γ i).card : ℝ) := by
      intro i hi
      have := hΓ i hi
      rw [div_le_div_iff₀ hcR hΩR] at this
      rw [div_le_iff₀ hcR]
      linarith
    calc (2:ℝ) * (Fintype.card Ω : ℝ)
        = ∑ _i ∈ I, (Fintype.card Ω : ℝ) / c := by
          rw [Finset.sum_const, hI, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ ∑ i ∈ I, ((Γ i).card : ℝ) := Finset.sum_le_sum hstep
  -- `n(n-1) ≥ 2n - 2` for every natural number `n`
  have hpt : ∀ n : ℕ, 3 * n ≤ n * n + 2 := by
    intro n
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | (k+2) => nlinarith
  have key : ∀ ω : Ω, (2:ℝ) * (d ω : ℝ) - 2
      ≤ (((I.filter fun i => ω ∈ Γ i).offDiag).card : ℝ) := by
    intro ω
    rw [Finset.offDiag_card, ← hdI ω]
    have h1 : d ω ≤ d ω * d ω := by
      rcases Nat.eq_zero_or_pos (d ω) with h | h
      · simp [h]
      · exact Nat.le_mul_of_pos_left _ h
    have h2R : (3 : ℝ) * (d ω : ℝ) ≤ (d ω : ℝ) * (d ω : ℝ) + 2 := by exact_mod_cast hpt (d ω)
    rw [Nat.cast_sub h1]
    push_cast
    linarith
  have hsumd : (2:ℝ) * (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, (d ω : ℝ) := by
    have hcast : ((∑ i ∈ I, (Γ i).card : ℕ) : ℝ) = ((∑ ω : Ω, d ω : ℕ) : ℝ) := by rw [e1]
    push_cast at hcast
    linarith [hbig, hcast]
  -- `∑_{i ≠ j} |Γᵢ ∩ Γⱼ| ≥ 2|Ω|`
  have hsum : (2 : ℝ) * (Fintype.card Ω : ℝ)
      ≤ ∑ p ∈ I.offDiag, ((Γ p.1 ∩ Γ p.2).card : ℝ) := by
    calc (2:ℝ) * (Fintype.card Ω : ℝ)
        = 2 * (2 * (Fintype.card Ω : ℝ)) - 2 * (Fintype.card Ω : ℝ) := by ring
      _ ≤ 2 * (∑ ω : Ω, (d ω : ℝ)) - 2 * (Fintype.card Ω : ℝ) := by linarith
      _ = ∑ ω : Ω, ((2:ℝ) * (d ω : ℝ) - 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ ≤ ∑ ω : Ω, (((I.filter fun i => ω ∈ Γ i).offDiag).card : ℝ) :=
          Finset.sum_le_sum fun ω _ => key ω
      _ = ∑ p ∈ I.offDiag, ((Γ p.1 ∩ Γ p.2).card : ℝ) := by
          exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) e2.symm
  -- averaging over the at most `4c²` ordered pairs
  obtain ⟨s, hs⟩ : ∃ s, c * c = s := ⟨_, rfl⟩
  have hcs : c ≤ s := by rw [← hs]; exact Nat.le_mul_of_pos_left _ hc
  have hodcard : I.offDiag.card = 4 * s - 2 * c := by
    rw [Finset.offDiag_card, hI, ← hs]
    congr 1
    ring
  have hodpos : 0 < I.offDiag.card := by rw [hodcard]; omega
  have hodle : I.offDiag.card ≤ 4 * s := by rw [hodcard]; omega
  have hodne : I.offDiag.Nonempty := Finset.card_pos.1 hodpos
  have hodposR : (0:ℝ) < (I.offDiag.card : ℝ) := by exact_mod_cast hodpos
  have hodR : (I.offDiag.card : ℝ) ≤ 4 * (c : ℝ) ^ 2 := by
    have h1 : (I.offDiag.card : ℝ) ≤ ((4 * s : ℕ) : ℝ) := by exact_mod_cast hodle
    have h2 : ((4 * s : ℕ) : ℝ) = 4 * (c:ℝ)^2 := by rw [← hs]; push_cast; ring
    linarith [h1, h2.le, h2.ge]
  have hstep : ∑ _p ∈ I.offDiag, (2 * (Fintype.card Ω : ℝ) / (I.offDiag.card : ℝ))
      ≤ ∑ p ∈ I.offDiag, ((Γ p.1 ∩ Γ p.2).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hodposR)]
    exact hsum
  obtain ⟨p, hp, hple⟩ := Finset.exists_le_of_sum_le hodne hstep
  obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.1 hp
  have hbound : (Fintype.card Ω : ℝ) / (2 * (c:ℝ)^2) ≤ ((Γ p.1 ∩ Γ p.2).card : ℝ) := by
    refine le_trans ?_ hple
    rw [div_le_div_iff₀ (by positivity) hodposR]
    nlinarith [hodR, hΩR.le]
  have hfinal : ∀ a b : ℕ, (Fintype.card Ω : ℝ) / (2 * (c:ℝ)^2) ≤ ((Γ a ∩ Γ b).card : ℝ) →
      (1 : ℝ) / (2 * (c : ℝ) ^ 2) ≤ (((Γ a) ∩ (Γ b)).card : ℝ) / (Fintype.card Ω : ℝ) := by
    intro a b h
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (c:ℝ)^2)] at h
    rw [le_div_iff₀ hΩR, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity : (0:ℝ) < 2 * (c:ℝ)^2)]
    linarith
  rcases lt_or_gt_of_ne hpne with h | h
  · exact ⟨p.1, hp1, p.2, hp2, h, hfinal _ _ hbound⟩
  · refine ⟨p.2, hp2, p.1, hp1, h, ?_⟩
    rw [Finset.inter_comm]
    exact hfinal _ _ hbound

/-! ### Step 5 — the layer-to-layer random walk as a product

The walk of Step 5 ("start uniform in `𝒱₁`, then step to a uniform neighbour in `𝒱₂`, …") has a
product structure that the paper does not spell out but which is what makes its two claims
("marginally uniform over each `𝒱ᵢ`", "the pair `(v^{(i)}, v^{(j)})` is uniform over `ℰ_{i,j}`")
true, and which is how they should be formalised: **a chain is exactly one edge of `Ψ` per
coordinate**.  Coordinate `s` contributes its `V₀`-endpoint to every layer `i ≤ s+1` and its
`V₁`-endpoint to every layer `i > s+1`, and distinct coordinates never interact.

So the sample space is `Fin (ℓ-1) → E`, of size `|E|^{ℓ-1}`, and for `(v, v') ∈ ℰ_{i,j}` the fibre
over `(v, v')` should have the constant size `d₁^{i-1} · d₀^{ℓ-j}` — `d₁` choices for each of the
`i-1` coordinates already switched, one for each of the `j-i` window coordinates, and `d₀` for each
of the `ℓ-j` not yet switched.  That count is consistent with Equation (A.1): by biregularity
`|ℰ_{i,j}| · d₁^{i-1} d₀^{ℓ-j} = (|V₁| d₁)^{i-1} (|V₀| d₀)^{ℓ-i} = |E|^{ℓ-1}`, which is exactly
the uniformity claim. -/

/-- **Step 5.**  The vertex of layer `i` visited by the chain `e` (one edge of `Ψ` per
coordinate). -/
def chainVertex (ℓ i : ℕ) (e : Fin (ℓ - 1) → V₀ × V₁) : Vec V₀ V₁ ℓ :=
  fun s => if (s : ℕ) + 1 < i then Sum.inr (e s).2 else Sum.inl (e s).1

/-- **Step 5.**  A chain does visit the `i`-th layer at step `i`. -/
theorem inLayer_chainVertex (ℓ i : ℕ) (e : Fin (ℓ - 1) → V₀ × V₁) :
    InLayer ℓ i (chainVertex ℓ i e) := by
  intro s
  by_cases h : (s : ℕ) + 1 < i <;> simp [chainVertex, h]

/-- **Step 5.**  Consecutive (indeed, arbitrary `i < j`) vertices of a chain form an edge of
`ℰ_{i,j}`, which is the half of the correspondence between chains and `ℰ_{i,j}` that needs no
counting. -/
theorem layerEdge_chainVertex (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) (hij : i < j)
    (e : Fin (ℓ - 1) → V₀ × V₁) (he : ∀ s, e s ∈ Ψ.edges) :
    LayerEdge Ψ ℓ i j (chainVertex ℓ i e) (chainVertex ℓ j e) := by
  refine ⟨inLayer_chainVertex ℓ i e, inLayer_chainVertex ℓ j e, ?_, ?_⟩
  · intro s hs
    rcases hs with hs | hs
    · simp [chainVertex, hs, show (s : ℕ) + 1 < j by omega]
    · simp [chainVertex, show ¬ ((s : ℕ) + 1 < i) by omega, show ¬ ((s : ℕ) + 1 < j) by omega]
  · intro s h1 h2 a b ha hb
    simp only [chainVertex, if_neg (show ¬ ((s : ℕ) + 1 < i) by omega), if_pos h2] at ha hb
    cases ha
    cases hb
    exact he s

/-- **Step 5, the uniformity count.**  For every `(v, v') ∈ ℰ_{i,j}` the number of chains passing
through `v` at layer `i` and `v'` at layer `j` is the *same*, namely `d₁^{i-1} · d₀^{ℓ-j}`: the
`i-1` coordinates that have already switched can be any edge at their `V₁`-endpoint, the `j-i`
window coordinates are determined, and the `ℓ-j` coordinates not yet switched can be any edge at
their `V₀`-endpoint.  This is the precise form of the paper's "the distribution of the pair
`(v^{(i)}, v^{(j)})` is uniform over `ℰ_{i,j}`". -/
theorem card_chainFiber (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (ℓ i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ ℓ)
    {v v' : Vec V₀ V₁ ℓ} (h : LayerEdge Ψ ℓ i j v v') :
    ((Finset.univ : Finset (Fin (ℓ - 1) → V₀ × V₁)).filter
        (fun e => (∀ s, e s ∈ Ψ.edges) ∧ chainVertex ℓ i e = v ∧ chainVertex ℓ j e = v')).card
      = d₁ ^ (i - 1) * d₀ ^ (ℓ - j) := by
  classical
  obtain ⟨hv, hv', hagree, hwin⟩ := h
  -- the per-coordinate choice sets
  set T : Fin (ℓ - 1) → Finset (V₀ × V₁) := fun s =>
    if (s : ℕ) + 1 < i then Ψ.edges.filter (fun p => Sum.inr p.2 = v s)
    else if (s : ℕ) + 1 < j then Ψ.edges.filter (fun p => Sum.inl p.1 = v s ∧ Sum.inr p.2 = v' s)
    else Ψ.edges.filter (fun p => Sum.inl p.1 = v s) with hT
  have hset : ((Finset.univ : Finset (Fin (ℓ - 1) → V₀ × V₁)).filter
      (fun e => (∀ s, e s ∈ Ψ.edges) ∧ chainVertex ℓ i e = v ∧ chainVertex ℓ j e = v'))
      = Fintype.piFinset T := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hT]
    constructor
    · rintro ⟨hmem, hci, hcj⟩ s
      have hcis := congrFun hci s
      have hcjs := congrFun hcj s
      simp only [chainVertex] at hcis hcjs
      by_cases h1 : (s : ℕ) + 1 < i
      · rw [if_pos h1]
        rw [if_pos h1] at hcis
        exact Finset.mem_filter.2 ⟨hmem s, hcis⟩
      · rw [if_neg h1] at hcis ⊢
        by_cases h2 : (s : ℕ) + 1 < j
        · rw [if_pos h2]
          rw [if_pos h2] at hcjs
          exact Finset.mem_filter.2 ⟨hmem s, hcis, hcjs⟩
        · rw [if_neg h2]
          exact Finset.mem_filter.2 ⟨hmem s, hcis⟩
    · intro hall
      have hmem : ∀ s, e s ∈ Ψ.edges := by
        intro s
        have := hall s
        by_cases h1 : (s : ℕ) + 1 < i
        · rw [if_pos h1] at this; exact (Finset.mem_filter.1 this).1
        · rw [if_neg h1] at this
          by_cases h2 : (s : ℕ) + 1 < j
          · rw [if_pos h2] at this; exact (Finset.mem_filter.1 this).1
          · rw [if_neg h2] at this; exact (Finset.mem_filter.1 this).1
      refine ⟨hmem, funext fun s => ?_, funext fun s => ?_⟩
      · have hs := hall s
        simp only [chainVertex]
        by_cases h1 : (s : ℕ) + 1 < i
        · rw [if_pos h1] at hs ⊢
          exact (Finset.mem_filter.1 hs).2
        · rw [if_neg h1] at hs ⊢
          by_cases h2 : (s : ℕ) + 1 < j
          · rw [if_pos h2] at hs
            exact (Finset.mem_filter.1 hs).2.1
          · rw [if_neg h2] at hs
            exact (Finset.mem_filter.1 hs).2
      · have hs := hall s
        simp only [chainVertex]
        by_cases h2 : (s : ℕ) + 1 < j
        · rw [if_pos h2]
          by_cases h1 : (s : ℕ) + 1 < i
          · rw [if_pos h1] at hs
            rw [(Finset.mem_filter.1 hs).2]
            exact (hagree s (Or.inl h1)).symm ▸ rfl
          · rw [if_neg h1, if_pos h2] at hs
            exact (Finset.mem_filter.1 hs).2.2
        · rw [if_neg h2]
          have h1 : ¬ ((s : ℕ) + 1 < i) := by omega
          rw [if_neg h1, if_neg h2] at hs
          rw [(Finset.mem_filter.1 hs).2]
          exact hagree s (Or.inr (by omega))
  rw [hset, Fintype.card_piFinset]
  -- the three per-coordinate counts
  have hcard : ∀ s : Fin (ℓ - 1), (T s).card
      = if (s : ℕ) + 1 < i then d₁ else if (s : ℕ) + 1 < j then 1 else d₀ := by
    intro s
    by_cases h1 : (s : ℕ) + 1 < i
    · have hr : (v s).isRight = true := by have := hv s; rwa [if_pos h1] at this
      obtain ⟨b, hb⟩ := Sum.isRight_iff.1 hr
      rw [hT]
      simp only [if_pos h1]
      have : Ψ.edges.filter (fun p => Sum.inr p.2 = v s)
          = Ψ.edges.filter (fun p : V₀ × V₁ => p.2 = b) := by
        apply Finset.filter_congr
        intro p _
        rw [hb]
        exact ⟨fun hp => Sum.inr_injective hp, fun hp => by rw [hp]⟩
      rw [this, hbi.2 b]
    · have hl : (v s).isLeft = true := by have := hv s; rwa [if_neg h1] at this
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hl
      rw [hT]
      simp only [if_neg h1]
      by_cases h2 : (s : ℕ) + 1 < j
      · have hr' : (v' s).isRight = true := by have := hv' s; rwa [if_pos h2] at this
        obtain ⟨b, hb⟩ := Sum.isRight_iff.1 hr'
        have hedge : (a, b) ∈ Ψ.edges := hwin s (by omega) h2 a b ha hb
        simp only [if_pos h2]
        have : Ψ.edges.filter (fun p => Sum.inl p.1 = v s ∧ Sum.inr p.2 = v' s) = {(a, b)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton, ha, hb]
          constructor
          · rintro ⟨-, h3, h4⟩
            exact Prod.ext (Sum.inl_injective h3) (Sum.inr_injective h4)
          · rintro rfl
            exact ⟨hedge, rfl, rfl⟩
        rw [this, Finset.card_singleton]
      · simp only [if_neg h2]
        have : Ψ.edges.filter (fun p => Sum.inl p.1 = v s)
            = Ψ.edges.filter (fun p : V₀ × V₁ => p.1 = a) := by
          apply Finset.filter_congr
          intro p _
          rw [ha]
          exact ⟨fun hp => Sum.inl_injective hp, fun hp => by rw [hp]⟩
        rw [this, hbi.1 a]
  rw [Finset.prod_congr rfl fun s _ => hcard s]
  -- and the three coordinate counts
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    one_pow, one_mul]
  have hc1 : ((Finset.univ : Finset (Fin (ℓ-1))).filter
      (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < i)).card = i - 1 := by
    have heq : ((Finset.univ : Finset (Fin (ℓ-1))).filter (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < i))
        = ((Finset.univ : Finset (Fin (ℓ-1))).filter (fun s : Fin (ℓ-1) => (s : ℕ) < i - 1)) := by
      apply Finset.filter_congr
      intro s _
      omega
    rw [heq, card_filter_val_lt (ℓ-1) (i-1) (by omega)]
  have hc3 : (((Finset.univ : Finset (Fin (ℓ-1))).filter
      (fun s : Fin (ℓ-1) => ¬ ((s : ℕ) + 1 < i))).filter
      (fun s : Fin (ℓ-1) => ¬ ((s : ℕ) + 1 < j))).card = ℓ - j := by
    rw [Finset.filter_filter]
    have heq : ((Finset.univ : Finset (Fin (ℓ-1))).filter
        (fun s : Fin (ℓ-1) => ¬ ((s : ℕ) + 1 < i) ∧ ¬ ((s : ℕ) + 1 < j)))
        = ((Finset.univ : Finset (Fin (ℓ-1))).filter
          (fun s : Fin (ℓ-1) => ¬ ((s : ℕ) + 1 < j))) := by
      apply Finset.filter_congr
      intro s _
      omega
    rw [heq]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (ℓ-1)))) (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < j)
    have hcj : ((Finset.univ : Finset (Fin (ℓ-1))).filter
        (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < j)).card = j - 1 := by
      have heq2 : ((Finset.univ : Finset (Fin (ℓ-1))).filter
          (fun s : Fin (ℓ-1) => (s : ℕ) + 1 < j))
          = ((Finset.univ : Finset (Fin (ℓ-1))).filter (fun s : Fin (ℓ-1) => (s : ℕ) < j - 1)) := by
        apply Finset.filter_congr
        intro s _
        omega
      rw [heq2, card_filter_val_lt (ℓ-1) (j-1) (by omega)]
    rw [hcj, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [hc1, hc3]

open Classical in
/-- **Step 5, the transfer.**  All fibres of `e ↦ (v^{(i)}, v^{(j)})` have the same size
(`card_chainFiber`), so for *every* predicate `P` on pairs the chains whose layer-`i`/layer-`j`
pair satisfies `P` are exactly `d₁^{i-1} d₀^{ℓ-j}` per such pair of `ℰ_{i,j}`.  Taking
`P = True` gives the total chain count, and the quotient of the two instances is the paper's
"the distribution of `(v^{(i)}, v^{(j)})` is uniform over `ℰ_{i,j}`", i.e. the step from the walk
to Equation (A.3). -/
theorem card_chains_with_pair (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (ℓ i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ ℓ)
    (P : Vec V₀ V₁ ℓ → Vec V₀ V₁ ℓ → Prop) :
    ((Finset.univ : Finset (Fin (ℓ - 1) → V₀ × V₁)).filter
        (fun e => (∀ s, e s ∈ Ψ.edges) ∧ P (chainVertex ℓ i e) (chainVertex ℓ j e))).card
      = ((Finset.univ : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ)).filter
          (fun p => LayerEdge Ψ ℓ i j p.1 p.2 ∧ P p.1 p.2)).card * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)) := by
  classical
  have hmaps : ∀ e ∈ (Finset.univ : Finset (Fin (ℓ - 1) → V₀ × V₁)).filter
      (fun e => (∀ s, e s ∈ Ψ.edges) ∧ P (chainVertex ℓ i e) (chainVertex ℓ j e)),
      (chainVertex ℓ i e, chainVertex ℓ j e) ∈
        (Finset.univ : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ)).filter
          (fun p => LayerEdge Ψ ℓ i j p.1 p.2 ∧ P p.1 p.2) := by
    intro e he
    obtain ⟨-, hchain, hP⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      layerEdge_chainVertex Ψ ℓ i j hij e hchain, hP⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl (fun p hp => ?_), Finset.sum_const, smul_eq_mul]
  obtain ⟨-, hLE, hP⟩ := Finset.mem_filter.1 hp
  have hfib : (((Finset.univ : Finset (Fin (ℓ - 1) → V₀ × V₁)).filter
      (fun e => (∀ s, e s ∈ Ψ.edges) ∧ P (chainVertex ℓ i e) (chainVertex ℓ j e))).filter
        (fun e => (chainVertex ℓ i e, chainVertex ℓ j e) = p))
      = (Finset.univ : Finset (Fin (ℓ - 1) → V₀ × V₁)).filter
          (fun e => (∀ s, e s ∈ Ψ.edges) ∧ chainVertex ℓ i e = p.1 ∧ chainVertex ℓ j e = p.2) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hchain, -⟩, h1, h2⟩
      exact ⟨hchain, h1, h2⟩
    · rintro ⟨hchain, h1, h2⟩
      refine ⟨⟨hchain, ?_⟩, h1, h2⟩
      rw [h1, h2]
      exact hP
  rw [hfib, card_chainFiber Ψ hbi ℓ i j hi hij hj hLE]

/-- **Step 4, pigeonhole.**  With `ℓ = 2c²` layers and one "leading colour" `c^{(i)}` per layer,
some colour `c*` occurs as `c^{(i)}` for at least `2c` layers. -/
theorem exists_leading_color (c : ℕ) (hc : 0 < c) (lead : Fin (2 * c ^ 2) → Fin c) :
    ∃ γ : Fin c, 2 * c ≤ (Finset.univ.filter fun i => lead i = γ).card := by
  classical
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hcard : (Finset.univ : Finset (Fin c)).card * (2 * c) ≤
      (Finset.univ : Finset (Fin (2 * c ^ 2))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [pow_two]
    ring_nf
    exact le_rfl
  obtain ⟨γ, -, hγ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun a _ => Finset.mem_univ (lead a)) Finset.univ_nonempty hcard
  exact ⟨γ, hγ⟩

/-- **Step 6, Equation (A.4).**  If at most an `ε` fraction of the hyperedges of `H` are
monochromatic and `ε` is small enough to make the total number of monochromatic hyperedges at
most `|ℰ_{i,j}|/(4c²)`, then the set `ℰ*` of pairs that are both `c*`-coloured and carry no
monochromatic hyperedge has `|ℰ*| ≥ |ℰ_{i,j}|/(4c²)`.

**Erratum (item 4 of the module docstring).**  The paper's bound is
`ε · 3^{u(ℓ-1)} 8^{7^{u(ℓ-1)}} ℓ² ≤ 1/(4c²)`, obtained by replacing the `|V₀|^{ℓ-1}` of
Equation (A.2) by `|ℰ_{i,j}|`.  That replacement uses `|V₀|^{ℓ-1} ≤ |ℰ_{i,j}|`, which holds only
for the *printed* (incorrect) ratio of Equation (A.1); with the corrected ratio
`card_layerEdges_ge` gives only `|V₀|^{ℓ-1} ≤ (5/3)^{u(ℓ-1)} |ℰ_{i,j}|`, so the `3^{u(ℓ-1)}`
has to become `5^{u(ℓ-1)}`.  This does not change the shape of `ε`: it is still
`exp(-exp(O(c³)))` once `ℓ = 2c²`. -/
def StepSixEpsilonBound (c u ℓ : ℕ) (ε : ℝ) : Prop :=
  ε * (5 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2) ≤ 1 / (4 * (c : ℝ) ^ 2)

/-- **The strengthened Step 6 bound is still satisfiable with `ε > 0`.**

The erratum above tightens `StepSixEpsilonBound` (`5^{u(ℓ-1)}` in place of the paper's
`3^{u(ℓ-1)}`), which strengthens a hypothesis of `steps4to8_soundness` and so weakens that lemma.
This lemma shows the hypothesis is not vacuous: the bracketed factor is a fixed positive real (or
zero, at `ℓ = 0`), so `ε` can always be taken small enough.

`theorem3_1` needs the stronger requirement `ε ≥ exp(-exp(Ac³))`; that is
`stepSixEpsilonBound_exp` in `HypergraphColoring`. -/
theorem exists_pos_stepSixEpsilonBound (c u ℓ : ℕ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ StepSixEpsilonBound c u ℓ ε := by
  have hc' : (0:ℝ) < 1 / (4 * (c:ℝ) ^ 2) := by
    have : (0:ℝ) < (c:ℝ) := by exact_mod_cast hc
    positivity
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · exact ⟨1, one_pos, by simp [StepSixEpsilonBound, hℓ]⟩
  · have hpos : (0:ℝ) < 5 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 := by
      have : (0:ℝ) < (ℓ:ℝ) := by exact_mod_cast hℓ
      positivity
    refine ⟨(1 / (4 * (c:ℝ) ^ 2)) /
      (5 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2), by positivity, ?_⟩
    rw [StepSixEpsilonBound, div_mul_cancel₀ _ (ne_of_gt hpos)]

/-- Counting inside a subtype: the `Q`-elements of `{x // C x}` are the `C ∧ Q` elements of the
ambient type. -/
theorem card_filter_subtype {α : Type*} [Fintype α] (C : α → Prop) [DecidablePred C]
    (Q : α → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset {x // C x}).filter (fun x => Q x.1)).card
      = (Finset.univ.filter (fun x => C x ∧ Q x)).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter C Q)

/-- A vector cannot lie in two different layers: the number of its `V₁`-coordinates is `i - 1`. -/
theorem not_inLayer_lt {X Y : Type*} {ℓ i i' : ℕ} {v : Fin (ℓ - 1) → X ⊕ Y}
    (hlt : i < i') (hi : 1 ≤ i) (hi'ℓ : i' ≤ ℓ)
    (h : InLayer ℓ i v) (h' : InLayer ℓ i' v) : False := by
  have hs : i - 1 < ℓ - 1 := by omega
  have hsv : ((⟨i - 1, hs⟩ : Fin (ℓ - 1)) : ℕ) + 1 = i := by simp; omega
  have h1 := h ⟨i - 1, hs⟩
  have h2 := h' ⟨i - 1, hs⟩
  rw [if_neg (by omega)] at h1
  rw [if_pos (by omega)] at h2
  cases hvs : v ⟨i - 1, hs⟩ with
  | inl a => rw [hvs] at h2; simp at h2
  | inr b => rw [hvs] at h1; simp at h1

/-- The layer of a blown-up vertex is unique. -/
theorem inLayer_unique {X Y : Type*} {ℓ i i' : ℕ} {v : Fin (ℓ - 1) → X ⊕ Y}
    (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) (hi' : 1 ≤ i') (hi'ℓ : i' ≤ ℓ)
    (h : InLayer ℓ i v) (h' : InLayer ℓ i' v) : i = i' := by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd (not_inLayer_lt h1 hi hi'ℓ h h') not_false
  · exact h1
  · exact absurd (not_inLayer_lt h1 hi' hiℓ h' h) not_false

/-- `8 ^ c ≥ 6 * c`. -/
theorem six_mul_le_eight_pow (c : ℕ) : 6 * c ≤ 8 ^ c := by
  induction c with
  | zero => simp
  | succ n ih =>
      have h1 : (1 : ℕ) ≤ 8 ^ n := Nat.one_le_pow _ _ (by norm_num)
      calc 6 * (n + 1) = 6 * n + 6 := by ring
        _ ≤ 8 ^ n + 6 * 8 ^ n := by
            have : 6 ≤ 6 * 8 ^ n := by nlinarith
            omega
        _ ≤ 8 ^ (n + 1) := by rw [pow_succ]; nlinarith

/-- **Step 2, nondegeneracy of the layer alphabets.**  With `ℓ = 2c²` layers, `|Σ₀| = 7^u`,
`|Σ₁| = 2^u`, `c ≥ 2` and `u ≥ 1`, every layer alphabet has at least `6c` elements — the
hypothesis Lemma A.3 needs. -/
theorem six_mul_le_card_layerLabels (c u ℓ i : ℕ) (hc : 2 ≤ c) (hu : 1 ≤ u)
    (hℓ : ℓ = 2 * c ^ 2) (hL₀ : Fintype.card L₀ = 7 ^ u) (hL₁ : Fintype.card L₁ = 2 ^ u)
    (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    6 * c ≤ (layerLabels L₀ L₁ ℓ i).card := by
  rw [card_layerLabels ℓ i hi hiℓ, hL₀, hL₁]
  have h1 : (2 : ℕ) ^ (u * (ℓ - 1)) ≤ (2 ^ u) ^ (i - 1) * (7 ^ u) ^ (ℓ - i) := by
    calc (2 : ℕ) ^ (u * (ℓ - 1)) = (2 ^ u) ^ (i - 1) * (2 ^ u) ^ (ℓ - i) := by
          rw [← pow_add, ← pow_mul, show (i - 1) + (ℓ - i) = ℓ - 1 from by omega]
      _ ≤ (2 ^ u) ^ (i - 1) * (7 ^ u) ^ (ℓ - i) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by norm_num) u) _)
  refine le_trans ?_ h1
  have h2 : 3 * c ≤ u * (ℓ - 1) := by
    have hsq : 3 * c + 1 ≤ 2 * c ^ 2 := by nlinarith
    have : 3 * c ≤ ℓ - 1 := by omega
    calc 3 * c ≤ ℓ - 1 := this
      _ ≤ u * (ℓ - 1) := Nat.le_mul_of_pos_left _ hu
  calc 6 * c ≤ 8 ^ c := six_mul_le_eight_pow c
    _ = 2 ^ (3 * c) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (u * (ℓ - 1)) := Nat.pow_le_pow_right (by norm_num) h2

/-- **[DRS05, Corollary 2.3]** over the `r`-subsets of a `Finset` `W`, which is the shape Step 4
of Appendix A uses (the layer alphabet `Rᵢ` is a `Finset` of the ambient label type).

Carries the palette bound `hcr` of `drs05_lemma2_2`, without which the statement is false. -/
theorem drs05_lemma2_2_finset {R : Type*} [Fintype R] [DecidableEq R]
    (W : Finset R) (c r : ℕ) (hc : 0 < c)
    (hr : 2 * r ≤ W.card) (hW : 0 < W.card) (hcr : c + 2 * r ≤ W.card + 1)
    (f : Finset R → Fin c) :
    ∃ γ : Fin c,
      ((W.card : ℝ) ^ (c + 1))⁻¹ ≤ finsetFraction W r (fun S => f S = γ) ∧
      ∃ S₁ ∈ W.powersetCard r, ∃ S₂ ∈ W.powersetCard r,
        Disjoint S₁ S₂ ∧ f S₁ = γ ∧ f S₂ = γ := by
  classical
  have hcardW : Fintype.card {x // x ∈ W} = W.card := Fintype.card_coe W
  obtain ⟨γ, h1, S₁, hS₁, S₂, hS₂, hdisj, hf1, hf2⟩ :=
    Layered.drs05_lemma2_2 (R := {x // x ∈ W}) c r hc (by rw [hcardW]; exact hr)
      (by rw [hcardW]; exact hW) (by rw [hcardW]; exact hcr)
      (fun S => f (S.map (Function.Embedding.subtype (fun x => x ∈ W))))
  refine ⟨γ, ?_, _, map_subtype_mem_powersetCard hS₁, _, map_subtype_mem_powersetCard hS₂,
    ?_, hf1, hf2⟩
  · rw [hcardW] at h1
    rwa [subsetFraction_subtype W r (fun S => f S = γ)] at h1
  · exact Finset.disjoint_map _ |>.2 hdisj

omit [Fintype L₀] [Fintype L₁] [DecidableEq L₀] [DecidableEq L₁] in
open Classical in
/-- **Equation (A.1), lower bound.**  `|ℰ_{i,j}| ≥ (3/5)^{u(ℓ-1)} |V₀|^{ℓ-1}`.

This is the companion of `card_layerEdges_le_nat` and it is what Step 6 needs: with the
*corrected* ratio of Equation (A.1) the quantity `|ℰ_{i,j}|` can be much **smaller** than
`|V₀|^{ℓ-1}` (the paper's Step 6 silently uses `|V₀|^{ℓ-1} ≤ |ℰ_{i,j}|`, which holds only for the
printed, incorrect ratio). -/
theorem card_layerEdges_ge (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (u ℓ i j : ℕ)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u)) (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ ℓ) :
    (3 / 5 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1)
      ≤ ((Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
            LayerEdge Ψ ℓ i j p.1 p.2).card : ℝ) := by
  classical
  rw [card_layerEdges_eq Ψ u ℓ i j hbi hij hi hj]
  have hV : (0 : ℝ) ≤ (Fintype.card V₀ : ℝ) ^ (ℓ - 1) := by positivity
  have h3 : (1 : ℝ) ≤ 3 ^ (u * (j - i)) := one_le_pow₀ (by norm_num)
  have h35 : (3 / 5 : ℝ) ^ (u * (ℓ - 1)) ≤ (3 / 5 : ℝ) ^ (u * (i - 1)) := by
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ (u * (i - 1)) := by positivity
  have key : (3 / 5 : ℝ) ^ (u * (ℓ - 1)) ≤ 3 ^ (u * (j - i)) * (3 / 5 : ℝ) ^ (u * (i - 1)) := by
    calc (3 / 5 : ℝ) ^ (u * (ℓ - 1)) ≤ (3 / 5 : ℝ) ^ (u * (i - 1)) := h35
      _ = 1 * (3 / 5 : ℝ) ^ (u * (i - 1)) := (one_mul _).symm
      _ ≤ 3 ^ (u * (j - i)) * (3 / 5 : ℝ) ^ (u * (i - 1)) := mul_le_mul_of_nonneg_right h3 hpos
  exact mul_le_mul_of_nonneg_right key hV

/-! ### The named objects of Steps 4-8 -/

/-- **Step 5/6.**  `ℰ_{i,j}`, the layer-`i`-to-layer-`j` edge set, as a `Finset`. -/
def layerEdgeFinset (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) :
    Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :=
  letI := Classical.dec
  Finset.univ.filter fun p => LayerEdge Ψ ℓ i j p.1 p.2

open Classical in
theorem layerEdgeFinset_eq (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) :
    layerEdgeFinset Ψ ℓ i j
      = Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
          LayerEdge Ψ ℓ i j p.1 p.2 := by
  ext p
  simp [layerEdgeFinset]

open Classical in
theorem card_layerEdgeFinset (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ) :
    (layerEdgeFinset Ψ ℓ i j).card
      = (Finset.univ.filter fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ =>
          LayerEdge Ψ ℓ i j p.1 p.2).card := by
  rw [layerEdgeFinset_eq]

open Classical in
/-- **Step 6.**  The pair `(v, v')` carries no monochromatic hyperedge of `H`. -/
def NoMonoOver (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (v v' : Vec V₀ V₁ ℓ) : Prop :=
  ∀ x y z : HVertex V₀ V₁ L₀ L₁ ℓ, IsHEdge Ψ c ℓ x y z → x.2.1 = v → z.2.1 = v' →
    ¬ IsMonochromatic f ({x, y, z} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ))

/-- **Step 5.**  The pairs of `ℰ_{i,j}` whose two endpoints both carry the leading colour. -/
def goodPairs (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c) : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :=
  letI := Classical.dec
  (layerEdgeFinset Ψ ℓ i j).filter fun p => col p.1 = γ ∧ col p.2 = γ

/-- **Step 6.**  `ℰ*`: the good pairs that carry no monochromatic hyperedge. -/
def starPairs (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c) :
    Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :=
  letI := Classical.dec
  (goodPairs Ψ c ℓ i j col γ).filter fun p => NoMonoOver Ψ c ℓ f p.1 p.2

/-- **Step 7.**  The pairs of `ℰ_{i,j}` on which the decoded layer assignments agree. -/
def satPairs (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ)
    (Ai Aj : Vec V₀ V₁ ℓ → LabelVec L₀ L₁ ℓ) : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :=
  letI := Classical.dec
  (layerEdgeFinset Ψ ℓ i j).filter fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai p.1) = Aj p.2

/-- **Step 7.**  The paper's `η = 6^{-c} / (c (c+1) ln N)` for `N = |R_j|`. -/
def etaA3 (c N : ℕ) : ℝ := ((6 : ℝ) ^ c)⁻¹ / ((c : ℝ) * ((c : ℝ) + 1) * Real.log N)

/-! ### Step 4 -/

/-- **Step 4 of the proof of Theorem 3.1.**  Applying [DRS05, Lemma 2.2] layer by layer produces,
for every blown-up vertex `v`, a colour `c_v` that is used on at least an `|R_i|^{-(c+1)}`
fraction of the `r_i`-subsets of `R_i` *and* on two disjoint ones; `B(v)` is the complement of
their union. -/
theorem exists_stepFour_data (c ℓ : ℕ) (hc : 0 < c)
    (hR : ∀ a : Fin ℓ, 6 * c ≤ (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) :
    ∃ (col : Vec V₀ V₁ ℓ → Fin c) (Bs : Vec V₀ V₁ ℓ → Finset (LabelVec L₀ L₁ ℓ)),
      ∀ (a : Fin ℓ) (v : Vec V₀ V₁ ℓ), InLayer ℓ ((a : ℕ) + 1) v →
        (((layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card : ℝ) ^ (c + 1))⁻¹ ≤
            finsetFraction (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)) (rAt L₀ L₁ c ℓ ((a : ℕ) + 1))
              (fun S => f (a, v, S) = col v)
          ∧ Bs v ⊆ layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)
          ∧ (Bs v).card ≤ c
          ∧ ∃ S₁ S₂ : Finset (LabelVec L₀ L₁ ℓ),
              IsHVertex c ℓ (a, v, S₁) ∧ IsHVertex c ℓ (a, v, S₂) ∧
              Disjoint S₁ S₂ ∧ S₁ ≠ S₂ ∧ f (a, v, S₁) = col v ∧ f (a, v, S₂) = col v ∧
              Bs v = layerLabels L₀ L₁ ℓ ((a : ℕ) + 1) \ (S₁ ∪ S₂) := by
  classical
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have key : ∀ v : Vec V₀ V₁ ℓ, ∃ (g : Fin c) (b : Finset (LabelVec L₀ L₁ ℓ)),
      ∀ a : Fin ℓ, InLayer ℓ ((a : ℕ) + 1) v →
        (((layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)).card : ℝ) ^ (c + 1))⁻¹ ≤
            finsetFraction (layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)) (rAt L₀ L₁ c ℓ ((a : ℕ) + 1))
              (fun S => f (a, v, S) = g)
          ∧ b ⊆ layerLabels L₀ L₁ ℓ ((a : ℕ) + 1)
          ∧ b.card ≤ c
          ∧ ∃ S₁ S₂ : Finset (LabelVec L₀ L₁ ℓ),
              IsHVertex c ℓ (a, v, S₁) ∧ IsHVertex c ℓ (a, v, S₂) ∧
              Disjoint S₁ S₂ ∧ S₁ ≠ S₂ ∧ f (a, v, S₁) = g ∧ f (a, v, S₂) = g ∧
              b = layerLabels L₀ L₁ ℓ ((a : ℕ) + 1) \ (S₁ ∪ S₂) := by
    intro v
    by_cases hv : ∃ a : Fin ℓ, InLayer ℓ ((a : ℕ) + 1) v
    · obtain ⟨a₀, ha₀⟩ := hv
      set W : Finset (LabelVec L₀ L₁ ℓ) := layerLabels L₀ L₁ ℓ ((a₀ : ℕ) + 1) with hW
      set r : ℕ := rAt L₀ L₁ c ℓ ((a₀ : ℕ) + 1) with hr
      have hrdef : r = (W.card - c + 1) / 2 := rfl
      have hWc : 6 * c ≤ W.card := hR a₀
      have h2r : 2 * r ≤ W.card := by rw [hrdef]; omega
      have hWpos : 0 < W.card := by omega
      have hr1 : 1 ≤ r := by rw [hrdef]; omega
      -- the palette bound DRS need: `c` colours is strictly below `χ(KG(|W|, r)) = |W| - 2r + 2`
      have hcr : c + 2 * r ≤ W.card + 1 := by rw [hrdef]; omega
      obtain ⟨γ, hfrac, S₁, hS₁, S₂, hS₂, hdisj, hf1, hf2⟩ :=
        drs05_lemma2_2_finset W c r hc h2r hWpos hcr (fun S => f (a₀, v, S))
      obtain ⟨hS₁W, hS₁c⟩ := Finset.mem_powersetCard.1 hS₁
      obtain ⟨hS₂W, hS₂c⟩ := Finset.mem_powersetCard.1 hS₂
      have hne : S₁ ≠ S₂ := by
        intro hcon
        have : Disjoint S₁ S₁ := by rw [hcon] at hdisj ⊢; exact hdisj
        rw [Finset.disjoint_self_iff_empty] at this
        rw [this] at hS₁c
        simp at hS₁c
        omega
      have hunion : (S₁ ∪ S₂).card = 2 * r := by
        rw [Finset.card_union_of_disjoint hdisj, hS₁c, hS₂c]
        ring
      have hbcard : (W \ (S₁ ∪ S₂)).card ≤ c := by
        have hsub : S₁ ∪ S₂ ⊆ W := Finset.union_subset hS₁W hS₂W
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hunion, hrdef]
        omega
      refine ⟨γ, W \ (S₁ ∪ S₂), ?_⟩
      intro a ha
      have haa : a = a₀ := by
        have h1 := a.isLt
        have h2 := a₀.isLt
        have := inLayer_unique (i := (a : ℕ) + 1) (i' := (a₀ : ℕ) + 1)
          (by omega) (by omega) (by omega) (by omega) ha ha₀
        exact Fin.ext (by omega)
      subst haa
      exact ⟨hfrac, Finset.sdiff_subset, hbcard, S₁, S₂,
        ⟨ha, hS₁W, hS₁c⟩, ⟨ha, hS₂W, hS₂c⟩, hdisj, hne, hf1, hf2, rfl⟩
    · push_neg at hv
      exact ⟨Classical.arbitrary _, ∅, fun a ha => absurd ha (hv a)⟩
  choose col Bs hdata using key
  exact ⟨col, Bs, fun a v hva => hdata v a hva⟩

/-! ### Step 5 -/

/-- **Step 5 of the proof of Theorem 3.1, Equation (A.3).**  Some colour `γ` and some pair of
layers `i < j` have `|{(v,v') ∈ ℰ_{i,j} : c_v = c_{v'} = γ}| ≥ |ℰ_{i,j}| / (2c²)`.

The proof is the layer-to-layer random walk of Step 5, formalised on the chain space
`{e : Fin (ℓ-1) → E}` of `card_chainFiber`: `exists_leading_color` picks `γ` and `2c` layers,
`exists_two_events_inter_ge` picks the two of them whose events intersect often, and
`card_chains_with_pair` transfers the statement from chains to `ℰ_{i,j}`.

Deviation from the paper: the leading colour `c^{(i)}` is chosen to maximise the *chain*
probability of `c_{v^{(i)}} = ·` rather than the fraction of `𝒱ᵢ`.  The two agree because the
walk is marginally uniform on each layer, but the chain version needs no marginal uniformity
lemma: pigeonhole over the `c` colour classes of the chain space gives `P[Γᵢ] ≥ 1/c`
directly. -/
theorem exists_two_layers_good (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hedges : Ψ.edges.Nonempty)
    (c ℓ : ℕ) (hc : 0 < c) (hℓ : ℓ = 2 * c ^ 2) (col : Vec V₀ V₁ ℓ → Fin c) :
    ∃ (γ : Fin c) (i j : ℕ), 1 ≤ i ∧ i < j ∧ j ≤ ℓ ∧ 0 < (layerEdgeFinset Ψ ℓ i j).card ∧
      ((layerEdgeFinset Ψ ℓ i j).card : ℝ) / (2 * (c : ℝ) ^ 2)
        ≤ ((goodPairs Ψ c ℓ i j col γ).card : ℝ) := by
  classical
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨e₀, he₀⟩ := hedges
  haveI hne : Nonempty {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} :=
    ⟨⟨fun _ => e₀, fun _ => he₀⟩⟩
  have hΩpos : 0 < Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} :=
    Fintype.card_pos
  have hΩR : (0 : ℝ) < (Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} : ℝ) := by
    exact_mod_cast hΩpos
  -- a leading colour for each layer, chosen to maximise the chain probability
  have hlead : ∀ a : Fin ℓ, ∃ g : Fin c,
      (Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} : ℝ) / c ≤
        (((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
            fun e => col (chainVertex ℓ ((a : ℕ) + 1) e.1) = g).card : ℝ) := by
    intro a
    have hsum : ∑ g : Fin c,
        (((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
            fun e => col (chainVertex ℓ ((a : ℕ) + 1) e.1) = g).card : ℝ)
        = (Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} : ℝ) := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun e : {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} =>
          col (chainVertex ℓ ((a : ℕ) + 1) e.1))
        (s := (Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}))
        (t := (Finset.univ : Finset (Fin c))) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at h
      exact_mod_cast h.symm
    have hconst : ∑ _g : Fin c,
        (Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} : ℝ) / c
        = (Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hle : ∑ _g : Fin c,
          (Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges} : ℝ) / c
        ≤ ∑ g : Fin c,
          (((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
              fun e => col (chainVertex ℓ ((a : ℕ) + 1) e.1) = g).card : ℝ) := by
      rw [hconst, hsum]
    obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin c)) hle
    exact ⟨g, hg⟩
  choose lead hlead using hlead
  -- a colour that leads on at least `2c` layers
  obtain ⟨γ, hγ⟩ := exists_leading_color c hc (fun k : Fin (2 * c ^ 2) => lead (Fin.cast hℓ.symm k))
  set I : Finset ℕ :=
    (Finset.univ.filter fun k : Fin (2 * c ^ 2) => lead (Fin.cast hℓ.symm k) = γ).image
      (fun k => ((Fin.cast hℓ.symm k : Fin ℓ) : ℕ) + 1) with hI
  have hIcard : 2 * c ≤ I.card := by
    rw [hI, Finset.card_image_of_injective _ ?_]
    · exact hγ
    · intro k k' hkk'
      simp only at hkk'
      have h1 : ((Fin.cast hℓ.symm k : Fin ℓ) : ℕ) = ((Fin.cast hℓ.symm k' : Fin ℓ) : ℕ) := by
        omega
      simp only [Fin.coe_cast] at h1
      exact Fin.ext h1
  have hImem : ∀ n ∈ I, ∃ a : Fin ℓ, n = (a : ℕ) + 1 ∧ lead a = γ := by
    intro n hn
    rw [hI, Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    exact ⟨Fin.cast hℓ.symm k, rfl, (Finset.mem_filter.1 hk).2⟩
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hIcard
  -- the two layers
  obtain ⟨i, hiI, j, hjI, hij, hbound⟩ :=
    exists_two_events_inter_ge (Ω := {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}) c hc
      hΩpos I' hI'card
      (fun n => (Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
        fun e => col (chainVertex ℓ n e.1) = γ)
      (by
        intro n hn
        obtain ⟨a, rfl, hlg⟩ := hImem n (hI'sub hn)
        have h := hlead a
        rw [hlg] at h
        rw [div_le_div_iff₀ hcR hΩR]
        rw [div_le_iff₀ hcR] at h
        linarith)
  obtain ⟨a, hai, hla⟩ := hImem i (hI'sub hiI)
  obtain ⟨b, hbj, hlb⟩ := hImem j (hI'sub hjI)
  have hi1 : 1 ≤ i := by omega
  have hjℓ : j ≤ ℓ := by have := b.isLt; omega
  -- transfer from chains to `ℰ_{i,j}`
  have hKpos : 0 < d₁ ^ (i - 1) * d₀ ^ (ℓ - j) := by positivity
  have hKR : (0 : ℝ) < ((d₁ ^ (i - 1) * d₀ ^ (ℓ - j) : ℕ) : ℝ) := by exact_mod_cast hKpos
  have hnum : (((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
        fun e => col (chainVertex ℓ i e.1) = γ) ∩
      ((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
        fun e => col (chainVertex ℓ j e.1) = γ)).card
      = (goodPairs Ψ c ℓ i j col γ).card * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)) := by
    have hcc := card_chains_with_pair Ψ hbi ℓ i j hi1 hij hjℓ
      (fun v v' : Vec V₀ V₁ ℓ => col v = γ ∧ col v' = γ)
    have hset : (((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
          fun e => col (chainVertex ℓ i e.1) = γ) ∩
        ((Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
          fun e => col (chainVertex ℓ j e.1) = γ))
        = (Finset.univ : Finset {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}).filter
            fun e => col (chainVertex ℓ i e.1) = γ ∧ col (chainVertex ℓ j e.1) = γ := by
      ext e; simp [Finset.mem_inter, and_assoc]
    rw [hset, card_filter_subtype (fun e : Fin (ℓ - 1) → V₀ × V₁ => ∀ s, e s ∈ Ψ.edges)
      (fun e => col (chainVertex ℓ i e) = γ ∧ col (chainVertex ℓ j e) = γ)]
    refine Eq.trans (congrArg Finset.card ?_) (hcc.trans ?_)
    · ext e
      simp [and_assoc]
    · exact congrArg (fun n : ℕ => n * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)))
        (congrArg Finset.card (by unfold goodPairs layerEdgeFinset; ext p; simp [and_assoc]))
  have hden : Fintype.card {e : Fin (ℓ - 1) → V₀ × V₁ // ∀ s, e s ∈ Ψ.edges}
      = (layerEdgeFinset Ψ ℓ i j).card * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)) := by
    have hcc := card_chains_with_pair Ψ hbi ℓ i j hi1 hij hjℓ
      (fun _ _ : Vec V₀ V₁ ℓ => True)
    rw [Fintype.card_subtype]
    refine Eq.trans (congrArg Finset.card ?_) (hcc.trans ?_)
    · ext e
      simp
    · exact congrArg (fun n : ℕ => n * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)))
        (congrArg Finset.card (by unfold layerEdgeFinset; ext p; simp))
  rw [hnum, hden] at hbound
  push_cast at hbound
  have hcancel : ((goodPairs Ψ c ℓ i j col γ).card : ℝ) *
        ((d₁ : ℝ) ^ (i - 1) * (d₀ : ℝ) ^ (ℓ - j)) /
        (((layerEdgeFinset Ψ ℓ i j).card : ℝ) * ((d₁ : ℝ) ^ (i - 1) * (d₀ : ℝ) ^ (ℓ - j)))
      = ((goodPairs Ψ c ℓ i j col γ).card : ℝ) / ((layerEdgeFinset Ψ ℓ i j).card : ℝ) := by
    have hK0 : ((d₁ : ℝ) ^ (i - 1) * (d₀ : ℝ) ^ (ℓ - j)) ≠ 0 := by
      have : (0 : ℝ) < (d₁ : ℝ) ^ (i - 1) * (d₀ : ℝ) ^ (ℓ - j) := by
        push_cast at hKR; exact hKR
      exact ne_of_gt this
    rw [mul_comm ((goodPairs Ψ c ℓ i j col γ).card : ℝ),
      mul_comm ((layerEdgeFinset Ψ ℓ i j).card : ℝ), mul_div_mul_left _ _ hK0]
  rw [hcancel] at hbound
  have hEposN : 0 < (layerEdgeFinset Ψ ℓ i j).card := by
    rcases Nat.eq_zero_or_pos (layerEdgeFinset Ψ ℓ i j).card with h | h
    · rw [hden, h, zero_mul] at hΩpos
      exact absurd hΩpos (lt_irrefl 0)
    · exact h
  refine ⟨γ, i, j, hi1, hij, hjℓ, hEposN, ?_⟩
  have hEpos : (0 : ℝ) < ((layerEdgeFinset Ψ ℓ i j).card : ℝ) := by exact_mod_cast hEposN
  rw [div_le_div_iff₀ (by positivity) hEpos] at hbound
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (c : ℝ) ^ 2)]
  linarith

/-! ### Step 6 -/

open Classical in
/-- The monochromatic fraction of `H`, unfolded. -/
theorem monochromaticFraction_hEdges (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) :
    monochromaticFraction (hypergraph Ψ c ℓ) f
      = (((hEdges Ψ c ℓ).filter (IsMonochromatic f)).card : ℝ) / ((hEdges Ψ c ℓ).card : ℝ) := by
  unfold monochromaticFraction
  congr 2

open Classical in
/-- **Step 6, the pair carried by a hyperedge is well defined.**  A hyperedge of `H` determines
the pair `(v, v') ∈ ℰ_{i,j}` it lies over: the two vertices sharing the smaller layer index carry
`v`, and the third carries `v'`. -/
theorem isHEdge_pair_unique {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ : ℕ}
    {x y z x' y' z' : HVertex V₀ V₁ L₀ L₁ ℓ}
    (h : IsHEdge Ψ c ℓ x y z) (h' : IsHEdge Ψ c ℓ x' y' z')
    (he : ({x, y, z} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) = {x', y', z'}) :
    x.2.1 = x'.2.1 ∧ z.2.1 = z'.2.1 := by
  classical
  obtain ⟨-, hne2', -⟩ := h'.pairwise_ne
  obtain ⟨-, -, -, hxy, hxz, hv, -⟩ := h
  obtain ⟨-, -, -, hxy', hxz', hv', -⟩ := h'
  have hxyN : (x.1 : ℕ) = (y.1 : ℕ) := congrArg (fun w : Fin ℓ => (w : ℕ)) hxy
  have hxyN' : (x'.1 : ℕ) = (y'.1 : ℕ) := congrArg (fun w : Fin ℓ => (w : ℕ)) hxy'
  have hzmem : z' ∈ ({x, y, z} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) := by rw [he]; simp
  have hxmem : x' ∈ ({x, y, z} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) := by rw [he]; simp
  have hzz : z' = z := by
    rcases Finset.mem_insert.1 hzmem with h1 | h1
    · exfalso
      have hx1 : (x'.1 : ℕ) < (x.1 : ℕ) := by rw [← h1]; exact hxz'
      rcases Finset.mem_insert.1 hxmem with h2 | h2
      · rw [h2] at hx1; omega
      · rcases Finset.mem_insert.1 h2 with h3 | h3
        · rw [h3] at hx1; omega
        · rw [Finset.mem_singleton.1 h3] at hx1; omega
    · rcases Finset.mem_insert.1 h1 with h2 | h2
      · exfalso
        have hx1 : (x'.1 : ℕ) < (y.1 : ℕ) := by rw [← h2]; exact hxz'
        rcases Finset.mem_insert.1 hxmem with h3 | h3
        · rw [h3] at hx1; omega
        · rcases Finset.mem_insert.1 h3 with h4 | h4
          · rw [h4] at hx1; omega
          · rw [Finset.mem_singleton.1 h4] at hx1; omega
      · exact Finset.mem_singleton.1 h2
  refine ⟨?_, by rw [hzz]⟩
  have hx'z : x' ≠ z := by rw [← hzz]; exact hne2'
  rcases Finset.mem_insert.1 hxmem with h2 | h2
  · rw [h2]
  · rcases Finset.mem_insert.1 h2 with h3 | h3
    · rw [h3, hv]
    · exact absurd (Finset.mem_singleton.1 h3) hx'z

open Classical in
/-- **Step 6, the discarded pairs are at most the monochromatic hyperedges.**  Each pair of
`ℰ_{i,j}` that is thrown away carries at least one monochromatic hyperedge, and distinct pairs
carry distinct ones (`isHEdge_pair_unique`). -/
theorem card_badPairs_le_card_mono (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c) :
    ((goodPairs Ψ c ℓ i j col γ).filter (fun p => ¬ NoMonoOver Ψ c ℓ f p.1 p.2)).card
      ≤ ((hEdges Ψ c ℓ).filter (IsMonochromatic f)).card := by
  classical
  set M := (hEdges Ψ c ℓ).filter (IsMonochromatic f) with hM
  set Bad := (goodPairs Ψ c ℓ i j col γ).filter (fun p => ¬ NoMonoOver Ψ c ℓ f p.1 p.2) with hBad
  have hex : ∀ p ∈ Bad, ∃ e : Finset (HVertex V₀ V₁ L₀ L₁ ℓ), e ∈ M ∧
      ∃ x y z : HVertex V₀ V₁ L₀ L₁ ℓ, IsHEdge Ψ c ℓ x y z ∧ e = {x, y, z} ∧
        x.2.1 = p.1 ∧ z.2.1 = p.2 := by
    intro p hp
    have hnm : ¬ NoMonoOver Ψ c ℓ f p.1 p.2 := (Finset.mem_filter.1 hp).2
    unfold NoMonoOver at hnm
    push_neg at hnm
    obtain ⟨x, y, z, hE, hx, hz, hmono⟩ := hnm
    refine ⟨{x, y, z}, ?_, x, y, z, hE, rfl, hx, hz⟩
    exact Finset.mem_filter.2 ⟨mem_hEdges.2 ⟨x, y, z, hE, rfl⟩, hmono⟩
  choose! g hgM hgdec using hex
  refine Finset.card_le_card_of_injOn g (fun p hp => hgM p hp) ?_
  intro p hp p' hp' hgg
  obtain ⟨x, y, z, hE, heq, hx, hz⟩ := hgdec p hp
  obtain ⟨x', y', z', hE', heq', hx', hz'⟩ := hgdec p' hp'
  have hsets : ({x, y, z} : Finset (HVertex V₀ V₁ L₀ L₁ ℓ)) = {x', y', z'} := by
    rw [← heq, ← heq', hgg]
  obtain ⟨h1, h2⟩ := isHEdge_pair_unique hE hE' hsets
  exact Prod.ext (by rw [← hx, ← hx', h1]) (by rw [← hz, ← hz', h2])

/-- **Step 6 of the proof of Theorem 3.1, Equation (A.4).**  Discarding from the good pairs those
that carry a monochromatic hyperedge costs at most `|ℰ_{i,j}|/(4c²)`. -/
theorem card_stepSix_ge (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c u ℓ i j : ℕ) (hc : 0 < c)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u))
    (hL₀ : Fintype.card L₀ = 7 ^ u) (hL₁ : Fintype.card L₁ = 2 ^ u)
    (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ ℓ)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : StepSixEpsilonBound c u ℓ ε)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c)
    (hf : monochromaticFraction (hypergraph Ψ c ℓ) f ≤ ε)
    (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (hgood : ((layerEdgeFinset Ψ ℓ i j).card : ℝ) / (2 * (c : ℝ) ^ 2)
      ≤ ((goodPairs Ψ c ℓ i j col γ).card : ℝ)) :
    ((layerEdgeFinset Ψ ℓ i j).card : ℝ) / (4 * (c : ℝ) ^ 2)
      ≤ ((starPairs Ψ c ℓ i j f col γ).card : ℝ) := by
  classical
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  set E : ℝ := ((layerEdgeFinset Ψ ℓ i j).card : ℝ) with hE
  have hEnn : (0 : ℝ) ≤ E := by rw [hE]; positivity
  set Bad := (goodPairs Ψ c ℓ i j col γ).filter (fun p => ¬ NoMonoOver Ψ c ℓ f p.1 p.2) with hBad
  -- the good pairs split into the starred ones and the discarded ones
  have hcover : goodPairs Ψ c ℓ i j col γ ⊆ starPairs Ψ c ℓ i j f col γ ∪ Bad := by
    intro p hp
    by_cases hnm : NoMonoOver Ψ c ℓ f p.1 p.2
    · refine Finset.mem_union_left _ ?_
      unfold starPairs
      exact Finset.mem_filter.2 ⟨hp, hnm⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, hnm⟩)
  have hGcard : ((goodPairs Ψ c ℓ i j col γ).card : ℝ)
      ≤ ((starPairs Ψ c ℓ i j f col γ).card : ℝ) + (Bad.card : ℝ) := by
    have := le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    exact_mod_cast this
  -- the discarded pairs are at most the monochromatic hyperedges
  have hbad : (Bad.card : ℝ) ≤ E / (4 * (c : ℝ) ^ 2) := by
    have h1 : (Bad.card : ℝ) ≤ (((hEdges Ψ c ℓ).filter (IsMonochromatic f)).card : ℝ) := by
      exact_mod_cast card_badPairs_le_card_mono Ψ c ℓ i j f col γ
    have h2 : (((hEdges Ψ c ℓ).filter (IsMonochromatic f)).card : ℝ)
        ≤ ε * ((hEdges Ψ c ℓ).card : ℝ) := by
      rcases Nat.eq_zero_or_pos (hEdges Ψ c ℓ).card with h | h
      · have hz : ((hEdges Ψ c ℓ).filter (IsMonochromatic f)).card = 0 := by
          have := Finset.card_le_card (Finset.filter_subset (IsMonochromatic f) (hEdges Ψ c ℓ))
          omega
        rw [hz, h]
        norm_num
      · have hpos : (0 : ℝ) < ((hEdges Ψ c ℓ).card : ℝ) := by exact_mod_cast h
        rw [monochromaticFraction_hEdges, div_le_iff₀ hpos] at hf
        exact hf
    have h3 : ((hEdges Ψ c ℓ).card : ℝ)
        ≤ 3 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 *
          (Fintype.card V₀ : ℝ) ^ (ℓ - 1) := card_hEdges_le Ψ c u ℓ hbi hL₀ hL₁
    have h4 : (3 / 5 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1) ≤ E := by
      rw [hE, card_layerEdgeFinset]
      exact card_layerEdges_ge Ψ u ℓ i j hbi hij hi hj
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ (u * (ℓ - 1)) := by positivity
    have key : (3 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1)
        ≤ (5 : ℝ) ^ (u * (ℓ - 1)) * E := by
      have heq : (3 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1)
          = (5 : ℝ) ^ (u * (ℓ - 1)) *
            ((3 / 5 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1)) := by
        rw [div_pow]
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left h4 h5pos.le
    have hchain : ε * (3 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 *
          (Fintype.card V₀ : ℝ) ^ (ℓ - 1)) ≤ (1 / (4 * (c : ℝ) ^ 2)) * E := by
      have hfac : (0 : ℝ) ≤ ε * ((8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2) := by positivity
      have e1 : ε * (3 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 *
            (Fintype.card V₀ : ℝ) ^ (ℓ - 1))
          = (ε * ((8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2)) *
            ((3 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1)) := by ring
      have e2 := mul_le_mul_of_nonneg_left key hfac
      have e3 : (ε * ((8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2)) *
            ((5 : ℝ) ^ (u * (ℓ - 1)) * E)
          = (ε * (5 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2)) * E := by
        ring
      have e4 := mul_le_mul_of_nonneg_right hε hEnn
      rw [e1]
      calc (ε * ((8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2)) *
            ((3 : ℝ) ^ (u * (ℓ - 1)) * (Fintype.card V₀ : ℝ) ^ (ℓ - 1))
          ≤ (ε * ((8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2)) *
            ((5 : ℝ) ^ (u * (ℓ - 1)) * E) := e2
        _ = (ε * (5 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2)) * E := e3
        _ ≤ (1 / (4 * (c : ℝ) ^ 2)) * E := e4
    have h6 : ε * ((hEdges Ψ c ℓ).card : ℝ)
        ≤ ε * (3 ^ (u * (ℓ - 1)) * (8 : ℝ) ^ (7 ^ (u * (ℓ - 1))) * (ℓ : ℝ) ^ 2 *
          (Fintype.card V₀ : ℝ) ^ (ℓ - 1)) := mul_le_mul_of_nonneg_left h3 hε0
    have hfinal : (1 / (4 * (c : ℝ) ^ 2)) * E = E / (4 * (c : ℝ) ^ 2) := by ring
    linarith
  have hsub : E / (2 * (c : ℝ) ^ 2) - E / (4 * (c : ℝ) ^ 2) = E / (4 * (c : ℝ) ^ 2) := by
    field_simp
    ring
  linarith

/-! ### Step 7 -/

omit [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁] in
/-- **Step 1.**  `π_{(v,v')}` maps the layer-`i` alphabet into the layer-`j` alphabet. -/
theorem inLayer_layerProj {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {ℓ i j : ℕ} (hij : i ≤ j)
    {v v' : Vec V₀ V₁ ℓ} (h : LayerEdge Ψ ℓ i j v v')
    {σ : LabelVec L₀ L₁ ℓ} (hσ : InLayer ℓ i σ) :
    InLayer ℓ j (layerProj Ψ ℓ i j v v' σ) := by
  obtain ⟨hv, hv', hagree, hwin⟩ := h
  intro s
  by_cases hc : i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j
  · obtain ⟨hc1, hc2⟩ := hc
    have hl : (v s).isLeft = true := by
      have h1 := hv s; rwa [if_neg (by omega)] at h1
    have hr : (v' s).isRight = true := by
      have h1 := hv' s; rwa [if_pos hc2] at h1
    have hsl : (σ s).isLeft = true := by
      have h1 := hσ s; rwa [if_neg (by omega)] at h1
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hl
    obtain ⟨b, hb⟩ := Sum.isRight_iff.1 hr
    obtain ⟨α, hα⟩ := Sum.isLeft_iff.1 hsl
    rw [if_pos hc2]
    simp [layerProj, hc1, hc2, ha, hb, hα]
  · rcases Nat.lt_or_ge ((s : ℕ) + 1) i with h1 | h1
    · rw [if_pos (by omega : (s : ℕ) + 1 < j)]
      have h2 := hσ s
      rw [if_pos h1] at h2
      simpa [layerProj, show ¬(i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j) from hc] using h2
    · rw [if_neg (by omega : ¬((s : ℕ) + 1 < j))]
      have h2 := hσ s
      rw [if_neg (by omega)] at h2
      simpa [layerProj, show ¬(i ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < j) from hc] using h2

open Classical in
/-- **Step 7, the key consequence of `ℰ*`.**  Let `(v, v')` be a pair of `ℰ*` — both endpoints
carry the leading colour `γ` and no hyperedge over the pair is monochromatic — and let `S` be an
`r_j`-subset of `R_j` on which `f(v', ·)` takes the value `γ`.  Then `S` cannot contain
`B(v, v') = π_{(v,v')}(B(v))`: if it did, `{(v,S₁),(v,S₂),(v',S)}` would be a monochromatic
hyperedge of `H`. -/
theorem not_forall_mem_of_star {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ : ℕ}
    {a b : Fin ℓ} (hab : (a : ℕ) < (b : ℕ))
    {v v' : Vec V₀ V₁ ℓ} {f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c} {γ : Fin c}
    (hLE : LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) v v')
    (hnm : NoMonoOver Ψ c ℓ f v v')
    {S₁ S₂ : Finset (LabelVec L₀ L₁ ℓ)}
    (hS₁ : IsHVertex c ℓ (a, v, S₁)) (hS₂ : IsHVertex c ℓ (a, v, S₂))
    (hdisj : Disjoint S₁ S₂) (hne : S₁ ≠ S₂)
    (hf₁ : f (a, v, S₁) = γ) (hf₂ : f (a, v, S₂) = γ)
    {S : Finset (LabelVec L₀ L₁ ℓ)} (hS : IsHVertex c ℓ (b, v', S)) (hfS : f (b, v', S) = γ) :
    ¬ ∀ σ ∈ layerLabels L₀ L₁ ℓ ((a : ℕ) + 1) \ (S₁ ∪ S₂),
        layerProj Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) v v' σ ∈ S := by
  intro hcon
  refine hnm (a, v, S₁) (a, v, S₂) (b, v', S) ?_ rfl rfl ?_
  · refine ⟨hS₁, hS₂, hS, rfl, hab, rfl, hLE, hdisj, hne, ?_⟩
    intro σ hσ hσ₁ hσ₂
    refine hcon σ ?_
    rw [Finset.mem_sdiff]
    exact ⟨hσ, fun hmem => (Finset.mem_union.1 hmem).elim hσ₁ hσ₂⟩
  · intro p hp q hq
    have hval : ∀ w ∈ ({(a, v, S₁), (a, v, S₂), (b, v', S)} :
        Finset (HVertex V₀ V₁ L₀ L₁ ℓ)), f w = γ := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hf₁
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hf₂
        · rw [Finset.mem_singleton.1 hw]; exact hfS
    rw [hval p hp, hval q hq]

open Classical in
/-- **Step 7.**  `N*(v')`: the layer-`i` partners of `v'` in `ℰ*`. -/
def starNbhd (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (v' : Vec V₀ V₁ ℓ) : Finset (Vec V₀ V₁ ℓ) :=
  Finset.univ.filter fun v => (v, v') ∈ starPairs Ψ c ℓ i j f col γ

/-- **Step 7.**  `B(v, v') = π_{(v,v')}(B(v))`. -/
def projB (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ)
    (Bs : Vec V₀ V₁ ℓ → Finset (LabelVec L₀ L₁ ℓ)) (v v' : Vec V₀ V₁ ℓ) :
    Finset (LabelVec L₀ L₁ ℓ) :=
  (Bs v).image (layerProj Ψ ℓ i j v v')

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Step 7, the decoded label of a layer-`j` vertex.**  For `v'` carrying the leading colour,
Lemma A.3 applied to the family `{B(v, v') : v ∈ N*(v')}` produces a label of `R_j` lying in an
`η`-fraction of them.  The hypothesis of Lemma A.3 is supplied by `not_forall_mem_of_star`: the
`|R_j|^{-(c+1)}` fraction of `r_j`-subsets `S` with `f(v', S) = γ` contain none of the
`B(v, v')`. -/
theorem exists_decoding_label {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ : ℕ} (hc : 0 < c)
    {a b : Fin ℓ} (hab : (a : ℕ) < (b : ℕ))
    (hRj : 6 * c ≤ (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
    {f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c} {col : Vec V₀ V₁ ℓ → Fin c}
    {Bs : Vec V₀ V₁ ℓ → Finset (LabelVec L₀ L₁ ℓ)} {γ : Fin c}
    (hdata : ∀ (d : Fin ℓ) (w : Vec V₀ V₁ ℓ), InLayer ℓ ((d : ℕ) + 1) w →
        ((((layerLabels L₀ L₁ ℓ ((d : ℕ) + 1)).card : ℝ) ^ (c + 1))⁻¹ ≤
            finsetFraction (layerLabels L₀ L₁ ℓ ((d : ℕ) + 1)) (rAt L₀ L₁ c ℓ ((d : ℕ) + 1))
              (fun S => f (d, w, S) = col w))
          ∧ Bs w ⊆ layerLabels L₀ L₁ ℓ ((d : ℕ) + 1)
          ∧ (Bs w).card ≤ c
          ∧ ∃ S₁ S₂ : Finset (LabelVec L₀ L₁ ℓ),
              IsHVertex c ℓ (d, w, S₁) ∧ IsHVertex c ℓ (d, w, S₂) ∧
              Disjoint S₁ S₂ ∧ S₁ ≠ S₂ ∧ f (d, w, S₁) = col w ∧ f (d, w, S₂) = col w ∧
              Bs w = layerLabels L₀ L₁ ℓ ((d : ℕ) + 1) \ (S₁ ∪ S₂))
    (v' : Vec V₀ V₁ ℓ) (hv' : InLayer ℓ ((b : ℕ) + 1) v') (hcol : col v' = γ)
    (hNne : (starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').Nonempty) :
    ∃ α ∈ layerLabels L₀ L₁ ℓ ((b : ℕ) + 1),
      etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
          * ((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card : ℝ)
        ≤ (((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
            (fun v => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs v v')).card : ℝ) := by
  classical
  have hm : 0 < (starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card :=
    Finset.card_pos.2 hNne
  -- every member of `N*(v')` really is a starred partner
  have hstar : ∀ v ∈ starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v',
      LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) v v' ∧ col v = γ ∧
        NoMonoOver Ψ c ℓ f v v' := by
    intro v hv
    have h1 : (v, v') ∈ starPairs Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ :=
      (Finset.mem_filter.1 hv).2
    unfold starPairs goodPairs layerEdgeFinset at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact ⟨h1.1.1, h1.1.2.1, h1.2⟩
  -- the family of Lemma A.3, indexed by `Fin |N*(v')|`
  obtain ⟨enum, henum⟩ : ∃ enum : Fin (starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card
      → Vec V₀ V₁ ℓ, enum = fun k =>
      ((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').equivFin.symm k : Vec V₀ V₁ ℓ) :=
    ⟨_, rfl⟩
  have henumMem : ∀ k, enum k ∈ starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v' := by
    intro k; rw [henum]; exact ((starNbhd _ _ _ _ _ _ _ _ _).equivFin.symm k).2
  have hBW : ∀ k, projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs (enum k) v'
      ⊆ layerLabels L₀ L₁ ℓ ((b : ℕ) + 1) := by
    intro k
    obtain ⟨hLE, -, -⟩ := hstar _ (henumMem k)
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
    have hσlab : σ ∈ layerLabels L₀ L₁ ℓ ((a : ℕ) + 1) := (hdata a (enum k) hLE.1).2.1 hσ
    simp only [layerLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hσlab ⊢
    exact inLayer_layerProj (by omega) hLE hσlab
  have hBc : ∀ k, (projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs (enum k) v').card ≤ c := by
    intro k
    obtain ⟨hLE, -, -⟩ := hstar _ (henumMem k)
    exact le_trans Finset.card_image_le (hdata a (enum k) hLE.1).2.2.1
  -- the hypothesis of Lemma A.3
  have hfrac : (((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card : ℝ) ^ (c + 1))⁻¹ ≤
      finsetFraction (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)) (rAt L₀ L₁ c ℓ ((b : ℕ) + 1))
        (fun S => ∀ k, ¬ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs (enum k) v' ⊆ S) := by
    have hbase : (((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card : ℝ) ^ (c + 1))⁻¹ ≤
        finsetFraction (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)) (rAt L₀ L₁ c ℓ ((b : ℕ) + 1))
          (fun S => f (b, v', S) = γ) := by
      have h := (hdata b v' hv').1
      rw [hcol] at h
      exact h
    refine le_trans hbase (finsetFraction_mono _ _ ?_)
    · intro S hS hfS k hsub
      obtain ⟨hSW, hScard⟩ := Finset.mem_powersetCard.1 hS
      obtain ⟨hLE, hcv, hnm⟩ := hstar _ (henumMem k)
      obtain ⟨-, -, -, S₁, S₂, hS₁, hS₂, hdisj, hne, hf₁, hf₂, hBeq⟩ := hdata a (enum k) hLE.1
      refine not_forall_mem_of_star hab hLE hnm hS₁ hS₂ hdisj hne
        (by rw [hf₁, hcv]) (by rw [hf₂, hcv]) ⟨hv', hSW, hScard⟩ hfS ?_
      intro σ hσ
      refine hsub (Finset.mem_image.2 ⟨σ, ?_, rfl⟩)
      rw [hBeq]
      exact hσ
  -- the arithmetic hypotheses of Lemma A.3
  have hrdef : rAt L₀ L₁ c ℓ ((b : ℕ) + 1)
      = ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card - c + 1) / 2 := rfl
  have hnat1 : 2 * (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card
      ≤ 6 * rAt L₀ L₁ c ℓ ((b : ℕ) + 1) := by rw [hrdef]; omega
  have hnat2 : 6 * rAt L₀ L₁ c ℓ ((b : ℕ) + 1)
      ≤ 4 * (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card := by rw [hrdef]; omega
  have hr₁ : ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card : ℝ) / 3
      ≤ (rAt L₀ L₁ c ℓ ((b : ℕ) + 1) : ℝ) := by
    have h : (2 * (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card : ℝ)
        ≤ 6 * (rAt L₀ L₁ c ℓ ((b : ℕ) + 1) : ℝ) := by exact_mod_cast hnat1
    linarith
  have hr₂ : (rAt L₀ L₁ c ℓ ((b : ℕ) + 1) : ℝ)
      ≤ 2 * ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card : ℝ) / 3 := by
    have h : (6 * rAt L₀ L₁ c ℓ ((b : ℕ) + 1) : ℝ)
        ≤ 4 * ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card : ℝ) := by exact_mod_cast hnat2
    linarith
  obtain ⟨α, hαW, hα⟩ := lemmaA3_finset (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)) hc hm hRj hr₁ hr₂
    (fun k => projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs (enum k) v') hBW hBc hfrac
  refine ⟨α, hαW, ?_⟩
  -- translate the hitting fraction back to a count over `N*(v')`
  have hcount : (Finset.univ.filter fun k => α ∈
        projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs (enum k) v').card
      = ((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
          (fun v => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs v v')).card := by
    refine Finset.card_bij (fun k _ => enum k) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.2 ⟨henumMem k, (Finset.mem_filter.1 hk).2⟩
    · intro k hk k' hk' hkk'
      rw [henum] at hkk'
      have := Subtype.ext hkk'
      simpa using congrArg (starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').equivFin this
    · intro w hw
      obtain ⟨hwN, hwα⟩ := Finset.mem_filter.1 hw
      refine ⟨(starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').equivFin ⟨w, hwN⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [henum]
        simpa using hwα
      · rw [henum]
        simp
  unfold hitFraction at hα
  rw [hcount] at hα
  rw [etaA3]
  have hmR : (0 : ℝ) < ((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card : ℝ) := by
    exact_mod_cast hm
  rw [le_div_iff₀ hmR] at hα
  exact hα

open Classical in
/-- **Step 7.**  The fibre of `ℰ*` over a layer-`j` vertex. -/
def starFibre (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (v' : Vec V₀ V₁ ℓ) : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :=
  (starPairs Ψ c ℓ i j f col γ).filter fun p => p.2 = v'

open Classical in
/-- **Step 7.**  The fibre of `ℰ*` over a layer-`i` vertex. -/
def starCofibre (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (v : Vec V₀ V₁ ℓ) : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :=
  (starPairs Ψ c ℓ i j f col γ).filter fun p => p.1 = v

/-- `N*(v')` and the fibre of `ℰ*` over `v'` have the same size, compatibly with any predicate on
the layer-`i` endpoint. -/
theorem card_starNbhd_filter (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (v' : Vec V₀ V₁ ℓ) (P : Vec V₀ V₁ ℓ → Prop) [DecidablePred P] :
    ((starNbhd Ψ c ℓ i j f col γ v').filter P).card
      = ((starFibre Ψ c ℓ i j f col γ v').filter (fun p => P p.1)).card := by
  classical
  refine Finset.card_bij (fun v _ => (v, v')) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv1).2, rfl⟩, hv2⟩
  · intro v hv w hw hvw
    exact (Prod.mk.injEq _ _ _ _ ▸ hvw).1
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_filter.1 hp1
    refine ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hp2⟩, ?_⟩
    · rw [← hp4]; exact hp3
    · rw [← hp4]

/-- `N*(v')` and the fibre of `ℰ*` over `v'` have the same size. -/
theorem card_starNbhd (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (v' : Vec V₀ V₁ ℓ) :
    (starNbhd Ψ c ℓ i j f col γ v').card = (starFibre Ψ c ℓ i j f col γ v').card := by
  classical
  refine Finset.card_bij (fun v _ => (v, v')) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, rfl⟩
  · intro v hv w hw hvw
    exact (Prod.mk.injEq _ _ _ _ ▸ hvw).1
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    refine ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← hp2]; exact hp1
    · rw [← hp2]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Step 7, the greedy inner assignment.**  Suppose that for every layer-`j` vertex `v'` the
decoded label `Ã_j(v')` lies in `B(v, v')` for at least an `η` fraction of the pairs `(v, v')` of
`ℰ*`.  Choosing, for each `v`, the element of `B(v)` that satisfies the most pairs of `ℰ*` at `v`
gives layer assignments satisfying at least an `η/c` fraction of `ℰ*`.

The paper draws `Ãᵢ(v)` uniformly from `B(v)` and averages; the greedy choice avoids the product
probability space `∏_v B(v)` entirely, because the objective is a sum of terms each depending on a
single `v`.  `|B(v)| ≤ c` is what turns "the best is at least the average" into the factor
`1/c`. -/
theorem exists_inner_assignment {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} {c ℓ i j : ℕ} (hc : 0 < c)
    {f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c} {col : Vec V₀ V₁ ℓ → Fin c}
    {Bs : Vec V₀ V₁ ℓ → Finset (LabelVec L₀ L₁ ℓ)} {γ : Fin c}
    (hBc : ∀ v, (starCofibre Ψ c ℓ i j f col γ v).Nonempty → (Bs v).card ≤ c)
    (Aj Ai₀ : Vec V₀ V₁ ℓ → LabelVec L₀ L₁ ℓ) (η : ℝ)
    (hAj : ∀ v' : Vec V₀ V₁ ℓ, η * ((starFibre Ψ c ℓ i j f col γ v').card : ℝ)
        ≤ (((starFibre Ψ c ℓ i j f col γ v').filter
            (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card : ℝ)) :
    ∃ Ai : Vec V₀ V₁ ℓ → LabelVec L₀ L₁ ℓ,
      (∀ v, Ai v ∈ Bs v ∨ Ai v = Ai₀ v) ∧
      η / c * ((starPairs Ψ c ℓ i j f col γ).card : ℝ)
        ≤ (((starPairs Ψ c ℓ i j f col γ).filter
            (fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai p.1) = Aj p.2)).card : ℝ) := by
  classical
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  -- Step A: sum the hypothesis over the layer-`j` vertices
  have hfibSum : ∀ (R : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ → Prop) [DecidablePred R],
      ∑ v' : Vec V₀ V₁ ℓ, ((starFibre Ψ c ℓ i j f col γ v').filter R).card
        = ((starPairs Ψ c ℓ i j f col γ).filter R).card := by
    intro R _
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ => p.2)
      (s := (starPairs Ψ c ℓ i j f col γ).filter R)
      (t := (Finset.univ : Finset (Vec V₀ V₁ ℓ))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    congr 1
    unfold starFibre
    ext p
    simp only [Finset.mem_filter]
    tauto
  have hstepA : η * ((starPairs Ψ c ℓ i j f col γ).card : ℝ)
      ≤ (((starPairs Ψ c ℓ i j f col γ).filter
          (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card : ℝ) := by
    have hid : ∀ S : Finset (Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ), S.filter (fun _ => True) = S := by
      intro S; ext p; simp
    have h1 : ∑ v' : Vec V₀ V₁ ℓ, ((starFibre Ψ c ℓ i j f col γ v').card : ℝ)
        = ((starPairs Ψ c ℓ i j f col γ).card : ℝ) := by
      have h0 := hfibSum (fun _ => True)
      simp only [hid] at h0
      rw [← Nat.cast_sum, h0]
    have h2 : ∑ v' : Vec V₀ V₁ ℓ, (((starFibre Ψ c ℓ i j f col γ v').filter
          (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card : ℝ)
        = (((starPairs Ψ c ℓ i j f col γ).filter
            (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card : ℝ) := by
      rw [← Nat.cast_sum, hfibSum (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)]
    calc η * ((starPairs Ψ c ℓ i j f col γ).card : ℝ)
        = ∑ v' : Vec V₀ V₁ ℓ, η * ((starFibre Ψ c ℓ i j f col γ v').card : ℝ) := by
          rw [← Finset.mul_sum, h1]
      _ ≤ ∑ v' : Vec V₀ V₁ ℓ, (((starFibre Ψ c ℓ i j f col γ v').filter
            (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card : ℝ) :=
          Finset.sum_le_sum fun v' _ => hAj v'
      _ = _ := h2
  -- Step B: at each layer-`i` vertex, the best element of `B(v)` beats the average
  have hgreedy : ∀ v : Vec V₀ V₁ ℓ, ∃ σ : LabelVec L₀ L₁ ℓ, (σ ∈ Bs v ∨ σ = Ai₀ v) ∧
      ((starCofibre Ψ c ℓ i j f col γ v).filter
          (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card
        ≤ c * ((starCofibre Ψ c ℓ i j f col γ v).filter
          (fun p => layerProj Ψ ℓ i j p.1 p.2 σ = Aj p.2)).card := by
    intro v
    have hsub : (starCofibre Ψ c ℓ i j f col γ v).filter
          (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)
        ⊆ (Bs v).biUnion (fun σ => (starCofibre Ψ c ℓ i j f col γ v).filter
            (fun p => layerProj Ψ ℓ i j p.1 p.2 σ = Aj p.2)) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hv : p.1 = v := (Finset.mem_filter.1 hp1).2
      unfold projB at hp2
      obtain ⟨σ, hσ, hσ'⟩ := Finset.mem_image.1 hp2
      exact Finset.mem_biUnion.2 ⟨σ, by rw [← hv]; exact hσ,
        Finset.mem_filter.2 ⟨hp1, hσ'⟩⟩
    have hle1 : ((starCofibre Ψ c ℓ i j f col γ v).filter
          (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card
        ≤ ∑ σ ∈ Bs v, ((starCofibre Ψ c ℓ i j f col γ v).filter
            (fun p => layerProj Ψ ℓ i j p.1 p.2 σ = Aj p.2)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    rcases (starCofibre Ψ c ℓ i j f col γ v).eq_empty_or_nonempty with hCe | hCne
    · refine ⟨Ai₀ v, Or.inr rfl, ?_⟩
      rw [hCe]
      simp
    rcases (Bs v).eq_empty_or_nonempty with hBe | hBne
    · refine ⟨Ai₀ v, Or.inr rfl, ?_⟩
      rw [hBe, Finset.sum_empty] at hle1
      omega
    · obtain ⟨σ₀, hσ₀, hσ₀max⟩ := Finset.exists_max_image (Bs v)
        (fun σ => ((starCofibre Ψ c ℓ i j f col γ v).filter
          (fun p => layerProj Ψ ℓ i j p.1 p.2 σ = Aj p.2)).card) hBne
      refine ⟨σ₀, Or.inl hσ₀, le_trans hle1 ?_⟩
      calc ∑ σ ∈ Bs v, ((starCofibre Ψ c ℓ i j f col γ v).filter
              (fun p => layerProj Ψ ℓ i j p.1 p.2 σ = Aj p.2)).card
          ≤ ∑ _σ ∈ Bs v, ((starCofibre Ψ c ℓ i j f col γ v).filter
              (fun p => layerProj Ψ ℓ i j p.1 p.2 σ₀ = Aj p.2)).card :=
            Finset.sum_le_sum fun σ hσ => hσ₀max σ hσ
        _ = (Bs v).card * ((starCofibre Ψ c ℓ i j f col γ v).filter
              (fun p => layerProj Ψ ℓ i j p.1 p.2 σ₀ = Aj p.2)).card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ c * ((starCofibre Ψ c ℓ i j f col γ v).filter
              (fun p => layerProj Ψ ℓ i j p.1 p.2 σ₀ = Aj p.2)).card :=
            Nat.mul_le_mul_right _ (hBc v hCne)
  choose Ai hAimem hAile using hgreedy
  refine ⟨Ai, hAimem, ?_⟩
  -- Step C: sum the greedy bound over the layer-`i` vertices
  have hcofibSum : ∀ (R : Vec V₀ V₁ ℓ → Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ → Prop)
      [∀ v, DecidablePred (R v)] [DecidablePred (fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ => R p.1 p)],
      ∑ v : Vec V₀ V₁ ℓ, ((starCofibre Ψ c ℓ i j f col γ v).filter (R v)).card
        = ((starPairs Ψ c ℓ i j f col γ).filter (fun p => R p.1 p)).card := by
    intro R _ _
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ => p.1)
      (s := (starPairs Ψ c ℓ i j f col γ).filter (fun p => R p.1 p))
      (t := (Finset.univ : Finset (Vec V₀ V₁ ℓ))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    unfold starCofibre
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      subst hp2
      exact ⟨⟨hp1, hp3⟩, rfl⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      subst hp3
      exact ⟨⟨hp1, rfl⟩, hp2⟩
  have hA : ((starPairs Ψ c ℓ i j f col γ).filter
        (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card
      ≤ c * ((starPairs Ψ c ℓ i j f col γ).filter
        (fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai p.1) = Aj p.2)).card := by
    calc ((starPairs Ψ c ℓ i j f col γ).filter
            (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card
        = ∑ v : Vec V₀ V₁ ℓ, ((starCofibre Ψ c ℓ i j f col γ v).filter
            (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card :=
          (hcofibSum (fun _ p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).symm
      _ ≤ ∑ v : Vec V₀ V₁ ℓ, c * ((starCofibre Ψ c ℓ i j f col γ v).filter
            (fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai v) = Aj p.2)).card :=
          Finset.sum_le_sum fun v _ => hAile v
      _ = c * ∑ v : Vec V₀ V₁ ℓ, ((starCofibre Ψ c ℓ i j f col γ v).filter
            (fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai v) = Aj p.2)).card := by
          rw [Finset.mul_sum]
      _ = c * ((starPairs Ψ c ℓ i j f col γ).filter
            (fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai p.1) = Aj p.2)).card := by
          rw [hcofibSum (fun v p => layerProj Ψ ℓ i j p.1 p.2 (Ai v) = Aj p.2)]
  have hAR : (((starPairs Ψ c ℓ i j f col γ).filter
        (fun p => Aj p.2 ∈ projB Ψ ℓ i j Bs p.1 p.2)).card : ℝ)
      ≤ (c : ℝ) * (((starPairs Ψ c ℓ i j f col γ).filter
        (fun p => layerProj Ψ ℓ i j p.1 p.2 (Ai p.1) = Aj p.2)).card : ℝ) := by
    exact_mod_cast hA
  rw [div_mul_eq_mul_div, div_le_iff₀ hcR]
  linarith [hstepA, hAR]

open Classical in
/-- Membership in `ℰ*`, unfolded. -/
theorem mem_starPairs_iff (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c) (γ : Fin c)
    (p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :
    p ∈ starPairs Ψ c ℓ i j f col γ ↔
      LayerEdge Ψ ℓ i j p.1 p.2 ∧ col p.1 = γ ∧ col p.2 = γ ∧ NoMonoOver Ψ c ℓ f p.1 p.2 := by
  unfold starPairs goodPairs layerEdgeFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

open Classical in
/-- Membership in the set of satisfied pairs, unfolded. -/
theorem mem_satPairs_iff (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ i j : ℕ)
    (Ai Aj : Vec V₀ V₁ ℓ → LabelVec L₀ L₁ ℓ) (p : Vec V₀ V₁ ℓ × Vec V₀ V₁ ℓ) :
    p ∈ satPairs Ψ ℓ i j Ai Aj ↔
      p ∈ layerEdgeFinset Ψ ℓ i j ∧ layerProj Ψ ℓ i j p.1 p.2 (Ai p.1) = Aj p.2 := by
  unfold satPairs
  simp only [Finset.mem_filter]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Step 7 of the proof of Theorem 3.1, Equation (A.5).**  Decoding `Ã_j` from Lemma A.3
(`exists_decoding_label`) and `Ãᵢ` greedily from `B(v)` (`exists_inner_assignment`) gives layer
assignments satisfying at least an `η/(4c³)` fraction of `ℰ_{i,j}`.

`hLE : 0 < |ℰ_{i,j}|` is necessary, not cosmetic: on an empty `ℰ_{i,j}` the right-hand side is
`0/0 = 0` while `η/(4c³) > 0`.  `exists_two_layers_good` supplies it. -/
theorem exists_layer_assignments [Nonempty L₀] [Nonempty L₁]
    (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ i j : ℕ) (hc : 0 < c)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ ℓ)
    (hLE : 0 < (layerEdgeFinset Ψ ℓ i j).card)
    (hRj : 6 * c ≤ (layerLabels L₀ L₁ ℓ j).card)
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → Fin c) (col : Vec V₀ V₁ ℓ → Fin c)
    (Bs : Vec V₀ V₁ ℓ → Finset (LabelVec L₀ L₁ ℓ)) (γ : Fin c)
    (hdata : ∀ (d : Fin ℓ) (w : Vec V₀ V₁ ℓ), InLayer ℓ ((d : ℕ) + 1) w →
        ((((layerLabels L₀ L₁ ℓ ((d : ℕ) + 1)).card : ℝ) ^ (c + 1))⁻¹ ≤
            finsetFraction (layerLabels L₀ L₁ ℓ ((d : ℕ) + 1)) (rAt L₀ L₁ c ℓ ((d : ℕ) + 1))
              (fun S => f (d, w, S) = col w))
          ∧ Bs w ⊆ layerLabels L₀ L₁ ℓ ((d : ℕ) + 1)
          ∧ (Bs w).card ≤ c
          ∧ ∃ S₁ S₂ : Finset (LabelVec L₀ L₁ ℓ),
              IsHVertex c ℓ (d, w, S₁) ∧ IsHVertex c ℓ (d, w, S₂) ∧
              Disjoint S₁ S₂ ∧ S₁ ≠ S₂ ∧ f (d, w, S₁) = col w ∧ f (d, w, S₂) = col w ∧
              Bs w = layerLabels L₀ L₁ ℓ ((d : ℕ) + 1) \ (S₁ ∪ S₂))
    (hstar : ((layerEdgeFinset Ψ ℓ i j).card : ℝ) / (4 * (c : ℝ) ^ 2)
      ≤ ((starPairs Ψ c ℓ i j f col γ).card : ℝ)) :
    ∃ Ai Aj : Vec V₀ V₁ ℓ → LabelVec L₀ L₁ ℓ,
      (∀ v, InLayer ℓ i v → InLayer ℓ i (Ai v)) ∧ (∀ v, InLayer ℓ j v → InLayer ℓ j (Aj v)) ∧
      etaA3 c ((layerLabels L₀ L₁ ℓ j).card) / (4 * (c : ℝ) ^ 3)
        ≤ ((satPairs Ψ ℓ i j Ai Aj).card : ℝ) / ((layerEdgeFinset Ψ ℓ i j).card : ℝ) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin ℓ, (a : ℕ) + 1 = i :=
    ⟨⟨i - 1, by omega⟩, by simp only [Fin.val_mk]; omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin ℓ, (b : ℕ) + 1 = j :=
    ⟨⟨j - 1, by omega⟩, by simp only [Fin.val_mk]; omega⟩
  subst ha
  subst hb
  have hab : (a : ℕ) < (b : ℕ) := by omega
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  -- `η` and its positivity
  have hNge : 2 ≤ (layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card := by omega
  have hlogpos : 0 < Real.log ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) :=
    Real.log_pos (by exact_mod_cast hNge)
  have hηpos : 0 < etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) := by
    rw [etaA3]
    have hden : (0 : ℝ) < (c : ℝ) * ((c : ℝ) + 1)
        * Real.log ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) := by positivity
    positivity
  -- base labels for the two layers
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : LabelVec L₀ L₁ ℓ, InLayer ℓ ((a : ℕ) + 1) σ :=
    ⟨fun s => if (s : ℕ) + 1 < (a : ℕ) + 1 then Sum.inr (Classical.arbitrary L₁)
      else Sum.inl (Classical.arbitrary L₀),
     fun s => by by_cases h : (s : ℕ) + 1 < (a : ℕ) + 1 <;> simp [h]⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ : LabelVec L₀ L₁ ℓ, InLayer ℓ ((b : ℕ) + 1) τ :=
    ⟨fun s => if (s : ℕ) + 1 < (b : ℕ) + 1 then Sum.inr (Classical.arbitrary L₁)
      else Sum.inl (Classical.arbitrary L₀),
     fun s => by by_cases h : (s : ℕ) + 1 < (b : ℕ) + 1 <;> simp [h]⟩
  -- the decoded layer-`j` assignment
  have hAjex : ∀ v' : Vec V₀ V₁ ℓ, ∃ α : LabelVec L₀ L₁ ℓ, InLayer ℓ ((b : ℕ) + 1) α ∧
      etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
          * ((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card : ℝ)
        ≤ (((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
            (fun p => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 p.2)).card : ℝ) := by
    intro v'
    by_cases hne : (starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hmem : (v, v') ∈ starPairs Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ :=
        (Finset.mem_filter.1 hv).2
      have hunpack : LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) v v' ∧ col v' = γ := by
        unfold starPairs goodPairs layerEdgeFinset at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨hmem.1.1, hmem.1.2.2⟩
      obtain ⟨α, hαW, hα⟩ := exists_decoding_label hc hab hRj hdata v' hunpack.1.2.1
        hunpack.2 ⟨v, hv⟩
      refine ⟨α, ?_, ?_⟩
      · simpa [layerLabels] using hαW
      · have hfil : (starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
              (fun p => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 v')
            = (starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
              (fun p => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 p.2) := by
          refine Finset.filter_congr fun p hp => ?_
          have hp2 : p.2 = v' := (Finset.mem_filter.1 hp).2
          rw [hp2]
        calc etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
              * ((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card : ℝ)
            = etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
              * ((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card : ℝ) := by
              rw [card_starNbhd]
          _ ≤ (((starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
                (fun v => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs v v')).card : ℝ) := hα
          _ = (((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
                (fun p => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 v')).card : ℝ) := by
              exact_mod_cast card_starNbhd_filter Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v'
                (fun v => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs v v')
          _ = (((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
                (fun p => α ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 p.2)).card : ℝ) := by
              rw [hfil]
    · have hempty : starNbhd Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v' = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 hne
      have h0 : (starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card = 0 := by
        rw [← card_starNbhd, hempty, Finset.card_empty]
      refine ⟨τ₀, hτ₀, ?_⟩
      rw [h0]
      simp
  choose Aj hAjlay hAjbound using hAjex
  have hAj : ∀ v' : Vec V₀ V₁ ℓ,
      etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)
          * ((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').card : ℝ)
        ≤ (((starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
            (fun p => Aj p.2 ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 p.2)).card : ℝ) := by
    intro v'
    have hfil : (starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
          (fun p => Aj v' ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 p.2)
        = (starFibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v').filter
          (fun p => Aj p.2 ∈ projB Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Bs p.1 p.2) := by
      refine Finset.filter_congr fun p hp => ?_
      have hp2 : p.2 = v' := (Finset.mem_filter.1 hp).2
      rw [hp2]
    rw [← hfil]
    exact hAjbound v'
  -- the greedy layer-`i` assignment
  have hBc : ∀ v, (starCofibre Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ v).Nonempty →
      (Bs v).card ≤ c := by
    intro v hv
    obtain ⟨p, hp⟩ := hv
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    have hLEp : LayerEdge Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) p.1 p.2 := by
      unfold starPairs goodPairs layerEdgeFinset at hp1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      exact hp1.1.1
    rw [← hp2]
    exact (hdata a p.1 hLEp.1).2.2.1
  obtain ⟨Ai, hAimem, hAibound⟩ := exists_inner_assignment hc hBc Aj (fun _ => σ₀)
    (etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card)) hAj
  refine ⟨Ai, Aj, ?_, fun v _ => hAjlay v, ?_⟩
  · intro v hv
    rcases hAimem v with hmem | heq
    · have := (hdata a v hv).2.1 hmem
      simpa [layerLabels] using this
    · rw [heq]; exact hσ₀
  -- the final arithmetic
  · have hsub : (starPairs Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ).filter
          (fun p => layerProj Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) p.1 p.2 (Ai p.1) = Aj p.2)
        ⊆ satPairs Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Ai Aj := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      refine (mem_satPairs_iff _ _ _ _ _ _ _).2 ⟨?_, hp2⟩
      rw [layerEdgeFinset_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((mem_starPairs_iff _ _ _ _ _ _ _ _ _).1 hp1).1
    have hsubR : (((starPairs Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ).filter
          (fun p => layerProj Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) p.1 p.2 (Ai p.1) = Aj p.2)).card : ℝ)
        ≤ ((satPairs Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) Ai Aj).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hLER : (0 : ℝ) < ((layerEdgeFinset Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1)).card : ℝ) := by
      exact_mod_cast hLE
    rw [le_div_iff₀ hLER]
    have hstep : etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) / c
          * (((layerEdgeFinset Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1)).card : ℝ) / (4 * (c : ℝ) ^ 2))
        ≤ etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) / c
          * ((starPairs Ψ c ℓ ((a : ℕ) + 1) ((b : ℕ) + 1) f col γ).card : ℝ) :=
      mul_le_mul_of_nonneg_left hstar (by positivity)
    have hid : etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) / c
          * (((layerEdgeFinset Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1)).card : ℝ) / (4 * (c : ℝ) ^ 2))
        = etaA3 c ((layerLabels L₀ L₁ ℓ ((b : ℕ) + 1)).card) / (4 * (c : ℝ) ^ 3)
          * ((layerEdgeFinset Ψ ℓ ((a : ℕ) + 1) ((b : ℕ) + 1)).card : ℝ) := by
      field_simp
    linarith [hstep, hAibound, hsubR, hid.ge, hid.le]

/-! ### Step 8 -/

open Classical in
/-- Counting a filtered product fibrewise over the first factor. -/
theorem card_filter_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    ((A ×ˢ B).filter fun p => R p.1 p.2).card = ∑ a ∈ A, (B.filter (R a)).card := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

open Classical in
/-- **Step 8, the resampling bijection.**  Replacing the critical coordinate of a chain by a
uniformly random edge of `Ψ`, and remembering the old value, is a bijection of
`chains × E` with itself that turns the event "`Q` holds of the resampled chain" into
"`Q` holds of the first factor".  This is the precise form of the paper's "if we first sample
`φ₀, φ₁` and then independently sample `(w, w') ∈ E`, then `(φ₀(w), φ₁(w'))` is uniform over
`ℰ_{i,j}`". -/
theorem card_resample (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (ℓ : ℕ) (s₀ : Fin (ℓ - 1))
    (Q : (Fin (ℓ - 1) → V₀ × V₁) → Prop) :
    (((Finset.univ.filter fun f : Fin (ℓ - 1) → V₀ × V₁ => ∀ s, f s ∈ Ψ.edges) ×ˢ Ψ.edges).filter
        fun p => Q (Function.update p.1 s₀ p.2)).card
      = (((Finset.univ.filter fun f : Fin (ℓ - 1) → V₀ × V₁ => ∀ s, f s ∈ Ψ.edges).filter Q) ×ˢ
          Ψ.edges).card := by
  classical
  refine Finset.card_bij (fun p _ => (Function.update p.1 s₀ p.2, p.1 s₀)) ?_ ?_ ?_
  · rintro ⟨f, x⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨⟨-, hf⟩, hx⟩, hQ⟩ := hp
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩, hQ⟩, hf s₀⟩
    intro s
    dsimp only
    by_cases hs : s = s₀
    · subst hs; rwa [Function.update_self]
    · rw [Function.update_of_ne hs]; exact hf s
  · rintro ⟨f, x⟩ hp ⟨f', x'⟩ hp' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hff : f = f' := by
      funext s
      by_cases hs : s = s₀
      · subst hs; exact h2
      · have h3 := congrFun h1 s
        rwa [Function.update_of_ne hs, Function.update_of_ne hs] at h3
    subst hff
    have hxx : x = x' := by
      have h3 := congrFun h1 s₀
      rwa [Function.update_self, Function.update_self] at h3
    subst hxx
    rfl
  · rintro ⟨g, y⟩ hq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
    obtain ⟨⟨⟨-, hg⟩, hQ⟩, hy⟩ := hq
    refine ⟨(Function.update g s₀ y, g s₀), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨⟨Finset.mem_univ _, ?_⟩, hg s₀⟩, ?_⟩
      · intro s
        dsimp only
        by_cases hs : s = s₀
        · subst hs; rwa [Function.update_self]
        · rw [Function.update_of_ne hs]; exact hg s
      · rwa [Function.update_idem, Function.update_eq_self]
    · simp [Function.update_idem, Function.update_eq_self]

set_option maxHeartbeats 1000000 in
/-- **Step 8 of the proof of Theorem 3.1.**  Averaging over the random pair of embeddings
`φ₀ : V₀ ↪ 𝒱ᵢ`, `φ₁ : V₁ ↪ 𝒱_j` turns layer assignments satisfying a `t` fraction of `ℰ_{i,j}`
into an assignment pair of `Ψ` of value at least `t`. -/
theorem exists_original_assignment [Nonempty L₀] [Nonempty L₁]
    (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) {d₀ d₁ : ℕ}
    (hbi : Ψ.IsBiregular d₀ d₁) (hedges : Ψ.edges.Nonempty)
    (ℓ i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ ℓ)
    (Ai Aj : Vec V₀ V₁ ℓ → LabelVec L₀ L₁ ℓ)
    (hAi : ∀ v, InLayer ℓ i v → InLayer ℓ i (Ai v))
    (hAj : ∀ v, InLayer ℓ j v → InLayer ℓ j (Aj v))
    (t : ℝ)
    (ht : t ≤ ((satPairs Ψ ℓ i j Ai Aj).card : ℝ) / ((layerEdgeFinset Ψ ℓ i j).card : ℝ)) :
    ∃ (A₀ : V₀ → L₀) (A₁ : V₁ → L₁), t ≤ Ψ.value A₀ A₁ := by
  classical
  obtain ⟨e₀, he₀⟩ := hedges
  have hd₀ : 0 < d₀ := by
    have h := hbi.1 e₀.1
    rw [← h]
    exact Finset.card_pos.2 ⟨e₀, Finset.mem_filter.2 ⟨he₀, rfl⟩⟩
  have hd₁ : 0 < d₁ := by
    have h := hbi.2 e₀.2
    rw [← h]
    exact Finset.card_pos.2 ⟨e₀, Finset.mem_filter.2 ⟨he₀, rfl⟩⟩
  have hEpos : 0 < Ψ.edges.card := Finset.card_pos.2 ⟨e₀, he₀⟩
  have hEposR : (0 : ℝ) < (Ψ.edges.card : ℝ) := by exact_mod_cast hEpos
  have hs₀lt : i - 1 < ℓ - 1 := by omega
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin (ℓ - 1), (s₀ : ℕ) + 1 = i :=
    ⟨⟨i - 1, hs₀lt⟩, by simp only [Fin.val_mk]; omega⟩
  obtain ⟨Ch, hCh⟩ : ∃ Ch : Finset (Fin (ℓ - 1) → V₀ × V₁),
      Ch = Finset.univ.filter fun f => ∀ s, f s ∈ Ψ.edges := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin (ℓ - 1) → V₀ × V₁) → Prop, Q = fun g =>
      layerProj Ψ ℓ i j (chainVertex ℓ i g) (chainVertex ℓ j g) (Ai (chainVertex ℓ i g))
        = Aj (chainVertex ℓ j g) := ⟨_, rfl⟩
  -- the resampling identity
  have hsum : ∑ f ∈ Ch, (Ψ.edges.filter (fun x => Q (Function.update f s₀ x))).card
      = (Ch.filter Q).card * Ψ.edges.card := by
    rw [← card_filter_product Ch Ψ.edges (fun f x => Q (Function.update f s₀ x)), hCh,
      card_resample Ψ ℓ s₀ Q, Finset.card_product]
  -- the two chain counts
  have hchQ : (Ch.filter Q).card
      = (satPairs Ψ ℓ i j Ai Aj).card * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)) := by
    have hcc := card_chains_with_pair Ψ hbi ℓ i j hi hij hj
      (fun v v' : Vec V₀ V₁ ℓ => layerProj Ψ ℓ i j v v' (Ai v) = Aj v')
    refine Eq.trans (congrArg Finset.card ?_) (hcc.trans ?_)
    · rw [hCh]
      ext g
      simp [hQ]
    · exact congrArg (fun n : ℕ => n * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)))
        (congrArg Finset.card (by unfold satPairs layerEdgeFinset; ext p; simp))
  have hchC : Ch.card = (layerEdgeFinset Ψ ℓ i j).card * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)) := by
    have hcc := card_chains_with_pair Ψ hbi ℓ i j hi hij hj (fun _ _ : Vec V₀ V₁ ℓ => True)
    refine Eq.trans (congrArg Finset.card ?_) (hcc.trans ?_)
    · rw [hCh]
      ext g
      simp
    · exact congrArg (fun n : ℕ => n * (d₁ ^ (i - 1) * d₀ ^ (ℓ - j)))
        (congrArg Finset.card (by unfold layerEdgeFinset; ext p; simp))
  have hChne : Ch.Nonempty := by
    refine ⟨fun _ => e₀, ?_⟩
    rw [hCh]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => he₀⟩
  have hKpos : 0 < d₁ ^ (i - 1) * d₀ ^ (ℓ - j) := by positivity
  have hKR : (0 : ℝ) < ((d₁ ^ (i - 1) * d₀ ^ (ℓ - j) : ℕ) : ℝ) := by exact_mod_cast hKpos
  have hLEpos : 0 < (layerEdgeFinset Ψ ℓ i j).card := by
    have hCpos : 0 < Ch.card := Finset.card_pos.2 hChne
    rw [hchC] at hCpos
    rcases Nat.eq_zero_or_pos (layerEdgeFinset Ψ ℓ i j).card with h | h
    · rw [h, zero_mul] at hCpos
      exact absurd hCpos (lt_irrefl 0)
    · exact h
  have hLER : (0 : ℝ) < ((layerEdgeFinset Ψ ℓ i j).card : ℝ) := by exact_mod_cast hLEpos
  -- the averaging step
  have htsat : t * ((layerEdgeFinset Ψ ℓ i j).card : ℝ) ≤ ((satPairs Ψ ℓ i j Ai Aj).card : ℝ) := by
    rw [le_div_iff₀ hLER] at ht
    exact ht
  have hsumR : ∑ _f ∈ Ch, (t * (Ψ.edges.card : ℝ))
      ≤ ∑ f ∈ Ch, ((Ψ.edges.filter (fun x => Q (Function.update f s₀ x))).card : ℝ) := by
    have hcast : ∑ f ∈ Ch, ((Ψ.edges.filter (fun x => Q (Function.update f s₀ x))).card : ℝ)
        = (((Ch.filter Q).card * Ψ.edges.card : ℕ) : ℝ) := by
      rw [← hsum]
      push_cast
      rfl
    rw [hcast, Finset.sum_const, nsmul_eq_mul, hchQ, hchC]
    push_cast
    have hKE : (0 : ℝ) ≤ ((d₁ : ℝ) ^ (i - 1) * (d₀ : ℝ) ^ (ℓ - j)) * (Ψ.edges.card : ℝ) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right htsat hKE]
  obtain ⟨f, hfCh, hfle⟩ := Finset.exists_le_of_sum_le hChne hsumR
  -- the deterministic embedding pair
  have hfchain : ∀ s, f s ∈ Ψ.edges := by
    rw [hCh] at hfCh
    exact (Finset.mem_filter.1 hfCh).2
  have hcvi : ∀ x : V₀ × V₁, chainVertex ℓ i (Function.update f s₀ x)
      = chainVertex ℓ i (Function.update f s₀ (x.1, e₀.2)) := by
    intro x
    funext s
    by_cases hs : s = s₀
    · rw [hs]
      simp [chainVertex, Function.update_self, show ¬((s₀ : ℕ) + 1 < i) by omega]
    · simp [chainVertex, Function.update_of_ne hs]
  have hcvj : ∀ x : V₀ × V₁, chainVertex ℓ j (Function.update f s₀ x)
      = chainVertex ℓ j (Function.update f s₀ (e₀.1, x.2)) := by
    intro x
    funext s
    by_cases hs : s = s₀
    · rw [hs]
      simp [chainVertex, Function.update_self, show (s₀ : ℕ) + 1 < j by omega]
    · simp [chainVertex, Function.update_of_ne hs]
  refine ⟨fun w => ((Ai (chainVertex ℓ i (Function.update f s₀ (w, e₀.2))) s₀).getLeft?).getD
      (Classical.arbitrary L₀),
    fun w' => ((Aj (chainVertex ℓ j (Function.update f s₀ (e₀.1, w'))) s₀).getRight?).getD
      (Classical.arbitrary L₁), ?_⟩
  -- the win event of the layered game implies the win event of `Ψ`
  have hkey : ∀ x ∈ Ψ.edges, Q (Function.update f s₀ x) →
      Ψ.proj x (((Ai (chainVertex ℓ i (Function.update f s₀ (x.1, e₀.2))) s₀).getLeft?).getD
          (Classical.arbitrary L₀))
        = ((Aj (chainVertex ℓ j (Function.update f s₀ (e₀.1, x.2))) s₀).getRight?).getD
          (Classical.arbitrary L₁) := by
    intro x hx hQx
    rw [hQ] at hQx
    have hvi : chainVertex ℓ i (Function.update f s₀ x) s₀ = Sum.inl x.1 := by
      simp [chainVertex, Function.update_self, show ¬((s₀ : ℕ) + 1 < i) by omega]
    have hvj : chainVertex ℓ j (Function.update f s₀ x) s₀ = Sum.inr x.2 := by
      simp [chainVertex, Function.update_self, show (s₀ : ℕ) + 1 < j by omega]
    obtain ⟨α, hα⟩ : ∃ α : L₀, Ai (chainVertex ℓ i (Function.update f s₀ x)) s₀ = Sum.inl α := by
      have h := hAi (chainVertex ℓ i (Function.update f s₀ x))
        (inLayer_chainVertex ℓ i _) s₀
      rw [if_neg (by omega : ¬((s₀ : ℕ) + 1 < i))] at h
      exact Sum.isLeft_iff.1 h
    obtain ⟨β, hβ⟩ : ∃ β : L₁, Aj (chainVertex ℓ j (Function.update f s₀ x)) s₀ = Sum.inr β := by
      have h := hAj (chainVertex ℓ j (Function.update f s₀ x))
        (inLayer_chainVertex ℓ j _) s₀
      rw [if_pos (by omega : (s₀ : ℕ) + 1 < j)] at h
      exact Sum.isRight_iff.1 h
    have hat := congrFun hQx s₀
    rw [layerProj] at hat
    simp only [if_pos (show i ≤ (s₀ : ℕ) + 1 ∧ (s₀ : ℕ) + 1 < j from ⟨by omega, by omega⟩),
      hvi, hvj, hα, hβ] at hat
    rw [← hcvi x, ← hcvj x, hα, hβ]
    simpa using hat
  -- and the counting
  have hsubset : Ψ.edges.filter (fun x => Q (Function.update f s₀ x)) ⊆
      Ψ.edges.filter fun x => Ψ.proj x
          (((Ai (chainVertex ℓ i (Function.update f s₀ (x.1, e₀.2))) s₀).getLeft?).getD
            (Classical.arbitrary L₀))
        = ((Aj (chainVertex ℓ j (Function.update f s₀ (e₀.1, x.2))) s₀).getRight?).getD
            (Classical.arbitrary L₁) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx1, hkey x hx1 hx2⟩
  have hcardle : ((Ψ.edges.filter (fun x => Q (Function.update f s₀ x))).card : ℝ)
      ≤ ((Ψ.edges.filter fun x => Ψ.proj x
          (((Ai (chainVertex ℓ i (Function.update f s₀ (x.1, e₀.2))) s₀).getLeft?).getD
            (Classical.arbitrary L₀))
        = ((Aj (chainVertex ℓ j (Function.update f s₀ (e₀.1, x.2))) s₀).getRight?).getD
            (Classical.arbitrary L₁)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  unfold ProjLabelCover.value
  rw [le_div_iff₀ hEposR]
  linarith [hfle, hcardle]

/-! ### The final arithmetic -/

/-- `96 c⁷ ≤ 2^{10c}` for every `c`; an arithmetic step of `inv_le_etaA3_div`. -/
theorem ninetysix_mul_pow_seven_le (c : ℕ) : 96 * c ^ 7 ≤ 2 ^ (10 * c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · norm_num
  · induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
        have h1 : (n + 1) ^ 7 ≤ 128 * n ^ 7 := by
          calc (n + 1) ^ 7 ≤ (2 * n) ^ 7 := Nat.pow_le_pow_left (by omega) 7
            _ = 128 * n ^ 7 := by ring
        have h2 : (128 : ℕ) ≤ 2 ^ 10 := by norm_num
        calc 96 * (n + 1) ^ 7 ≤ 96 * (128 * n ^ 7) := Nat.mul_le_mul_left _ h1
          _ = 128 * (96 * n ^ 7) := by ring
          _ ≤ 128 * 2 ^ (10 * n) := Nat.mul_le_mul_left _ ih
          _ ≤ 2 ^ 10 * 2 ^ (10 * n) := Nat.mul_le_mul_right _ h2
          _ = 2 ^ (10 * (n + 1)) := by rw [← pow_add]; ring_nf

theorem ninetysix_mul_pow_seven_mul_six_pow_le (c : ℕ) :
    96 * c ^ 7 * 6 ^ c ≤ 2 ^ (20 * c) := by
  have h6 : (6 : ℕ) ^ c ≤ 2 ^ (3 * c) := by
    calc (6 : ℕ) ^ c ≤ 8 ^ c := Nat.pow_le_pow_left (by norm_num) c
      _ = 2 ^ (3 * c) := by rw [pow_mul]; norm_num
  calc 96 * c ^ 7 * 6 ^ c ≤ 2 ^ (10 * c) * 2 ^ (3 * c) :=
        Nat.mul_le_mul (ninetysix_mul_pow_seven_le c) h6
    _ = 2 ^ (13 * c) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (20 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The last display of Appendix A.**  For `ℓ = 2c²`, `c, u ≥ 1` and `2 ≤ N ≤ 7^{u(ℓ-1)}`
(`N = |R_j|`), `η/(4c³) ≥ 6^{-c}/(4c⁴(c+1)(ℓ-1)u ln 7) ≥ 1/(2^{20c} u)`, where
`η = etaA3 c N`.  The theorem states the outer inequality `1/(2^{20c} u) ≤ η/(4c³)`. -/
theorem inv_le_etaA3_div (c u ℓ N : ℕ) (hc : 0 < c) (hu : 0 < u) (hℓ : ℓ = 2 * c ^ 2)
    (hN : 2 ≤ N) (hNle : N ≤ 7 ^ (u * (ℓ - 1))) :
    ((2 : ℝ) ^ (20 * c) * (u : ℝ))⁻¹ ≤ etaA3 c N / (4 * (c : ℝ) ^ 3) := by
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hcpos : (0 : ℝ) < (c : ℝ) := by linarith
  have hupos : (0 : ℝ) < (u : ℝ) := by linarith
  -- the logarithm bound
  have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hlog7 : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 7 by norm_num)
    linarith
  have hlogle : Real.log N ≤ 12 * (u : ℝ) * (c : ℝ) ^ 2 := by
    have h1 : Real.log N ≤ Real.log ((7 : ℝ) ^ (u * (ℓ - 1))) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast hNle
    rw [Real.log_pow] at h1
    have h2 : ((u * (ℓ - 1) : ℕ) : ℝ) ≤ 2 * (u : ℝ) * (c : ℝ) ^ 2 := by
      have hnat : u * (ℓ - 1) ≤ 2 * u * c ^ 2 := by
        subst hℓ
        have : 2 * c ^ 2 - 1 ≤ 2 * c ^ 2 := by omega
        calc u * (2 * c ^ 2 - 1) ≤ u * (2 * c ^ 2) := Nat.mul_le_mul_left _ this
          _ = 2 * u * c ^ 2 := by ring
      exact_mod_cast hnat
    have h3 : (0 : ℝ) ≤ ((u * (ℓ - 1) : ℕ) : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ Real.log 7 := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 7 by norm_num); linarith
    nlinarith [h1, h2, h3, h4, hlog7]
  -- the key natural-number inequality, in `ℝ`
  have hnatR : (96 : ℝ) * (c : ℝ) ^ 7 * (6 : ℝ) ^ c ≤ (2 : ℝ) ^ (20 * c) := by
    have := ninetysix_mul_pow_seven_mul_six_pow_le c
    exact_mod_cast this
  have hkey : ((6 : ℝ) ^ c) * (((c : ℝ) * ((c : ℝ) + 1) * Real.log N) * (4 * (c : ℝ) ^ 3))
      ≤ 2 ^ (20 * c) * (u : ℝ) := by
    have hfac : (0 : ℝ) ≤ (6 : ℝ) ^ c * ((c : ℝ) * ((c : ℝ) + 1) * (4 * (c : ℝ) ^ 3)) := by
      positivity
    have step1 : ((6 : ℝ) ^ c) * (((c : ℝ) * ((c : ℝ) + 1) * Real.log N) * (4 * (c : ℝ) ^ 3))
        ≤ ((6 : ℝ) ^ c) *
          (((c : ℝ) * ((c : ℝ) + 1) * (12 * (u : ℝ) * (c : ℝ) ^ 2)) * (4 * (c : ℝ) ^ 3)) := by
      nlinarith [hlogle, hfac]
    have step2 : ((6 : ℝ) ^ c) *
          (((c : ℝ) * ((c : ℝ) + 1) * (12 * (u : ℝ) * (c : ℝ) ^ 2)) * (4 * (c : ℝ) ^ 3))
        ≤ (u : ℝ) * (96 * (c : ℝ) ^ 7 * (6 : ℝ) ^ c) := by
      have hb : (c : ℝ) + 1 ≤ 2 * (c : ℝ) := by linarith
      have hmul : (0 : ℝ) ≤ 48 * (u : ℝ) * (6 : ℝ) ^ c * (c : ℝ) ^ 6 := by positivity
      have e1 : ((6 : ℝ) ^ c) *
            (((c : ℝ) * ((c : ℝ) + 1) * (12 * (u : ℝ) * (c : ℝ) ^ 2)) * (4 * (c : ℝ) ^ 3))
          = (48 * (u : ℝ) * (6 : ℝ) ^ c * (c : ℝ) ^ 6) * ((c : ℝ) + 1) := by ring
      have e2 : (u : ℝ) * (96 * (c : ℝ) ^ 7 * (6 : ℝ) ^ c)
          = (48 * (u : ℝ) * (6 : ℝ) ^ c * (c : ℝ) ^ 6) * (2 * (c : ℝ)) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hb hmul
    have step3 : (u : ℝ) * (96 * (c : ℝ) ^ 7 * (6 : ℝ) ^ c) ≤ (u : ℝ) * (2 : ℝ) ^ (20 * c) :=
      mul_le_mul_of_nonneg_left hnatR hupos.le
    calc ((6 : ℝ) ^ c) * (((c : ℝ) * ((c : ℝ) + 1) * Real.log N) * (4 * (c : ℝ) ^ 3))
        ≤ (u : ℝ) * (96 * (c : ℝ) ^ 7 * (6 : ℝ) ^ c) := le_trans step1 step2
      _ ≤ (u : ℝ) * (2 : ℝ) ^ (20 * c) := step3
      _ = 2 ^ (20 * c) * (u : ℝ) := by ring
  have hrw : etaA3 c N / (4 * (c : ℝ) ^ 3)
      = (((6 : ℝ) ^ c) * (((c : ℝ) * ((c : ℝ) + 1) * Real.log N) * (4 * (c : ℝ) ^ 3)))⁻¹ := by
    unfold etaA3
    rw [div_div, div_eq_mul_inv, ← mul_inv]
  rw [hrw]
  have hposd : (0 : ℝ) <
      ((6 : ℝ) ^ c) * (((c : ℝ) * ((c : ℝ) + 1) * Real.log N) * (4 * (c : ℝ) ^ 3)) := by
    have : (0 : ℝ) < (c : ℝ) * ((c : ℝ) + 1) * Real.log N := by positivity
    positivity
  exact inv_anti₀ hposd hkey

open Classical in
/-- **Step 2, nondegeneracy of `H`.**  A `Ψ` with an edge, together with layer alphabets large
enough at the first two layers, does produce a hyperedge of `H`: take `v` all-`V₀`, take `v'` the
same with the first coordinate switched along an edge of `Ψ`, split `R₁` into two disjoint
`r₁`-subsets, and complete the image of the `|R₁| - 2r₁` leftover labels to an `r₂`-subset of
`R₂`. -/
theorem hEdges_nonempty (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hedges : Ψ.edges.Nonempty)
    (h1 : 1 ≤ rAt L₀ L₁ c ℓ 1)
    (h2 : 2 * rAt L₀ L₁ c ℓ 1 ≤ (layerLabels L₀ L₁ ℓ 1).card)
    (h3 : (layerLabels L₀ L₁ ℓ 1).card - 2 * rAt L₀ L₁ c ℓ 1 ≤ rAt L₀ L₁ c ℓ 2)
    (h4 : rAt L₀ L₁ c ℓ 2 ≤ (layerLabels L₀ L₁ ℓ 2).card) :
    (hEdges Ψ c ℓ).Nonempty := by
  classical
  obtain ⟨e₀, he₀⟩ := hedges
  obtain ⟨v, hvdef⟩ : ∃ v : Vec V₀ V₁ ℓ, v = fun _ => Sum.inl e₀.1 := ⟨_, rfl⟩
  obtain ⟨v', hv'def⟩ : ∃ v' : Vec V₀ V₁ ℓ,
      v' = fun s : Fin (ℓ - 1) => if (s : ℕ) = 0 then Sum.inr e₀.2 else Sum.inl e₀.1 := ⟨_, rfl⟩
  have hvlay : InLayer ℓ 1 v := by
    intro s
    rw [if_neg (by omega : ¬((s : ℕ) + 1 < 1)), hvdef]
    simp
  have hv'lay : InLayer ℓ 2 v' := by
    intro s
    by_cases h : (s : ℕ) = 0
    · rw [if_pos (by omega : (s : ℕ) + 1 < 2), hv'def]
      simp [h]
    · rw [if_neg (by omega : ¬((s : ℕ) + 1 < 2)), hv'def]
      simp [h]
  have hLE : LayerEdge Ψ ℓ 1 2 v v' := by
    refine ⟨hvlay, hv'lay, ?_, ?_⟩
    · intro s hs
      have hs0 : (s : ℕ) ≠ 0 := by omega
      rw [hvdef, hv'def]
      simp [hs0]
    · intro s hs1 hs2 a b ha hb
      have hs0 : (s : ℕ) = 0 := by omega
      rw [hvdef] at ha
      rw [hv'def] at hb
      simp only [hs0, if_pos] at hb
      simp only [Sum.inl.injEq] at ha
      simp only [Sum.inr.injEq] at hb
      subst ha
      subst hb
      simpa using he₀
  -- two disjoint `r₁`-subsets of `R₁`
  obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq
    (show rAt L₀ L₁ c ℓ 1 ≤ (layerLabels L₀ L₁ ℓ 1).card by omega)
  have hsdiff : ((layerLabels L₀ L₁ ℓ 1) \ S₁).card = (layerLabels L₀ L₁ ℓ 1).card
      - rAt L₀ L₁ c ℓ 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hS₁sub, hS₁card]
  obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq
    (show rAt L₀ L₁ c ℓ 1 ≤ ((layerLabels L₀ L₁ ℓ 1) \ S₁).card by rw [hsdiff]; omega)
  have hS₂sub' : S₂ ⊆ layerLabels L₀ L₁ ℓ 1 := fun x hx =>
    (Finset.mem_sdiff.1 (hS₂sub hx)).1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_right]
    intro x hx
    exact (Finset.mem_sdiff.1 (hS₂sub hx)).2
  have hne : S₁ ≠ S₂ := by
    intro hcon
    rw [hcon, Finset.disjoint_self_iff_empty] at hdisj
    rw [hdisj] at hS₂card
    simp at hS₂card
    omega
  -- the leftover labels and their image in `R₂`
  have hWcard : ((layerLabels L₀ L₁ ℓ 1) \ (S₁ ∪ S₂)).card
      = (layerLabels L₀ L₁ ℓ 1).card - 2 * rAt L₀ L₁ c ℓ 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.union_subset hS₁sub hS₂sub'),
      Finset.card_union_of_disjoint hdisj, hS₁card, hS₂card]
    ring_nf
  have hTsub : ((layerLabels L₀ L₁ ℓ 1) \ (S₁ ∪ S₂)).image (layerProj Ψ ℓ 1 2 v v')
      ⊆ layerLabels L₀ L₁ ℓ 2 := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
    have hσlab : σ ∈ layerLabels L₀ L₁ ℓ 1 := (Finset.mem_sdiff.1 hσ).1
    simp only [layerLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hσlab ⊢
    exact inLayer_layerProj (by omega) hLE hσlab
  have hTcard : (((layerLabels L₀ L₁ ℓ 1) \ (S₁ ∪ S₂)).image
      (layerProj Ψ ℓ 1 2 v v')).card ≤ rAt L₀ L₁ c ℓ 2 :=
    le_trans Finset.card_image_le (by rw [hWcard]; exact h3)
  obtain ⟨S₃, hT3, hS₃sub, hS₃card⟩ := Finset.exists_subsuperset_card_eq hTsub hTcard h4
  -- the hyperedge
  have hz : (1 : ℕ) < ℓ := by omega
  have hz0 : (0 : ℕ) < ℓ := by omega
  refine ⟨{((⟨0, hz0⟩ : Fin ℓ), v, S₁), ((⟨0, hz0⟩ : Fin ℓ), v, S₂),
    ((⟨1, hz⟩ : Fin ℓ), v', S₃)}, ?_⟩
  refine mem_hEdges.2 ⟨_, _, _, ?_, rfl⟩
  refine ⟨⟨hvlay, hS₁sub, hS₁card⟩, ⟨hvlay, hS₂sub', hS₂card⟩,
    ⟨hv'lay, hS₃sub, hS₃card⟩, rfl, by norm_num, rfl, hLE, hdisj, hne, ?_⟩
  intro σ hσ hσ₁ hσ₂
  refine hT3 (Finset.mem_image.2 ⟨σ, Finset.mem_sdiff.2 ⟨hσ, ?_⟩, rfl⟩)
  intro hmem
  rcases Finset.mem_union.1 hmem with h | h
  · exact hσ₁ h
  · exact hσ₂ h

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Steps 4-8 in the degenerate one-colour case.**  With `c = 1` the colouring `f` is constant,
so *every* hyperedge of `H` is monochromatic and the hypothesis `hf` forces `H` to have no
hyperedge at all.  But `hEdges_nonempty` produces one (`ℓ = 2` layers, `|R₁| = 7^u`,
`|R₂| = 2^u`, `r₁ = ⌈(7^u-1)/2⌉ ≥ 3`, `r₂ = ⌈(2^u-1)/2⌉ ≥ 1`), so the hypotheses are
contradictory and Steps 4-8 hold vacuously at `c = 1`. -/
theorem steps4to8_one_color {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} (c u : ℕ) (hc : c = 1)
    (hu : 0 < u) (ε : ℝ)
    (hε : StepSixEpsilonBound c u (2 * c ^ 2) ε)
    (hedges : Ψ.edges.Nonempty)
    (hL₀ : Fintype.card L₀ = 7 ^ u) (hL₁ : Fintype.card L₁ = 2 ^ u)
    (f : HVertex V₀ V₁ L₀ L₁ (2 * c ^ 2) → Fin c)
    (hf : monochromaticFraction (hypergraph Ψ c (2 * c ^ 2)) f < ε) : False := by
  classical
  have hcs : c ^ 2 = 1 := by rw [hc]; norm_num
  have hℓ : 2 * c ^ 2 = 2 := by omega
  have h7 : 7 ≤ 7 ^ u := Nat.le_self_pow (by omega) 7
  have h2u : 2 ≤ 2 ^ u := Nat.le_self_pow (by omega) 2
  have hR1 : (layerLabels L₀ L₁ (2 * c ^ 2) 1).card = 7 ^ u := by
    rw [card_layerLabels (2 * c ^ 2) 1 (le_refl 1) (by omega), hL₀, hL₁,
      show 1 - 1 = 0 from rfl, show 2 * c ^ 2 - 1 = 1 from by omega]
    ring
  have hR2 : (layerLabels L₀ L₁ (2 * c ^ 2) 2).card = 2 ^ u := by
    rw [card_layerLabels (2 * c ^ 2) 2 (by omega) (by omega), hL₀, hL₁,
      show 2 - 1 = 1 from rfl, show 2 * c ^ 2 - 2 = 0 from by omega]
    ring
  have hr1 : rAt L₀ L₁ c (2 * c ^ 2) 1 = (7 ^ u - c + 1) / 2 := by
    simp only [rAt, rSize, hR1]
  have hr2 : rAt L₀ L₁ c (2 * c ^ 2) 2 = (2 ^ u - c + 1) / 2 := by
    simp only [rAt, rSize, hR2]
  obtain ⟨e, he⟩ := hEdges_nonempty Ψ c (2 * c ^ 2) (by omega) hedges
    (by rw [hr1]; omega) (by rw [hr1, hR1]; omega)
    (by rw [hr1, hr2, hR1]; omega) (by rw [hr2, hR2]; omega)
  have hcard : 0 < (hEdges Ψ c (2 * c ^ 2)).card := Finset.card_pos.2 ⟨e, he⟩
  have hcardR : ((hEdges Ψ c (2 * c ^ 2)).card : ℝ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    omega
  -- with one colour every hyperedge is monochromatic
  have hmono : monochromaticFraction (hypergraph Ψ c (2 * c ^ 2)) f = 1 := by
    rw [monochromaticFraction_hEdges]
    have hfil : (hEdges Ψ c (2 * c ^ 2)).filter (IsMonochromatic f)
        = hEdges Ψ c (2 * c ^ 2) := by
      refine Finset.filter_true_of_mem fun e' _ => ?_
      intro x _ y _
      have hx := (f x).isLt
      have hy := (f y).isLt
      exact Fin.ext (by omega)
    rw [hfil, div_self hcardR]
  rw [hmono] at hf
  -- and `1 < ε` contradicts the `ε` bound of Step 6
  have hℓR : ((2 * c ^ 2 : ℕ) : ℝ) = 2 := by rw [hℓ]; norm_num
  have h5 : (1 : ℝ) ≤ 5 ^ (u * (2 * c ^ 2 - 1)) := one_le_pow₀ (by norm_num)
  have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ (7 ^ (u * (2 * c ^ 2 - 1))) := one_le_pow₀ (by norm_num)
  have hfac : (1 : ℝ) ≤ 5 ^ (u * (2 * c ^ 2 - 1)) * (8 : ℝ) ^ (7 ^ (u * (2 * c ^ 2 - 1)))
      * ((2 * c ^ 2 : ℕ) : ℝ) ^ 2 := by
    rw [hℓR]
    nlinarith [h5, h8]
  have hquarter : (1 : ℝ) / (4 * (c : ℝ) ^ 2) = 1 / 4 := by
    rw [hc]; norm_num
  unfold StepSixEpsilonBound at hε
  rw [hquarter] at hε
  have hεpos : (0 : ℝ) < ε := lt_trans zero_lt_one hf
  have hstep : ε * 1 ≤ ε * (5 ^ (u * (2 * c ^ 2 - 1)) * (8 : ℝ) ^ (7 ^ (u * (2 * c ^ 2 - 1)))
      * ((2 * c ^ 2 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hfac hεpos.le
  linarith [hε, hstep, hf]

set_option maxHeartbeats 1000000 in
/-- **Steps 4-8 (soundness) of the proof of Theorem 3.1.**  If some `c`-colouring of `H` makes
fewer than an `ε` fraction of the hyperedges monochromatic, with `ε` as small as Step 6 demands,
then `Ψ` has an assignment satisfying at least a `1/(2^{20c} u)` fraction of its constraints,
which is `> 2^{-γu}` for `u ≥ 40 γ^{-2} c`, contradicting the No case of Theorem A.2.

The intermediate quantity is the paper's `η = 6^{-c} / (c(c+1) ln|R_j|)` (`etaA3`), and the chain
is Equation (A.5) `≥ η/(4c³)` followed by Step 8's averaging over the random embeddings
`φ₀, φ₁`.

The proof is assembled from the five steps, each a named lemma above:
`exists_stepFour_data` (Step 4, through the Kneser-graph result `drs05_lemma2_2`
([DRS05, Lemma 2.2])), `exists_two_layers_good` (Step 5, Equation (A.3)),
`card_stepSix_ge` (Step 6, Equation (A.4)), `exists_layer_assignments` (Step 7, Equation (A.5))
and `exists_original_assignment` (Step 8), closed off by `inv_le_etaA3_div`.
The degenerate `c = 1` case is handled by `steps4to8_one_color`, where the hypotheses are
contradictory (`hEdges_nonempty`).

**Nondegeneracy.**  `hedges : Ψ.edges.Nonempty` is not in the paper, and without it the statement
is *false*: if `Ψ.edges = ∅` then `(3^u, 5^u)`-biregularity forces `V₀` and `V₁` to be empty
(every vertex would need positive degree), hence `Vec V₀ V₁ (2c²)` is empty (`2c² - 1 ≥ 1`), hence
`HVertex` is empty and `hEdges Ψ c (2c²) = ∅`; so `monochromaticFraction = 0/0 = 0 < ε` holds for
any `ε > 0` while `Ψ.value A₀ A₁ = 0/0 = 0` for the unique pair of (empty) assignments, and the
conclusion `(2^{20c}u)⁻¹ ≤ 0` fails.  The paper tacitly assumes a nondegenerate instance. -/
theorem steps4to8_soundness {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} (c u : ℕ) (hc : 0 < c) (hu : 0 < u)
    (ε : ℝ) (hε : StepSixEpsilonBound c u (2 * c ^ 2) ε)
    (hedges : Ψ.edges.Nonempty)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u))
    (hL₀ : Fintype.card L₀ = 7 ^ u) (hL₁ : Fintype.card L₁ = 2 ^ u)
    (f : HVertex V₀ V₁ L₀ L₁ (2 * c ^ 2) → Fin c)
    (hf : monochromaticFraction (hypergraph Ψ c (2 * c ^ 2)) f < ε) :
    ∃ (A₀ : V₀ → L₀) (A₁ : V₁ → L₁),
      ((2 : ℝ) ^ (20 * c) * (u : ℝ))⁻¹ ≤ Ψ.value A₀ A₁ := by
  classical
  haveI : Nonempty L₀ := Fintype.card_pos_iff.1 (by rw [hL₀]; positivity)
  haveI : Nonempty L₁ := Fintype.card_pos_iff.1 (by rw [hL₁]; positivity)
  have hε0 : 0 ≤ ε := le_trans (monochromaticFraction_nonneg _ _) hf.le
  rcases lt_or_ge c 2 with hc1 | hc2
  · exact absurd (steps4to8_one_color c u (by omega) hu ε hε hedges hL₀ hL₁ f hf) not_false
  have hR : ∀ a : Fin (2 * c ^ 2),
      6 * c ≤ (layerLabels L₀ L₁ (2 * c ^ 2) ((a : ℕ) + 1)).card := by
    intro a
    have ha := a.isLt
    exact six_mul_le_card_layerLabels c u (2 * c ^ 2) ((a : ℕ) + 1) hc2 hu rfl hL₀ hL₁
      (by omega) (by omega)
  -- Step 4
  obtain ⟨col, Bs, hdata⟩ := exists_stepFour_data (V₀ := V₀) (V₁ := V₁) c (2 * c ^ 2) hc hR f
  -- Step 5
  obtain ⟨γ, i, j, hi, hij, hj, hLEpos, hgood⟩ :=
    exists_two_layers_good Ψ hbi (by positivity) (by positivity) hedges c (2 * c ^ 2) hc rfl col
  -- Step 6
  have hstar := card_stepSix_ge Ψ c u (2 * c ^ 2) i j hc hbi hL₀ hL₁ hij hi hj ε hε0 hε f
    hf.le col γ hgood
  -- Step 7
  have hRj : 6 * c ≤ (layerLabels L₀ L₁ (2 * c ^ 2) j).card :=
    six_mul_le_card_layerLabels c u (2 * c ^ 2) j hc2 hu rfl hL₀ hL₁ (by omega) hj
  obtain ⟨Ai, Aj, hAi, hAj, hA5⟩ :=
    exists_layer_assignments Ψ c (2 * c ^ 2) i j hc hi hij hj hLEpos hRj f col Bs γ hdata hstar
  -- Step 8
  obtain ⟨A₀, A₁, hval⟩ :=
    exists_original_assignment Ψ hbi hedges (2 * c ^ 2) i j hi hij hj Ai Aj hAi hAj _ hA5
  refine ⟨A₀, A₁, le_trans ?_ hval⟩
  refine inv_le_etaA3_div c u (2 * c ^ 2) _ hc hu rfl (by omega) ?_
  exact card_layerLabels_le u (2 * c ^ 2) j hL₀ hL₁ (by omega) hj


/-- **Soundness of the reduction of Theorem 3.1**, in the form used for the `No` side of a
`GapReducesPoly`: if *no* assignment pair of `Ψ` satisfies a `1/(2^{20c}u)` fraction of
the constraints, then every `c`-colouring of `H` leaves at least an `ε` fraction of the hyperedges
monochromatic.  This is the contrapositive of `steps4to8_soundness`, and it is the counterpart of
`twoColorable_of_satisfiable` on the `Yes` side. -/
theorem noCase_of_value_lt {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} (c u : ℕ) (hc : 0 < c) (hu : 0 < u)
    (ε : ℝ) (hε : StepSixEpsilonBound c u (2 * c ^ 2) ε)
    (hedges : Ψ.edges.Nonempty)
    (hbi : Ψ.IsBiregular (3 ^ u) (5 ^ u))
    (hL₀ : Fintype.card L₀ = 7 ^ u) (hL₁ : Fintype.card L₁ = 2 ^ u)
    (hval : ∀ (A₀ : V₀ → L₀) (A₁ : V₁ → L₁),
      Ψ.value A₀ A₁ < ((2 : ℝ) ^ (20 * c) * (u : ℝ))⁻¹) :
    NoCase (hypergraph Ψ c (2 * c ^ 2)) c ε := by
  intro f
  by_contra hcon
  push_neg at hcon
  obtain ⟨A₀, A₁, hA⟩ := steps4to8_soundness c u hc hu ε hε hedges hbi hL₀ hL₁ f hcon
  exact absurd hA (not_le.2 (hval A₀ A₁))

/-! ### The nondegeneracy hypothesis of `steps4to8_soundness` is necessary

Appendix A never says that `Ψ` has an edge, and Definition A.1 does not require it.  The lemmas
below prove the remark in the docstring of `steps4to8_soundness`: on the empty instance every
hypothesis of Steps 4-8 holds and the conclusion fails. -/

/-- With no constraints, every assignment pair has value `0/0 = 0`. -/
theorem value_eq_zero_of_edges_empty {Ψ : ProjLabelCover V₀ V₁ L₀ L₁} (h : Ψ.edges = ∅)
    (A₀ : V₀ → L₀) (A₁ : V₁ → L₁) : Ψ.value A₀ A₁ = 0 := by
  simp [ProjLabelCover.value, h]

/-- With no vertices at all there is no blown-up vertex either, as soon as there are at least two
layers. -/
theorem isEmpty_vec [IsEmpty V₀] [IsEmpty V₁] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsEmpty (Vec V₀ V₁ ℓ) := by
  haveI : Nonempty (Fin (ℓ - 1)) := ⟨⟨0, by omega⟩⟩
  exact instIsEmptyForallOfNonempty

/-- Hence the constructed hypergraph has no hyperedge, and its monochromatic fraction is `0`. -/
theorem monochromaticFraction_hypergraph_eq_zero [IsEmpty V₀] [IsEmpty V₁]
    (Ψ : ProjLabelCover V₀ V₁ L₀ L₁) (c ℓ : ℕ) (hℓ : 2 ≤ ℓ) {C : Type*}
    (f : HVertex V₀ V₁ L₀ L₁ ℓ → C) : monochromaticFraction (hypergraph Ψ c ℓ) f = 0 := by
  classical
  haveI := isEmpty_vec (V₀ := V₀) (V₁ := V₁) hℓ
  haveI : IsEmpty (HVertex V₀ V₁ L₀ L₁ ℓ) := by
    constructor
    rintro ⟨-, v, -⟩
    exact (isEmpty_vec (V₀ := V₀) (V₁ := V₁) hℓ).elim v
  have hE : (hypergraph Ψ c ℓ).edges = ∅ := by
    simp [hypergraph, hEdges, Finset.univ_eq_empty]
  simp [monochromaticFraction, hE]

/-- **The nondegeneracy hypothesis of `steps4to8_soundness` cannot be dropped.**  With
`V₀ = V₁ = PEmpty`, `c = u = 1`, `Σ₀ = Fin 7`, `Σ₁ = Fin 2` and `ε = 10⁻⁹`, every other
hypothesis of Steps 4-8 holds — biregularity vacuously, the alphabet sizes on the nose, the
`ε` bound by arithmetic, and the colouring hypothesis because `H` has no hyperedge — while the
conclusion asks for `2⁻²⁰ ≤ val(Ψ) = 0`. -/
theorem not_steps4to8_soundness_of_degenerate :
    ¬ ∀ (Ψ : ProjLabelCover PEmpty PEmpty (Fin 7) (Fin 2)) (ε : ℝ),
        StepSixEpsilonBound 1 1 (2 * 1 ^ 2) ε →
        Ψ.IsBiregular (3 ^ 1) (5 ^ 1) →
        ∀ f : HVertex PEmpty PEmpty (Fin 7) (Fin 2) (2 * 1 ^ 2) → Fin 1,
          monochromaticFraction (hypergraph Ψ 1 (2 * 1 ^ 2)) f < ε →
          ∃ (A₀ : PEmpty → Fin 7) (A₁ : PEmpty → Fin 2),
            ((2 : ℝ) ^ (20 * 1) * (1 : ℝ))⁻¹ ≤ Ψ.value A₀ A₁ := by
  intro h
  have hbi : (⟨∅, fun _ _ => 0⟩ : ProjLabelCover PEmpty PEmpty (Fin 7) (Fin 2)).IsBiregular
      (3 ^ 1) (5 ^ 1) := ⟨fun a => a.elim, fun b => b.elim⟩
  have hε : StepSixEpsilonBound 1 1 (2 * 1 ^ 2) (1 / 10 ^ 9 : ℝ) := by
    norm_num [StepSixEpsilonBound]
  have hf : monochromaticFraction
      (hypergraph (⟨∅, fun _ _ => 0⟩ : ProjLabelCover PEmpty PEmpty (Fin 7) (Fin 2)) 1 (2 * 1 ^ 2))
      (fun _ => 0) < (1 / 10 ^ 9 : ℝ) := by
    rw [monochromaticFraction_hypergraph_eq_zero _ _ _ (by norm_num)]
    norm_num
  obtain ⟨A₀, A₁, hle⟩ :=
    h (⟨∅, fun _ _ => 0⟩ : ProjLabelCover PEmpty PEmpty (Fin 7) (Fin 2))
      (1 / 10 ^ 9 : ℝ) hε hbi (fun _ => 0) hf
  rw [value_eq_zero_of_edges_empty rfl] at hle
  norm_num at hle

end Layered

/-! ## The reduction of Theorem 3.1

Appendix A is assembled into a `UniqueGames.DKKMS.GapReducesPoly`.  Three dictionaries are
needed, and each is a separate group of declarations below.

* **`toProjLabelCover`**: the instance type `UniqueGames.DKKMS.BundledGame` carries its
  constraints as `Finset (L₀ × L₁)`, while Definition A.1 carries the projection map as
  *data*.  `projOf` reads the projection off the constraint table (the least related label,
  not `Exists.choose`, so that the map stays specified off the projection constraints too), and
  `projOf_spec` is the dictionary; `value_toProjLabelCover` identifies the two notions of value.
* **`reducedHypergraph`**: the hypergraph `H` of Step 2 lives on the abstract vertex type
  `HVertex V₀ V₁ L₀ L₁ ℓ`, while `BundledHypergraph3` is presented on `Fin n`.  The relabelling
  is `hVertexNumbering`, an explicit mixed-radix numbering, transported by `isTwoColorable_map` /
  `noCase_map`.  It is not `Fintype.equivFin`: that is `Classical.choice` (see
  `FourToOne.Numbering`), and a target instance defined by an unspecified bijection has an
  unprovable `Complexity.FP` obligation, because there is no equation saying what the machine
  should emit.  The transport lemmas hold for any equivalence, so the explicit one costs nothing.
* **`reductionBits`**: the same map on bit strings, which is what `GapReducesPoly` asks for.

Outside the promise the reduction outputs the empty hypergraph.  The number of vertices of `H`
is `ℓ · |𝒱|^{ℓ-1} · 2^{|R|}`, which is polynomial in the instance size only *because*
Theorem A.2 fixes the alphabet sizes at `7^u` and `2^u`; on an instance with a large alphabet the
construction is not polynomially bounded at all.  `GapReducesPoly` constrains the map only on the
promise, exactly as informal promise-problem reductions do. -/

open Layered

/-- The set of labels the constraint at `e` relates to `a`. -/
def projFiber (G : UniqueGames.DKKMS.BundledGame) (e : Fin G.nA × Fin G.nB) (a : Fin G.sA) :
    Finset (Fin G.sB) :=
  Finset.univ.filter fun b => (a, b) ∈ G.game.constraint e

/-- The projection map of an edge, read off a `LabelCover` constraint table: the **least** label
related to `a`, and `0` if there is none.

It must be the least, not `Exists.choose`.  Where the constraint at `e` really is a projection
`projOf_spec` pins the value either way — the fibre is a singleton — but `reductionBits` has to
be a *total* map on bit strings, and off the projection constraints a fibre can have several
elements, at which point `Exists.choose` names no particular one and no machine can be proved to
emit the resulting instance.  Taking the minimum keeps the map specified everywhere, at no cost
to the promise: see `FourToOne.Numbering` for the same issue in its sharper form.

`hsB` is only needed to have *some* label to fall back on on an empty fibre; every application
has `G.sB = 2 ^ u`. -/
def projOf (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB)
    (e : Fin G.nA × Fin G.nB) (a : Fin G.sA) : Fin G.sB :=
  if h : (projFiber G e a).Nonempty then (projFiber G e a).min' h else ⟨0, hsB⟩

@[simp] theorem mem_projFiber {G : UniqueGames.DKKMS.BundledGame} {e : Fin G.nA × Fin G.nB}
    {a : Fin G.sA} {b : Fin G.sB} : b ∈ projFiber G e a ↔ (a, b) ∈ G.game.constraint e := by
  simp [projFiber]

/-- **Definition A.1 read off a `UniqueGames.DKKMS.BundledGame`.**  Same edge set; the projection
map is `projOf`. -/
def toProjLabelCover (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB) :
    ProjLabelCover (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) where
  edges := G.game.edges
  proj := projOf G hsB

@[simp] theorem toProjLabelCover_edges (G : UniqueGames.DKKMS.BundledGame) (hsB : 0 < G.sB) :
    (toProjLabelCover G hsB).edges = G.game.edges := rfl

/-- **The dictionary.**  On an edge whose constraint is a projection, `projOf` computes it: the
fibre is the singleton `{g a}`, so its minimum is `g a`. -/
theorem projOf_spec {G : UniqueGames.DKKMS.BundledGame} (hsB : 0 < G.sB) {e : Fin G.nA × Fin G.nB}
    (he : IsProjectionConstraint (G.game.constraint e)) (a : Fin G.sA) (b : Fin G.sB) :
    (a, b) ∈ G.game.constraint e ↔ projOf G hsB e a = b := by
  obtain ⟨g, hg⟩ := he
  have hfil : projFiber G e a = {g a} := by
    ext j
    simp [mem_projFiber, hg a j, eq_comm]
  have hne : (projFiber G e a).Nonempty := by
    rw [hfil]; exact ⟨g a, Finset.mem_singleton_self _⟩
  have hval : projOf G hsB e a = g a := by
    simp only [projOf, hne, ↓reduceDIte]
    simp [Finset.min'_eq_sorted_zero, hfil]
  rw [hval, hg a b]

/-- Biregularity is the same condition on both sides of the dictionary: the edge sets are
literally the same `Finset`. -/
theorem isBiregular_toProjLabelCover {G : UniqueGames.DKKMS.BundledGame} (hsB : 0 < G.sB) {d₀ d₁ : ℕ}
    (h : IsBiregularGame G.game d₀ d₁) : (toProjLabelCover G hsB).IsBiregular d₀ d₁ := h

/-- **The dictionary on values.**  `ProjLabelCover.value` of an assignment pair is
`Games.LabelCover.value` of the corresponding `Assignment`. -/
theorem value_toProjLabelCover {G : UniqueGames.DKKMS.BundledGame} (hsB : 0 < G.sB)
    (hproj : IsProjectionGame G.game) (A₀ : Fin G.nA → Fin G.sA) (A₁ : Fin G.nB → Fin G.sB) :
    (toProjLabelCover G hsB).value A₀ A₁ = G.game.value ⟨A₀, A₁⟩ := by
  have hfil : (toProjLabelCover G hsB).edges.filter
        (fun e => (toProjLabelCover G hsB).proj e (A₀ e.1) = A₁ e.2)
      = G.game.edges.filter (fun e => G.game.satisfies ⟨A₀, A₁⟩ e) := by
    refine Finset.filter_congr fun e he => ?_
    exact (projOf_spec hsB (hproj e he) (A₀ e.1) (A₁ e.2)).symm
  unfold ProjLabelCover.value LabelCover.value LabelCover.numSatisfied
  rw [hfil]
  rfl

/-- `BundledGame.Yes G 1` means that some assignment satisfies *every* constraint: the value is a
fraction of the (nonempty) edge set, so it can reach `1` only on the nose. -/
theorem forall_satisfies_of_yes {G : UniqueGames.DKKMS.BundledGame} (h : UniqueGames.DKKMS.BundledGame.Yes G 1) :
    ∃ cA : LabelCover.Assignment G.game, ∀ e ∈ G.game.edges, G.game.satisfies cA e := by
  classical
  obtain ⟨cA, hcA⟩ := h
  refine ⟨cA, ?_⟩
  have hpos : (0 : ℝ) < (G.game.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 G.game.edges_nonempty
  rw [LabelCover.value, one_le_div hpos] at hcA
  have hnat : G.game.edges.card ≤ G.game.numSatisfied cA := by exact_mod_cast hcA
  have hfil : G.game.edges.filter (fun e => G.game.satisfies cA e) = G.game.edges :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hnat
  intro e he
  have hmem : e ∈ G.game.edges.filter (fun e => G.game.satisfies cA e) := by rw [hfil]; exact he
  exact (Finset.mem_filter.1 hmem).2

/-- **The vertex count of `H`.**  `|V(H)| = ℓ · |V₀ ⊕ V₁|^{ℓ-1} · 2^{|L₀ ⊕ L₁|^{ℓ-1}}`: a layer
index, a blown-up vertex, and a subset of the layer alphabet. -/
theorem card_hVertex_fin (nA nB sA sB ℓ : ℕ) :
    Fintype.card (HVertex (Fin nA) (Fin nB) (Fin sA) (Fin sB) ℓ)
      = ℓ * ((nA + nB) ^ (ℓ - 1) * 2 ^ ((sA + sB) ^ (ℓ - 1))) := by
  simp [Fintype.card_prod, Fintype.card_sum]

/-! ### The numbering of the vertex set

`BundledHypergraph3` lives on `Fin n`, so `H` has to be relabelled.  The relabelling appears in
the reduction's *output*, so it has to be a bijection a machine can reproduce — see
`FourToOne.Numbering` for why `Fintype.equivFin` is not one. -/

/-- **An explicit numbering of the vertex type of `H`.**  A vertex is a layer index, a blown-up
vertex and a subset of the layer alphabet, so its number is the mixed-radix digit string

  `(layer; base-(nA+nB) digits of the vertex; base-two digits of the subset's indicator)`,

read through `Numbering.sumVecEquiv` and `Numbering.sumVecFinsetEquiv`.  Every step is computable
(`#eval` on it terminates), which is exactly what `Fintype.equivFin` is not. -/
def hVertexNumbering (nA nB sA sB ℓ : ℕ) :
    HVertex (Fin nA) (Fin nB) (Fin sA) (Fin sB) ℓ ≃
      Fin (Fintype.card (HVertex (Fin nA) (Fin nB) (Fin sA) (Fin sB) ℓ)) :=
  (((Equiv.refl (Fin ℓ)).prodCongr
        ((Numbering.sumVecEquiv nA nB (ℓ - 1)).prodCongr
          (Numbering.sumVecFinsetEquiv sA sB (ℓ - 1)))).trans
      (((Equiv.refl (Fin ℓ)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
    (finCongr (card_hVertex_fin nA nB sA sB ℓ).symm)

/-! ### The numbering's fields, as the machine reads them

`hVertexNumbering` is `Hardness.FourToOne.Numbering.tripleNum` composed with a cast, so the three
fields of a vertex are two divisions away from its code, and the four component clauses of
`IsHEdge` are integer comparisons on those codes (`Numbering.tripleNum_layer_eq` and friends).

The wiring and the layer field are `rfl`; the other two are not, because recovering a component's
code round-trips through its equivalence (`Equiv.apply_symm_apply`), which is propositional. -/

theorem hVertexNumbering_eq (nA nB sA sB ℓ : ℕ) :
    hVertexNumbering nA nB sA sB ℓ
      = (Numbering.tripleNum ℓ (Numbering.sumVecEquiv nA nB (ℓ - 1))
          (Numbering.sumVecFinsetEquiv sA sB (ℓ - 1))).trans
        (finCongr (card_hVertex_fin nA nB sA sB ℓ).symm) := rfl

theorem hVertexNumbering_symm_layer (nA nB sA sB ℓ : ℕ)
    (i : Fin (Fintype.card (HVertex (Fin nA) (Fin nB) (Fin sA) (Fin sB) ℓ))) :
    (((hVertexNumbering nA nB sA sB ℓ).symm i).1 : ℕ)
      = (i : ℕ) / ((nA + nB) ^ (ℓ - 1) * 2 ^ ((sA + sB) ^ (ℓ - 1))) := rfl

theorem hVertexNumbering_symm_vec (nA nB sA sB ℓ : ℕ)
    (i : Fin (Fintype.card (HVertex (Fin nA) (Fin nB) (Fin sA) (Fin sB) ℓ))) :
    ((Numbering.sumVecEquiv nA nB (ℓ - 1) ((hVertexNumbering nA nB sA sB ℓ).symm i).2.1 : ℕ))
      = (i : ℕ) % ((nA + nB) ^ (ℓ - 1) * 2 ^ ((sA + sB) ^ (ℓ - 1)))
          / 2 ^ ((sA + sB) ^ (ℓ - 1)) := by
  rw [hVertexNumbering_eq, Equiv.symm_trans_apply, Numbering.tripleNum_symm_left]
  rfl

theorem hVertexNumbering_symm_subset (nA nB sA sB ℓ : ℕ)
    (i : Fin (Fintype.card (HVertex (Fin nA) (Fin nB) (Fin sA) (Fin sB) ℓ))) :
    ((Numbering.sumVecFinsetEquiv sA sB (ℓ - 1)
        ((hVertexNumbering nA nB sA sB ℓ).symm i).2.2 : ℕ))
      = (i : ℕ) % ((nA + nB) ^ (ℓ - 1) * 2 ^ ((sA + sB) ^ (ℓ - 1)))
          % 2 ^ ((sA + sB) ^ (ℓ - 1)) := by
  rw [hVertexNumbering_eq, Equiv.symm_trans_apply, Numbering.tripleNum_symm_right]
  rfl

/-- **`InLayer` as a count.**  `InLayer` is exactly what `TableFill.count_measured` at
`TableFill.inLayerBody` computes: each coordinate contributes `1` precisely when it sits on the
correct side of the layer boundary, so the predicate holds iff the count reaches `ℓ-1`.

This is the statement that lets the machine's `count` replace the quantifier; the machine side is
`TableFill.inLayerBody_contract` and the arithmetic side is `Numbering.sumVecEquiv_symm_isLeft`
and `_isRight`. -/
theorem inLayer_iff_count (p q ℓ i : ℕ) (x : Fin ((p + q) ^ (ℓ - 1))) :
    Layered.InLayer ℓ i ((Numbering.sumVecEquiv p q (ℓ - 1)).symm x) ↔
      (∑ k ∈ Finset.range (ℓ - 1),
        TableFill.inLayerVal p i (TableFill.digit (p + q) (x : ℕ)) k) = ℓ - 1 := by
  rw [TableFill.count_eq_card_iff (fun k _ => TableFill.inLayerVal_le_one _ _ _ _)]
  constructor
  · intro h k hk
    have hs := h ⟨k, hk⟩
    simp only [Fin.val_mk] at hs
    by_cases hc : k + 1 < i
    · have hr := (Numbering.sumVecEquiv_symm_isRight p q (ℓ - 1) x ⟨k, hk⟩).1
        (by rwa [if_pos hc] at hs)
      simp only [Fin.val_mk] at hr
      simp only [TableFill.inLayerVal, if_pos hc, if_pos hr]
    · have hl := (Numbering.sumVecEquiv_symm_isLeft p q (ℓ - 1) x ⟨k, hk⟩).1
        (by rwa [if_neg hc] at hs)
      simp only [Fin.val_mk] at hl
      simp only [TableFill.inLayerVal, if_neg hc, if_pos hl]
  · intro h s
    have hk := h (s : ℕ) s.isLt
    by_cases hc : (s : ℕ) + 1 < i
    · rw [if_pos hc]
      refine (Numbering.sumVecEquiv_symm_isRight p q (ℓ - 1) x s).2 ?_
      simp only [TableFill.inLayerVal, if_pos hc] at hk
      by_contra hn
      rw [if_neg hn] at hk
      omega
    · rw [if_neg hc]
      refine (Numbering.sumVecEquiv_symm_isLeft p q (ℓ - 1) x s).2 ?_
      simp only [TableFill.inLayerVal, if_neg hc] at hk
      by_contra hn
      rw [if_neg hn] at hk
      omega

/-- **`LayerEdge`'s agreement clause as a count.**  Outside the window `{i, …, j-1}` the two
vertices must share a coordinate, which under the numbering is sharing a digit; inside it the
clause says nothing.  That is exactly `TableFill.agreeVal`, so the clause holds iff the count
reaches `ℓ-1`. -/
theorem agree_iff_count (p q ℓ i j : ℕ) (x y : Fin ((p + q) ^ (ℓ - 1))) :
    (∀ s : Fin (ℓ - 1), ((s : ℕ) + 1 < i ∨ j ≤ (s : ℕ) + 1) →
        (Numbering.sumVecEquiv p q (ℓ - 1)).symm x s
          = (Numbering.sumVecEquiv p q (ℓ - 1)).symm y s) ↔
      (∑ k ∈ Finset.range (ℓ - 1),
        TableFill.agreeVal i j (TableFill.digit (p + q) (x : ℕ))
          (TableFill.digit (p + q) (y : ℕ)) k) = ℓ - 1 := by
  rw [TableFill.count_eq_card_iff (fun k _ => TableFill.agreeVal_le_one _ _ _ _ _)]
  constructor
  · intro h k hk
    by_cases hc : k + 1 < i ∨ j ≤ k + 1
    · have hd := (Numbering.sumVecEquiv_symm_coord_eq p q (ℓ - 1) x y ⟨k, hk⟩).1
        (h ⟨k, hk⟩ (by simpa only [Fin.val_mk] using hc))
      simp only [Fin.val_mk] at hd
      simp only [TableFill.agreeVal, if_pos hc, if_pos hd]
    · simp only [TableFill.agreeVal, if_neg hc]
  · intro h s hs
    have hk := h (s : ℕ) s.isLt
    simp only [TableFill.agreeVal, if_pos hs] at hk
    refine (Numbering.sumVecEquiv_symm_coord_eq p q (ℓ - 1) x y s).2 ?_
    by_contra hn
    rw [if_neg hn] at hk
    omega

/-- **`LayerEdge`'s edge-table clause as a count.**  Inside the window the clause asks that a
left entry of `v` and a right entry of `v'` form an edge of `Ψ`; outside it, and wherever the
entries have the wrong sides, it says nothing.  That is `TableFill.edgeVal` against a table
`cellE` whose cell `a·q + b` holds the edge bit of `(a, b)`.

`cellE` is abstract with only `hcell` pinning it, exactly as `cellV`/`cellW` are: what fills it
is the first part of the machine, and this lemma only needs the specification. -/
theorem layerEdgeWindow_iff_count (p q ℓ i j : ℕ) (x y : Fin ((p + q) ^ (ℓ - 1)))
    (E : Finset (Fin p × Fin q)) (cellE : ℕ → ℕ)
    (hcell : ∀ (a : Fin p) (b : Fin q),
      cellE ((a : ℕ) * q + (b : ℕ)) = if (a, b) ∈ E then 1 else 0) :
    (∀ s : Fin (ℓ - 1), i ≤ (s : ℕ) + 1 → (s : ℕ) + 1 < j →
        ∀ a b, (Numbering.sumVecEquiv p q (ℓ - 1)).symm x s = Sum.inl a →
          (Numbering.sumVecEquiv p q (ℓ - 1)).symm y s = Sum.inr b → (a, b) ∈ E) ↔
      (∑ k ∈ Finset.range (ℓ - 1),
        TableFill.edgeVal p q i j (TableFill.digit (p + q) (x : ℕ))
          (TableFill.digit (p + q) (y : ℕ)) cellE k) = ℓ - 1 := by
  classical
  -- At a coordinate in the window whose sides are right, the two entries are named by the digits.
  have hwit : ∀ (s : Fin (ℓ - 1)),
      TableFill.digit (p + q) (x : ℕ) (s : ℕ) < p →
      p ≤ TableFill.digit (p + q) (y : ℕ) (s : ℕ) →
      ∃ (a : Fin p) (b : Fin q),
        (Numbering.sumVecEquiv p q (ℓ - 1)).symm x s = Sum.inl a ∧
        (Numbering.sumVecEquiv p q (ℓ - 1)).symm y s = Sum.inr b ∧
        (a : ℕ) = TableFill.digit (p + q) (x : ℕ) (s : ℕ) ∧
        (b : ℕ) = TableFill.digit (p + q) (y : ℕ) (s : ℕ) - p := by
    intro s hlx hry
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.1
      ((Numbering.sumVecEquiv_symm_isLeft p q (ℓ - 1) x s).2 hlx)
    obtain ⟨b, hb⟩ := Sum.isRight_iff.1
      ((Numbering.sumVecEquiv_symm_isRight p q (ℓ - 1) y s).2 hry)
    refine ⟨a, b, ha, hb, Numbering.sumVecEquiv_symm_inl_val ha, ?_⟩
    have := Numbering.sumVecEquiv_symm_inr_val hb
    omega
  -- Each coordinate contributes at most one.
  have hle : ∀ k, k < ℓ - 1 →
      TableFill.edgeVal p q i j (TableFill.digit (p + q) (x : ℕ))
        (TableFill.digit (p + q) (y : ℕ)) cellE k ≤ 1 := by
    intro k hk
    simp only [TableFill.edgeVal]
    split
    · split
      · split
        · rename_i hlx
          split
          · rename_i hry
            obtain ⟨a, b, -, -, hav, hbv⟩ := hwit ⟨k, hk⟩ (by simpa only [Fin.val_mk] using hlx)
              (by simpa only [Fin.val_mk] using hry)
            simp only [Fin.val_mk] at hav hbv
            rw [← hav, ← hbv, hcell a b]
            split <;> omega
          · omega
        · omega
      · omega
    · omega
  rw [TableFill.count_eq_card_iff hle]
  constructor
  · intro h k hk
    simp only [TableFill.edgeVal]
    split
    · split
      · split
        · rename_i hlx
          split
          · rename_i hry
            obtain ⟨a, b, ha, hb, hav, hbv⟩ := hwit ⟨k, hk⟩
              (by simpa only [Fin.val_mk] using hlx) (by simpa only [Fin.val_mk] using hry)
            simp only [Fin.val_mk] at hav hbv
            rw [← hav, ← hbv, hcell a b, if_pos]
            rename_i hw0 hw1
            exact h ⟨k, hk⟩ (by simpa only [Fin.val_mk] using hw0)
              (by simpa only [Fin.val_mk] using hw1) a b ha hb
          · rfl
        · rfl
      · rfl
    · rfl
  · intro h s hw0 hw1 a b ha hb
    have hk := h (s : ℕ) s.isLt
    have hav : (a : ℕ) = TableFill.digit (p + q) (x : ℕ) (s : ℕ) :=
      Numbering.sumVecEquiv_symm_inl_val ha
    have hbv : p + (b : ℕ) = TableFill.digit (p + q) (y : ℕ) (s : ℕ) :=
      Numbering.sumVecEquiv_symm_inr_val hb
    have hlx : TableFill.digit (p + q) (x : ℕ) (s : ℕ) < p := by rw [← hav]; exact a.isLt
    have hry : p ≤ TableFill.digit (p + q) (y : ℕ) (s : ℕ) := by omega
    simp only [TableFill.edgeVal, if_pos hw0, if_pos hw1, if_pos hlx, if_pos hry] at hk
    have hidx : TableFill.digit (p + q) (x : ℕ) (s : ℕ) * q
        + (TableFill.digit (p + q) (y : ℕ) (s : ℕ) - p) = (a : ℕ) * q + (b : ℕ) := by
      rw [← hav]; omega
    rw [hidx, hcell a b] at hk
    by_contra hn
    rw [if_neg hn] at hk
    omega

/-- **Step 2, as an instance of `BundledHypergraph3`.**  The hypergraph `H` of Appendix A built
from `G`, relabelled onto `Fin n` by the explicit numbering `hVertexNumbering`.
Off the alphabet profile of Theorem A.2 the output is the empty hypergraph (see the section
docstring). -/
noncomputable def reducedHypergraph (c u : ℕ) (G : UniqueGames.DKKMS.BundledGame) : BundledHypergraph3 :=
  if h : G.sA = 7 ^ u ∧ G.sB = 2 ^ u then
    ⟨Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) (2 * c ^ 2)),
      (hypergraph (toProjLabelCover G (by rw [h.2]; positivity)) c (2 * c ^ 2)).map
        (hVertexNumbering G.nA G.nB G.sA G.sB (2 * c ^ 2))⟩
  else ⟨0, ⟨∅, by simp⟩⟩

theorem reducedHypergraph_eq (c u : ℕ) {G : UniqueGames.DKKMS.BundledGame}
    (h : G.sA = 7 ^ u ∧ G.sB = 2 ^ u) :
    reducedHypergraph c u G
      = ⟨Fintype.card (HVertex (Fin G.nA) (Fin G.nB) (Fin G.sA) (Fin G.sB) (2 * c ^ 2)),
          (hypergraph (toProjLabelCover G (by rw [h.2]; positivity)) c (2 * c ^ 2)).map
            (hVertexNumbering G.nA G.nB G.sA G.sB (2 * c ^ 2))⟩ :=
  dif_pos h

/-- **Yes side.**  A Theorem A.2 instance of value `1` is sent to a 2-colourable hypergraph
(Step 3, `twoColorable_of_satisfiable`). -/
theorem isTwoColorable_reducedHypergraph (c u : ℕ) {G : UniqueGames.DKKMS.BundledGame}
    (hA : IsTheoremA2Instance G u) (hYes : UniqueGames.DKKMS.BundledGame.Yes G 1) :
    IsTwoColorable (reducedHypergraph c u G).H := by
  obtain ⟨hsA, hsB, hproj, _⟩ := hA
  rw [reducedHypergraph_eq c u ⟨hsA, hsB⟩]
  refine (isTwoColorable_map _ _).2 ?_
  obtain ⟨cA, hcA⟩ := forall_satisfies_of_yes hYes
  refine twoColorable_of_satisfiable c (2 * c ^ 2) ⟨cA.labelA, cA.labelB, fun e he => ?_⟩
  exact (projOf_spec _ (hproj e he) (cA.labelA e.1) (cA.labelB e.2)).1 (hcA e he)

/-- **No side.**  A Theorem A.2 instance of value below `(2^{20c}u)⁻¹` is sent to a hypergraph in
which every `c`-colouring leaves an `ε` fraction of the hyperedges monochromatic (Steps 4-8,
`noCase_of_value_lt`). -/
theorem noCase_reducedHypergraph (c u : ℕ) (hc : 0 < c) (hu : 0 < u) (ε : ℝ)
    (hε : StepSixEpsilonBound c u (2 * c ^ 2) ε) {G : UniqueGames.DKKMS.BundledGame} {δ : ℝ}
    (hA : IsTheoremA2Instance G u) (hNo : UniqueGames.DKKMS.BundledGame.No G δ)
    (hδ : δ < ((2 : ℝ) ^ (20 * c) * (u : ℝ))⁻¹) :
    NoCase (reducedHypergraph c u G).H c ε := by
  obtain ⟨hsA, hsB, hproj, hbi⟩ := hA
  rw [reducedHypergraph_eq c u ⟨hsA, hsB⟩]
  refine (noCase_map _ _ c ε).2 ?_
  refine noCase_of_value_lt c u hc hu ε hε G.game.edges_nonempty
    (isBiregular_toProjLabelCover _ hbi) (by simpa using hsA) (by simpa using hsB) ?_
  intro A₀ A₁
  have hle := hNo ⟨A₀, A₁⟩
  rw [← value_toProjLabelCover (G := G) (by rw [hsB]; positivity) hproj A₀ A₁] at hle
  exact lt_of_le_of_lt hle hδ

end AppendixA

end

end Hardness.FourToOne
