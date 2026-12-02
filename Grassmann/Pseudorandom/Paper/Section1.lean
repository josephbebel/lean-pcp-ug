import Grassmann.Pseudorandom.Theorem18
import Grassmann.Pseudorandom.Fact17

/-!
# Section 1 of Khot–Minzer–Safra: the Grassmann graph and Theorem 1.8

Numbered statements for Section 1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006, cited below as TR18-006): Definition 1.5 (the
Grassmann graph `Gr_{k,ℓ}`), Definition 1.6 (the induced interval subgraph `Gr_{k,ℓ}[A,B]` and its
co-order), Fact 1.7, and Theorem 1.8, the paper's main result.

Definitions 1.1–1.4 (Unique Games, the Unique Games Conjecture, 2-to-2 games and their
NP-hardness) are background that the introduction cites and does not prove. The proof of
Theorem 1.8 does not use them, and they are not formalized here.

Two items of Section 1 are corrected here (see `Grassmann/Pseudorandom/ERRATA.md`):

* E22. The printed Fact 1.7, `Φ(S) ≤ 1 - ε · 2^{-(a+b)}`, is false: the Grassmann graph is
  loopless, so a singleton has `Φ(S) = 1` and positive density.
  `Paper.Section1.not_fact17_printed_form` records this; `Paper.Section1.fact17` is an exact
  corrected inequality, and `Paper.Section1.fact17_paper_asymptotic_form` recovers the paper's
  shape with the omitted `O(2^{-ℓ})` error terms written out.
* Definition 1.6 at `t = 0`. Definition 1.5 is stated here with natural-number subtraction, under
  which `Gr_{·,0}` has a self-loop at its single vertex, while the interval `Gr_{k,ℓ}[A,B]` with
  `dim A = ℓ` is a single vertex without a loop. (In the paper `ℓ - 1` is an integer and both
  graphs are a single vertex with no edges.) The vertex bijection and the equality of vertex
  counts hold unconditionally; preservation of adjacency is stated under `0 < t`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Definition 1.5: the Grassmann graph `Gr_{k,ℓ}` -/

/-- **TR18-006 Definition 1.5, adjacency.**  `(L, L')` is an edge of `Gr_{k,ℓ}` iff
`dim(L ∩ L') = ℓ - 1`. -/
theorem Paper.Section1.definition15_adjacent_iff (L L' : GrVertex ell V) :
    GrVertex.Adjacent L L' ↔
      Module.finrank F2 ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) =
        ell - 1 :=
  Iff.rfl

/-- **TR18-006 Definition 1.5, the uniform neighbour sampler.**  Summing any weight
over the charts of `L` — a nonzero functional `b` on `L` together with a point
`y ∉ L`, giving the neighbour `L'(b, y) = T ⊕ Span(y)` with `T = ker b`, exactly the
paper's "pick a random hyperplane `T ⊆ L` and a random point `x ∉ L`" sampler — is
`2^(ℓ-1)` times the sum over the neighbours themselves, i.e. the sampler is uniform on
neighbours. -/
theorem Paper.Section1.definition15_uniformNeighborSampler
    [Fintype V] [DecidableEq V]
    (hell : 0 < ell) (L : GrVertex ell V) (f : GrVertex ell V → ℝ) :
    ∑ p : GrChart L, f p.vertex =
      (2 : ℝ) ^ (ell - 1) *
        ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), f L' :=
  sum_grChart_eq hell L f

/-- **TR18-006 Definition 1.5, regularity.**  `Gr_{k,ℓ}` is `grDegree ell m`-regular,
where `k = ell + m`. -/
theorem Paper.Section1.definition15_regular
    [Fintype V] [DecidableEq V] {m : ℕ}
    (hell : 0 < ell) (hk : Module.finrank F2 V = ell + m) (L : GrVertex ell V) :
    (Finset.univ.filter (GrVertex.Adjacent L)).card = grDegree ell m :=
  card_adjacent_eq_grDegree hell hk L

/-- **TR18-006 Definition 1.5, expansion.**  `Φ(S) = |E(S, S̄)| / (d · |S|)`, the
displayed formula in the paper's preamble to Definition 1.5, valid for nonempty `S`. -/
theorem Paper.Section1.definition15_expansion_eq_boundaryCount_div
    [Fintype V] [DecidableEq V] {m : ℕ}
    (hk : Module.finrank F2 V = ell + m) (hm : 0 < m) (hell : 0 < ell)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grExpansion m S = (grBoundaryCount S : ℝ) / ((grDegree ell m : ℝ) * (S.card : ℝ)) :=
  grExpansion_eq_boundaryCount_div hk hm hell hS

/-! ## Definition 1.6: the interval subgraph `Gr_{k,ℓ}[A,B]` and its co-order -/

/-- **TR18-006 Definition 1.6, the co-order.**  The co-order `a + b = dim(A) + codim(B)`
of `Gr_{k,ℓ}[A,B]` inside `Gr_{k,ℓ}` (`grCoorder A B`) is exactly the ambient dimension
gap between `k` and the target graph `Gr_{k-a-b, ℓ-a}` on `intervalAmbient A B = B ⧸ A`. -/
theorem Paper.Section1.definition16_coorder_add_finrank_intervalAmbient_eq
    [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B) :
    Module.finrank F2 (intervalAmbient A B) + grCoorder A B = Module.finrank F2 V :=
  finrank_intervalAmbient hAB

/-- **TR18-006 Definition 1.6, the vertex bijection.**  Vertices `L` of `Gr_{k,ℓ}` with
`A ≤ L ≤ B` correspond bijectively to vertices of the lower-order Grassmann graph
`Gr_{t,s}` on `B ⧸ A`, `t = ℓ - a`.  Unconditional: unlike adjacency preservation below,
no hypothesis on `t` is needed. -/
theorem Paper.Section1.definition16_vertexEquiv_nonempty
    [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) :
    Nonempty
      ({ L : GrVertex ell V //
          A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B } ≃
        GrVertex t (intervalAmbient A B)) :=
  ⟨grIntervalEquiv hAB ha hell⟩

/-- **TR18-006 Definition 1.6, uniform-measure preservation.** `Gr_{k,ℓ}[A,B]` has the same
number of vertices as the lower-order Grassmann graph `Gr_{t,s}` on `B ⧸ A`. Like the vertex
bijection, this needs no hypothesis on `t`; it lets `grLocalDensity` be computed either inside
`Gr_{k,ℓ}[A,B]` or after transport across Definition 1.6. -/
theorem Paper.Section1.definition16_card_grSlice_eq_card_grVertex
    [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) :
    (grSlice ell A B).card = Fintype.card (GrVertex t (intervalAmbient A B)) :=
  card_grSlice_eq_card_grVertex hAB ha hell

/-- **TR18-006 Definition 1.6, adjacency preservation.** The bijection `grIntervalEquiv` of
Definition 1.6 is a graph isomorphism onto `Gr_{t,s}` on `B ⧸ A`, `t = ℓ - a`, under `0 < t`. At
`t = 0` the interval `Gr_{k,ℓ}[A,B]` is the single vertex `A` without a loop, while
Definition 1.5 with truncated subtraction gives `Gr_{·,0}` a self-loop at its single vertex `⊥`,
so no isomorphism exists. -/
theorem Paper.Section1.definition16_grIntervalEquiv_adjacent_iff
    [Finite V] {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (ht : 0 < t)
    (L L' : { L : GrVertex ell V //
        A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B }) :
    GrVertex.Adjacent (grIntervalEquiv hAB ha hell L) (grIntervalEquiv hAB ha hell L') ↔
      GrVertex.Adjacent L.1 L'.1 :=
  grIntervalEquiv_adjacent_iff hAB ha hell ht L L'

/-! ## Fact 1.7 -/

/-- **TR18-006 Fact 1.7, exact finite form (corrected).** Let `S ⊆ Gr_{k,ℓ}[A,B] ⊆ Gr_{k,ℓ}`
with `dim A = a`, `codim B = b`, and let `ε = grLocalDensity S A B` be the density of `S` inside
`Gr_{k,ℓ}[A,B]`. Then

`Φ(S) ≤ 1 - (stay probability) * (ε - correction)`,

where the stay probability `grStayProb a b ell (ell+m)` is the exact quantity that the paper
approximates by `2^{-(a+b)}`, and the correction `(2^{s+1} - 2)⁻¹` is the defect of the
density-edge bound in the interval graph, `s` being the zoom-out dimension of `B ⧸ A`. The
printed Fact 1.7 is false (`not_fact17_printed_form` below). -/
theorem Paper.Section1.fact17
    [Fintype V] {A B : Submodule F2 V} (hAB : A ≤ B)
    {a b t s m : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (hBrank : Module.finrank F2 B = ell + s) (hbcodim : submoduleCodim B = b)
    (hk : Module.finrank F2 V = ell + m) (ht : 0 < t) (hs : 0 < s) (hm : 0 < m)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty) (hSsub : S ⊆ grSlice ell A B) :
    grExpansion m S ≤
      1 - grStayProb a b ell (ell + m) *
        (grLocalDensity S A B - ((2 : ℝ) ^ (s + 1) - 2)⁻¹) :=
  Grassmann.Pseudorandom.fact17 hAB ha hell hBrank hbcodim hk ht hs hm hS hSsub

/-- **TR18-006 Fact 1.7, the paper's printed shape, with its elided `O(2^{-ℓ})` error
terms made explicit.**  This is the closest correct restatement of the paper's displayed
`Φ(S) ≤ 1 - ε · 2^{-(a+b)}`: the idealized coefficient `2^{-(a+b)}` reappears exactly,
at the cost of three additive error terms the paper's prose promises but does not
display. -/
theorem Paper.Section1.fact17_paper_asymptotic_form
    [Fintype V] {A B : Submodule F2 V} (hAB : A ≤ B)
    {a b t s m : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (hBrank : Module.finrank F2 B = ell + s) (hbcodim : submoduleCodim B = b)
    (hk : Module.finrank F2 V = ell + m) (ht : 0 < t) (hs : 0 < s) (hm : 0 < m)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty) (hSsub : S ⊆ grSlice ell A B) :
    grExpansion m S ≤
      1 - grLocalDensity S A B * ((2 : ℝ) ^ (a + b))⁻¹ +
        (((2 : ℝ) ^ t)⁻¹ + ((2 : ℝ) ^ s)⁻¹ + ((2 : ℝ) ^ (s + 1) - 2)⁻¹) :=
  Grassmann.Pseudorandom.fact17_paper_asymptotic_form hAB ha hell hBrank hbcodim hk ht hs hm hS
    hSsub

/-- **The printed form of Fact 1.7 is false.** It rests on the paper's unproved remark that
"any set of density `ε` inside a Grassmann graph has at least an `ε²` fraction of the edges inside
it (and hence has expansion at most `1 - ε`)". For a singleton, of density `ε = 1/|Gr_{k,ℓ}|`,
the printed conclusion demands `Φ(S) < 1`, but the Grassmann graph is loopless, so the expansion
of a singleton is exactly `1` (`Grassmann/Pseudorandom/ERRATA.md` E22). `Paper.Section1.fact17` is
the corrected statement. -/
theorem Paper.Section1.not_fact17_printed_form :
    ¬ ∀ (ell m : ℕ) (V : Type) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V],
        0 < ell → 0 < m → Module.finrank F2 V = ell + m →
        ∀ (A B : Submodule F2 V) (S : Finset (GrVertex ell V)),
          A ≤ B → S.Nonempty → S ⊆ grSlice ell A B →
          grExpansion m S ≤
            1 - grLocalDensity S A B * ((2 : ℝ) ^ grCoorder A B)⁻¹ :=
  Grassmann.Pseudorandom.not_fact17_printed_form

/-! ## Theorem 1.8 -/

/-- **TR18-006 Theorem 1.8, the paper's main result.**  For every constant `0 < α < 1`
there exist a constant `ε > 0` and an integer `r ≥ 0` such that for all sufficiently
large `ℓ` and (after fixing it) for all sufficiently large `k`: if `S ⊆ Gr_{k,ℓ}` has
`Φ(S) ≤ α`, then there are subspaces `A ⊆ B ⊆ F₂^k` with `dim A + codim B ≤ r` and
`|S ∩ Gr_{k,ℓ}[A,B]| / |Gr_{k,ℓ}[A,B]| ≥ ε`. -/
theorem Paper.Section1.theorem18 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (eps : ℝ) (r : ℕ), 0 < eps ∧
      ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
        ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
          ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V],
            Module.finrank F2 V = ell + m →
            ∀ S : Finset (GrVertex ell V), grExpansion m S ≤ α →
              ∃ A B : Submodule F2 V, A ≤ B ∧
                Module.finrank F2 A + submoduleCodim B ≤ r ∧
                eps ≤ grLocalDensity S A B :=
  Grassmann.Pseudorandom.theorem18 hα0 hα1

end Grassmann.Pseudorandom
