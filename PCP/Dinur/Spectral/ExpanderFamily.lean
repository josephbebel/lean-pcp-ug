import PCP.Dinur.Spectral.ExpanderInterface
import PCP.Dinur.Spectral.MixingLemma
import ForMathlib.LinearAlgebra.HermitianMinMax
import PCP.Dinur.Spectral.CountedSelfLoop
import PCP.Dinur.Spectral.PerronAllOnes

/-!
# Constant-degree expander families (Dinur Corollary 2.4)

This module defines the structures through which Dinur's preprocessing step (`prep`,
Lemma 1.7 / Corollary 2.4) uses an expander family:

> **Corollary 2.4 (Dinur).** There exist `d₀' ∈ ℕ` and `0 < λ₀ < d₀'` such that
> there is a polynomial-time-constructible family `{Xₙ}ₙ∈ℕ` of `d₀'`-regular
> graphs `Xₙ` on `n` vertices with `λ(Xₙ) ≤ λ₀`.

Mathlib has no construction of constant-degree expanders on every vertex count with a
uniform spectral-gap bound. Here the family is constructed from the Reingold–Vadhan–Wigderson
(RVW) affine-plane / zig-zag construction in `Expanders.ZigZag.Dinur.Spectral`, which imports
this file; the existence theorems `exists_expanderGraphSupply` and `exists_expanderFamily`
are stated there. Polynomial-time constructibility is not modeled.

## Main definitions

* `ExpanderGraphSupply S`: the per-vertex-count data that an expander family is
  built from: a uniform degree `d`, a uniform eigenvalue bound `lam` with
  `0 < lam < d`, and for each `n ≥ 2` an `Expander (Fin n) S d lam`. Fixing the
  vertex type to `Fin n` supplies the `Fintype`, `DecidableEq`, and `card = n`
  facts that `ExpanderFamily` requires.
* `ExpanderGraphSupply.toFamily`: turns any such supply into an `ExpanderFamily S`.
* `edgeExpansion`, `EdgeExpanderSupply` (Lemma 2.1), `SpectralGapWitness`,
  `CheegerTransform`, `CheegerSpectralOutput`: the derivation of Corollary 2.4 from edge
  expansion and Cheeger's inequality, with the elementary parts of Cheeger's inequality
  proved.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
open ForMathlib

open scoped BigOperators RealInnerProductSpace

/-- The per-vertex-count data from which a constant-degree expander family is
assembled (Dinur Corollary 2.4).

We pin the vertex type at each count `n` to `Fin n`. This loses nothing (any
finite vertex type of cardinality `n` is in bijection with `Fin n`) and lets
the resulting `ExpanderFamily` reuse the canonical `Fintype (Fin n)`,
`DecidableEq (Fin n)`, and `Fintype.card (Fin n) = n` facts.

The spectral content lives inside the supplied `Expander (Fin n) S d lam` values (their
`regular`, `lambda2_le`, and `mixing` fields, see `PCP.Dinur.Spectral.ExpanderInterface`). -/
structure ExpanderGraphSupply (S : Type*) where
  /-- The uniform (constant) degree across the whole family. -/
  d : ℕ
  /-- The uniform (constant) second-eigenvalue bound across the whole family. -/
  lam : ℝ
  /-- The degree is positive. -/
  d_pos : 0 < d
  /-- The eigenvalue bound is positive. -/
  lam_pos : 0 < lam
  /-- The eigenvalue bound is strictly below the degree (`λ < d`, Lemma 1.7). -/
  lam_lt_d : lam < (d : ℝ)
  /-- For each vertex count `n ≥ 2`, a `d`-regular `lam`-expander on `Fin n`
  vertices.  (Expansion is vacuous for `n ≤ 1`; see `ExpanderFamily.expander`.) -/
  expander : ∀ n : ℕ, 2 ≤ n → Expander (Fin n) S d lam

/-- An `ExpanderGraphSupply` yields an `ExpanderFamily`, with `vertexType n = Fin n`; the
cardinality field is `Fintype.card_fin` and the constants are those of the supply. -/
def ExpanderGraphSupply.toFamily {S : Type*} (E : ExpanderGraphSupply S) :
    ExpanderFamily S where
  degree := E.d
  lam := E.lam
  vertexType := fun n => Fin n
  vertexFintype := fun n => inferInstanceAs (Fintype (Fin n))
  vertexDecEq := fun n => inferInstanceAs (DecidableEq (Fin n))
  card_vertexType := fun n => Fintype.card_fin n
  expander := E.expander
  degree_pos := E.d_pos
  lam_lt_degree := E.lam_lt_d
  lam_pos := E.lam_pos

/-- The degree of the family built from a supply is the supply's degree. -/
@[simp]
theorem ExpanderGraphSupply.toFamily_degree {S : Type*} (E : ExpanderGraphSupply S) :
    E.toFamily.degree = E.d := rfl

/-- The eigenvalue bound of the family built from a supply is the supply's bound. -/
@[simp]
theorem ExpanderGraphSupply.toFamily_lam {S : Type*} (E : ExpanderGraphSupply S) :
    E.toFamily.lam = E.lam := rfl

/-- The vertex type of the family built from a supply is `Fin n`. -/
@[simp]
theorem ExpanderGraphSupply.toFamily_vertexType {S : Type*}
    (E : ExpanderGraphSupply S) (n : ℕ) :
    E.toFamily.vertexType n = Fin n := rfl

/-- Existence of an expander family follows from existence of an
`ExpanderGraphSupply`. -/
theorem exists_expanderFamily_of_supply {S : Type*}
    (h : Nonempty (ExpanderGraphSupply S)) : Nonempty (ExpanderFamily.{_, 0} S) :=
  h.elim fun E => ⟨E.toFamily⟩

/-- Every expander in a family has a spectral gap: its second eigenvalue
is strictly below its degree (the field `lam_lt_degree` with `lambda2_le`). -/
theorem ExpanderFamily.spectral_gap {S : Type*} (F : ExpanderFamily S) (n : ℕ)
    (hn : 2 ≤ n) :
    letI := F.vertexDecEq n
    letI := F.vertexFintype n
    (F.expander n hn).graph.lambda2 < (F.degree : ℝ) := by
  let := F.vertexDecEq n
  let := F.vertexFintype n
  exact lt_of_le_of_lt (F.expander n hn).lambda2_le F.lam_lt_degree

/-- Every expander in a family is regular with the family's (constant) degree. -/
theorem ExpanderFamily.isRegular {S : Type*} (F : ExpanderFamily S) (n : ℕ)
    (hn : 2 ≤ n) :
    letI := F.vertexDecEq n
    letI := F.vertexFintype n
    (F.expander n hn).graph.IsRegularWithLoops F.degree := by
  let := F.vertexDecEq n
  let := F.vertexFintype n
  exact (F.expander n hn).regular

/-! ## Edge expansion and the Cheeger reduction (Dinur §2.1)

The following decomposition of Dinur's Corollary 2.4 goes through two results of the
paper. (The existence proof in `Expanders.ZigZag.Dinur.Spectral` follows the same two
steps without the structures below: the RVW edge-expander family, then
`expander_of_connected_signfree`, the converse Cheeger inequality with self-loops.)

* **Lemma 2.1**: existence of a constant-degree family of *combinatorial*
  expanders, measured by **edge expansion** `h(G)` (Definition 2.1) (random `d`-regular
  graphs, or the explicit zig-zag / Margulis families).
* **Theorem 2.3 (Cheeger's inequality)**: for a `d`-regular graph,
  `λ₁ ≤ d − h(G)²/(2d)`, together with the self-loop step of Corollary 2.4
  (adding `d` self-loops makes all eigenvalues nonnegative, so the
  second-largest-in-absolute-value `λ(G)` equals `λ₁`, and the degree doubles
  to `2d`). Mathlib has no Cheeger inequality for this graph model.

This section:

1. defines `edgeExpansion` (Definition 2.1) from a `ConstraintGraph`;
2. states Lemma 2.1 as the structure `EdgeExpanderSupply`;
3. states the per-graph Cheeger + self-loop step of Corollary 2.4 as the structure
   `CheegerTransform`;
4. proves that an `EdgeExpanderSupply` together with a `CheegerTransform` yields an
   `ExpanderGraphSupply` (`ExpanderGraphSupply.ofEdgeExpander`). -/

/-- The number of underlying edges of `G` crossing the cut `(X, Xᶜ)` — i.e. with
exactly one endpoint in `X` (counted with multiplicity).  This is Dinur's
`E(S, S̄)` (Definition 2.1): an underlying ordered endpoint pair `(a, b)` is a cut
edge iff exactly one of `a, b` lies in `X`. -/
def cutEdgeCount {V S : Type*} [DecidableEq V]
    (G : ConstraintGraph V S) (X : Finset V) : ℕ :=
  Multiset.card
    ((underlyingMultiset G).filter
      (fun p => (p.1 ∈ X ∧ p.2 ∉ X) ∨ (p.1 ∉ X ∧ p.2 ∈ X)))

/-- The **edge expansion** `h(G)` of a graph (Dinur Definition 2.1):
`h(G) = min_{S : 0 < |S| ≤ |V|/2} E(S, S̄)/|S|`.

We take the infimum (as a `Finset.inf'` / minimum over the nonempty family of
admissible cuts) of `E(S, S̄)/|S|` over nonempty `S` with `2|S| ≤ |V|`.  When no
such `S` exists (`|V| ≤ 1`) the expansion is `0`. -/
noncomputable def edgeExpansion {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) : ℝ :=
  let cuts : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card V)
  if h : cuts.Nonempty then
    cuts.inf' h (fun X => (G.cutEdgeCount X : ℝ) / X.card)
  else 0

/-- The empty cut has no crossing edges. -/
@[simp]
theorem cutEdgeCount_empty {V S : Type*} [DecidableEq V] (G : ConstraintGraph V S) :
    G.cutEdgeCount ∅ = 0 := by
  unfold cutEdgeCount
  simp

/-- The full cut (`X = univ`) has no crossing edges: no endpoint can lie outside
`univ`. -/
@[simp]
theorem cutEdgeCount_univ {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) : G.cutEdgeCount Finset.univ = 0 := by
  unfold cutEdgeCount
  simp

/-! ### The combinatorial bound `h(G) ≤ d` for a `d`-regular graph

For a `d`-regular graph, every cut has at most `d·|S|` crossing edges (each of the
`d·|S|` "half-edges" leaving `S` can cross at most once), so the edge expansion is
at most `d`. This gives the side condition `h ≤ 2d` of `cheegerLam_pos` (in the sharper
form `h ≤ d`); it is purely combinatorial.

The proof reindexes the multiset counts: writing `U = underlyingMultiset G`, the
filtered cardinality `cutEdgeCount X` equals `∑ p, [cut p]·count p U`, and the
degree sum `∑_{i∈X} ∑_j adjCount i j = d·|X|` equals
`∑ p, ([p.1∈X] + [p.2∈X])·count p U`. Pointwise, a cut pair contributes `1` to
the cut indicator and at least `1` to `[p.1∈X] + [p.2∈X]`, so the cut count is
dominated by the degree sum. -/

/-- The cardinality of a predicate-filtered slice of the underlying multiset,
written as a sum of `count`s over the (finite) product of vertices. -/
theorem card_filter_underlying_eq_sum {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (P : V × V → Prop) [DecidablePred P] :
    Multiset.card ((underlyingMultiset G).filter P) =
      ∑ p : V × V, (if P p then Multiset.count p (underlyingMultiset G) else 0) := by
  rw [← Multiset.sum_count_eq_card (s := Finset.univ)
      (m := (underlyingMultiset G).filter P) (by intro a _; exact Finset.mem_univ a)]
  exact Finset.sum_congr rfl (fun p _ => Multiset.count_filter)

/-- The "first-coordinate" half of the degree sum: summing `count (i, j)` over
`i ∈ X` and all `j` is the same as summing `count p` over all pairs whose first
coordinate lies in `X`. -/
theorem sum_count_fst_mem {V : Type*} [DecidableEq V] [Fintype V]
    (U : Multiset (V × V)) (X : Finset V) :
    (∑ i ∈ X, ∑ j : V, Multiset.count (i, j) U) =
      ∑ p : V × V, (if p.1 ∈ X then Multiset.count p U else 0) := by
  rw [Fintype.sum_prod_type]
  rw [show (∑ x : V, ∑ y : V, if (x, y).1 ∈ X then Multiset.count (x, y) U else 0)
        = ∑ x : V, (if x ∈ X then ∑ y : V, Multiset.count (x, y) U else 0) from
      Finset.sum_congr rfl (fun x _ => by split_ifs with h <;> simp)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The "second-coordinate" half of the degree sum: summing `count (j, i)` over
`i ∈ X` and all `j` is the same as summing `count p` over all pairs whose second
coordinate lies in `X`. -/
theorem sum_count_snd_mem {V : Type*} [DecidableEq V] [Fintype V]
    (U : Multiset (V × V)) (X : Finset V) :
    (∑ i ∈ X, ∑ j : V, Multiset.count (j, i) U) =
      ∑ p : V × V, (if p.2 ∈ X then Multiset.count p U else 0) := by
  rw [Fintype.sum_prod_type_right]
  rw [show (∑ y : V, ∑ x : V, if (x, y).2 ∈ X then Multiset.count (x, y) U else 0)
        = ∑ y : V, (if y ∈ X then ∑ x : V, Multiset.count (x, y) U else 0) from
      Finset.sum_congr rfl (fun y _ => by split_ifs with h <;> simp)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The degree sum over a vertex subset `X` equals the count-weighted sum of the
"endpoint multiplicity in `X`" `[p.1 ∈ X] + [p.2 ∈ X]` over all underlying pairs. -/
theorem sum_adjCount_eq_sum_endpoint {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (X : Finset V) :
    (∑ i ∈ X, ∑ j : V, G.adjCount i j) =
      ∑ p : V × V,
        ((if p.1 ∈ X then Multiset.count p (underlyingMultiset G) else 0) +
          (if p.2 ∈ X then Multiset.count p (underlyingMultiset G) else 0)) := by
  simp only [adjCount, Finset.sum_add_distrib]
  congr 1
  · exact sum_count_fst_mem (underlyingMultiset G) X
  · exact sum_count_snd_mem (underlyingMultiset G) X

/-- A cut pair `p` (exactly one endpoint in `X`) contributes `1` to the cut
indicator and at least `1 = [p.1∈X] + [p.2∈X]` to the endpoint-multiplicity sum;
a non-cut pair contributes `0` to the cut indicator.  Hence the cut indicator is
pointwise dominated by the endpoint multiplicity, weighted by any nonnegative
multiplicity. -/
theorem cut_indicator_le_endpoint {V : Type*} [DecidableEq V]
    (U : Multiset (V × V)) (X : Finset V) (p : V × V) :
    (if (p.1 ∈ X ∧ p.2 ∉ X) ∨ (p.1 ∉ X ∧ p.2 ∈ X) then Multiset.count p U else 0) ≤
      (if p.1 ∈ X then Multiset.count p U else 0) +
        (if p.2 ∈ X then Multiset.count p U else 0) := by
  by_cases h1 : p.1 ∈ X <;> by_cases h2 : p.2 ∈ X <;> simp [h1, h2]

/-- **`cutEdgeCount X ≤ d · |X|`** for a `d`-regular graph: the number of edges
crossing any cut is at most `d` times the size of the smaller side (each of the `d|X|`
half-edges leaving `X` crosses at most once). -/
theorem cutEdgeCount_le_degree_mul_card {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d) (X : Finset V) :
    G.cutEdgeCount X ≤ d * X.card := by
  have hsum : (∑ i ∈ X, ∑ j : V, G.adjCount i j) = d * X.card := by
    rw [Finset.sum_congr rfl (fun i _ => hreg i), Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  calc
    G.cutEdgeCount X
        = ∑ p : V × V,
            (if (p.1 ∈ X ∧ p.2 ∉ X) ∨ (p.1 ∉ X ∧ p.2 ∈ X)
              then Multiset.count p (underlyingMultiset G) else 0) := by
          unfold cutEdgeCount; exact card_filter_underlying_eq_sum G _
    _ ≤ ∑ p : V × V,
            ((if p.1 ∈ X then Multiset.count p (underlyingMultiset G) else 0) +
              (if p.2 ∈ X then Multiset.count p (underlyingMultiset G) else 0)) :=
          Finset.sum_le_sum
            (fun p _ => cut_indicator_le_endpoint (underlyingMultiset G) X p)
    _ = ∑ i ∈ X, ∑ j : V, G.adjCount i j := (sum_adjCount_eq_sum_endpoint G X).symm
    _ = d * X.card := hsum

/-- **`h(G) ≤ d`** for a `d`-regular graph (so in particular `h(G) ≤ 2d`, the side
condition of `cheegerLam_pos`).  The edge expansion is a minimum of ratios
`cutEdgeCount S / |S|`, each bounded by `d` via `cutEdgeCount_le_degree_mul_card`. -/
theorem edgeExpansion_le_degree {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d) :
    G.edgeExpansion ≤ (d : ℝ) := by
  rw [edgeExpansion]
  dsimp only
  split_ifs with h
  · obtain ⟨X, hX⟩ := h
    refine le_trans (Finset.inf'_le _ hX) ?_
    have hmem := Finset.mem_filter.mp hX
    have hXne : X.Nonempty := hmem.2.1
    have hcard : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hXne
    rw [div_le_iff₀ hcard]
    have hle : (G.cutEdgeCount X : ℝ) ≤ (d : ℝ) * X.card := by
      exact_mod_cast cutEdgeCount_le_degree_mul_card hreg X
    linarith
  · exact_mod_cast Nat.zero_le d

/-- Edge expansion is nonnegative: it is either `0` or a minimum of ratios of
nonnegative quantities (`cutEdgeCount ≥ 0`, `card > 0` on the admissible cuts). -/
theorem edgeExpansion_nonneg {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) : 0 ≤ G.edgeExpansion := by
  rw [edgeExpansion]
  dsimp only
  split_ifs with h
  · refine Finset.le_inf' h _ ?_
    intro X _
    positivity
  · exact le_refl 0

/-! ### From a spectral-gap witness to `lambda2 ≤ lam`

`lambda2` (Definition following Lemma 2.2) is `sup'` of `|eigenvalue i|` over all
indices except a chosen maximiser of the *signed* eigenvalue.  The following lemma
shows that the natural spectral-gap witness — a distinguished index `i₀` whose
eigenvalue is the (strict) top `> lam` and all *other* eigenvalues `≤ lam` in
absolute value — forces `lambda2 ≤ lam`.  Under the strict gap the chosen
maximiser is forced to equal `i₀`, so the surviving supremum ranges only over
`i ≠ i₀`, all bounded by `lam`. -/

/-- If `i₀` is a strict top eigenvalue index (`eigenvalues i ≤ eigenvalues i₀` for
all `i`, with `lam < eigenvalues i₀`) and every *other* eigenvalue is `≤ lam` in
absolute value, then `G.lambda2 ≤ lam`.  This turns the spectral-gap data used by
`expanderMixing_of_spectralGap` into the `lambda2` bound of the `Expander.lambda2_le`
field. -/
theorem lambda2_le_of_gap {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (lam : ℝ) (hlam : 0 ≤ lam) (i₀ : V)
    (hgaplt : lam < G.eigenvalues i₀)
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam) :
    G.lambda2 ≤ lam := by
  rw [lambda2]
  split_ifs with h h2
  · -- The chosen maximiser `m` of the signed eigenvalue must equal `i₀`.
    set m := ((Finset.univ : Finset V).exists_max_image G.eigenvalues h).choose with hm
    have hmspec := ((Finset.univ : Finset V).exists_max_image G.eigenvalues h).choose_spec
    -- `m` maximises the signed eigenvalue over all of `univ`.
    have hmmax : ∀ i : V, G.eigenvalues i ≤ G.eigenvalues m :=
      fun i => hmspec.2 i (Finset.mem_univ i)
    have hmi₀ : m = i₀ := by
      by_contra hne
      -- then |eigenvalues m| ≤ lam < eigenvalues i₀ ≤ eigenvalues m, contradiction
      have h1 : |G.eigenvalues m| ≤ lam := hgap m hne
      have h2' : G.eigenvalues i₀ ≤ G.eigenvalues m := hmmax i₀
      have h3 : G.eigenvalues m ≤ |G.eigenvalues m| := le_abs_self _
      linarith
    -- The supremum ranges over `univ.erase m = univ.erase i₀`, all bounded by `lam`.
    apply Finset.sup'_le
    intro i hi
    have hine : i ≠ m := Finset.ne_of_mem_erase hi
    rw [hmi₀] at hine
    exact hgap i hine
  · exact hlam
  · exact hlam

/-! ### A spectral-gap witness gives an `Expander`

The two non-numeric `Expander` fields, `lambda2_le` and `mixing`, both follow
from a single uniform spectral-gap *witness*: a distinguished top index `i₀`
whose eigenvector is the (normalized) all-ones vector with eigenvalue `D`, with a
gap `lam < D` and all other eigenvalues `≤ lam` in absolute value. We
record this witness and prove that it yields an `Expander`, using `lambda2_le_of_gap`
(for `lambda2_le`) and `expanderMixing_of_spectralGap` (for `mixing`). The Cheeger
transform then reduces to producing the witness for the self-looped graph. -/

/-- A **spectral-gap witness** for a `D`-regular graph `G` at second-eigenvalue
bound `lam`: the all-ones top eigenvector with eigenvalue `D`, a strict gap
`lam < D`, and every other eigenvalue `≤ lam` in absolute value. These are the
spectral facts that `expanderMixing_of_spectralGap` (the mixing lemma) and
`lambda2_le_of_gap` (the `lambda2` bound) use.

For `G` on `Fin n` this is the spectral conclusion of Cheeger's inequality
together with the self-loop step (which makes `i₀` the top, eigenvalue `D = 2d`,
all others nonnegative and `≤ cheegerLam`). -/
structure SpectralGapWitness {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (D : ℕ) (lam : ℝ) where
  /-- The eigenvalue bound is nonnegative. -/
  lam_nonneg : 0 ≤ lam
  /-- The distinguished top eigenvector index. -/
  i₀ : V
  /-- The `i₀`-th eigenvector is the normalized all-ones vector (the Perron
  eigenvector of a regular graph). -/
  top_eigenvector :
    (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
      = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V)
  /-- The top eigenvalue equals the degree `D`. -/
  top_eigenvalue : G.eigenvalues i₀ = (D : ℝ)
  /-- The gap is strict: `lam < D` (so `i₀` is the *strict* top). -/
  gap_lt : lam < (D : ℝ)
  /-- Every other eigenvalue is `≤ lam` in absolute value. -/
  gap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam

/-- **A spectral-gap witness builds an `Expander`.** `regular` is supplied, `lambda2_le`
is `lambda2_le_of_gap`, and `mixing` is `expanderMixing_of_spectralGap`. -/
def Expander.ofSpectralGapWitness {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {D : ℕ} {lam : ℝ}
    (hreg : G.IsRegularWithLoops D) (W : SpectralGapWitness G D lam) :
    Expander V S D lam where
  graph := G
  regular := hreg
  lambda2_le :=
    lambda2_le_of_gap G lam W.lam_nonneg W.i₀
      (W.top_eigenvalue ▸ W.gap_lt) W.gap
  mixing :=
    expanderMixing_of_spectralGap G D lam W.lam_nonneg W.i₀
      W.top_eigenvector W.top_eigenvalue W.gap

/-- **A `SpectralGapWitness` for a self-looped graph from two spectral
inputs.** For a `d`-regular `G` (with `2c ≥ d`, so the self-looped spectrum is
`≥ 0`), the witness for `addSelfLoopsCount G c` at degree `d + 2c` and eigenvalue bound
`lam` follows from two facts taken as hypotheses:

* **Top eigenvector**: a top index `i₀` whose eigenvector is the normalized all-ones vector
  with eigenvalue `d + 2c` (`htop`, `htopval`). Existence of *an* index with this
  eigenvalue is `exists_top_index_addSelfLoopsCount`; identifying its eigenvector with the
  all-ones vector needs simplicity of the top eigenvalue.
* **Cheeger upper bound**: the *signed* bound `eigenvalues i ≤ lam` for every
  non-top index (`hcheeger`).

The absolute `gap` bound comes from `abs_eigenvalues_addSelfLoopsCount_le` (signed upper
bound + nonnegativity of the spectrum), and `lam_nonneg`/`gap_lt` from the numeric
hypotheses. -/
def spectralGapWitness_addSelfLoopsCount {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    {c : ℕ} (hc : d ≤ 2 * c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : lam < ((d + 2 * c : ℕ) : ℝ))
    (i₀ : V)
    (htop :
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (htopval : (addSelfLoopsCount G c).eigenvalues i₀ = ((d + 2 * c : ℕ) : ℝ))
    (hcheeger : ∀ i : V, i ≠ i₀ → (addSelfLoopsCount G c).eigenvalues i ≤ lam) :
    SpectralGapWitness (addSelfLoopsCount G c) (d + 2 * c) lam where
  lam_nonneg := hlam
  i₀ := i₀
  top_eigenvector := htop
  top_eigenvalue := htopval
  gap_lt := hlt
  gap := fun i hi =>
    abs_eigenvalues_addSelfLoopsCount_le hreg hc i (hcheeger i hi)

/-- **A `SpectralGapWitness` for a self-looped graph from connectivity and
the signed Cheeger bound.**

For a `d`-regular `G` on a nonempty vertex type whose self-looped adjacency matrix
is *irreducible* (strongly connected), the Perron theorem
`exists_top_index_eigenvectorBasis_eq_normalizedAllOnes` gives a top index `i₀` with
`eigenvalues i₀ = d + 2c` and `eigenvectorBasis i₀ = (√n)⁻¹ • 𝟙`, which are the
`top_eigenvalue` and `top_eigenvector` fields. The remaining hypotheses are:

* `hsign`: the Perron sign normalization (the all-ones coefficient at any top
  index is nonnegative), needed because mathlib's sorted eigenbasis fixes eigenvectors
  only up to sign;
* `hcheeger`: the *signed* Cheeger upper bound `eigenvalues i ≤ lam` for every
  non-top index (relative to *any* Perron index), which is the converse Cheeger inequality.

The absolute `gap` bound is then `abs_eigenvalues_addSelfLoopsCount_le` (signed bound +
nonnegativity), and `lam_nonneg`/`gap_lt` are the numeric hypotheses. -/
noncomputable def spectralGapWitness_addSelfLoopsCount_of_irreducible {V S : Type*}
    [DecidableEq V] [Fintype V] [Nonempty V] {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hc : d ≤ 2 * c) {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : lam < ((d + 2 * c : ℕ) : ℝ))
    (hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : V) (a : ℝ),
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = a • indicatorVec (Finset.univ : Finset V) → 0 ≤ a)
    (hcheeger : ∀ i₀ : V, (addSelfLoopsCount G c).eigenvalues i₀ = ((d + 2 * c : ℕ) : ℝ) →
      ∀ i : V, i ≠ i₀ → (addSelfLoopsCount G c).eigenvalues i ≤ lam) :
    SpectralGapWitness (addSelfLoopsCount G c) (d + 2 * c) lam :=
  let h :=
    exists_top_index_eigenvectorBasis_eq_normalizedAllOnes
      (isRegularWithLoops_addSelfLoopsCount hreg c) hirr hsign
  spectralGapWitness_addSelfLoopsCount hreg hc hlam hlt h.choose h.choose_spec.2
    h.choose_spec.1 (hcheeger h.choose h.choose_spec.1)

/-- **Lemma 2.1 (Dinur).** A family `{Xₙ}` of `d₀`-regular graphs on `Fin n` with edge
expansion at least `h₀ > 0` for every `n ≥ 2` (the paper also asks for polynomial-time
constructibility, which is not recorded here).

This is the *combinatorial* expander existence statement (edge expansion, not the
spectral gap). An instance is `exists_edgeExpanderSupply` in
`Expanders.ZigZag.Dinur.Supply`. -/
structure EdgeExpanderSupply (S : Type*) where
  /-- The uniform (constant) degree `d₀`. -/
  d : ℕ
  /-- The uniform edge-expansion lower bound `h₀`. -/
  h : ℝ
  /-- The degree is positive. -/
  d_pos : 0 < d
  /-- The edge-expansion bound is positive (`h₀ > 0`). -/
  h_pos : 0 < h
  /-- For each vertex count `n`, a `d₀`-regular graph on `Fin n`. -/
  graph : ∀ n : ℕ, ConstraintGraph (Fin n) S
  /-- Each graph is `d₀`-regular. -/
  regular : ∀ n : ℕ, (graph n).IsRegularWithLoops d
  /-- Each graph on `n ≥ 2` vertices has edge expansion at least `h₀`. (A graph on
  `≤ 1` vertex has no admissible cut, so `edgeExpansion = 0` there and no uniform
  `h₀ > 0` could hold; the preprocessing applies expanders only to non-trivial
  instances.) -/
  expansion_ge : ∀ n : ℕ, 2 ≤ n → h ≤ (graph n).edgeExpansion

/-- **Theorem 2.3 (Cheeger) + the self-loop step of Corollary 2.4.**

Given a `d`-regular graph `G` on `Fin n` with edge expansion `≥ h > 0`, the
Cheeger inequality `λ₁ ≤ d − h²/(2d)` together with the self-loop step
(add `d` self-loops, doubling the degree to `2d` and making every eigenvalue
nonnegative, so `λ(G') = λ₁(G')`) produces a `2d`-regular *spectral* expander
`G'` on the same vertices `Fin n` with `λ(G') ≤ 2d − h²/(4d) < 2d`.

This structure records the per-graph transform as one function field: for
each `n ≥ 2` it returns a spectral `Expander (Fin n) S (2d) lam` at one fixed
eigenvalue bound `lam` with `0 < lam < 2d`. The spectral content (Cheeger; eigenvalue
nonnegativity after self-loops; the mixing lemma) lives inside the returned `Expander`. -/
structure CheegerTransform (S : Type*) (d : ℕ) (h : ℝ) where
  /-- The uniform second-eigenvalue bound delivered by Cheeger + self-loops. -/
  lam : ℝ
  /-- The eigenvalue bound is positive. -/
  lam_pos : 0 < lam
  /-- The eigenvalue bound is a spectral gap below the doubled degree
  `2d` (`λ < 2d`, the conclusion `λ₀ < d₀'` of Corollary 2.4). -/
  lam_lt : lam < (2 * d : ℝ)
  /-- The Cheeger transform: from any `d`-regular edge-`h`-expander on `Fin n`
  (`n ≥ 2`), produce a `2d`-regular spectral `lam`-expander on `Fin n`. -/
  transform :
    ∀ n : ℕ, 2 ≤ n → ∀ G : ConstraintGraph (Fin n) S,
      G.IsRegularWithLoops d → h ≤ G.edgeExpansion →
        Expander (Fin n) S (2 * d) lam

/-- **Corollary 2.4 from Lemma 2.1 and Theorem 2.3.** An edge-expander family
(Lemma 2.1) together with the Cheeger + self-loop transform (Theorem 2.3) yields
a spectral expander supply at degree `2d₀` and eigenvalue bound `lam`. -/
def ExpanderGraphSupply.ofEdgeExpander {S : Type*}
    (E : EdgeExpanderSupply S) (C : CheegerTransform S E.d E.h) :
    ExpanderGraphSupply S where
  d := 2 * E.d
  lam := C.lam
  d_pos := by have := E.d_pos; omega
  lam_pos := C.lam_pos
  lam_lt_d := by exact_mod_cast C.lam_lt
  expander := fun n hn => C.transform n hn (E.graph n) (E.regular n) (E.expansion_ge n hn)

/-- Existence of a spectral expander supply follows from existence of an
edge-expander family (Lemma 2.1) and a Cheeger transform (Theorem 2.3). -/
theorem exists_expanderGraphSupply_of_edgeExpander {S : Type*}
    (hE : Nonempty (EdgeExpanderSupply S))
    (hC : ∀ E : EdgeExpanderSupply S, Nonempty (CheegerTransform S E.d E.h)) :
    Nonempty (ExpanderGraphSupply S) :=
  hE.elim fun E => (hC E).elim fun C => ⟨ExpanderGraphSupply.ofEdgeExpander E C⟩

/-! ## The Cheeger value

Deriving Corollary 2.4 from Cheeger's inequality needs the two inputs of the reduction above
(`exists_expanderGraphSupply_of_edgeExpander`): an `EdgeExpanderSupply` (Lemma 2.1) and a
`CheegerTransform` (Theorem 2.3). This section and the next ones prove the elementary
parts of Cheeger's inequality. -/

/-- The **Cheeger eigenvalue value** at the doubled degree `2d`:
`cheegerLam d h = 2d − h²/(4d)`.  This is `2d − h²/(2·(2d))`, the bound Cheeger's
inequality (Theorem 2.3, `λ₁ ≤ D − h²/(2D)`) gives at degree `D = 2d`. -/
noncomputable def cheegerLam (d : ℕ) (h : ℝ) : ℝ :=
  (2 * d : ℝ) - h ^ 2 / (4 * d)

/-- The Cheeger value is **strictly below** the doubled degree `2d`, since the subtracted
term `h²/(4d)` is strictly positive when `0 < h` and `0 < d`. -/
theorem cheegerLam_lt {d : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    cheegerLam d h < (2 * d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : 0 < h ^ 2 / (4 * d) := by positivity
  unfold cheegerLam
  linarith

/-- The Cheeger value is **strictly positive** provided the edge expansion is not
too large relative to the degree (`h ≤ 2d`, which holds for a `d`-regular graph
since every cut has at most `d|S|` crossing edges, so `h(G) ≤ d ≤ 2d`).  Then
`h²/(4d) ≤ (2d)²/(4d) = d < 2d`, so `2d − h²/(4d) > 0`. -/
theorem cheegerLam_pos {d : ℕ} {h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hhd : h ≤ (2 * d : ℝ)) : 0 < cheegerLam d h := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold cheegerLam
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg h, mul_pos hd' hd']

/-! ### The cut test vector `x_S = 𝟙_S − (|S|/|V|)·𝟙`, orthogonal to the all-ones vector

For a cut `S ⊆ V`, the **balanced test vector** `x_S = 𝟙_S − (|S|/n)·𝟙_V` is the
standard Rayleigh-quotient test vector of Cheeger's inequality. It is orthogonal
to the all-ones (top) eigenvector, and its squared norm is
`|S|·(1 − |S|/n)`. These finite computations are used in the Rayleigh upper bound from the
cut below.

We work with `indicatorVec` (from `PCP.Dinur.Spectral.MixingLemma`), using
`inner_indicatorVec` for the cross terms. -/

/-- The balanced cut test vector `x_S = 𝟙_S − (|S|/|V|)·𝟙_V` in `EuclideanSpace ℝ V`. -/
noncomputable def cutTestVec {V : Type*} [DecidableEq V] [Fintype V] (S : Finset V) :
    EuclideanSpace ℝ V :=
  indicatorVec S - ((S.card : ℝ) / (Fintype.card V)) • indicatorVec (Finset.univ : Finset V)

/-- The inner product of the all-ones vector with the cut test vector vanishes:
`⟪𝟙_V, x_S⟫ = |S| − (|S|/n)·n = 0` (for `n = |V| > 0`). -/
theorem inner_allOnes_cutTestVec {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (hV : 0 < Fintype.card V) :
    (⟪indicatorVec (Finset.univ : Finset V), cutTestVec S⟫) = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [cutTestVec, inner_sub_right, inner_smul_right]
  rw [inner_indicatorVec, inner_indicatorVec]
  rw [Finset.univ_inter, Finset.univ_inter, Finset.card_univ]
  field_simp
  ring

/-- The cut test vector is orthogonal to the normalized all-ones vector `(√n)⁻¹·𝟙_V`, the
`SpectralGapWitness.top_eigenvector`. This is the `hperp` hypothesis of
`quadForm_le_of_perp_top_add_smul_one` at the top index. -/
theorem inner_normAllOnes_cutTestVec {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (hV : 0 < Fintype.card V) :
    (⟪(Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V),
        cutTestVec S⟫) = 0 := by
  rw [inner_smul_left, inner_allOnes_cutTestVec S hV]
  simp

/-- The squared norm of the cut test vector is the cut "variance"
`‖x_S‖² = |S| − |S|²/n = |S|·(1 − |S|/n)`. -/
theorem normSq_cutTestVec {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (hV : 0 < Fintype.card V) :
    ‖cutTestVec S‖ ^ 2 = (S.card : ℝ) - (S.card : ℝ) ^ 2 / (Fintype.card V) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [← real_inner_self_eq_norm_sq, cutTestVec]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  rw [inner_indicatorVec, inner_indicatorVec, inner_indicatorVec, inner_indicatorVec]
  rw [Finset.inter_self, Finset.inter_univ, Finset.univ_inter, Finset.inter_self,
    Finset.card_univ]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-! ### The Rayleigh upper bound at a cut test vector (easy direction)

If the normalized all-ones vector is the top eigenvector and every other eigenvalue is
`≤ c₀`, then the quadratic form of the shifted operator `A + c·I` (the self-loop shift) at
the balanced test vector `x_S ⟂ 𝟙` is at most `(c₀ + c)·‖x_S‖²`. This is the easy half
of Courant–Fischer (`quadForm_le_of_perp_top`) transported through the diagonal
shift; the converse Cheeger inequality is a different argument (a sweep over level sets). -/

/-- **Rayleigh bound at a cut (easy direction).** If the normalized all-ones
vector is the eigenvector of `G.adjCountMatrix` at index `i₀` and every other
eigenvalue is `≤ c₀`, then for any cut `S` the quadratic form of the
diagonal-shifted operator `A + c·I` at the balanced test vector `x_S` is at most
`(c₀ + c)·‖x_S‖²`.

This composes `inner_normAllOnes_cutTestVec` (orthogonality of `x_S` to the
normalized all-ones vector) with `Spectral.quadForm_le_of_perp_top_add_smul_one` (the
shifted Courant–Fischer upper bound). The converse Cheeger inequality
`λ₂ ≤ 2d − h²/(4d)` is not proved here. -/
theorem cutTestVec_shifted_rayleigh_le {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (c₀ c : ℝ) (i₀ : V) (hV : 0 < Fintype.card V)
    (htop : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → G.eigenvalues i ≤ c₀)
    (cut : Finset V) :
    (⟪cutTestVec cut,
        Matrix.toEuclideanLin (G.adjCountMatrix + c • (1 : Matrix V V ℝ))
          (cutTestVec cut)⟫) ≤ (c₀ + c) * ‖cutTestVec cut‖ ^ 2 := by
  have hperp :
      (⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
          cutTestVec cut⟫) = 0 := by
    rw [htop]
    exact inner_normAllOnes_cutTestVec cut hV
  exact Spectral.quadForm_le_of_perp_top_add_smul_one G.adjCountMatrix
    G.isHermitian_adjCountMatrix c₀ c i₀ hgap (cutTestVec cut) hperp

/-! ### The Laplacian quadratic form at a cut test vector: `⟪x_S, L x_S⟫ = cut(S)`

For the graph Laplacian `L = d·I − A`, the quadratic form of the balanced cut test vector
`x_S` equals the (multiset-weighted) number of crossing edges:
`2·⟪x_S, L x_S⟫ = ∑_{i,j} adjCount i j · ((𝟙_S)_i − (𝟙_S)_j)²`, and each
summand `((𝟙_S)_i − (𝟙_S)_j)²` is the **cut indicator** (1 iff exactly one of
`i, j` lies in `S`). Since `adjCount` counts each edge in both directions, the right side is
`2 · cutEdgeCount S`, so `⟪x_S, L x_S⟫ = cutEdgeCount S`
(`laplacian_cutTestVec_eq_cutEdgeCount`).

Divided by `‖x_S‖² = |S|(1−|S|/n)` (`normSq_cutTestVec`), this is the Rayleigh quotient of
`L` at `x_S` (`rayleigh_cutTestVec_eq`). -/

/-- The coordinate difference of the balanced cut test vector equals the coordinate
difference of the raw indicator: the `(|S|/n)·𝟙` shift cancels.
`x_S i − x_S j = (𝟙_S)_i − (𝟙_S)_j`. -/
theorem cutTestVec_sub_coord {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (i j : V) :
    cutTestVec S i - cutTestVec S j = indicatorVec S i - indicatorVec S j := by
  simp only [cutTestVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    indicatorVec_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> (simp_all; try ring)

/-- The squared indicator difference is the **cut indicator**:
`((𝟙_S)_i − (𝟙_S)_j)² = 1` iff exactly one of `i, j` lies in `S`, else `0`. -/
theorem indicatorVec_sub_sq_eq_cut {V : Type*} [DecidableEq V] [Fintype V]
    (S : Finset V) (i j : V) :
    (indicatorVec S i - indicatorVec S j) ^ 2 =
      (if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then (1 : ℝ) else 0) := by
  simp only [indicatorVec_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all

/-- **Laplacian numerator.**  For a `d`-regular graph,
`2·(d·‖x_S‖² − ⟪x_S, A x_S⟫) = ∑_{i,j} adjCount i j · [cut edge (i,j)]`.
Combines the Laplacian identity `two_degree_sub_quadForm_eq` with
`cutTestVec_sub_coord` and `indicatorVec_sub_sq_eq_cut`. -/
theorem two_laplacian_cutTestVec_eq_cutSum {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (cut : Finset V) :
    2 * ((d : ℝ) * ‖cutTestVec cut‖ ^ 2 -
        ⟪cutTestVec cut, Matrix.toEuclideanLin G.adjCountMatrix (cutTestVec cut)⟫) =
      ∑ i, ∑ j, (G.adjCount i j : ℝ) *
        (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0) := by
  rw [two_degree_sub_quadForm_eq hreg]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cutTestVec_sub_coord, indicatorVec_sub_sq_eq_cut]

/-- The cut predicate `[(i∈cut ∧ j∉cut) ∨ (i∉cut ∧ j∈cut)]` is symmetric in
`i, j` (it depends only on the unordered pair). -/
theorem cutPred_symm {V : Type*} [DecidableEq V] (cut : Finset V) (i j : V) :
    ((i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut)) ↔
      ((j ∈ cut ∧ i ∉ cut) ∨ (j ∉ cut ∧ i ∈ cut)) := by
  tauto

/-- The `count (i,j)`-weighted cut-indicator double sum equals `cutEdgeCount cut`:
reindex `card_filter_underlying_eq_sum` to a `Fintype` double sum. -/
theorem cutCount_fst_eq_cutEdgeCount {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (cut : Finset V) :
    (∑ i, ∑ j, (Multiset.count (i, j) (underlyingMultiset G) : ℝ) *
        (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0)) =
      (G.cutEdgeCount cut : ℝ) := by
  rw [cutEdgeCount, card_filter_underlying_eq_sum G _]
  push_cast
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hcut : (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) <;> simp [hcut]

/-- The `count (j,i)`-weighted (transposed) cut-indicator double sum also equals
`cutEdgeCount cut`: swap the summation indices and use the cut-predicate symmetry. -/
theorem cutCount_snd_eq_cutEdgeCount {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (cut : Finset V) :
    (∑ i, ∑ j, (Multiset.count (j, i) (underlyingMultiset G) : ℝ) *
        (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0)) =
      (G.cutEdgeCount cut : ℝ) := by
  rw [Finset.sum_comm]
  rw [← cutCount_fst_eq_cutEdgeCount G cut]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [if_congr (cutPred_symm cut j i) rfl rfl]

/-- **The `adjCount`-weighted crossing-edge sum equals `2·cutEdgeCount`.**
`adjCount i j = count(i,j) + count(j,i)` double-counts the unordered pair, and the
cut indicator is symmetric, so the ordered double sum is *twice* the
`cutEdgeCount`.  Splits into `cutCount_fst_eq_cutEdgeCount` +
`cutCount_snd_eq_cutEdgeCount`. -/
theorem cutSum_eq_two_cutEdgeCount {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (cut : Finset V) :
    (∑ i, ∑ j, (G.adjCount i j : ℝ) *
        (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0)) =
      2 * (G.cutEdgeCount cut : ℝ) := by
  have hsplit :
      (∑ i, ∑ j, (G.adjCount i j : ℝ) *
          (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0)) =
        (∑ i, ∑ j, (Multiset.count (i, j) (underlyingMultiset G) : ℝ) *
            (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0)) +
          (∑ i, ∑ j, (Multiset.count (j, i) (underlyingMultiset G) : ℝ) *
            (if (i ∈ cut ∧ j ∉ cut) ∨ (i ∉ cut ∧ j ∈ cut) then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold adjCount
    push_cast
    ring
  rw [hsplit, cutCount_fst_eq_cutEdgeCount, cutCount_snd_eq_cutEdgeCount]
  ring

/-- **Laplacian numerator, closed form.**  For a `d`-regular graph,
the Laplacian quadratic form of the balanced cut test vector equals the
crossing-edge count:
`d·‖x_S‖² − ⟪x_S, A x_S⟫ = cutEdgeCount(S)`. -/
theorem laplacian_cutTestVec_eq_cutEdgeCount {V S : Type*} [DecidableEq V]
    [Fintype V] {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (cut : Finset V) :
    (d : ℝ) * ‖cutTestVec cut‖ ^ 2 -
        ⟪cutTestVec cut, Matrix.toEuclideanLin G.adjCountMatrix (cutTestVec cut)⟫ =
      (G.cutEdgeCount cut : ℝ) := by
  have h := two_laplacian_cutTestVec_eq_cutSum hreg cut
  rw [cutSum_eq_two_cutEdgeCount] at h
  linarith

/-- **The adjacency quadratic form at a cut test vector, closed form.**  Rearranging
`laplacian_cutTestVec_eq_cutEdgeCount`:
`⟪x_S, A x_S⟫ = d·‖x_S‖² − cutEdgeCount(S)`. -/
theorem quadForm_cutTestVec_eq {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (cut : Finset V) :
    ⟪cutTestVec cut, Matrix.toEuclideanLin G.adjCountMatrix (cutTestVec cut)⟫ =
      (d : ℝ) * ‖cutTestVec cut‖ ^ 2 - (G.cutEdgeCount cut : ℝ) := by
  have h := laplacian_cutTestVec_eq_cutEdgeCount hreg cut
  linarith

/-- **The Rayleigh quotient at a cut equals `d − cutEdgeCount(S)/‖x_S‖²`.** For a
nonzero cut test vector (`0 < ‖x_S‖²`, i.e. `S` is a proper nonempty cut), the
Rayleigh quotient of the adjacency operator at `x_S` is
`⟪x_S, A x_S⟫ / ‖x_S‖² = d − cutEdgeCount(S)/‖x_S‖²`.

Since `x_S ⟂ 𝟙`, Courant–Fischer bounds this quotient by `λ₂`, which is the easy direction
of Cheeger's inequality. The bound `λ₂ ≤ cheegerLam` needed for `CheegerTransform` is the
converse direction, which is not proved in this file. -/
theorem rayleigh_cutTestVec_eq {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (cut : Finset V) (hpos : 0 < ‖cutTestVec cut‖ ^ 2) :
    ⟪cutTestVec cut, Matrix.toEuclideanLin G.adjCountMatrix (cutTestVec cut)⟫ /
        ‖cutTestVec cut‖ ^ 2 =
      (d : ℝ) - (G.cutEdgeCount cut : ℝ) / ‖cutTestVec cut‖ ^ 2 := by
  rw [quadForm_cutTestVec_eq hreg]
  rw [sub_div, mul_div_assoc, div_self (ne_of_gt hpos), mul_one]

/-- The edge-expansion bound `h₀` of an `EdgeExpanderSupply` is at most its degree
`d₀`, by `edgeExpansion_le_degree` applied to the `n = 2` graph of the family (the
smallest with an admissible cut) together with `expansion_ge`. In particular
`E.h ≤ 2·E.d`, the side condition of `cheegerLam_pos`. -/
theorem EdgeExpanderSupply.h_le_degree {S : Type*} (E : EdgeExpanderSupply S) :
    E.h ≤ (E.d : ℝ) :=
  le_trans (E.expansion_ge 2 (le_refl 2)) (edgeExpansion_le_degree (E.regular 2))

/-- Consequently `E.h ≤ 2·E.d`, the exact side condition of `cheegerLam_pos`. -/
theorem EdgeExpanderSupply.h_le_two_degree {S : Type*} (E : EdgeExpanderSupply S) :
    E.h ≤ (2 * E.d : ℝ) := by
  have h1 := E.h_le_degree
  have h2 : (0 : ℝ) ≤ (E.d : ℝ) := by exact_mod_cast Nat.zero_le E.d
  linarith

/-- The Cheeger eigenvalue bound `cheegerLam E.d E.h` of a supply is a spectral gap:
`0 < cheegerLam E.d E.h < 2·E.d`; the lower bound uses `h_le_two_degree`. -/
theorem EdgeExpanderSupply.cheegerLam_mem {S : Type*} (E : EdgeExpanderSupply S) :
    0 < cheegerLam E.d E.h ∧ cheegerLam E.d E.h < (2 * E.d : ℝ) :=
  ⟨cheegerLam_pos E.d_pos E.h_pos E.h_le_two_degree,
    cheegerLam_lt E.d_pos E.h_pos⟩

-- Lemma 2.1 of Dinur (existence, `exists_edgeExpanderSupply`) is proved in
-- `Expanders.ZigZag.Dinur.Supply` via the explicit RVW affine-plane zig-zag construction,
-- which imports this file's `EdgeExpanderSupply`. Corollary 2.4 (`exists_expanderGraphSupply`,
-- `exists_expanderFamily`) is proved in `Expanders.ZigZag.Dinur.Spectral` by applying
-- `expander_of_connected_signfree` to that family, without the structures below.

/-- **The per-graph Cheeger spectral output** (Dinur Theorem 2.3 + the self-loop step of
Corollary 2.4).

For a `d`-regular edge-`h`-expander `G` on `Fin n`, the Cheeger inequality
`λ₁ ≤ d − h²/(2d)` together with the self-loop step (doubling
the degree to `2d` and making every eigenvalue nonnegative) produces:

* a `2d`-regular graph `G'` on `Fin n` (`graph`, `regular`), and
* a `SpectralGapWitness G' (2d) (cheegerLam d h)` (`witness`): the all-ones top
  eigenvector at eigenvalue `2d`, a strict gap `cheegerLam d h < 2d`, and every
  other eigenvalue `≤ cheegerLam d h` in absolute value.

It combines Cheeger's inequality and the nonnegativity of the self-looped spectrum in the
form (`SpectralGapWitness`) used by `Expander.ofSpectralGapWitness`, which then supplies
the `Expander` fields `lambda2_le` and `mixing`. -/
structure CheegerSpectralOutput {S : Type*} (n : ℕ) (G : ConstraintGraph (Fin n) S)
    (d : ℕ) (h : ℝ) where
  /-- The self-looped graph `G'` of degree `2d`. -/
  graph : ConstraintGraph (Fin n) S
  /-- `G'` is `2d`-regular. -/
  regular : graph.IsRegularWithLoops (2 * d)
  /-- The Cheeger + self-loop spectral-gap witness for `G'` at eigenvalue bound
  `cheegerLam d h`. -/
  witness : SpectralGapWitness graph (2 * d) (cheegerLam d h)

/-- A `CheegerSpectralOutput` for `G` yields the spectral
`Expander (Fin n) S (2d) (cheegerLam d h)` that the `transform` field needs; the
`Expander` fields (`lambda2_le` via `lambda2_le_of_gap`, `mixing` via
`expanderMixing_of_spectralGap`) come from `Expander.ofSpectralGapWitness`. -/
noncomputable def CheegerSpectralOutput.toExpander {S : Type*} {n : ℕ}
    {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (C : CheegerSpectralOutput n G d h) :
    Expander (Fin n) S (2 * d) (cheegerLam d h) :=
  Expander.ofSpectralGapWitness C.regular C.witness

/-- **`CheegerSpectralOutput` from connectivity and the signed Cheeger bound**, for `d = 2c`
(`c` self-loops per vertex, each counted twice by `adjCount`, so `addSelfLoopsCount G c` is
`(d + 2c) = 2d`-regular). The self-looped graph `G' = addSelfLoopsCount G c` gives the
`graph`/`regular` fields, and its spectral-gap witness is
`spectralGapWitness_addSelfLoopsCount_of_irreducible`, so
`top_eigenvector`/`top_eigenvalue` come from the Perron theorem. The remaining hypotheses
are connectivity (`hirr`), the Perron sign (`hsign`), and the signed Cheeger upper bound
(`hcheeger`, the converse Cheeger inequality). -/
noncomputable def cheegerSpectralOutput_of_irreducible {S : Type*} (n : ℕ)
    [Nonempty (Fin n)] {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hd2 : 2 * c = d)
    (hpos : 0 < cheegerLam d h) (hlt : cheegerLam d h < (2 * d : ℝ))
    (hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : Fin n) (a : ℝ),
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Fin n))
        = a • indicatorVec (Finset.univ : Finset (Fin n)) → 0 ≤ a)
    (hcheeger : ∀ i₀ : Fin n,
      (addSelfLoopsCount G c).eigenvalues i₀ = ((d + 2 * c : ℕ) : ℝ) →
        ∀ i : Fin n, i ≠ i₀ →
          (addSelfLoopsCount G c).eigenvalues i ≤ cheegerLam d h) :
    CheegerSpectralOutput n G d h := by
  have hdeg : d + 2 * c = 2 * d := by omega
  have hc : d ≤ 2 * c := by omega
  have hlt' : cheegerLam d h < ((d + 2 * c : ℕ) : ℝ) := by
    rw [hdeg]; push_cast; exact hlt
  refine
    { graph := addSelfLoopsCount G c
      regular := ?_
      witness := ?_ }
  · rw [← hdeg]; exact isRegularWithLoops_addSelfLoopsCount hreg c
  · rw [← hdeg]
    exact
      spectralGapWitness_addSelfLoopsCount_of_irreducible hreg hc (le_of_lt hpos) hlt'
        hirr hsign hcheeger


-- `Expanders.ZigZag.Dinur.Spectral` builds the Dinur spectral expander family without the
-- hypotheses `hsign` and `hirr`, via `expander_of_connected_signfree` (connectivity follows
-- from positive edge expansion).


end ConstraintGraph
end
end PCP.Dinur
