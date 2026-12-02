import UniqueGames.DKKMS.Weighted.Bundled
import Expanders.Cayley.DisjointConnections

/-!
# The quasirandom blow-up datum

To simulate a *weighted* game by an *unweighted* one, whose value is a uniform average over a
`Finset (A × B)` (module `UniqueGames.DKKMS.Applications.Unweighted`), each left vertex `a` becomes
`K` copies, each right vertex `b` becomes `T` copies, and the weighted edge `e` is simulated by a
set `edgeSet e ⊆ copies(left e) × copies(right e)` whose *size* carries the weight.  This file
defines the combinatorial object that construction needs (`QuasirandomBlowup`) and proves that it
exists; no game, assignment or value appears below.

## Why the blocks must be joined by a sparse quasirandom graph

Joining every copy of `a` to every copy of `b` realizes only weight arrays of the form
`w e ∝ K a * K b`; `UniqueGames.DKKMS.rankOne_cross_eq` and
`UniqueGames.DKKMS.not_rankOne_fourCycle` show that this is a real obstruction (the four-cycle
with weights `2/5, 1/10, 1/10, 2/5` is not rank one).  Using a *sparse* `edgeSet e` of prescribed
size removes the obstruction, at the price of a soundness loss: an assignment of the blow-up is
rounded to one of the weighted game by giving each vertex the label of a random copy, and the
rounding error is exactly the failure of `edgeSet e` to be quasirandom inside the full product.

`QuasirandomBlowup.mixing` is that quasirandomness, summed over the edges: for *every* pair of
copy-colourings `φ`, `ψ` and *every* family of accepting relations `R`, the number of
`edgeSet`-pairs accepted is at most the expected number under the full product, plus `η` times
the total number of pairs. The construction proves a comparison for each edge and sums these
inequalities. Uniformity over the copy-colourings and accepting relations uses the fixed alphabet
sizes `sA`, `sB`: the rectangle bound has error factor `lam * sqrt (sA * sB)`, chosen to be at most
`η`. The relations act on labels, rather than arbitrary pairs of copies, so their pullbacks are
constrained by those alphabet sizes.

## Why a one-sided blow-up does not suffice

The weighted-to-uniform transfer `UniqueGames.KhotODonnell.exists_outer_of_weightedData` blows up
one side only and rounds by giving each original vertex the label that a *maximum* over its copies
attains, which is legitimate because the value splits over the left vertices.  For that argument
to apply to an edge `e`, the simulating set must be the whole product `copies(a) × S e` in the
left coordinate, which forces all edges at `a` to have equal weight; carrying the multiplicity on
both sides gives `m e ∝ K a * T b`, the rank-one array excluded by
`UniqueGames.DKKMS.not_rankOne_fourCycle`.  So the weight is carried by a set that is sparse in at
least one coordinate, and quasirandomness, not a maximum, controls the rounding.

The one-sided version of `mixing` is false: with only `copies(b)` blown up, the sets simulating the
edges at `b` must be disjoint within each endpoint pair, so the right degree of the incidence graph
is at most the inverse of the heaviest pair's relative mass, and a weighted game with one heavy and
many light edges at `b` lets an assignment colour each light edge's private block with its own
colour.  Blowing up both sides removes that constraint, because `∑ m e ≤ K * T` over a parallel
class is satisfiable with room to spare.

## Main results

* `QuasirandomBlowup` — the datum: copy counts `K`, `T`, a common scaling `N`, the simulating sets
  `edgeSet`, their prescribed sizes, edge-disjointness for parallel edges, and `mixing`;
* `exists_quasirandomBlowup_of_connections` — a family of pairwise disjoint, `λ`-biased connection
  sets in a finite abelian group `G` yields a datum with `K = T = |G|`;
* `exists_quasirandomBlowup` — such a datum exists for every multiplicity vector and every
  `η > 0`, using the explicit disjoint small-bias blocks of
  `Expanders.Cayley.exists_disjoint_families` in `(ZMod p)³` for a large prime `p`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-- **A quasirandom blow-up datum.**

`lf`, `rt` are the endpoint maps of a weighted game on `Fin nA ⊔ Fin nB` with edge index
`Fin nE`, and `m e` is the multiplicity the simulation must give edge `e` — the weight of `e` is
`m e / ∑ m`.  A datum supplies

* `K` copies of every left vertex and `T` copies of every right vertex;
* a common scaling `N`, so that edge `e` is simulated by exactly `N * m e` pairs of copies (the
  ratios `m e / ∑ m` are therefore realized *exactly*, which is what makes the completeness side
  of the transfer exact);
* the simulating sets `edgeSet e ⊆ Fin K × Fin T`, edge-disjoint for edges sharing both endpoints
  — this is what lets each simulated pair carry a single, well-defined constraint;
* `mixing`: the sets are jointly `η`-quasirandom against all copy-colourings.

`sA`, `sB` are the two alphabet sizes.  They enter only through `mixing`: the number of colours a
colouring may use is what the quasirandomness has to beat, and a datum for a larger alphabet is a
stronger object. -/
structure QuasirandomBlowup (nA nB nE sA sB : ℕ) (lf : Fin nE → Fin nA) (rt : Fin nE → Fin nB)
    (m : Fin nE → ℕ) (η : ℝ) where
  /-- number of copies of each left vertex -/
  K : ℕ
  /-- number of copies of each right vertex -/
  T : ℕ
  /-- the common scaling of the multiplicities -/
  N : ℕ
  /-- there is at least one left copy -/
  K_pos : 0 < K
  /-- there is at least one right copy -/
  T_pos : 0 < T
  /-- the scaling is nontrivial -/
  N_pos : 0 < N
  /-- the pairs of copies simulating each weighted edge -/
  edgeSet : Fin nE → Finset (Fin K × Fin T)
  /-- edge `e` is simulated exactly `N * m e` times -/
  card_edgeSet : ∀ e, (edgeSet e).card = N * m e
  /-- parallel weighted edges are simulated by disjoint sets of pairs -/
  disjoint_parallel : ∀ e e', e ≠ e' → lf e = lf e' → rt e = rt e' →
    Disjoint (edgeSet e) (edgeSet e')
  /-- **Joint quasirandomness.**  For every colouring `φ` of the left copies by `Fin sA`, every
  colouring `ψ` of the right copies by `Fin sB` and every family `R` of accepting relations, the
  total number of accepted simulating pairs is at most what the full products would give, up to
  `η` times the total number of simulating pairs. -/
  mixing : ∀ (φ : Fin nA → Fin K → Fin sA) (ψ : Fin nB → Fin T → Fin sB)
      (R : Fin nE → Fin sA → Fin sB → Bool),
    (∑ e : Fin nE,
        (((edgeSet e).filter fun p => R e (φ (lf e) p.1) (ψ (rt e) p.2)).card : ℝ))
      ≤ (∑ e : Fin nE, ((N * m e : ℕ) : ℝ) *
            ((((Finset.univ : Finset (Fin K × Fin T)).filter
                fun p => R e (φ (lf e) p.1) (ψ (rt e) p.2)).card : ℝ) / ((K : ℝ) * (T : ℝ))))
        + η * ((N : ℝ) * (∑ e : Fin nE, (m e : ℝ)))

section Assembly

open Expanders.Cayley

variable {nA nB nE sA sB : ℕ}

/-- **Biased connection sets give a blow-up datum.**

Given a finite abelian group `G` and connection sets `Tc e ⊆ G` that are pairwise disjoint, of
prescribed sizes `c * m e`, and `lam`-biased, the Cayley edge sets `{(x, y) : y - x ∈ Tc e}`
form a quasirandom blow-up datum with `K = T = |G|` and `N = |G| * c`, provided
`lam √(sA sB) ≤ η`.  The mixing property comes from `Expanders.Cayley.edge_rectangle_bound`,
applied to each edge and summed. -/
theorem exists_quasirandomBlowup_of_connections
    (lf : Fin nE → Fin nA) (rt : Fin nE → Fin nB) (m : Fin nE → ℕ) {η : ℝ}
    (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (c : ℕ) (hc : 0 < c) (Tc : Fin nE → Finset G)
    (hcardT : ∀ e, (Tc e).card = c * m e)
    (hdisjT : ∀ e e', e ≠ e' → Disjoint (Tc e) (Tc e'))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hbias : ∀ e, ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ t ∈ Tc e, ψ t‖ ≤ lam * ((Tc e).card : ℝ))
    (hη : lam * Real.sqrt ((sA : ℝ) * (sB : ℝ)) ≤ η) :
    Nonempty (QuasirandomBlowup nA nB nE sA sB lf rt m η) := by
  classical
  set n : ℕ := Fintype.card G with hn
  have hnpos : 0 < n := Fintype.card_pos (α := G)
  set eG : G ≃ Fin n := Fintype.equivFin G with heG
  set eGG : G × G ≃ Fin n × Fin n := eG.prodCongr eG with heGG
  refine ⟨{
    K := n
    T := n
    N := n * c
    K_pos := hnpos
    T_pos := hnpos
    N_pos := Nat.mul_pos hnpos hc
    edgeSet := fun e => (edgeSetOf (Tc e)).map eGG.toEmbedding
    card_edgeSet := ?_
    disjoint_parallel := ?_
    mixing := ?_ }⟩
  · intro e
    rw [Finset.card_map, card_edgeSetOf, hcardT e, ← hn, mul_assoc]
  · intro e e' hee _ _
    rw [Finset.disjoint_map]
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : p.2 - p.1 ∈ Tc e := by
      simpa [edgeSetOf] using hp
    have h2 : p.2 - p.1 ∈ Tc e' := by
      simpa [edgeSetOf] using hp'
    exact (Finset.disjoint_left.mp (hdisjT e e' hee) h1) h2
  · intro φ ψ R
    -- transport the two counts to `G`
    have hcount : ∀ e : Fin nE,
        ((((edgeSetOf (Tc e)).map eGG.toEmbedding).filter
            fun p => R e (φ (lf e) p.1) (ψ (rt e) p.2)).card : ℝ)
          = (((edgeSetOf (Tc e)).filter
              (fun p : G × G => R e (φ (lf e) (eG p.1)) (ψ (rt e) (eG p.2)))).card : ℝ) := by
      intro e
      rw [Finset.filter_map, Finset.card_map]
      rfl
    have hfull : ∀ e : Fin nE,
        (((Finset.univ : Finset (Fin n × Fin n)).filter
            fun p => R e (φ (lf e) p.1) (ψ (rt e) p.2)).card : ℝ)
          = (((Finset.univ : Finset (G × G)).filter
              (fun p : G × G => R e (φ (lf e) (eG p.1)) (ψ (rt e) (eG p.2)))).card : ℝ) := by
      intro e
      congr 1
      rw [← Finset.map_univ_equiv eGG, Finset.filter_map, Finset.card_map]
      rfl
    have hterm : ∀ e : Fin nE,
        ((((edgeSetOf (Tc e)).map eGG.toEmbedding).filter
            fun p => R e (φ (lf e) p.1) (ψ (rt e) p.2)).card : ℝ)
          ≤ (((n * c) * m e : ℕ) : ℝ) *
              ((((Finset.univ : Finset (Fin n × Fin n)).filter
                fun p => R e (φ (lf e) p.1) (ψ (rt e) p.2)).card : ℝ) / ((n : ℝ) * (n : ℝ)))
            + η * (((n * c : ℕ) : ℝ) * (m e : ℝ)) := by
      intro e
      rw [hcount e, hfull e]
      have hmain := edge_rectangle_bound (Tc e) hlam (hbias e)
        (fun x : G => φ (lf e) (eG x)) (fun x : G => ψ (rt e) (eG x)) (R e)
      refine hmain.trans ?_
      have hTe : ((Tc e).card : ℝ) = (c : ℝ) * (m e : ℝ) := by
        rw [hcardT e]; push_cast; ring
      have hncast : ((n : ℕ) : ℝ) = (Fintype.card G : ℝ) := by rw [hn]
      have hne : ((n : ℝ)) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]
        omega
      have hfst : ((Tc e).card : ℝ) *
          ((((Finset.univ : Finset (G × G)).filter
            (fun p : G × G => R e (φ (lf e) (eG p.1)) (ψ (rt e) (eG p.2)))).card : ℝ)
              / (Fintype.card G : ℝ))
          = (((n * c) * m e : ℕ) : ℝ) *
              ((((Finset.univ : Finset (G × G)).filter
                (fun p : G × G => R e (φ (lf e) (eG p.1)) (ψ (rt e) (eG p.2)))).card : ℝ)
                  / ((n : ℝ) * (n : ℝ))) := by
        rw [hTe, ← hncast]
        push_cast
        field_simp
      have hsnd : lam * Real.sqrt ((sA : ℝ) * (sB : ℝ)) *
          ((Fintype.card G : ℝ) * ((Tc e).card : ℝ))
          ≤ η * (((n * c : ℕ) : ℝ) * (m e : ℝ)) := by
        rw [hTe, ← hncast]
        have hrw : (n : ℝ) * ((c : ℝ) * (m e : ℝ)) = ((n * c : ℕ) : ℝ) * (m e : ℝ) := by
          push_cast; ring
        rw [hrw]
        exact mul_le_mul_of_nonneg_right hη (by positivity)
      rw [hfst]
      exact add_le_add le_rfl hsnd
    refine (Finset.sum_le_sum (fun e _ => hterm e)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end Assembly

/-- **Quasirandom blow-up data exist** for every multiplicity vector `m` and every `η > 0`.

*The construction.*  Fix a large prime `p`, work in the group `G = (ZMod p)³`, and take
`K = T = |G| = p³`.  The blocks are the translates of the Alon–Goldreich–Håstad–Peralta curve
`{(b, a b, a² b) : a ∈ ZMod p, b ≠ 0}` (`Expanders.Cayley.curveSet`) by vectors supported on the
last coordinate: they are pairwise disjoint, each of size `p (p - 1)`, and each union of them is
`ε`-biased with `ε = 3 / (p - 1)`.  Edge `e` is simulated by the Cayley edge set
`{(x, y) : y - x ∈ T e}` of the union `T e` of `m e` distinct blocks
(`Expanders.Cayley.exists_disjoint_families`), which has exactly
`p³ · p (p-1) · m e = N · m e` elements.  The sets for distinct edges are disjoint, which gives
`disjoint_parallel`.

For `mixing`: for a fixed pair `(σ, τ) ∈ Fin sA × Fin sB` the two colour classes
`φ (lf e) ⁻¹' {σ}` and `ψ (rt e) ⁻¹' {τ}` are a pair of vertex sets, so the expander mixing lemma
(`PCP.BSVW03.mixing_of_bias`, in the counting form `Expanders.Cayley.cayley_mixing_count`) bounds
the deviation of `edgeSet e` on that rectangle by `ε |T e| √(|A σ| |B τ|)`.  Summing over the at
most `sA * sB` rectangles that make up `R e` and applying Cauchy–Schwarz —
`∑ σ √|A σ| ≤ √(sA |G|)` and `∑ τ √|B τ| ≤ √(sB |G|)`, since the colour classes partition the
copies — gives a deviation of at most `ε √(sA sB)` times `N * m e` for each `e`, hence `η` in
total as soon as `ε ≤ η / √(sA sB)`, which a large enough `p` supplies.  The bound is uniform in
`φ`, `ψ` and `R`.  The aggregation is `exists_quasirandomBlowup_of_connections`; the module
`Expanders.Cayley.Rectangles` holds the Cauchy–Schwarz step. -/
theorem exists_quasirandomBlowup (nA nB nE sA sB : ℕ) (lf : Fin nE → Fin nA)
    (rt : Fin nE → Fin nB) (m : Fin nE → ℕ) {η : ℝ} (hη : 0 < η) :
    Nonempty (QuasirandomBlowup nA nB nE sA sB lf rt m η) := by
  classical
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes
    (max (∑ e, m e) (2 + ⌈3 * Real.sqrt ((sA : ℝ) * (sB : ℝ)) / η⌉₊))
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero p := ⟨by omega⟩
  have hcardF : Fintype.card (ZMod p) = p := ZMod.card p
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  -- the pairwise disjoint families of shifts
  obtain ⟨C, hCcard, hCdisj⟩ := Expanders.Cayley.exists_disjoint_families (α := ZMod p) m
    (by rw [hcardF]; exact le_trans (le_max_left _ _) hple)
  have hccard : (Expanders.Cayley.curveSet (ZMod p)).card = p * (p - 1) := by
    rw [Expanders.Cayley.card_curveSet, hcardF]
  have hcR : (((Expanders.Cayley.curveSet (ZMod p)).card : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [hccard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  -- the bias parameter
  have hXle : 3 * Real.sqrt ((sA : ℝ) * (sB : ℝ)) / η ≤ (p : ℝ) - 1 := by
    have h1 : 3 * Real.sqrt ((sA : ℝ) * (sB : ℝ)) / η
        ≤ (⌈3 * Real.sqrt ((sA : ℝ) * (sB : ℝ)) / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 + ⌈3 * Real.sqrt ((sA : ℝ) * (sB : ℝ)) / η⌉₊ : ℕ) ≤ p :=
      le_trans (le_max_right _ _) hple
    have h3 : ((2 + ⌈3 * Real.sqrt ((sA : ℝ) * (sB : ℝ)) / η⌉₊ : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  refine exists_quasirandomBlowup_of_connections lf rt m (Fin 3 → ZMod p)
    ((Expanders.Cayley.curveSet (ZMod p)).card)
    (Finset.card_pos.mpr Expanders.Cayley.curveSet_nonempty)
    (fun e => Expanders.Cayley.blockSet (C e)) ?_ ?_
    (lam := 3 / ((p : ℝ) - 1)) (by positivity) ?_ ?_
  · intro e
    rw [Expanders.Cayley.card_blockSet, hCcard e, mul_comm]
  · intro e e' hee
    exact Expanders.Cayley.disjoint_blockSet (hCdisj e e' hee)
  · intro e ψ hψ
    have h1 := Expanders.Cayley.charSum_blockSet_le (C e) ψ hψ
    rw [hCcard e, hcardF] at h1
    have h2 : ((Expanders.Cayley.blockSet (C e)).card : ℝ)
        = (m e : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Expanders.Cayley.card_blockSet, hCcard e, Nat.cast_mul, hcR]
    have h3 : (3 / ((p : ℝ) - 1)) * ((m e : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)))
        = (m e : ℝ) * (3 * (p : ℝ)) := by
      field_simp
    rw [h2, h3]
    exact h1
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpm1]
    rw [div_le_iff₀ hη] at hXle
    linarith

end UniqueGames.DKKMS
