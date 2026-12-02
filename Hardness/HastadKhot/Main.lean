import Hardness.HastadKhot.Graph.Test

/-!
# Håstad–Khot Theorem 1.1: a `4k + k²`-query PCP with perfect completeness

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), Theorem 1.1:

> For any integer `k > 0` and any `ε > 0`, any language in NP has a PCP verifier that queries
> `4k + k²` bits, has perfect completeness and accepts a proof of an incorrect statement with
> probability at most `2^{-k²} + ε`.

The paper obtains this "either from Theorem 3.3 … or Theorem 3.4" (the almost disjoint sets test
and the bipartite graph test).  This file assembles the three ingredients:

| ingredient | where |
|---|---|
| the verifier queries `4k + k²` proof bits | `iterAccepts_determined_by_queries`, `card_Z0` |
| perfect completeness | `almostDisjoint_complete` |
| soundness `2^{-k²} + ε` for large `u` | `almostDisjoint_sound` |

**Scope.**  This component contains no model of NP and no reduction from an arbitrary NP
language; the outer hardness input — that gap-3SAT (`φ` satisfiable versus `satFrac ≤ c`) is
NP-hard, i.e. the PCP theorem (Theorem 2.24 of Håstad, *Some optimal inapproximability results*) —
is neither proved nor assumed here.  `hastadKhot_main` is therefore stated as a gap theorem about
the test, as `basicTest_gap` is: it takes a `c`-satisfiability promise on the formula and bounds
the two acceptance probabilities.  Composed with the NP-hardness of that promise problem it is
Theorem 1.1.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## The query complexity: `4k + k²` bits -/

section Queries

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- **The verifier reads `4k + |Z|` bits of the proof.**

Two proofs that agree on

* the `k` bits `A_U(f_i)`,
* the `k` bits `A_U(f'_j)`,
* the `k` bits `B_{W_l}(g_l)`,
* the `k` bits `B_{W_l}(g'_l)`, and
* the `|Z|` bits `B_{W_l}(h_{ijl})`, one for each triple of `Z`

are accepted or rejected together.  For `Z = Z₀ k` (or `Zgraph k`) `|Z| = k²`, so the test is
non-adaptive and reads exactly `4k + k²` bits, the query count of Theorem 1.1. -/
theorem iterAccepts_determined_by_queries (G : ProjectionGame X Y A B)
    (P P' : PCP.Hastad.InnerProof G) {k : ℕ} (Z : Finset (Fin k × Fin k × Fin k))
    (x : X) (yv : Fin k → Y) (w : IterQueries k A B)
    (hf : ∀ i, P.left x (w.1 i) = P'.left x (w.1 i))
    (hf' : ∀ j, P.left x (w.2.1 j) = P'.left x (w.2.1 j))
    (hg : ∀ l, P.right (yv l) (w.2.2.1 l) = P'.right (yv l) (w.2.2.1 l))
    (hg' : ∀ l, P.right (yv l) (w.2.2.2 l) = P'.right (yv l) (w.2.2.2 l))
    (hh : ∀ t ∈ Z, P.right (yv t.2.2)
        (thirdQuery (G.proj x (yv t.2.2)) (w.1 t.1) (w.2.1 t.2.1) (w.2.2.1 t.2.2) (w.2.2.2 t.2.2))
      = P'.right (yv t.2.2)
        (thirdQuery (G.proj x (yv t.2.2)) (w.1 t.1) (w.2.1 t.2.1) (w.2.2.1 t.2.2)
          (w.2.2.2 t.2.2))) :
    IterAccepts G P Z x yv w ↔ IterAccepts G P' Z x yv w := by
  unfold IterAccepts BasicTestAccepts
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [hh t ht, hg t.2.2, hf t.1, hg' t.2.2, hf' t.2.1]

/-- The number of proof bits the `k`-iterated almost disjoint sets PCP reads. -/
theorem almostDisjoint_query_count (k : ℕ) : 4 * k + (Z0 k).card = 4 * k + k * k := by
  rw [card_Z0]

/-- The number of proof bits the `k`-iterated bipartite graph PCP reads. -/
theorem graphTest_query_count (k : ℕ) : 4 * k + (Zgraph k).card = 4 * k + k * k := by
  rw [card_Zgraph]

end Queries

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 of Håstad–Khot**, as a gap theorem about the test (see the module docstring
for the scope).

For every `0 ≤ c < 1` and every `ε > 0` there is a repetition count `u₀` — depending on `c` and
`ε` only, not on `k`, the formula or the proof — such that for every `k` and every `u ≥ u₀` the
`k`-iterated almost disjoint sets PCP built on `2PP(u)`:

* has `k²` triples, so reads `4k + k²` bits of the proof (`iterAccepts_determined_by_queries`);
* accepts the honest long-code proof of a satisfying assignment with probability exactly `1`,
  the honest proof being folded and conditioned;
* accepts every folded and conditioned proof of an at most `c`-satisfiable formula with
  probability at most `2^{-k²} + ε`.

`hastadKhot_main_graph` is the same statement for the bipartite graph test, the paper's second
proof of Theorem 1.1. -/
theorem hastadKhot_main {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (k u : ℕ), u₀ ≤ u →
      (Z0 k).card = k * k ∧
      (∀ τ : Var → Bool, φ.SatBy τ →
          (∀ x, BoolCube.Folded ((honestProof φ τ u).left x)) ∧
          (∀ y, BoolCube.Folded ((honestProof φ τ u).right y)) ∧
          (∀ y, Conditioned ((honestProof φ τ u).right y) (satAnswers φ y)) ∧
          iterAcceptProb (twoPP φ u) (honestProof φ τ u) (Z0 k) = 1) ∧
      ((∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
        ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
          (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
          (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
          iterAcceptProb (twoPP φ u) P (Z0 k) ≤ (1 / 2 : ℝ) ^ (k * k) + ε) := by
  obtain ⟨u₀, hu₀⟩ := almostDisjoint_gap hc0 hc1 hε
  refine ⟨u₀, fun Var hFin hDec φ hNZ k u hu => ⟨card_Z0 k, ?_⟩⟩
  exact hu₀ Var hFin hDec φ hNZ k u hu

/-- **Theorem 1.1 of Håstad–Khot via the bipartite graph test** (Theorem 3.4): the statement of
`hastadKhot_main` with the triple set `Zgraph k` in place of `Z0 k`. -/
theorem hastadKhot_main_graph {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (k u : ℕ), u₀ ≤ u →
      (Zgraph k).card = k * k ∧
      (∀ τ : Var → Bool, φ.SatBy τ →
          (∀ x, BoolCube.Folded ((honestProof φ τ u).left x)) ∧
          (∀ y, BoolCube.Folded ((honestProof φ τ u).right y)) ∧
          (∀ y, Conditioned ((honestProof φ τ u).right y) (satAnswers φ y)) ∧
          iterAcceptProb (twoPP φ u) (honestProof φ τ u) (Zgraph k) = 1) ∧
      ((∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
        ∀ P : PCP.Hastad.InnerProof (twoPP φ u),
          (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
          (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
          iterAcceptProb (twoPP φ u) P (Zgraph k) ≤ (1 / 2 : ℝ) ^ (k * k) + ε) := by
  obtain ⟨u₀, hu₀⟩ := graphTest_gap hc0 hc1 hε
  refine ⟨u₀, fun Var hFin hDec φ hNZ k u hu => ⟨card_Zgraph k, ?_⟩⟩
  exact hu₀ Var hFin hDec φ hNZ k u hu

end

end Hardness.HastadKhot
