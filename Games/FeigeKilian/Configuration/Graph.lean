import Games.FeigeKilian.FixedSet.Residual
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Feige–Kilian: configuration pairings and projected graphs

The configuration model places `d` half-edges (ports) at each vertex of `Fin n`. A
fixed-point-free involution on the set `Fin n × Fin d` of half-edges pairs them; projecting each
pair to its two vertex endpoints gives the underlying multigraph. This file defines that
projection and proves that when the pairing has no loops and no parallel edges the projected
graph is a simple `d`-regular graph (`pairingGraph_isRegularOfDegree`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The vertex reached by the half-edge paired with port `i` at vertex `v`. -/
def pairingEndpoint {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) (i : Fin d) : Fin n :=
  (p.1 (v, i)).1

/-- A configuration pairing is simple when no half-edge is paired with a half-edge at the same
vertex (no loops) and distinct ports at a vertex lead to distinct vertices (no parallel edges). -/
def pairingIsSimple {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  (∀ v i, pairingEndpoint p v i ≠ v) ∧
    ∀ v, Function.Injective (pairingEndpoint p v)

/-- The simple graph obtained by projecting paired half-edges to their vertex endpoints. -/
def pairingGraph {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun v w => ∃ i : Fin d, pairingEndpoint p v i = w)

lemma pairingEndpoint_reverse {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) {v w : Fin n} {i : Fin d}
    (h : pairingEndpoint p v i = w) :
    ∃ j : Fin d, pairingEndpoint p w j = v := by
  rcases hpi : p.1 (v, i) with ⟨w', j⟩
  have hw : w' = w := by
    simpa [pairingEndpoint, hpi] using h
  subst w'
  refine ⟨j, ?_⟩
  have hinv := p.property.1 (v, i)
  have hpair : p.1 (w, j) = (v, i) := by
    calc
      p.1 (w, j) = p.1 (p.1 (v, i)) := by rw [hpi]
      _ = (v, i) := hinv
  change (p.1 (w, j)).1 = v
  rw [hpair]

lemma pairingGraph_adj_iff_of_simple {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (hs : pairingIsSimple p)
    (v w : Fin n) :
    (pairingGraph p).Adj v w ↔ ∃ i : Fin d, pairingEndpoint p v i = w := by
  change (SimpleGraph.fromRel (fun v w => ∃ i : Fin d, pairingEndpoint p v i = w)).Adj v w ↔ _
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hvw | hwv⟩
    · exact hvw
    · rcases hwv with ⟨i, hi⟩
      exact pairingEndpoint_reverse p hi
  · rintro ⟨i, hi⟩
    have hne : v ≠ w := by
      intro hvw
      exact hs.1 v i (hi.trans hvw.symm)
    exact ⟨hne, Or.inl ⟨i, hi⟩⟩

lemma pairingGraph_neighborFinset_eq_image {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (hs : pairingIsSimple p) (v : Fin n) :
    (pairingGraph p).neighborFinset v =
      (Finset.univ : Finset (Fin d)).image (pairingEndpoint p v) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, pairingGraph_adj_iff_of_simple p hs]
  simp

/-- The projected graph of a simple configuration pairing is `d`-regular. -/
theorem pairingGraph_isRegularOfDegree {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (hs : pairingIsSimple p) :
    (pairingGraph p).IsRegularOfDegree d := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    pairingGraph_neighborFinset_eq_image p hs v,
    Finset.card_image_of_injective _ (hs.2 v),
    Finset.card_univ, Fintype.card_fin]

end
end
end Games.FeigeKilian
