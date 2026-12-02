import Games.FeigeKilian.RandomRegular.PairingEvent
import Games.FeigeKilian.FixedSet.ProductCarrier

/-!
# Feige–Kilian: internal ports of a simple pairing and internal edges

For a simple configuration pairing `p` and a vertex set `Q`, the ports of `Q` whose partner is
also a port of `Q` are exactly the two oriented incidences of the edges of the projected graph
inside `Q`, so their number is `2 e(Q)`. This identifies the fixed-set port count used in the
product-carrier formulas with the bad-event predicate on simple graphs.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The ports of `Q` paired inside `Q` correspond to pairs `(v, i)` with `v ∈ Q` and the endpoint
of port `i` at `v` in `Q`. -/
noncomputable def selectedHalfEdgeEquiv {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (Q : Finset (Fin n)) :
    (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p) ≃
      Σ v : Q, {i : Fin d // pairingEndpoint p v.1 i ∈ Q} where
  toFun x := by
    have hx : x.1 ∈ Q.product (Finset.univ : Finset (Fin d)) ∧
        p.val x.1 ∈ Q.product (Finset.univ : Finset (Fin d)) := by
      simpa [pairingInternalSet] using x.2
    have hv : x.1.1 ∈ Q := (Finset.mem_product.mp hx.1).1
    have hi : pairingEndpoint p x.1.1 x.1.2 ∈ Q := by
      exact (Finset.mem_product.mp hx.2).1
    exact ⟨⟨x.1.1, hv⟩, ⟨x.1.2, hi⟩⟩
  invFun y := by
    refine ⟨(y.1.1, y.2.1), ?_⟩
    simp only [pairingInternalSet, Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨y.1.2, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨y.2.2, Finset.mem_univ _⟩⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    rfl

/-- For a simple pairing, the number of ports of `Q` whose partner lies in `Q` is twice the number
of edges of the projected graph inside `Q`. -/
theorem pairingInternalSet_card_eq_twice_internalEdgeCount_of_simple
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (hs : pairingIsSimple p) (Q : Finset (Fin n)) :
    (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card =
      2 * internalEdgeCount (pairingGraph p) Q := by
  classical
  have hcard :
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card =
        ∑ v : Q, Fintype.card {i : Fin d // pairingEndpoint p v.1 i ∈ Q} := by
    calc
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card =
          Fintype.card
            (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p) := by
        rw [Fintype.card_coe]
      _ = Fintype.card
          (Σ v : Q, {i : Fin d // pairingEndpoint p v.1 i ∈ Q}) := by
        exact Fintype.card_congr (selectedHalfEdgeEquiv p Q)
      _ = ∑ v : Q, Fintype.card {i : Fin d // pairingEndpoint p v.1 i ∈ Q} := by
        rw [Fintype.card_sigma]
  calc
    (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card =
        ∑ v : Q, Fintype.card {i : Fin d // pairingEndpoint p v.1 i ∈ Q} := hcard
    _ = ∑ v : Q,
        ((Finset.univ : Finset (Fin d)).filter
          (fun i => pairingEndpoint p v.1 i ∈ Q)).card := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Fintype.card_subtype]
    _ = ∑ v : Q,
        (((pairingGraph p).neighborFinset v.1).filter (fun u => u ∈ Q)).card := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [pairingGraph_neighborFinset_eq_image p hs v.1, Finset.filter_image,
        Finset.card_image_of_injective _ (hs.2 v.1)]
    _ = internalNeighborSum (pairingGraph p) Q := by
      unfold internalNeighborSum
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach Q
          (fun v : Fin n =>
            (((pairingGraph p).neighborFinset v).filter (fun u => u ∈ Q)).card))
    _ = 2 * internalEdgeCount (pairingGraph p) Q :=
      internalNeighborSum_eq_twice_internalEdgeCount (pairingGraph p) Q

/-- For a simple pairing whose ports of `Q` contain exactly `2 j` internal ones, the graph bad event
at `Q` holds iff `k |Q| < 8 j`. -/
theorem simplePairingBadPredicate_iff_fixedInternalCard
    {n d k j : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (hs : pairingIsSimple p) (Q : Finset (Fin n))
    (hcard :
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p).card = 2 * j) :
    (¬ (8 * internalEdgeCount (pairingGraph p) Q ≤ k * Q.card)) ↔
      (¬ (8 * j ≤ k * Q.card)) := by
  have hbridge := pairingInternalSet_card_eq_twice_internalEdgeCount_of_simple p hs Q
  have hj : internalEdgeCount (pairingGraph p) Q = j := by
    omega
  rw [hj]

end
end
end Games.FeigeKilian
