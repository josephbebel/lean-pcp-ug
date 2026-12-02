import Games.FeigeKilian.Configuration.Fiber
import Games.FeigeKilian.RandomGraph

/-!
# Feige–Kilian: the bad event in simple configuration pairings

A pairing of the ports `Fin n × Fin d` (the configuration model) is simple when its projected
multigraph has no loops and no parallel edges; it then projects to a labeled `d`-regular simple
graph. For a fixed vertex set `Q`, this file restricts that projection to the bad event
`k |Q| < 8 e(Q)`, where `e(Q)` is the number of edges inside `Q`, and shows that every bad graph
has exactly `(d!)^n` simple pairings over it (`simplePairingBad_card_eq_graph_card_mul`). No
probability estimate is used here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The simple pairings of the ports `Fin n × Fin d`: those whose projected multigraph has no loops
and no parallel edges. -/
def simplePairingCarrier (n d : ℕ) :=
  {p : FinitePairingOn (Fin n × Fin d) // pairingIsSimple p}

/-- The labeled `d`-regular simple graphs on `Fin n`. -/
def simpleRegularGraphCarrier (n d : ℕ) :=
  {G : SimpleGraph (Fin n) // G.IsRegularOfDegree d}

/-- The simple pairings whose projected graph is bad at `Q`: it has more than `k |Q| / 8` edges
inside `Q`, that is, `k |Q| < 8 e(Q)`. -/
def simplePairingBadCarrier (n d k : ℕ) (Q : Finset (Fin n)) :=
  {p : simplePairingCarrier n d //
    ¬ (8 * internalEdgeCount (pairingGraph p.1) Q ≤ k * Q.card)}

/-- The `d`-regular simple graphs on `Fin n` that are bad at `Q`, that is, have more than
`k |Q| / 8` edges inside `Q`. -/
def simpleGraphBadCarrier (n d k : ℕ) (Q : Finset (Fin n)) :=
  {G : simpleRegularGraphCarrier n d //
    ¬ (8 * internalEdgeCount G.1 Q ≤ k * Q.card)}

noncomputable instance simplePairingCarrierFintype (n d : ℕ) :
    Fintype (simplePairingCarrier n d) := by
  unfold simplePairingCarrier
  infer_instance

noncomputable instance simpleRegularGraphCarrierFintype (n d : ℕ) :
    Fintype (simpleRegularGraphCarrier n d) := by
  unfold simpleRegularGraphCarrier
  infer_instance

noncomputable instance simplePairingBadCarrierFintype (n d k : ℕ) (Q : Finset (Fin n)) :
    Fintype (simplePairingBadCarrier n d k Q) := by
  unfold simplePairingBadCarrier
  infer_instance

noncomputable instance simpleGraphBadCarrierFintype (n d k : ℕ) (Q : Finset (Fin n)) :
    Fintype (simpleGraphBadCarrier n d k Q) := by
  unfold simpleGraphBadCarrier
  infer_instance

/-- The projection of a bad simple pairing to its (bad) regular graph. -/
noncomputable def simplePairingBadGraphMap {n d k : ℕ} (Q : Finset (Fin n))
    (p : simplePairingBadCarrier n d k Q) : simpleGraphBadCarrier n d k Q :=
  ⟨⟨pairingGraph p.1.1, pairingGraph_isRegularOfDegree p.1.1 p.1.2⟩, p.2⟩

/-- The bad simple pairings that project to the bad graph `G`. -/
noncomputable def simplePairingBadFiber {n d k : ℕ} (Q : Finset (Fin n))
    (G : simpleGraphBadCarrier n d k Q) :=
  {p : simplePairingBadCarrier n d k Q //
    simplePairingBadGraphMap Q p = G}

noncomputable instance simplePairingBadFiberFintype {n d k : ℕ} (Q : Finset (Fin n))
    (G : simpleGraphBadCarrier n d k Q) : Fintype (simplePairingBadFiber Q G) := by
  unfold simplePairingBadFiber
  infer_instance

/-- The fiber of bad pairings over a bad graph `G` is the full simple-pairing fiber over `G`,
since badness depends only on the projected graph. -/
noncomputable def simplePairingBadFiberEquiv {n d k : ℕ} (Q : Finset (Fin n))
    (G : simpleGraphBadCarrier n d k Q) :
    simplePairingBadFiber Q G ≃ simplePairingFiber G.1.1 d where
  toFun p :=
    ⟨p.1.1.1, p.1.1.2, by
      exact congrArg (fun H : simpleGraphBadCarrier n d k Q => H.1.1) p.2⟩
  invFun p :=
    ⟨⟨⟨p.1, p.2.1⟩, by
        rw [p.2.2]
        exact G.2⟩, by
      apply Subtype.ext
      apply Subtype.ext
      exact p.2.2⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

theorem simplePairingBadFiber_card {n d k : ℕ} (Q : Finset (Fin n))
    (G : simpleGraphBadCarrier n d k Q) :
    Fintype.card (simplePairingBadFiber Q G) =
      Fintype.card (simplePairingFiber G.1.1 d) := by
  exact @Fintype.card_congr _ _ (simplePairingBadFiberFintype Q G)
    (simplePairingFiberFintype G.1.1) (simplePairingBadFiberEquiv Q G)

theorem simplePairingBad_card_eq_sum_fibers {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simplePairingBadCarrier n d k Q) =
      ∑ G : simpleGraphBadCarrier n d k Q,
        Fintype.card (simplePairingBadFiber Q G) := by
  let f : simplePairingBadCarrier n d k Q → simpleGraphBadCarrier n d k Q :=
    simplePairingBadGraphMap Q
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  rfl

/-- The number of bad simple pairings is `(d!)^n` times the number of bad `d`-regular graphs. -/
theorem simplePairingBad_card_eq_graph_card_mul {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simplePairingBadCarrier n d k Q) =
      Fintype.card (simpleGraphBadCarrier n d k Q) * (Nat.factorial d)^n := by
  rw [simplePairingBad_card_eq_sum_fibers Q]
  calc
    (∑ G : simpleGraphBadCarrier n d k Q,
        Fintype.card (simplePairingBadFiber Q G)) =
        ∑ _G : simpleGraphBadCarrier n d k Q, (Nat.factorial d)^n := by
      apply Finset.sum_congr rfl
      intro G hG
      rw [simplePairingBadFiber_card Q G,
        simplePairingFiber_card G.1.1 G.1.2]
    _ = Fintype.card (simpleGraphBadCarrier n d k Q) * (Nat.factorial d)^n := by
      simp

end
end
end Games.FeigeKilian
