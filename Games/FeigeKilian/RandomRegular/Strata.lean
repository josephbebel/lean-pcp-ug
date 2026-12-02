import Games.FeigeKilian.RandomRegular.InducedEdges

/-!
# Feige–Kilian: strata of bad simple pairings by internal edge count

The bad simple pairings at a fixed vertex set `Q` are indexed by the number `j ≤ |Q| d` of
edges inside `Q`. The index and the pairing are stored together in one finite subtype of
`Fin (|Q| d + 1) × simplePairingCarrier n d`, so the partition is an equivalence of finite types
(`simplePairingBadStratumProductEquiv`). Forgetting simplicity injects these strata into the
corresponding strata of all pairings (`simplePairingBadStratumProduct_card_le_unrestricted`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Pairs `(j, p)` of a bad index `j` (with `k |Q| < 8 j`) and a simple pairing `p` in which exactly
`2 j` ports of `Q` are paired inside `Q`, that is, whose graph has `j` edges inside `Q`. -/
def simplePairingBadStratumProduct (n d k : ℕ) (Q : Finset (Fin n)) :=
  {z : Fin (Q.card * d + 1) × simplePairingCarrier n d //
    ¬ (8 * (z.1 : ℕ) ≤ k * Q.card) ∧
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) z.2.1).card =
        2 * (z.1 : ℕ)}

noncomputable instance simplePairingBadStratumProductFintype (n d k : ℕ)
    (Q : Finset (Fin n)) : Fintype (simplePairingBadStratumProduct n d k Q) := by
  unfold simplePairingBadStratumProduct
  infer_instance

/-- The bad simple pairings at `Q` correspond to pairs `(j, p)` with `j` the number of edges of
the graph of `p` inside `Q`. -/
noncomputable def simplePairingBadStratumProductEquiv {n d k : ℕ} (Q : Finset (Fin n)) :
    simplePairingBadCarrier n d k Q ≃ simplePairingBadStratumProduct n d k Q where
  toFun p := by
    have hbridge := pairingInternalSet_card_eq_twice_internalEdgeCount_of_simple
      p.1.1 p.1.2 Q
    have hcard_le :
        (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p.1.1).card ≤
          (Q.product (Finset.univ : Finset (Fin d))).card := by
      simpa [pairingInternalSet] using
        (Finset.card_filter_le
          (Q.product (Finset.univ : Finset (Fin d)))
          (fun x => p.1.1.val x ∈ Q.product (Finset.univ : Finset (Fin d))))
    have hselected_le :
        (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p.1.1).card ≤
          Q.card * d := by
      simpa [Finset.product, Fintype.card_fin] using hcard_le
    have hedge_le : internalEdgeCount (pairingGraph p.1.1) Q ≤ Q.card * d := by
      omega
    let j : Fin (Q.card * d + 1) :=
      ⟨internalEdgeCount (pairingGraph p.1.1) Q, by omega⟩
    have hbad : ¬ (8 * j.1 ≤ k * Q.card) := by
      simpa [j] using p.2
    have hfixed :
        (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p.1.1).card =
          2 * j.1 := by
      simpa [j] using hbridge
    exact ⟨⟨j, p.1⟩, ⟨hbad, hfixed⟩⟩
  invFun z := by
    refine ⟨z.1.2, ?_⟩
    exact (simplePairingBadPredicate_iff_fixedInternalCard
      z.1.2.1 z.1.2.2 Q z.2.2).mpr z.2.1
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (⟨internalEdgeCount (pairingGraph z.1.2.1) Q, _⟩ :
        Fin (Q.card * d + 1)) = z.1.1
      apply Fin.ext
      change internalEdgeCount (pairingGraph z.1.2.1) Q = (z.1.1 : ℕ)
      have hbridge := pairingInternalSet_card_eq_twice_internalEdgeCount_of_simple
        z.1.2.1 z.1.2.2 Q
      have hcard := z.2.2
      omega
    · rfl

/-- Pairs `(j, p)` of a bad index `j` (with `k |Q| < 8 j`) and an arbitrary pairing `p` of
`Fin n × Fin d` in which exactly `2 j` ports of `Q` are paired inside `Q`. -/
def unrestrictedFixedSetBadStratumProduct (n d k : ℕ) (Q : Finset (Fin n)) :=
  {z : Fin (Q.card * d + 1) × FinitePairingOn (Fin n × Fin d) //
    ¬ (8 * (z.1 : ℕ) ≤ k * Q.card) ∧
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) z.2).card =
        2 * (z.1 : ℕ)}

noncomputable instance unrestrictedFixedSetBadStratumProductFintype (n d k : ℕ)
    (Q : Finset (Fin n)) : Fintype (unrestrictedFixedSetBadStratumProduct n d k Q) := by
  unfold unrestrictedFixedSetBadStratumProduct
  infer_instance

/-- The inclusion of the simple strata into the unrestricted ones, forgetting simplicity. -/
noncomputable def simplePairingBadStratumProductForgetSimple
    {n d k : ℕ} (Q : Finset (Fin n)) :
    simplePairingBadStratumProduct n d k Q →
      unrestrictedFixedSetBadStratumProduct n d k Q :=
  fun z => ⟨⟨z.1.1, z.1.2.1⟩, z.2⟩

/-- There are at most as many simple bad strata elements as unrestricted ones. -/
theorem simplePairingBadStratumProduct_card_le_unrestricted
    {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simplePairingBadStratumProduct n d k Q) ≤
      Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) := by
  apply Fintype.card_le_of_injective (simplePairingBadStratumProductForgetSimple Q)
  intro x y h
  have hval :
      (simplePairingBadStratumProductForgetSimple Q x).val =
        (simplePairingBadStratumProductForgetSimple Q y).val :=
    congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · simpa [simplePairingBadStratumProductForgetSimple] using congrArg Prod.fst hval
  · apply Subtype.ext
    simpa [simplePairingBadStratumProductForgetSimple] using congrArg Prod.snd hval

end
end
end Games.FeigeKilian
