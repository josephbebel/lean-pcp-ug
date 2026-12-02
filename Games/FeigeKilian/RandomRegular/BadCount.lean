import Games.FeigeKilian.RandomRegular.StratumFold

/-!
# Feige--Kilian: bad simple pairings at a fixed vertex set

For a fixed vertex set `Q`, a simple pairing of the half-edges `Fin n × Fin d` is bad at `Q` if
its graph has more than `k |Q| / 8` edges inside `Q`. This file bounds the number of bad simple
pairings by the number of all pairings with exactly `j` links inside `Q`, summed over the `j`
with `k |Q| < 8 j`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The number of simple pairings bad at `Q` is at most the sum, over `j ≤ |Q| d` with
`k |Q| < 8 j`, of the number of pairings with exactly `2j` half-edges of `Q` paired inside `Q`. -/
theorem simplePairingBadCarrier_card_le_productFixedSetPairingEvent_sum
    {n d k : ℕ} (Q : Finset (Fin n)) :
    Fintype.card (simplePairingBadCarrier n d k Q) ≤
      ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          Fintype.card (productFixedSetPairingEvent n d j.1 Q)
        else 0 := by
  calc
    Fintype.card (simplePairingBadCarrier n d k Q) =
        Fintype.card (simplePairingBadStratumProduct n d k Q) := by
      exact Fintype.card_congr (simplePairingBadStratumProductEquiv Q)
    _ ≤ Fintype.card (unrestrictedFixedSetBadStratumProduct n d k Q) :=
      simplePairingBadStratumProduct_card_le_unrestricted Q
    _ = ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          Fintype.card (productFixedSetPairingEvent n d j.1 Q)
        else 0 :=
      unrestrictedFixedSetBadStratumProduct_card_eq_sum Q

end
end
end Games.FeigeKilian
