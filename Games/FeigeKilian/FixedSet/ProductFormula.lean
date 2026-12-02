import Games.FeigeKilian.FixedSet.ProductCarrier
import Games.FeigeKilian.FixedSet.FormulaBridge

/-!
# Feige–Kilian: the fixed-set formula for configuration pairings

For a vertex set `Q ⊆ Fin n`, the number of pairings of the half-edges `Fin n × Fin d` in which
exactly `2j` half-edges at `Q` are paired among themselves equals
`configurationFixedSetPairingFormula (n d) (|Q| d) j`. The half-edges at `Q` and at its
complement are identified with `Fin (|Q| d)` and `Fin ((n - |Q|) d)`, and the count for
fixed-set pairing data applies. Simplicity of the pairing is not imposed here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `n d` is even, `|Q| d ≤ n d / 2` and `2j ≤ |Q| d`, the number of pairings of
`Fin n × Fin d` with exactly `2j` half-edges at `Q` paired inside `Q` is
`configurationFixedSetPairingFormula (n * d) (Q.card * d) j`. -/
theorem productFixedSetPairingEvent_card_cast_eq_configurationFixedSetPairingFormula
    {n d j : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hinternal : 2 * j ≤ Q.card * d) :
    (Fintype.card (productFixedSetPairingEvent n d j Q) : ℚ) =
      configurationFixedSetPairingFormula (n * d) (Q.card * d) j := by
  let a := Q.card * d
  have houtside : (n - Q.card) * d = n * d - Q.card * d := by
    exact Nat.sub_mul n Q.card d
  calc
    (Fintype.card (productFixedSetPairingEvent n d j Q) : ℚ) =
        (Fintype.card
          (fixedSetPairingWithInternalCard a j ((n - Q.card) * d)) : ℚ) := by
      exact congrArg (fun x : ℕ => (x : ℚ))
        (Fintype.card_congr (productFixedSetPairingEventEquiv Q))
    _ = (Fintype.card (FixedSetPairingData a j ((n - Q.card) * d)) : ℚ) := by
      exact congrArg (fun x : ℕ => (x : ℚ))
        (Fintype.card_congr (fixedSetPairingDataEquiv (a := a) (j := j)
          (b := (n - Q.card) * d)).symm)
    _ = (Fintype.card (FixedSetPairingData a j (n * d - Q.card * d)) : ℚ) := by
      rw [houtside]
    _ = configurationFixedSetPairingFormula (n * d) (Q.card * d) j := by
      exact fixedSetPairingData_card_cast_eq_configurationFixedSetPairingFormula
        hN haHalf hinternal

end
end
end Games.FeigeKilian
