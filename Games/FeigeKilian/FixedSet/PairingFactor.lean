import Games.FeigeKilian.FixedSet.CarrierCount

/-!
# Feige–Kilian: the internal pairing factor

For fixed-set data `d` with `j` internal pairs, the internal set has `2j` elements, so it carries
`(2j)! / (j! 2^j)` pairings. The proof transfers the count for `Fin (2j)` along a bijection with
the internal set.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The internal set of fixed-set data with `j` internal pairs has `(2j)! / (j! 2^j)` pairings. -/
theorem fixedSetPairingData_internalPairing_factor {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    (Fintype.card (FinitePairingOn d.internalSet) : ℚ) =
      (Nat.factorial (2 * j) : ℚ) /
        ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j) := by
  have hcard :
      Fintype.card (Fin (2 * j)) = Fintype.card (↥d.internalSet) := by
    rw [Fintype.card_fin, Fintype.card_coe, d.internal_card]
  exact finitePairingOn_card_cast_eq_internalPairingFactor j
    (Fintype.equivOfCardEq hcard)

end
end
end Games.FeigeKilian
