import Games.FeigeKilian.FixedSet.CrossFactor

/-!
# Feige–Kilian: the residual pairing factor

If the residual set `Fin b \ K` has even size `r`, it carries `r! / ((r/2)! 2^(r/2))` pairings.
The proof identifies it with `Fin (2 (r/2))` and applies the general pairing count.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `|Fin b \ K| = r` and `r` is even, there are `r! / ((r/2)! 2^(r/2))` pairings of
`Fin b \ K`. -/
theorem fixedSetResidualPairing_factor {b r : ℕ}
    (K : Finset (Fin b))
    (hK : ((Finset.univ : Finset (Fin b)) \ K).card = r)
    (heven : Even r) :
    (Fintype.card (FinitePairingOn
      (↥((Finset.univ : Finset (Fin b)) \ K))) : ℚ) =
      (Nat.factorial r : ℚ) /
        ((Nat.factorial (r / 2) : ℚ) * (2 : ℚ) ^ (r / 2)) := by
  obtain ⟨n, hn⟩ := heven.two_dvd
  have hhalf : r / 2 = n := by
    rw [hn]
    exact Nat.mul_div_cancel_left n (by norm_num)
  have hdouble : 2 * (r / 2) = r := by
    rw [hhalf]
    exact hn.symm
  have hcard :
      Fintype.card (Fin (2 * (r / 2))) =
        Fintype.card
          (↥((Finset.univ : Finset (Fin b)) \ K)) := by
    rw [Fintype.card_fin, Fintype.card_coe, hK]
    exact hdouble
  have hfactor := finitePairingOn_card_cast_eq_internalPairingFactor (α :=
      ↥((Finset.univ : Finset (Fin b)) \ K)) (r / 2)
    (Fintype.equivOfCardEq hcard)
  simpa [hdouble] using hfactor

end
end
end Games.FeigeKilian
