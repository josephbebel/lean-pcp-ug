import Games.FeigeKilian.RandomRegular.BadCountFormula
import Games.FeigeKilian.Configuration.Code

/-!
# Feige--Kilian: the bad-pairing count as a factorial profile sum

This file rewrites the bound of
`simplePairingBadCarrier_rat_le_configurationFixedSetPairingFormula_sum` with the cancelled
factorial form `configurationPairingProfile` of each term, the form used in the tail estimate
through ratios of consecutive terms.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `2 ∣ n d` and `|Q| d ≤ n d / 2`, the number of simple pairings bad at `Q` is at most the sum,
over `j` with `k |Q| < 8 j` and `2j ≤ |Q| d`, of `configurationPairingProfile (n d) (|Q| d) j`. -/
theorem simplePairingBadCarrier_rat_le_configurationPairingProfile_sum
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2) :
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
      ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          if 2 * (j : ℕ) ≤ Q.card * d then
            configurationPairingProfile (n * d) (Q.card * d) j.1
          else 0
        else 0 := by
  calc
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
        ∑ j : Fin (Q.card * d + 1),
          if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
            if 2 * (j : ℕ) ≤ Q.card * d then
              configurationFixedSetPairingFormula (n * d) (Q.card * d) j.1
            else 0
          else 0 :=
      simplePairingBadCarrier_rat_le_configurationFixedSetPairingFormula_sum Q hN haHalf
    _ = ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          if 2 * (j : ℕ) ≤ Q.card * d then
            configurationPairingProfile (n * d) (Q.card * d) j.1
          else 0
        else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hbad : ¬ (8 * (j : ℕ) ≤ k * Q.card)
      · by_cases hinternal : 2 * (j : ℕ) ≤ Q.card * d
        · simp [hbad, hinternal]
          exact configurationFixedSetPairingFormula_eq_profile hN haHalf hinternal
        · simp [hbad, hinternal]
      · simp [hbad]

end
end
end Games.FeigeKilian
