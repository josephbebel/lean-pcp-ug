import Games.FeigeKilian.RandomRegular.BadCount
import Games.FeigeKilian.FixedSet.ProductFormula

/-!
# Feige--Kilian: the bad-pairing count through the configuration formula

This file replaces each term of the bound of
`simplePairingBadCarrier_card_le_productFixedSetPairingEvent_sum` by the configuration-model
formula `configurationFixedSetPairingFormula`. The sum also runs over indices `j` with
`2j > |Q| d`, more internal half-edges than `Q` has; those events are empty, so the formula is
used only when `2j ≤ |Q| d`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `2j > |Q| d`, no pairing has `2j` half-edges of `Q` paired inside `Q`. -/
theorem productFixedSetPairingEvent_card_eq_zero_of_not_internal
    {n d j : ℕ} (Q : Finset (Fin n))
    (hinternal : ¬ (2 * j ≤ Q.card * d)) :
    Fintype.card (productFixedSetPairingEvent n d j Q) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun p => ?_⟩
  have hcard_le :
      (pairingInternalSet (Q.product (Finset.univ : Finset (Fin d))) p.1).card ≤
        Q.card * d := by
    simpa [pairingInternalSet, Finset.product, Fintype.card_fin] using
      (Finset.card_filter_le
        (Q.product (Finset.univ : Finset (Fin d)))
        (fun x => p.1.val x ∈ Q.product (Finset.univ : Finset (Fin d))))
  have hcard := p.2
  exact hinternal (by omega)

/-- If `2 ∣ n d` and `|Q| d ≤ n d / 2`, the number of simple pairings bad at `Q` is at most the sum,
over `j` with `k |Q| < 8 j` and `2j ≤ |Q| d`, of
`configurationFixedSetPairingFormula (n d) (|Q| d) j`. -/
theorem simplePairingBadCarrier_rat_le_configurationFixedSetPairingFormula_sum
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2) :
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
      ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          if 2 * (j : ℕ) ≤ Q.card * d then
            configurationFixedSetPairingFormula (n * d) (Q.card * d) j.1
          else 0
        else 0 := by
  have hnat :=
    simplePairingBadCarrier_card_le_productFixedSetPairingEvent_sum
      (n := n) (d := d) (k := k) Q
  calc
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
        ((∑ j : Fin (Q.card * d + 1),
          if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
            Fintype.card (productFixedSetPairingEvent n d j.1 Q)
          else 0 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    _ = ∑ j : Fin (Q.card * d + 1),
        if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
          if 2 * (j : ℕ) ≤ Q.card * d then
            configurationFixedSetPairingFormula (n * d) (Q.card * d) j.1
          else 0
        else 0 := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hbad : ¬ (8 * (j : ℕ) ≤ k * Q.card)
      · simp only [hbad]
        by_cases hinternal : 2 * (j : ℕ) ≤ Q.card * d
        · simp only [hinternal]
          exact productFixedSetPairingEvent_card_cast_eq_configurationFixedSetPairingFormula
            Q hN haHalf hinternal
        · simp only [hinternal]
          have hzero :=
            productFixedSetPairingEvent_card_eq_zero_of_not_internal Q hinternal
          rw [hzero]
          norm_num
      · simp only [hbad]
        norm_num

end
end
end Games.FeigeKilian
