import Games.FeigeKilian.McKayWormald.ConfigurationClasses

/-!
# McKay--Wormald: normalizing the class partition by the simple class

The truncated pairings are partitioned by the classes `C_{ell,delta,t}`
(`mckayWormaldTruncated_card_eq_sum_classes`). Dividing by the class `C_{0,0,0}` of simple pairings
gives the finite identity behind McKay--Wormald Lemma 3.2:
`|truncated| / |pairings| = P(simple) · ∑ |C_{ell,delta,t}| / |C_{0,0,0}|`, with the sum over all
classes, including those with triple links.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The probability of a truncated pairing equals the probability of a simple pairing times the
sum over all classes of `|C_{ell,delta,t}| / |C_{0,0,0}|`, provided `C_{0,0,0}` is nonempty. -/
theorem mckayWormaldTruncatedCarrier_probability_eq_simplePairing_mul_class_ratio_sum
    {n d : ℕ}
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))) :
    (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
        ∑ i : mckayWormaldClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) := by
  have hT := mckayWormaldTruncated_card_eq_sum_classes n d
  have hTR :
      (Fintype.card (mckayWormaldTruncatedCarrier n d) : ℝ) =
        ∑ i : mckayWormaldClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hT
  have hzeroR :
      (0 : ℝ) <
        (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) := by
    exact_mod_cast hzero
  have hpairing : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    have hz : Nonempty
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) :=
      Fintype.card_pos_iff.mp hzero
    rcases hz with ⟨p⟩
    exact Fintype.card_pos_iff.mpr ⟨p.1.1⟩
  have hpairingR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hpairing
  rw [hTR, simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [ne_of_gt hpairingR, ne_of_gt hzeroR]

end
end
end Games.FeigeKilian
