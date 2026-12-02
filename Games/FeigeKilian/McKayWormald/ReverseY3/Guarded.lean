import Games.FeigeKilian.McKayWormald.ReverseY3.DoublePredClean

/-!
# McKay–Wormald: normalized clean reverse `Y₃` overlap

This file divides the class-sum bound on the clean reverse-`Y₃` overlap over the predecessor class
(`Games.FeigeKilian.McKayWormald.ReverseY3.DoublePredClean`) by the class size and by `M₂²`,
where `M₂ = n d (d - 1)`. The result is the normalized size of the clean-overlap correction in
the inclusion–exclusion for case `Y₃` of Lemma 4.4 of McKay–Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The clean reverse-`Y₃` overlap, averaged over the predecessor class and divided by `M₂²` with
`M₂ = n d (d - 1)`, is at most `10¹² (d² + d) / M₂`. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_doublePred_classAggregate_normalized_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscale :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdelta : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hclass : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    ((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) /
        ((Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) ≤
      10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) /
        (((n * d * (d - 1) : ℕ) : ℝ)) := by
  have hC : (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
    exact_mod_cast hclass
  have hM2nat : 0 < n * d * (d - 1) := by
    exact Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega)
  have hM2 : (0 : ℝ) < (((n * d * (d - 1) : ℕ) : ℝ)) := by
    exact_mod_cast hM2nat
  have hclean :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_doublePred_classAggregate_le_regularScale
      i hn hn2 hd hparity hscale hquad hdelta hBscale hloop htriple
  have hden :
      (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (((n * d * (d - 1) : ℕ) : ℝ) ^ 2) := by
    exact mul_pos hC (sq_pos_of_pos hM2)
  calc
    ((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) /
        ((Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2))
        ≤
      (10 ^ 12 * (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
        ((d : ℝ) ^ 2 + (d : ℝ))) /
        ((Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) := by
      exact div_le_div_of_nonneg_right hclean (le_of_lt hden)
    _ = 10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) /
        (((n * d * (d - 1) : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      ring

end
end
end Games.FeigeKilian
