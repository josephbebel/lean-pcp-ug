import Games.FeigeKilian.FixedSet.Product
import Games.FeigeKilian.Configuration.Code

/-!
# Feige–Kilian: the fixed-set pairing count equals the formula

For even `N`, `a ≤ N / 2` and `2j ≤ a`, the number of fixed-set pairings with outside side
`Fin (N - a)` equals `configurationFixedSetPairingFormula N a j`, the configuration-model
expression

  `C(a, 2j) (2j)! / (j! 2^j) · C(N - a, a - 2j) (a - 2j)! · (N - 2a + 2j)! / (M! 2^M)`

with `M = N/2 - a + j`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For even `N`, `a ≤ N / 2` and `2j ≤ a`, the number of fixed-set pairings
`FixedSetPairingData a j (N - a)` equals `configurationFixedSetPairingFormula N a j`. -/
theorem fixedSetPairingData_card_cast_eq_configurationFixedSetPairingFormula
    {N a j : ℕ} (hN : 2 ∣ N) (haHalf : a ≤ N / 2)
    (hinternal : 2 * j ≤ a) :
    (Fintype.card (FixedSetPairingData a j (N - a)) : ℚ) =
      configurationFixedSetPairingFormula N a j := by
  have heven : Even ((N - a) - (a - 2 * j)) := by
    obtain ⟨k, hk⟩ := hN
    refine ⟨k - a + j, ?_⟩
    omega
  have hrest : (N - a) - (a - 2 * j) = N - 2 * a + 2 * j := by
    obtain ⟨k, hk⟩ := hN
    omega
  have hhalf :
      ((N - a) - (a - 2 * j)) / 2 = N / 2 - a + j := by
    obtain ⟨k, hk⟩ := hN
    omega
  rw [fixedSetPairingData_card_cast_eq_product heven]
  unfold configurationFixedSetPairingFormula
  rw [hhalf, hrest]
  ring

end
end
end Games.FeigeKilian
