import Games.FeigeKilian.McKayWormald.Selectors.CarrierScale
import Games.FeigeKilian.McKayWormald.Selectors.Nonemptiness
import Games.FeigeKilian.McKayWormald.Selectors.RegularGraphWitness

/-!
# McKay--Wormald: every class in the cutoff rectangle is nonempty

Section 3 of McKay--Wormald starts from a nonempty base class `𝒞(L, ∅)` and propagates
nonemptiness through the classes with `ℓ ≤ N₁` loops, `δ ≤ N₂` double links and `t ≤ N₃` triple
links. This file proves that, for `4 ≤ d(n)`, `2 ∣ n d(n)` and `d(n) = o(√n)`, eventually every
configuration class in this rectangle is nonempty.

The proof bounds the three cutoffs by `n`, so that they are valid class coordinates; obtains a
simple `d(n)`-regular graph, which makes the class with no loops, double or triple links
nonempty; and propagates positivity through the rectangle using the positivity of the reverse
switching lower bounds, in loop, double-link and triple-link order.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- If `4 ≤ d(n)`, `2 ∣ n d(n)` and `d(n) = o(√n)`, then eventually in `n` the cutoffs
`N₁, N₂, N₃` are valid class coordinates and every configuration class `(a, b, c)` with `a ≤ N₁`,
`b ≤ N₂`, `c ≤ N₃` is nonempty. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) := by
  have hscale :=
    mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hgraph :=
    eventually_exists_simpleRegularGraph_of_parity_degreeLittleO d hN hdegree
  filter_upwards [hscale, hgraph, hd] with n hscale hnG hdn
  rcases hnG with ⟨G, hG⟩
  have hn : 0 < n := by omega
  have hN1le : mckayWormaldN1 n (d n) ≤ n := by
    omega
  have hN2le : mckayWormaldN2 n (d n) ≤ n := by
    omega
  have hN3le : mckayWormaldN3 n (d n) ≤ n := by
    omega
  have hd1 : 1 ≤ d n := by omega
  have hnd : n ≤ n * d n := by
    calc
      n = n * 1 := by omega
      _ ≤ n * d n := Nat.mul_le_mul_left n hd1
  have hnn : n ≤ n * n := by
    have hn1 : 1 ≤ n := by omega
    calc
      n = n * 1 := by omega
      _ ≤ n * n := Nat.mul_le_mul_left n hn1
  have hL : mckayWormaldN1 n (d n) <
      Fintype.card (Fin n × Fin (d n)) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : mckayWormaldN2 n (d n) <
      Fintype.card (Fin n × Fin n) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hT : mckayWormaldN3 n (d n) <
      Fintype.card (Fin n × Fin n) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hzero :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0 =
        mckayWormaldZeroClassIndex n (d n) := by
    simp [mckayWormaldFixedRectangleClassIndex, mckayWormaldZeroClassIndex]
    rfl
  have hbase0 := mckayWormaldZeroClass_card_pos_of_simpleRegularGraph G hG
  have hbase :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) := by
    rw [hzero]
    exact hbase0
  have hrev :=
    mckayWormald_fixedRectangle_reverse_lower_numerators_pos_of_carrier_scale
      hL hD hT hdn hscale
  have hclasses :=
    mckayWormald_fixedRectangle_class_card_pos_of_zeroClass_pos
      hL hD hT hbase hrev.1 hrev.2.1 hrev.2.2
  exact ⟨hL, hD, hT, hclasses⟩

end

end
end Games.FeigeKilian
