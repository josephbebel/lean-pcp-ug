import Games.FeigeKilian.McKayWormald.Selectors.CarrierScale

/-!
# McKay--Wormald: positive remaining ports at the selectors

The lower class-ratio rectangle requires the remaining-port condition
`0 < n*d - 2*L - 4*D - 6*T`.  This is the regular specialization of the
paper's strict inequality saying that the number of ports left after the selected
loops, double links and triple links is still positive.

Here `L`, `D` and `T` are the three selectors `N₁`, `N₂`, `N₃`.  The proof uses the
carrier-scale estimate `mckayWormaldSelectors_eventually_carrier_scale` to bound their weighted
sum, then uses `4 ≤ d` to make `n*d` strictly larger.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- If `4 ≤ d`, `n d` is even and `d = o(√n)`, then eventually
`0 < n d - 2 N₁ - 4 N₂ - 6 N₃`. -/
theorem mckayWormaldSelectors_eventually_remaining_ports_pos
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      0 < n * d n -
        2 * mckayWormaldN1 n (d n) -
        4 * mckayWormaldN2 n (d n) -
        6 * mckayWormaldN3 n (d n) := by
  have hscale :=
    mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  filter_upwards [hscale, hd] with n hscale hdn
  have hn : 0 < n := by omega
  have hbudget :
      2 * mckayWormaldN1 n (d n) +
          4 * mckayWormaldN2 n (d n) +
          6 * mckayWormaldN3 n (d n) ≤ n := by
    omega
  have hnd : n < n * d n := by
    calc
      n = n * 1 := by omega
      _ < n * d n := Nat.mul_lt_mul_of_pos_left (by omega) hn
  omega

end

end
end Games.FeigeKilian
