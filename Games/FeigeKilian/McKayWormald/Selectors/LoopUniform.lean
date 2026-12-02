import Games.FeigeKilian.McKayWormald.Selectors.LowerConditions

/-!
# McKay--Wormald: the loop uniform lower factor at the selectors

The lower rectangle estimate uses the loop error factor

```text
1 - 4 * (d^2 + 12*L*d + 3*d + 72*D) /
      (n*d - 2*L - 4*D - 6*T).
```

This file proves that it is eventually nonnegative at the selectors `L = N₁`, `D = N₂`, `T = N₃`.
The finite budget lemma keeps all three selector coordinates and the full loop error numerator;
the eventual theorem then uses the remaining-port condition and transports the natural-number
inequality through the real denominator.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- The finite budget for the loop uniform factor: if `4 ≤ d` and
`200 (L + D + T + d + 1) ≤ n`, then `4 (d² + 12 L d + 3 d + 72 D) + (2L + 4D + 6T) ≤ n d`. -/
lemma mckayWormald_loop_uniform_budget_of_carrier_scale
    {n d L D T : ℕ} (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    4 * (d ^ 2 + 12 * L * d + 3 * d + 72 * D) +
        (2 * L + 4 * D + 6 * T) ≤ n * d := by
  let S : ℕ := L + D + T + d + 1
  have hS : 200 * S ≤ n := by
    simpa [S] using hscale
  have hL : L ≤ S := by
    dsimp [S]
    omega
  have hD : D ≤ S := by
    dsimp [S]
    omega
  have hT : T ≤ S := by
    dsimp [S]
    omega
  have hdS : d ≤ S := by
    dsimp [S]
    omega
  have hSpos : 0 < S := by
    dsimp [S]
    omega
  have hLd : L * d ≤ S * d := Nat.mul_le_mul_right d hL
  have hDd : 4 * D ≤ S * d := by
    have h4D : 4 * D ≤ 4 * S := Nat.mul_le_mul_left 4 hD
    have h4S : 4 * S ≤ S * d := by
      calc
        4 * S = S * 4 := by omega
        _ ≤ S * d := Nat.mul_le_mul_left S hd
    omega
  have hd2 : d ^ 2 ≤ S * d := by
    simpa [pow_two] using Nat.mul_le_mul_right d hdS
  have htermL : 12 * L * d ≤ 12 * (S * d) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 12 hLd
  have htermD : 72 * D ≤ 18 * (S * d) := by
    have h18 := Nat.mul_le_mul_left 18 hDd
    omega
  have htermThree : 3 * d ≤ S * d := by
    have h3S : 3 ≤ S := by
      dsimp [S]
      omega
    exact Nat.mul_le_mul_right d h3S
  have hq : d ^ 2 + 12 * L * d + 3 * d + 72 * D ≤ 32 * (S * d) := by
    have h12 : d ^ 2 + 12 * L * d ≤
        (S * d) + 12 * (S * d) :=
      Nat.add_le_add hd2 htermL
    have h3 : 3 * d + 72 * D ≤ S * d + 18 * (S * d) :=
      Nat.add_le_add htermThree htermD
    have hleft : d ^ 2 + 12 * L * d + (3 * d + 72 * D) ≤
        (S * d) + 12 * (S * d) + (S * d + 18 * (S * d)) :=
      Nat.add_le_add h12 h3
    calc
      d ^ 2 + 12 * L * d + 3 * d + 72 * D
          = d ^ 2 + 12 * L * d + (3 * d + 72 * D) := by ring
      _ ≤ (S * d) + 12 * (S * d) + (S * d + 18 * (S * d)) := hleft
      _ = 32 * (S * d) := by ring
  have hcorr : 2 * L + 4 * D + 6 * T ≤ 2 * (S * d) := by
    have hweighted : 2 * L + 4 * D + 6 * T ≤ 6 * (L + D + T) := by
      omega
    have hsumLT : L + D + T ≤ S := by
      dsimp [S]
      omega
    have hweightedS : 6 * (L + D + T) ≤ 6 * S :=
      Nat.mul_le_mul_left 6 hsumLT
    have h6S : 6 * S ≤ 2 * (S * d) := by
      nlinarith
    exact le_trans hweighted (le_trans hweightedS h6S)
  have h4q : 4 * (d ^ 2 + 12 * L * d + 3 * d + 72 * D) ≤
      128 * (S * d) := by
    have h4 := Nat.mul_le_mul_left 4 hq
    omega
  have hsum : 4 * (d ^ 2 + 12 * L * d + 3 * d + 72 * D) +
      (2 * L + 4 * D + 6 * T) ≤ 130 * (S * d) := by
    have h := Nat.add_le_add h4q hcorr
    omega
  have hscale_mul' := Nat.mul_le_mul_right d hS
  have hscale_mul : 200 * (S * d) ≤ n * d := by
    simpa [Nat.mul_assoc] using hscale_mul'
  have h130 : 130 * (S * d) ≤ 200 * (S * d) := by
    exact Nat.mul_le_mul_right (S * d) (by omega)
  exact le_trans hsum (le_trans h130 hscale_mul)

/-- If `4 ≤ d`, `n d` is even and `d = o(√n)`, the loop uniform factor is eventually nonnegative
at the selectors `N₁`, `N₂`, `N₃`. -/
theorem mckayWormaldSelectors_eventually_loop_uniform
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ 1 -
        4 * (((d n) ^ 2 + 12 * mckayWormaldN1 n (d n) * d n +
          3 * d n + 72 * mckayWormaldN2 n (d n) : ℕ) : ℝ) /
          ((n * d n - 2 * mckayWormaldN1 n (d n) -
            4 * mckayWormaldN2 n (d n) -
            6 * mckayWormaldN3 n (d n) : ℕ) : ℝ) := by
  have hscale :=
    mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hports :=
    mckayWormaldSelectors_eventually_remaining_ports_pos d hd hN hdegree
  filter_upwards [hscale, hports, hd] with n hscale hports hdn
  let L := mckayWormaldN1 n (d n)
  let D := mckayWormaldN2 n (d n)
  let T := mckayWormaldN3 n (d n)
  have hbudget :=
    mckayWormald_loop_uniform_budget_of_carrier_scale
      (n := n) (d := d n) (L := L) (D := D) (T := T) hdn
      (by simpa [L, D, T] using hscale)
  have hqR :
      4 * ((d n) ^ 2 + 12 * L * d n + 3 * d n + 72 * D) ≤
        n * d n - 2 * L - 4 * D - 6 * T := by
    omega
  have hRreal :
      (0 : ℝ) < ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ) := by
    exact_mod_cast hports
  have hqrealNat :
      ((4 * ((d n) ^ 2 + 12 * L * d n + 3 * d n + 72 * D) : ℕ) : ℝ) ≤
        ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ) := by
    exact_mod_cast hqR
  have hratio :
      4 * (((d n) ^ 2 + 12 * L * d n + 3 * d n + 72 * D : ℕ) : ℝ) /
          ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hRreal).2
    norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hqrealNat ⊢
    exact hqrealNat
  dsimp [L, D, T] at hratio ⊢
  linarith

end

end
end Games.FeigeKilian
