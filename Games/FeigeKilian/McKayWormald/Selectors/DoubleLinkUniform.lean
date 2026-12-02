import Games.FeigeKilian.McKayWormald.Selectors.LoopUniform

/-!
# McKay--Wormald: the double-link uniform lower factor at the selectors

The lower rectangle estimate uses the double-link factor

```text
1 - 2 * (d*(d-1) + 8*d^2 + 3*d^3 + 4*L*d*(d-1) +
         12*L*d + 32*D*d) /
      ((d-1) * (n*d - 2*L - 4*D - 6*T)).
```

This file proves that it is eventually nonnegative at the selectors `L = N₁`, `D = N₂`, `T = N₃`.
The finite budget below is the paper's inequality with denominators cleared.  It keeps the full
double-link numerator and the weighted remaining-port correction, and the eventual theorem
transports it through the two positive real denominator factors.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- The finite budget for the double-link uniform factor: if `4 ≤ d` and
`200 (L + D + T + d + 1) ≤ n`, the doubled double-link numerator plus
`(d - 1) (2L + 4D + 6T)` is at most `n d (d - 1)`. -/
lemma mckayWormald_double_uniform_budget_of_carrier_scale
    {n d L D T : ℕ} (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    2 * (d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
        4 * L * d * (d - 1) + 12 * L * d + 32 * D * d) +
        (d - 1) * (2 * L + 4 * D + 6 * T) ≤
      n * d * (d - 1) := by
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
  have hd1 : 1 ≤ d := by omega
  have hdminus : d - 1 ≤ d := Nat.sub_le d 1
  have hd2 : d ^ 2 ≤ S * d ^ 2 := by
    have h1S : 1 ≤ S := by omega
    simpa using Nat.mul_le_mul_right (d ^ 2) h1S
  have hdd : d * (d - 1) ≤ d ^ 2 := by
    have h := Nat.mul_le_mul_left d hdminus
    simpa [pow_two] using h
  have hbase : d * (d - 1) ≤ S * d ^ 2 := le_trans hdd hd2
  have hd3 : d ^ 3 ≤ S * d ^ 2 := by
    have h := Nat.mul_le_mul_right (d ^ 2) hdS
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hLk : L * (d * (d - 1)) ≤ S * (d * (d - 1)) :=
    Nat.mul_le_mul_right (d * (d - 1)) hL
  have hSk : S * (d * (d - 1)) ≤ S * d ^ 2 :=
    Nat.mul_le_mul_left S hdd
  have hLdd : L * d * (d - 1) ≤ S * d ^ 2 := by
    calc
      L * d * (d - 1) = L * (d * (d - 1)) := by ring
      _ ≤ S * (d * (d - 1)) := hLk
      _ ≤ S * d ^ 2 := hSk
  have hLd : L * d ≤ S * d := Nat.mul_le_mul_right d hL
  have h12Ld : 12 * L * d ≤ 3 * (S * d ^ 2) := by
    have h12 := Nat.mul_le_mul_left 12 hLd
    have h12' : 12 * (L * d) ≤ 12 * (S * d) := h12
    have h3 : 12 * (S * d) ≤ 3 * (S * d ^ 2) := by
      nlinarith
    exact le_trans (by simpa [Nat.mul_assoc] using h12') h3
  have h32Dd : 32 * D * d ≤ 8 * (S * d ^ 2) := by
    have hDprod : D * d ≤ S * d := Nat.mul_le_mul_right d hD
    have h32 : 32 * (D * d) ≤ 32 * (S * d) :=
      Nat.mul_le_mul_left 32 hDprod
    have h8 : 32 * (S * d) ≤ 8 * (S * d ^ 2) := by
      nlinarith
    exact le_trans (by simpa [Nat.mul_assoc] using h32) h8
  have h4Ldd : 4 * L * d * (d - 1) ≤ 4 * (S * d ^ 2) := by
    have h4 := Nat.mul_le_mul_left 4 hLdd
    simpa [Nat.mul_assoc] using h4
  have hq :
      d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d ≤
        27 * (S * d ^ 2) := by
    have hterms :
        d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d ≤
          (S * d ^ 2) + 8 * (S * d ^ 2) + 3 * (S * d ^ 2) +
            4 * (S * d ^ 2) + 3 * (S * d ^ 2) + 8 * (S * d ^ 2) := by
      have hbase' := hbase
      have hd2' := Nat.mul_le_mul_left 8 hd2
      have hd3' := Nat.mul_le_mul_left 3 hd3
      have h4' := h4Ldd
      have h12' := h12Ld
      have h32' := h32Dd
      omega
    calc
      _ ≤ (S * d ^ 2) + 8 * (S * d ^ 2) + 3 * (S * d ^ 2) +
          4 * (S * d ^ 2) + 3 * (S * d ^ 2) + 8 * (S * d ^ 2) := hterms
      _ = 27 * (S * d ^ 2) := by ring
  have hweighted : 2 * L + 4 * D + 6 * T ≤ 6 * S := by
    have hsumLT : L + D + T ≤ S := by
      dsimp [S]
      omega
    exact le_trans (by omega) (Nat.mul_le_mul_left 6 hsumLT)
  have hcorr : (d - 1) * (2 * L + 4 * D + 6 * T) ≤
      2 * (S * d ^ 2) := by
    have hc' := Nat.mul_le_mul_left (d - 1) hweighted
    have hds : 6 * S * (d - 1) ≤ 2 * (S * d ^ 2) := by
      nlinarith
    calc
      (d - 1) * (2 * L + 4 * D + 6 * T) =
          (2 * L + 4 * D + 6 * T) * (d - 1) := by ring
      _ ≤ (6 * S) * (d - 1) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hc'
      _ ≤ 2 * (S * d ^ 2) := hds
  have h56 : 56 * d ≤ 200 * (d - 1) := by omega
  have hfactor :
      56 * (S * d ^ 2) ≤ 200 * (S * d * (d - 1)) := by
    have h := Nat.mul_le_mul_right (S * d) h56
    simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hscale' := Nat.mul_le_mul_right (d * (d - 1)) hS
  have hscale'' : 200 * (S * d * (d - 1)) ≤ n * d * (d - 1) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hscale'
  have hsum :
      2 * (d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d) +
          (d - 1) * (2 * L + 4 * D + 6 * T) ≤
        56 * (S * d ^ 2) := by
    have hq' := Nat.mul_le_mul_left 2 hq
    have hq'' := Nat.add_le_add hq' hcorr
    omega
  exact le_trans hsum (le_trans hfactor hscale'')

/-- If `4 ≤ d`, `n d` is even and `d = o(√n)`, the double-link uniform factor is eventually
nonnegative at the selectors `N₁`, `N₂`, `N₃`. -/
theorem mckayWormaldSelectors_eventually_double_uniform
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ 1 -
        2 * (((d n) * (d n - 1) + 8 * (d n) ^ 2 + 3 * (d n) ^ 3 +
          4 * mckayWormaldN1 n (d n) * d n * (d n - 1) +
          12 * mckayWormaldN1 n (d n) * d n +
          32 * mckayWormaldN2 n (d n) * d n : ℕ) : ℝ) /
          (((d n : ℝ) - 1) *
            ((n * d n - 2 * mckayWormaldN1 n (d n) -
              4 * mckayWormaldN2 n (d n) -
              6 * mckayWormaldN3 n (d n) : ℕ) : ℝ)) := by
  have hscale :=
    mckayWormaldSelectors_eventually_carrier_scale d hd hN hdegree
  have hports :=
    mckayWormaldSelectors_eventually_remaining_ports_pos d hd hN hdegree
  filter_upwards [hscale, hports, hd] with n hscale hports hdn
  let L := mckayWormaldN1 n (d n)
  let D := mckayWormaldN2 n (d n)
  let T := mckayWormaldN3 n (d n)
  have hbudget :=
    mckayWormald_double_uniform_budget_of_carrier_scale
      (n := n) (d := d n) (L := L) (D := D) (T := T) hdn
      (by simpa [L, D, T] using hscale)
  have hqR :
      2 * ((d n) * (d n - 1) + 8 * (d n) ^ 2 + 3 * (d n) ^ 3 +
          4 * L * d n * (d n - 1) + 12 * L * d n + 32 * D * d n) ≤
        (d n - 1) * (n * d n - 2 * L - 4 * D - 6 * T) := by
    have hprod :
        2 * ((d n) * (d n - 1) + 8 * (d n) ^ 2 + 3 * (d n) ^ 3 +
            4 * L * d n * (d n - 1) + 12 * L * d n + 32 * D * d n) +
            (d n - 1) * (2 * L + 4 * D + 6 * T) ≤
          (d n - 1) * (n * d n) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hbudget
    have hsub := Nat.le_sub_of_add_le hprod
    calc
      _ ≤ (d n - 1) * (n * d n) -
          (d n - 1) * (2 * L + 4 * D + 6 * T) := hsub
      _ = (d n - 1) * (n * d n - 2 * L - 4 * D - 6 * T) := by
        symm
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
          Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_add]
        omega
  have hd1 : 1 ≤ d n := by omega
  have hdreal4 : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hdreal : (1 : ℝ) < d n := by linarith
  have hRreal :
      (0 : ℝ) < ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ) := by
    exact_mod_cast hports
  have hdenreal : (0 : ℝ) < (d n : ℝ) - 1 := by linarith
  have hqrealNat :
      ((2 * ((d n) * (d n - 1) + 8 * (d n) ^ 2 + 3 * (d n) ^ 3 +
          4 * L * d n * (d n - 1) + 12 * L * d n + 32 * D * d n) : ℕ) : ℝ) ≤
        (((d n - 1) * (n * d n - 2 * L - 4 * D - 6 * T) : ℕ) : ℝ) := by
    exact_mod_cast hqR
  have hratio :
      2 * (((d n) * (d n - 1) + 8 * (d n) ^ 2 + 3 * (d n) ^ 3 +
          4 * L * d n * (d n - 1) + 12 * L * d n + 32 * D * d n : ℕ) : ℝ) /
          (((d n : ℝ) - 1) *
            ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hdenreal hRreal)).2
    norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hd1]
      at hqrealNat ⊢
    exact hqrealNat
  dsimp [L, D, T] at hratio ⊢
  linarith

end

end
end Games.FeigeKilian
