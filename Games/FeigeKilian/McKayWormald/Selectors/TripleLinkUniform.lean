import Games.FeigeKilian.McKayWormald.Selectors.LoopUniform

/-!
# McKay--Wormald: the triple-link uniform lower factor at the selectors

The lower rectangle estimate uses the triple-link factor

```text
1 - 2 * (6*(2*L + 4*D + 6*T)*d^2 + 16*d^3 + 4*d^4) /
      ((d-1) * (d-2) * (n*d - 2*L - 4*D - 6*T)).
```

This file proves that it is eventually nonnegative at the selectors `L = N₁`, `D = N₂`, `T = N₃`.
The finite budget below is the paper's inequality with denominators cleared.  It keeps the full
triple-link numerator and the weighted remaining-port correction, and the eventual theorem
transports it through all three positive real denominator factors.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- The finite budget for the triple-link uniform factor: if `4 ≤ d` and
`200 (L + D + T + d + 1) ≤ n`, the doubled triple-link numerator plus
`(d - 1) (d - 2) (2L + 4D + 6T)` is at most `n d (d - 1) (d - 2)`. -/
lemma mckayWormald_triple_uniform_budget_of_carrier_scale
    {n d L D T : ℕ} (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    2 * (6 * (2 * L + 4 * D + 6 * T) * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4) +
        (d - 1) * (d - 2) * (2 * L + 4 * D + 6 * T) ≤
      n * d * (d - 1) * (d - 2) := by
  let S : ℕ := L + D + T + d + 1
  have hS : 200 * S ≤ n := by
    simpa [S] using hscale
  have hdS : d ≤ S := by
    dsimp [S]
    omega
  have hSone : 1 ≤ S := by
    dsimp [S]
    omega
  have hd3 : 3 ≤ d := by omega
  have hdminus1 : d - 1 ≤ d := Nat.sub_le d 1
  have hdminus2 : d - 2 ≤ d := Nat.sub_le d 2
  have hweighted : 2 * L + 4 * D + 6 * T ≤ 6 * S := by
    have hsumLT : L + D + T ≤ S := by
      dsimp [S]
      omega
    exact le_trans (by omega) (Nat.mul_le_mul_left 6 hsumLT)
  have hd4pow : 4 * d ^ 2 ≤ d ^ 3 := by
    have h := Nat.mul_le_mul_right (d ^ 2) (by omega : 4 ≤ d)
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hfirst : 6 * (2 * L + 4 * D + 6 * T) * d ^ 2 ≤
      9 * (S * d ^ 3) := by
    have h := Nat.mul_le_mul_right (d ^ 2) (Nat.mul_le_mul_left 6 hweighted)
    have h36 : 36 * (S * d ^ 2) ≤ 9 * (S * d ^ 3) := by
      have h' := Nat.mul_le_mul_left (9 * S) hd4pow
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'
    exact le_trans
      (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h) h36
  have hd3S : d ^ 3 ≤ S * d ^ 3 := by
    simpa using Nat.mul_le_mul_right (d ^ 3) hSone
  have h16 : 16 * d ^ 3 ≤ 16 * (S * d ^ 3) :=
    Nat.mul_le_mul_left 16 hd3S
  have hd4S : d ^ 4 ≤ S * d ^ 3 := by
    have h := Nat.mul_le_mul_right (d ^ 3) hdS
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have h4 : 4 * d ^ 4 ≤ 4 * (S * d ^ 3) :=
    Nat.mul_le_mul_left 4 hd4S
  have hq :
      6 * (2 * L + 4 * D + 6 * T) * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4 ≤
        29 * (S * d ^ 3) := by
    have h := Nat.add_le_add (Nat.add_le_add hfirst h16) h4
    omega
  have hfac : (d - 1) * (d - 2) ≤ d ^ 2 := by
    have h := Nat.mul_le_mul hdminus1 hdminus2
    simpa [pow_two] using h
  have hcorrbase : 6 * S * ((d - 1) * (d - 2)) ≤ 2 * (S * d ^ 3) := by
    have hfac' := Nat.mul_le_mul_left (6 * S) hfac
    have h3pow : 3 * d ^ 2 ≤ d ^ 3 := by
      have h := Nat.mul_le_mul_right (d ^ 2) hd3
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    have hpow' := Nat.mul_le_mul_left (2 * S) h3pow
    have hfirst' :
        6 * S * (d - 1) * (d - 2) ≤ 6 * S * d ^ 2 := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hfac'
    calc
      6 * S * ((d - 1) * (d - 2)) = 6 * S * (d - 1) * (d - 2) := by ring
      _ ≤ 6 * S * d ^ 2 := hfirst'
      _ = S * (2 * (d ^ 2 * 3)) := by ring
      _ ≤ S * (2 * d ^ 3) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hpow'
      _ = 2 * (S * d ^ 3) := by ring
  have hcorr :
      (d - 1) * (d - 2) * (2 * L + 4 * D + 6 * T) ≤
        2 * (S * d ^ 3) := by
    have h := Nat.mul_le_mul_left ((d - 1) * (d - 2)) hweighted
    calc
      (d - 1) * (d - 2) * (2 * L + 4 * D + 6 * T) =
          (2 * L + 4 * D + 6 * T) * ((d - 1) * (d - 2)) := by ring
      _ ≤ (6 * S) * ((d - 1) * (d - 2)) := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      _ ≤ 2 * (S * d ^ 3) := hcorrbase
  have hsum :
      2 * (6 * (2 * L + 4 * D + 6 * T) * d ^ 2 + 16 * d ^ 3 + 4 * d ^ 4) +
          (d - 1) * (d - 2) * (2 * L + 4 * D + 6 * T) ≤
        60 * (S * d ^ 3) := by
    have hq' := Nat.mul_le_mul_left 2 hq
    have h := Nat.add_le_add hq' hcorr
    omega
  have h4a : 3 * d ≤ 4 * (d - 1) := by omega
  have h2a : d ≤ 2 * (d - 2) := by omega
  have hprod : 3 * d ^ 2 ≤ 8 * (d - 1) * (d - 2) := by
    have h := Nat.mul_le_mul h4a h2a
    calc
      3 * d ^ 2 = (3 * d) * d := by ring
      _ ≤ (4 * (d - 1)) * (2 * (d - 2)) := h
      _ = 8 * (d - 1) * (d - 2) := by ring
  have hprod' : 3 * d ^ 2 ≤ 10 * (d - 1) * (d - 2) := by
    have h := Nat.mul_le_mul_left (d - 1)
      (Nat.mul_le_mul_left (d - 2) (by omega : 8 ≤ 10))
    exact le_trans hprod (by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h)
  have h60 : 60 * d ^ 2 ≤ 200 * (d - 1) * (d - 2) := by
    have h := Nat.mul_le_mul_left 20 hprod'
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hfactor := Nat.mul_le_mul_right (S * d) h60
  have hfactor' :
      60 * (S * d ^ 3) ≤ 200 * (S * d * (d - 1) * (d - 2)) := by
    simpa [pow_two, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hfactor
  have hscale' := Nat.mul_le_mul_right (d * (d - 1) * (d - 2)) hS
  have hscale'' :
      200 * (S * d * (d - 1) * (d - 2)) ≤
        n * d * (d - 1) * (d - 2) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hscale'
  exact le_trans hsum (le_trans hfactor' hscale'')

/-- If `4 ≤ d`, `n d` is even and `d = o(√n)`, the triple-link uniform factor is eventually
nonnegative at the selectors `N₁`, `N₂`, `N₃`. -/
theorem mckayWormaldSelectors_eventually_triple_uniform
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ 1 -
        2 * (((6 * (2 * mckayWormaldN1 n (d n) + 4 * mckayWormaldN2 n (d n) +
          6 * mckayWormaldN3 n (d n)) * (d n) ^ 2 + 16 * (d n) ^ 3 +
          4 * (d n) ^ 4 : ℕ) : ℝ)) /
          (((d n : ℝ) - 1) * ((d n : ℝ) - 2) *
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
  let q := 6 * (2 * L + 4 * D + 6 * T) * (d n) ^ 2 +
    16 * (d n) ^ 3 + 4 * (d n) ^ 4
  have hbudget :=
    mckayWormald_triple_uniform_budget_of_carrier_scale
      (n := n) (d := d n) (L := L) (D := D) (T := T) hdn
      (by simpa [L, D, T] using hscale)
  have hqR :
      2 * q ≤ (d n - 1) * (d n - 2) *
        (n * d n - 2 * L - 4 * D - 6 * T) := by
    have hprod :
        2 * q + (d n - 1) * (d n - 2) * (2 * L + 4 * D + 6 * T) ≤
          (d n - 1) * (d n - 2) * (n * d n) := by
      simpa [q, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hbudget
    have hsub := Nat.le_sub_of_add_le hprod
    calc
      _ ≤ (d n - 1) * (d n - 2) * (n * d n) -
          (d n - 1) * (d n - 2) * (2 * L + 4 * D + 6 * T) := hsub
      _ = (d n - 1) * (d n - 2) *
          (n * d n - 2 * L - 4 * D - 6 * T) := by
        symm
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
          Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_add]
        omega
  have hd1 : 1 ≤ d n := by omega
  have hd2 : 2 ≤ d n := by omega
  have hdreal4 : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hdenreal :
      (0 : ℝ) < ((d n : ℝ) - 1) * ((d n : ℝ) - 2) := by
    have h1 : (1 : ℝ) < d n := by linarith
    have h2 : (2 : ℝ) < d n := by linarith
    exact mul_pos (by linarith) (by linarith)
  have hRreal :
      (0 : ℝ) < ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ) := by
    exact_mod_cast hports
  have hqrealNat :
      ((2 * q : ℕ) : ℝ) ≤
        (((d n - 1) * (d n - 2) *
          (n * d n - 2 * L - 4 * D - 6 * T) : ℕ) : ℝ) := by
    exact_mod_cast hqR
  have hratio :
      2 * (q : ℝ) /
          (((d n : ℝ) - 1) * ((d n : ℝ) - 2) *
            ((n * d n - 2 * L - 4 * D - 6 * T : ℕ) : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hdenreal hRreal)).2
    norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hd1,
      Nat.cast_sub hd2] at hqrealNat ⊢
    exact hqrealNat
  dsimp [q, L, D, T] at hratio ⊢
  linarith

end

end
end Games.FeigeKilian
