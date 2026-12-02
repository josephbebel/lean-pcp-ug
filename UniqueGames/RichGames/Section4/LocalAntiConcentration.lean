import UniqueGames.RichGames.Counting
import UniqueGames.RichGames.StirlingRatio
import Mathlib.Analysis.MeanInequalities

/-!
# Local binomial anti-concentration

This file proves the point-mass estimate used in §4.5 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games* (TR19-141), to bound the boundary of the set of roughly balanced points.  A one-coordinate
shift can leave that set only if some symbol count lies in a thin shell around the rough-balance
cutoff (`mem_shiftBoundary_balancedSet_countShell`); this file shows the shell has density
`O_m(n^{-1/2})`.

The exact fibre count `card_symbolCountFiber` is in `UniqueGames.RichGames.Counting`; here it is
combined with Stirling's formula into the estimate `binomialMultiplicityProbability_le` for one
fixed symbol.  The last section applies it on the shell `symbolCountShell`, where both
multiplicities are linear in the block length (`exists_card_symbolCountShell_div_pow_le`).
-/

namespace UniqueGames.RichGames

open Finset Real
open scoped Nat BigOperators

noncomputable section

/-- A fixed-symbol multiplicity has binomial point mass `O(√N/(√k√(N-k)))`. -/
theorem binomialMultiplicityProbability_le (m N k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hkl : k < N) :
    ((N.choose k : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (N - k)) / (m : ℝ) ^ N
      ≤ Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) := by
  have hN : 1 ≤ N := by omega
  have hl : 1 ≤ N - k := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hlpos : (0 : ℝ) < (N - k : ℕ) := by exact_mod_cast (Nat.zero_lt_of_lt hl)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt (by omega : 1 ≤ m))
  have hrpos : (0 : ℝ) < (m - 1 : ℕ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  have hdiff : (N : ℝ) - (k : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hkl))
  have hsplit : k + (N - k) = N := Nat.add_sub_of_le hkl.le
  have hqnonneg : (0 : ℝ) ≤ (m - 1 : ℕ) := by positivity
  have hchoose : (N.choose k : ℝ) = (N ! : ℝ) /
      ((k ! : ℝ) * ((N - k)! : ℝ)) := by
    simpa using (Nat.cast_choose ℝ hkl.le)
  have hfacN := factorial_le_stirling (k := N) hN
  have hfack := sqrt_mul_pow_le_factorial k
  have hfacl := sqrt_mul_pow_le_factorial (N - k)
  have hdenpos : (0 : ℝ) < (k ! : ℝ) * ((N - k)! : ℝ) := by positivity
  have hklpowpos : (0 : ℝ) < (k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k) := by positivity
  have hbinom : (N.choose k : ℝ) ≤
      Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) *
        (N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := by
    rw [hchoose, div_le_iff₀ hdenpos]
    have hden : Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k *
          (Real.sqrt ((N - k : ℕ) : ℝ) *
            (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))
        ≤ (k ! : ℝ) * ((N - k)! : ℝ) := by
      have h1 : Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := hfack
      have h2 : Real.sqrt ((N - k : ℕ) : ℝ) *
          (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k) ≤ ((N - k)! : ℝ) := hfacl
      calc
        Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k *
              (Real.sqrt ((N - k : ℕ) : ℝ) *
                (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))
            ≤ (k ! : ℝ) *
              (Real.sqrt ((N - k : ℕ) : ℝ) *
                (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k)) := by
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (k ! : ℝ) * ((N - k)! : ℝ) := by
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hupper := hfacN
    have hnonnegden : (0 : ℝ) ≤
        Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k *
          (Real.sqrt ((N - k : ℕ) : ℝ) *
            (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k)) := by positivity
    calc
      (N ! : ℝ) ≤ Real.exp 1 * Real.sqrt (N : ℝ) *
          ((N : ℝ) / Real.exp 1) ^ N := by
        exact hupper
      _ ≤ (Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) *
          (N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
            ((k ! : ℝ) * ((N - k)! : ℝ)) := by
        have hsplit : k + (N - k) = N := Nat.add_sub_of_le hkl.le
        have htargetD :
            (Real.exp 1 * Real.sqrt (N : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) *
              (N : ℝ) ^ N /
                ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
              (Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k *
                (Real.sqrt ((N - k : ℕ) : ℝ) *
                  (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))) =
            Real.exp 1 * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N := by
          simp only [div_pow]
          field_simp [ne_of_gt (Real.sqrt_pos.2 hkpos),
            ne_of_gt (Real.sqrt_pos.2 hlpos), ne_of_gt hmpos, ne_of_gt hNpos,
            Real.exp_ne_zero]
          rw [← pow_add, hsplit]
        calc
          Real.exp 1 * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N =
              (Real.exp 1 * Real.sqrt (N : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) *
              (N : ℝ) ^ N /
                ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
              (Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k *
                (Real.sqrt ((N - k : ℕ) : ℝ) *
                  (((N - k : ℕ) : ℝ) / Real.exp 1) ^ (N - k))) := htargetD.symm
          _ ≤ (Real.exp 1 * Real.sqrt (N : ℝ) /
              (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) *
              (N : ℝ) ^ N /
                ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
              ((k ! : ℝ) * ((N - k)! : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hden (by positivity)
  have hw1 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
  have hw2 : 0 ≤ ((N - k : ℕ) : ℝ) / (N : ℝ) := by positivity
  have ha : 0 ≤ (N : ℝ) / (m : ℝ) / (k : ℝ) := by positivity
  have hb : 0 ≤ (N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
      ((N - k : ℕ) : ℝ) := by positivity
  have hweights : (k : ℝ) / (N : ℝ) + ((N - k : ℕ) : ℝ) / (N : ℝ) = 1 := by
    rw [Nat.cast_sub hkl.le]
    field_simp [ne_of_gt hNpos]
    ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    hw1 hw2 ha hb hweights
  have hgmPow := pow_le_pow_left₀
    (a := ((N : ℝ) / (m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / (N : ℝ)) *
      (((N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
        ((N - k : ℕ) : ℝ)) ^ (((N - k : ℕ) : ℝ) / (N : ℝ))))
    (b := (k : ℝ) / (N : ℝ) * ((N : ℝ) / (m : ℝ) / (k : ℝ)) +
      ((N - k : ℕ) : ℝ) / (N : ℝ) *
        ((N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
          ((N - k : ℕ) : ℝ)))
    (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hgm N
  have hsum : (k : ℝ) / (N : ℝ) * ((N : ℝ) / (m : ℝ) / (k : ℝ)) +
      ((N - k : ℕ) : ℝ) / (N : ℝ) *
        ((N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
          ((N - k : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub hkl.le]
    field_simp [ne_of_gt hNpos, ne_of_gt hmpos, ne_of_gt hkpos, hdiff]
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  rw [hsum, one_pow] at hgmPow
  have hkexp : (k : ℝ) / (N : ℝ) * (N : ℝ) = k := by
    field_simp [ne_of_gt hNpos]
  have hlexp : ((N - k : ℕ) : ℝ) / (N : ℝ) * (N : ℝ) = N - k := by
    rw [Nat.cast_sub hkl.le]
    field_simp [ne_of_gt hNpos]
  rw [mul_pow, ← Real.rpow_mul_natCast ha _, ← Real.rpow_mul_natCast hb _,
    hkexp, hlexp] at hgmPow
  have hgmPow' :
      ((N : ℝ) / (m : ℝ) / (k : ℝ)) ^ k *
          ((N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
            ((N - k : ℕ) : ℝ)) ^ (N - k) ≤ 1 := by
    simpa only [← Nat.cast_sub hkl.le, Real.rpow_natCast] using hgmPow
  have hfactor :
      (N : ℝ) ^ N * (1 / (m : ℝ)) ^ k *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k) =
        (((N : ℝ) / (m : ℝ) / (k : ℝ)) ^ k *
          ((N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
            ((N - k : ℕ) : ℝ)) ^ (N - k)) *
          ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := by
    rw [Nat.cast_sub hkl.le]
    simp only [div_pow]
    field_simp [ne_of_gt hNpos, ne_of_gt hmpos, ne_of_gt hkpos, hdiff]
    rw [mul_pow, ← mul_assoc, ← pow_add, hsplit]
    ring
  have hentropy :
      (N : ℝ) ^ N * (1 / (m : ℝ)) ^ k *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)
        ≤ (k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k) := by
    calc
      (N : ℝ) ^ N * (1 / (m : ℝ)) ^ k *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k) =
          (((N : ℝ) / (m : ℝ) / (k : ℝ)) ^ k *
            ((N : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) /
              ((N - k : ℕ) : ℝ)) ^ (N - k)) *
            ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := hfactor
      _ ≤ 1 * ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := by
        exact mul_le_mul_of_nonneg_right hgmPow' (by positivity)
      _ = (k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k) := one_mul _
  have hratio :
      ((N : ℝ) ^ N * (1 / (m : ℝ)) ^ k *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)) /
        ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) ≤ 1 := by
    apply (div_le_iff₀ hklpowpos).2
    simpa only [one_mul] using hentropy
  have hprob :
      ((m - 1 : ℕ) : ℝ) ^ (N - k) / (m : ℝ) ^ N =
        (1 / (m : ℝ)) ^ k *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k) := by
    simp only [div_pow]
    field_simp [ne_of_gt hmpos]
    rw [← pow_add, hsplit]
    ring
  have hratio' :
      ((N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
          ((1 / (m : ℝ)) ^ k *
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)) ≤ 1 := by
    calc
      ((N : ℝ) ^ N / ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
          ((1 / (m : ℝ)) ^ k *
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)) =
          ((N : ℝ) ^ N * (1 / (m : ℝ)) ^ k *
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)) /
            ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k)) := by
              field_simp [ne_of_gt hklpowpos]
      _ ≤ 1 := hratio
  calc
    ((N.choose k : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (N - k)) / (m : ℝ) ^ N =
        (N.choose k : ℝ) *
          (((m - 1 : ℕ) : ℝ) ^ (N - k) / (m : ℝ) ^ N) := by ring
    _ = (N.choose k : ℝ) *
          ((1 / (m : ℝ)) ^ k *
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)) := by rw [hprob]
    _ ≤ (Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) *
          (N : ℝ) ^ N /
            ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
          ((1 / (m : ℝ)) ^ k *
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k)) := by
      exact mul_le_mul_of_nonneg_right hbinom (by positivity)
    _ = (Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ))) *
          (((N : ℝ) ^ N /
            ((k : ℝ) ^ k * ((N - k : ℕ) : ℝ) ^ (N - k))) *
            ((1 / (m : ℝ)) ^ k *
              (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (N - k))) := by ring
    _ ≤ (Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ))) * 1 := by
      exact mul_le_mul_of_nonneg_left hratio' (by positivity)
    _ = Real.exp 1 * Real.sqrt (N : ℝ) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ)) := by ring

/-! ## The finite shell and its local anti-concentration estimate -/

/-- The integers `k ∈ [0, N]` with `T - 1 < |k - q| ≤ T + 1`: a shell of width two around the
distance `T` from `q`.  It has at most six elements (`card_symbolCountShellIndices_le_six`). -/
def symbolCountShellIndices (N : ℕ) (q T : ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun k =>
    T - 1 < |(k : ℝ) - q| ∧ |(k : ℝ) - q| ≤ T + 1

theorem sqrt_mul_add_one_lt_mul_eventually {a c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n →
      Real.sqrt (a * (n : ℝ)) + 1 < c * (n : ℝ) := by
  have hc2 : 0 < c * c := mul_pos hc hc
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * a / (c * c))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / c)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ < n := lt_of_le_of_lt (Nat.le_max_left _ _) hn
  have hn₂ : N₂ < n := lt_of_le_of_lt (Nat.le_max_right _ _) hn
  have hn₁' : 4 * a / (c * c) < (n : ℝ) := by
    exact hN₁.trans (by exact_mod_cast hn₁)
  have hn₂' : 2 / c < (n : ℝ) := by
    exact hN₂.trans (by exact_mod_cast hn₂)
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 2 / c := by positivity
    exact this.trans hn₂'
  have hmul : 4 * a < (n : ℝ) * (c * c) :=
    (div_lt_iff₀ hc2).mp hn₁'
  have hmul' : 4 * a * (n : ℝ) < (n : ℝ) * ((n : ℝ) * (c * c)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (mul_lt_mul_of_pos_right hmul hnpos)
  have hquad : a * (n : ℝ) ≤ (c * (n : ℝ) / 2) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt (a * (n : ℝ)) ≤ c * (n : ℝ) / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hquad⟩
  have htwo : 2 < c * (n : ℝ) := by
    have := (div_lt_iff₀ hc).mp hn₂'
    nlinarith
  nlinarith

theorem shell_index_linear_bounds_eventually (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (K : ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → ∀ k : ℕ, k ≤ 2 * n →
      k ∈ symbolCountShellIndices (2 * n) ((2 * n : ℕ) / m)
        (Real.sqrt (K * Real.log m * (n / m))) →
      1 ≤ k ∧ k < 2 * n ∧
        (n : ℝ) / (m : ℝ) ≤ (k : ℝ) ∧
        (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤
          ((2 * n - k : ℕ) : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmone : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hmone
  let a : ℝ := K * Real.log (m : ℝ) / (m : ℝ)
  have hc0 : 0 < (1 : ℝ) / (m : ℝ) := by positivity
  have hrpos : (0 : ℝ) < (m - 1 : ℕ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  have hc1 : 0 < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := div_pos hrpos hmpos
  obtain ⟨N₁, hN₁⟩ := sqrt_mul_add_one_lt_mul_eventually hc0
  obtain ⟨N₂, hN₂⟩ := sqrt_mul_add_one_lt_mul_eventually hc1
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn k hkN hk
  have hn₁ : N₁ < n := lt_of_le_of_lt (Nat.le_max_left _ _) hn
  have hn₂ : N₂ < n := lt_of_le_of_lt (Nat.le_max_right _ _) hn
  have harg : K * Real.log (m : ℝ) * ((n : ℝ) / (m : ℝ)) = a * (n : ℝ) := by
    dsimp [a]
    ring
  have hlin0 : Real.sqrt (K * Real.log (m : ℝ) * ((n : ℝ) / (m : ℝ))) + 1 <
      (n : ℝ) / (m : ℝ) := by
    rw [harg]
    convert hN₁ n hn₁ using 1 ; ring
  have hlin1 : Real.sqrt (K * Real.log (m : ℝ) * ((n : ℝ) / (m : ℝ))) + 1 <
      (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [harg]
    convert hN₂ n hn₂ using 1 ; ring
  have hshell := (Finset.mem_filter.mp hk).2
  have hqeq : ((2 * n : ℕ) : ℝ) / (m : ℝ) =
      (2 : ℝ) * (n : ℝ) / (m : ℝ) := by
    push_cast
    ring
  rw [hqeq] at hshell
  have hlow := (abs_le.mp hshell.2).1
  have hhigh := (abs_le.mp hshell.2).2
  have hqtwice : (2 : ℝ) * (n : ℝ) / (m : ℝ) =
      2 * ((n : ℝ) / (m : ℝ)) := by ring
  rw [hqtwice] at hlow hhigh
  have hkreal : (n : ℝ) / (m : ℝ) < (k : ℝ) := by
    linarith [hlow, hlin0]
  have hkle : (n : ℝ) / (m : ℝ) ≤ (k : ℝ) := le_of_lt hkreal
  have hkpos : 0 < (k : ℝ) := by
    have : 0 < (n : ℝ) / (m : ℝ) := by linarith [hlin0]
    linarith
  have hkposNat : 0 < k := by exact_mod_cast hkpos
  have hkone : 1 ≤ k := by omega
  have hNminus : (2 * (n : ℝ)) - (k : ℝ) = ((2 * n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkN]
    push_cast
    rfl
  have hlreal : (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) <
      (2 * (n : ℝ)) - (k : ℝ) := by
    have hkg : (k : ℝ) - 2 * ((n : ℝ) / (m : ℝ)) <
        (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) :=
      lt_of_le_of_lt hhigh hlin1
    have hcalc :
        2 * ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) -
            ((k : ℝ) - 2 * ((n : ℝ) / (m : ℝ))) =
          (2 * (n : ℝ)) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      field_simp [ne_of_gt hmpos]
      ring
    calc
      (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) <
          2 * ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) -
            ((k : ℝ) - 2 * ((n : ℝ) / (m : ℝ))) := by linarith
      _ = (2 * (n : ℝ)) - (k : ℝ) := hcalc
  have hlpos : 0 < ((2 * n - k : ℕ) : ℝ) := by
    have hsqrt : 0 ≤ Real.sqrt (K * Real.log (m : ℝ) * ((n : ℝ) / (m : ℝ))) :=
      Real.sqrt_nonneg _
    have : 0 < (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by linarith [hlin1]
    linarith
  have hklt : k < 2 * n := by
    have hlposNat : 0 < 2 * n - k := by exact_mod_cast hlpos
    omega
  refine ⟨hkone, hklt, hkle, ?_⟩
  rw [← hNminus]
  exact le_of_lt hlreal

theorem mem_symbolCountShellIndices_candidate {N : ℕ} {q T : ℝ}
    (hq : 0 ≤ q) (hT : 0 ≤ T) {k : ℕ}
    (hk : k ∈ symbolCountShellIndices N q T) :
    k ∈ ({0, Nat.floor (q + T), Nat.floor (q + T) + 1,
      Nat.floor (q - T) - 1, Nat.floor (q - T), Nat.floor (q - T) + 1} : Finset ℕ) := by
  rw [symbolCountShellIndices, Finset.mem_filter] at hk
  have hshell := hk.2
  let x : ℝ := q + T
  let y : ℝ := q - T
  have hx : 0 ≤ x := by positivity
  by_cases hqk : q ≤ (k : ℝ)
  · have habs : |(k : ℝ) - q| = (k : ℝ) - q := abs_of_nonneg (sub_nonneg.mpr hqk)
    have hlo : x - 1 < (k : ℝ) := by
      rw [habs] at hshell
      dsimp [x]
      linarith [hshell.1]
    have hhi : (k : ℝ) ≤ x + 1 := by
      rw [habs] at hshell
      dsimp [x]
      linarith [hshell.2]
    have hfloorlo : Nat.floor x ≤ k := by
      have hxlt : x < (k : ℝ) + 1 := by linarith
      have hlt : Nat.floor x < k + 1 :=
        (Nat.floor_lt hx).2 (by simpa using hxlt)
      exact_mod_cast (show Nat.floor x ≤ k by omega)
    have hfloorhi : k ≤ Nat.floor x + 1 := by
      have hle : k ≤ Nat.floor (x + 1) := Nat.le_floor hhi
      rwa [Nat.floor_add_one hx] at hle
    have hcases : k = Nat.floor x ∨ k = Nat.floor x + 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with hcase | hcase
    · right; left; simpa [x] using hcase
    · right; right; left; simpa [x] using hcase
  · have hkq : (k : ℝ) ≤ q := le_of_not_ge hqk
    have habs : |(k : ℝ) - q| = q - (k : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hkq)]
      ring
    have hlo : y - 1 ≤ (k : ℝ) := by
      rw [habs] at hshell
      dsimp [y]
      linarith [hshell.2]
    have hhi : (k : ℝ) < y + 1 := by
      rw [habs] at hshell
      dsimp [y]
      linarith [hshell.1]
    by_cases hy : y < 0
    · have hkzero : k = 0 := by
        have : (k : ℝ) < 1 := by linarith
        have hklt : k < 1 := by exact_mod_cast this
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      exact hkzero
    · have hy0 : 0 ≤ y := le_of_not_gt hy
      have hfloorlo : Nat.floor y - 1 ≤ k := by
        have hylt : y < (k : ℝ) + 2 := by linarith
        have hlt : Nat.floor y < k + 2 :=
          (Nat.floor_lt hy0).2 (by simpa using hylt)
        have : Nat.floor y ≤ k + 1 := by omega
        omega
      have hfloorhi : k ≤ Nat.floor y + 1 := by
        by_contra hnot
        have hle : Nat.floor y + 2 ≤ k := by omega
        have hle' : (Nat.floor y : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hle
        have hfloorlt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
        linarith
      have hcases : k = Nat.floor y - 1 ∨ k = Nat.floor y ∨
          k = Nat.floor y + 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with hcase | hcase | hcase
      · right; right; right; left; simpa [y] using hcase
      · right; right; right; right; left; simpa [y] using hcase
      · right; right; right; right; right; simpa [y] using hcase

theorem card_symbolCountShellIndices_le_six (N : ℕ) (q T : ℝ) (hq : 0 ≤ q) (hT : 0 ≤ T) :
    (symbolCountShellIndices N q T).card ≤ 6 := by
  calc
    (symbolCountShellIndices N q T).card ≤
        ({0, Nat.floor (q + T), Nat.floor (q + T) + 1,
          Nat.floor (q - T) - 1, Nat.floor (q - T), Nat.floor (q - T) + 1} : Finset ℕ).card :=
      Finset.card_le_card (fun k hk => mem_symbolCountShellIndices_candidate hq hT hk)
    _ ≤ 6 := Finset.card_le_six

/-- The points `z ∈ [m]^{2n}` whose count of the symbol `s` lies in the width-two shell
`√(K log m · n/m) - 1 < |#{i : z_i = s} - 2n/m| ≤ √(K log m · n/m) + 1` around the
rough-balance cutoff of `IsRoughlyBalanced`. -/
def symbolCountShell (m n : ℕ) [NeZero m] (K : ℝ) (s : ZMod m) :
    Finset (LongCodePoint m (2 * n)) :=
  Finset.univ.filter fun z =>
    Real.sqrt (K * Real.log m * (n / m)) - 1 <
        |(symbolCount z s : ℝ) - ((2 * n : ℕ) : ℝ) / m| ∧
      |(symbolCount z s : ℝ) - ((2 * n : ℕ) : ℝ) / m| ≤
        Real.sqrt (K * Real.log m * (n / m)) + 1

theorem card_symbolCountShell_div_pow_le_of_linearBounds (m n : ℕ) [NeZero m] (hm : 2 ≤ m)
    (K : ℝ) (s : ZMod m)
    (hside : ∀ k : ℕ, k ≤ 2 * n →
      k ∈ symbolCountShellIndices (2 * n) ((2 * n : ℕ) / m)
        (Real.sqrt (K * Real.log m * (n / m))) →
      1 ≤ k ∧ k < 2 * n ∧
        (n : ℝ) / (m : ℝ) ≤ (k : ℝ) ∧
        (n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤
          ((2 * n - k : ℕ) : ℝ)) :
    ((symbolCountShell m n K s).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
      6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
        (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hrpos : (0 : ℝ) < (m - 1 : ℕ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  have hqnonneg : 0 ≤ ((2 * n : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hTnonneg : 0 ≤ Real.sqrt (K * Real.log m * (n / m)) := Real.sqrt_nonneg _
  let I : Finset ℕ := symbolCountShellIndices (2 * n) ((2 * n : ℕ) / m)
      (Real.sqrt (K * Real.log m * (n / m)))
  let S : Finset (LongCodePoint m (2 * n)) := symbolCountShell m n K s
  have hsubset : S ⊆ I.biUnion (fun k => symbolCountFiber m (2 * n) s k) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hkN : symbolCount z s ≤ 2 * n := by
      rw [symbolCount]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hkI : symbolCount z s ∈ I := by
      simp only [I, symbolCountShellIndices, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simpa [S, symbolCountShell] using hz'
    rw [Finset.mem_biUnion]
    exact ⟨symbolCount z s, hkI, mem_symbolCountFiber.mpr rfl⟩
  have hcardNat : S.card ≤ ∑ k ∈ I, (symbolCountFiber m (2 * n) s k).card := by
    exact (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
  have hcardReal : (S.card : ℝ) ≤
      ∑ k ∈ I, ((symbolCountFiber m (2 * n) s k).card : ℝ) := by
    exact_mod_cast hcardNat
  have hterm : ∀ k ∈ I,
      ((symbolCountFiber m (2 * n) s k).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
        Real.exp 1 * Real.sqrt 2 * (m : ℝ) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
    intro k hk
    have hkN : k ≤ 2 * n := by
      simp only [I, symbolCountShellIndices, Finset.mem_filter, Finset.mem_range] at hk
      omega
    have hs := hside k hkN (by simpa [I] using hk)
    have hnpos' : 0 < n := by omega
    have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos'
    have hpm := binomialMultiplicityProbability_le m (2 * n) k hm hs.1 hs.2.1
    rw [card_symbolCountFiber]
    push_cast
    have hrootk : Real.sqrt ((n : ℝ) / (m : ℝ)) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt hs.2.2.1
    have hrootl : Real.sqrt ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        Real.sqrt ((2 * n - k : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hs.2.2.2
    have hden : Real.sqrt ((n : ℝ) / (m : ℝ)) *
          Real.sqrt ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((2 * n - k : ℕ) : ℝ) := by
      exact mul_le_mul hrootk hrootl (by positivity) (by positivity)
    have hdenpos : 0 < Real.sqrt ((n : ℝ) / (m : ℝ)) *
          Real.sqrt ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by positivity
    have hnum : 0 ≤ Real.exp 1 * Real.sqrt ((2 * n : ℕ) : ℝ) := by positivity
    have hpm' :
        Real.exp 1 * Real.sqrt ((2 * n : ℕ) : ℝ) /
            (Real.sqrt (k : ℝ) * Real.sqrt ((2 * n - k : ℕ) : ℝ)) ≤
          Real.exp 1 * Real.sqrt ((2 * n : ℕ) : ℝ) /
            (Real.sqrt ((n : ℝ) / (m : ℝ)) *
              Real.sqrt ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ))) := by
      exact div_le_div_of_nonneg_left hnum hdenpos hden
    have hden_eq : Real.sqrt ((n : ℝ) / (m : ℝ)) *
          Real.sqrt ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
        (n : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      exact (by
        rw [← Real.sqrt_mul (by positivity)]
        have hprod :
            ((n : ℝ) / (m : ℝ)) *
                ((n : ℝ) * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
              (((n : ℝ) ^ 2) * ((m - 1 : ℕ) : ℝ)) / (m : ℝ) ^ 2 := by
          field_simp [ne_of_gt hmpos]
        rw [hprod, Real.sqrt_div (by positivity)]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ))]
        rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ))])
    rw [hden_eq] at hpm'
    have hnum_eq : Real.sqrt ((2 * n : ℕ) : ℝ) =
        Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by positivity)]
    rw [hnum_eq] at hpm'
    calc
      (((2 * n).choose k : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (2 * n - k)) /
          (m : ℝ) ^ (2 * n) ≤
          Real.exp 1 * Real.sqrt ((2 * n : ℕ) : ℝ) /
            (Real.sqrt (k : ℝ) * Real.sqrt ((2 * n - k : ℕ) : ℝ)) := hpm
      _ = Real.exp 1 * (Real.sqrt 2 * Real.sqrt (n : ℝ)) /
          (Real.sqrt (k : ℝ) * Real.sqrt ((2 * n - k : ℕ) : ℝ)) := by rw [hnum_eq]
      _ ≤ Real.exp 1 * (Real.sqrt 2 * Real.sqrt (n : ℝ)) /
          ((n : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ) / (m : ℝ)) := hpm'
      _ = Real.exp 1 * Real.sqrt 2 * (m : ℝ) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
        field_simp [ne_of_gt hmpos, ne_of_gt (Real.sqrt_pos.2 hrpos),
          ne_of_gt (Real.sqrt_pos.2 hnposR)]
        rw [Real.sq_sqrt hnposR.le]
  have hsum :
      (∑ k ∈ I, ((symbolCountFiber m (2 * n) s k).card : ℝ)) /
          (m : ℝ) ^ (2 * n) ≤
        ∑ k ∈ I, (Real.exp 1 * Real.sqrt 2 * (m : ℝ) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hterm
  calc
    ((S.card : ℝ) / (m : ℝ) ^ (2 * n)) ≤
        (∑ k ∈ I, ((symbolCountFiber m (2 * n) s k).card : ℝ)) /
          (m : ℝ) ^ (2 * n) := by
      exact (div_le_div_iff_of_pos_right (by positivity)).2 hcardReal
    _ ≤ ∑ k ∈ I, (Real.exp 1 * Real.sqrt 2 * (m : ℝ) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := hsum
    _ = (I.card : ℝ) * (Real.exp 1 * Real.sqrt 2 * (m : ℝ) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
      have hIcard : I.card ≤ 6 := by
        dsimp [I]
        exact card_symbolCountShellIndices_le_six (2 * n) ((2 * n : ℕ) / m)
          (Real.sqrt (K * Real.log m * (n / m))) hqnonneg hTnonneg
      have hIcardR : (I.card : ℝ) ≤ 6 := by exact_mod_cast hIcard
      gcongr
    _ = 6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by ring

/-- **Local anti-concentration on the shell.**  For `n` large enough (depending on `m` and `K`),
every symbol shell has density at most `6 e √2 m / (√(m-1) √n)` in `[m]^{2n}`. -/
theorem exists_card_symbolCountShell_div_pow_le (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (K : ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → ∀ s : ZMod m,
      ((symbolCountShell m n K s).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
        6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
  obtain ⟨N₀, hside⟩ := shell_index_linear_bounds_eventually m hm K
  refine ⟨N₀, ?_⟩
  intro n hn s
  exact card_symbolCountShell_div_pow_le_of_linearBounds m n hm K s (hside n hn)

end

end UniqueGames.RichGames
