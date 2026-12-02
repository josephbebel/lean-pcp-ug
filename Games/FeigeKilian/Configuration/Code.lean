import Mathlib

/-!
# Feige--Kilian: configuration-model fixed-set formula

This file records the algebraic counting step used in the random-regular part of Feige--Kilian.
If the total number of half-edges is `N`, a fixed vertex set contributes `a` half-edges,
and `j` pairs lie wholly inside that set, the paper counts pairings by

`choose a (2j) * (2j)!/(j! 2^j) * choose (N-a) (a-2j) * (a-2j)!
  * (N-2a+2j)! / ((N/2-a+j)! 2^(N/2-a+j))`.

The formula here is a `ℚ`-valued expression, not the cardinality of a pairing model; its
identification with a pairing count is
`fixedSetPairingData_card_cast_eq_configurationFixedSetPairingFormula`.  The file proves the exact
cancellation of the formula to a factorial profile, the ratio of adjacent profiles used by the
paper's tail estimate, and the monotonicity of that ratio.  It also counts perfect matchings of
`2n` points, `(2n)!/(n! 2^n)`, through the recursive code `ConfigurationPairingCode`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Codes for perfect matchings of `2n` half-edges, by the canonical recursive decomposition of a
pairing: pair the least unused half-edge with one of the `2n - 1` remaining half-edges, then
recurse on the rest.  The identification of these codes with the configuration-model pairing type
`FiniteConfigurationPairing` is in `Games.FeigeKilian.Configuration.Pairing`. -/
inductive ConfigurationPairingCode : ℕ → Type
  | nil : ConfigurationPairingCode 0
  | cons {n : ℕ} (partner : Fin (2 * n + 1))
      (tail : ConfigurationPairingCode n) : ConfigurationPairingCode (n + 1)

namespace ConfigurationPairingCode

/-- There is exactly one code for the empty pairing. -/
def nilEquiv : ConfigurationPairingCode 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := .nil
  left_inv x := by cases x; rfl
  right_inv x := by apply Fin.ext; omega

/-- A code on `n + 1` pairs is a partner choice among `2n + 1` half-edges and a code on `n`
pairs. -/
def consEquiv (n : ℕ) :
    ConfigurationPairingCode (n + 1) ≃ Fin (2 * n + 1) × ConfigurationPairingCode n where
  toFun x := match x with
    | .cons p t => (p, t)
  invFun x := .cons x.1 x.2
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

noncomputable instance fintype : ∀ n, Fintype (ConfigurationPairingCode n)
  | 0 => Fintype.ofEquiv (Fin 1) nilEquiv.symm
  | n + 1 =>
      letI := fintype n
      Fintype.ofEquiv (Fin (2 * n + 1) × ConfigurationPairingCode n) (consEquiv n).symm

/-- There are `(2n - 1)!!` pairing codes on `n` pairs. -/
theorem card_eq_doubleFactorial (n : ℕ) :
    Fintype.card (ConfigurationPairingCode n) = (2 * n - 1).doubleFactorial := by
  induction n with
  | zero =>
      rw [Fintype.card_congr nilEquiv]
      simp
  | succ n ih =>
      rw [Fintype.card_congr (consEquiv n), Fintype.card_prod, Fintype.card_fin, ih]
      rw [show 2 * (n + 1) - 1 = (2 * n) + 1 by omega]
      rw [Nat.doubleFactorial_add_one]

/-- The number of perfect matchings of `2n` points is `(2n)! / (n! 2^n)`, the internal-pairing
factor of the fixed-set formula. -/
theorem card_cast_eq_internalPairingFactor (n : ℕ) :
    (Fintype.card (ConfigurationPairingCode n) : ℚ) =
      (Nat.factorial (2 * n) : ℚ) /
        ((Nat.factorial n : ℚ) * (2 : ℚ) ^ n) := by
  cases n with
  | zero =>
      rw [card_eq_doubleFactorial]
      norm_num [Nat.doubleFactorial]
  | succ n =>
      rw [card_eq_doubleFactorial]
      have hfactorialNat :
          Nat.factorial (2 * n + 2) =
            Nat.doubleFactorial (2 * n + 2) * Nat.doubleFactorial (2 * n + 1) := by
        have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
        simpa [Nat.add_assoc] using h
      have hdoubleNat :
          Nat.doubleFactorial (2 * n + 2) =
            2 ^ (n + 1) * Nat.factorial (n + 1) := by
        have h := Nat.doubleFactorial_two_mul (n + 1)
        simpa [Nat.mul_succ] using h
      have hfactorial : (Nat.factorial (2 * n + 2) : ℚ) =
          (Nat.doubleFactorial (2 * n + 2) : ℚ) *
            (Nat.doubleFactorial (2 * n + 1) : ℚ) := by
        exact_mod_cast hfactorialNat
      have hdouble : (Nat.doubleFactorial (2 * n + 2) : ℚ) =
          (2 : ℚ) ^ (n + 1) * (Nat.factorial (n + 1) : ℚ) := by
        exact_mod_cast hdoubleNat
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
        show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [hfactorial, hdouble]
      have hfac : (Nat.factorial (n + 1) : ℚ) ≠ 0 := by positivity
      have hpow : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [hfac, hpow]

end ConfigurationPairingCode

/-- The factorial profile `a! (N-a)! / ((a-2j)! j! 2^j (N/2-a+j)! 2^(N/2-a+j))` obtained by
cancelling the fixed-set pairing formula `configurationFixedSetPairingFormula N a j`. -/
def configurationPairingProfile (N a j : ℕ) : ℚ :=
  (Nat.factorial a : ℚ) * (Nat.factorial (N - a) : ℚ) /
    ((Nat.factorial (a - 2 * j) : ℚ) * (Nat.factorial j : ℚ) * (2 : ℚ) ^ j *
      (Nat.factorial (N / 2 - a + j) : ℚ) * (2 : ℚ) ^ (N / 2 - a + j))

/-- The fixed-set pairing formula from the configuration model, before cancellation. -/
def configurationFixedSetPairingFormula (N a j : ℕ) : ℚ :=
  (Nat.choose a (2 * j) : ℚ) *
      (Nat.factorial (2 * j) : ℚ) /
        ((Nat.factorial j : ℚ) * (2 : ℚ) ^ j) *
    (Nat.choose (N - a) (a - 2 * j) : ℚ) *
      (Nat.factorial (a - 2 * j) : ℚ) *
      (Nat.factorial (N - 2 * a + 2 * j) : ℚ) /
        (Nat.factorial (N / 2 - a + j) : ℚ) /
        (2 : ℚ) ^ (N / 2 - a + j)

/-- For even `N`, `a ≤ N / 2` and `2j ≤ a`, the fixed-set pairing formula equals the factorial
profile `configurationPairingProfile N a j`.  The hypothesis `a ≤ N / 2` is the small-set range used
in the random-regular argument; with it the truncated subtractions in `ℕ` agree with the paper's
factorial arguments. -/
theorem configurationFixedSetPairingFormula_eq_profile
    {N a j : ℕ} (hN : 2 ∣ N) (haHalf : a ≤ N / 2)
    (hinternal : 2 * j ≤ a) :
    configurationFixedSetPairingFormula N a j = configurationPairingProfile N a j := by
  have hchoose₁ : 2 * j ≤ a := hinternal
  have hchoose₂ : a - 2 * j ≤ N - a := by
    obtain ⟨N₀, hN₀⟩ := hN
    rw [hN₀] at haHalf ⊢
    have hhalf : 2 * N₀ / 2 = N₀ := by omega
    rw [hhalf] at haHalf
    have hsub : j + j ≤ a := by simpa [two_mul] using hinternal
    omega
  have hrest : (N - a) - (a - 2 * j) = N - 2 * a + 2 * j := by
    obtain ⟨N₀, hN₀⟩ := hN
    rw [hN₀] at haHalf ⊢
    have hhalf : 2 * N₀ / 2 = N₀ := by omega
    rw [hhalf] at haHalf
    simp only [two_mul] at haHalf ⊢
    have hsub : j + j ≤ a := by simpa [two_mul] using hinternal
    have hsum : a + a ≤ N₀ + N₀ := by omega
    have hrewrite : a + (a - (j + j)) = a + a - (j + j) := by
      calc
        a + (a - (j + j)) = (a - (j + j)) + a := by ac_rfl
        _ = a + a - (j + j) := by
          exact tsub_add_eq_add_tsub (a := a) (b := j + j) (c := a) hsub
    have hsub' : j + j ≤ a + a := by omega
    calc
      N₀ + N₀ - a - (a - (j + j)) =
          N₀ + N₀ - (a + (a - (j + j))) := by rw [Nat.sub_sub]
      _ = N₀ + N₀ - (a + a - (j + j)) := by rw [hrewrite]
      _ = N₀ + N₀ - (a + a) + (j + j) :=
        tsub_tsub_assoc hsum hsub'
  unfold configurationFixedSetPairingFormula configurationPairingProfile
  rw [Nat.cast_choose ℚ hchoose₁, Nat.cast_choose ℚ hchoose₂]
  rw [hrest]
  have hfacA0 : (Nat.factorial a : ℚ) ≠ 0 := by positivity
  have hfacNa0 : (Nat.factorial (N - a) : ℚ) ≠ 0 := by positivity
  have hfac2j0 : (Nat.factorial (2 * j) : ℚ) ≠ 0 := by positivity
  have hfacSub0 : (Nat.factorial (a - 2 * j) : ℚ) ≠ 0 := by positivity
  have hfacJ0 : (Nat.factorial j : ℚ) ≠ 0 := by positivity
  have hfacRest0 : (Nat.factorial (N - 2 * a + 2 * j) : ℚ) ≠ 0 := by positivity
  have hfacRest'0 : (Nat.factorial (N / 2 - a + j) : ℚ) ≠ 0 := by positivity
  have hpow0 : (2 : ℚ) ^ j ≠ 0 := by positivity
  have hpow1 : (2 : ℚ) ^ (N / 2 - a + j) ≠ 0 := by positivity
  field_simp [hfacA0, hfacNa0, hfac2j0, hfacSub0, hfacJ0, hfacRest0, hfacRest'0,
    hpow0, hpow1]

/-- Adjacent fixed-set pairing profiles have the ratio used in the configuration-model tail
bound. -/
theorem configurationPairingProfile_succ_div
    {N a j : ℕ} (hstep : 2 * j + 2 ≤ a) :
    configurationPairingProfile N a (j + 1) / configurationPairingProfile N a j =
      (((a - 2 * j : ℕ) : ℚ) * ((a - 2 * j - 1 : ℕ) : ℚ)) /
        (4 * ((j + 1 : ℕ) : ℚ) * ((N / 2 - a + j + 1 : ℕ) : ℚ)) := by
  unfold configurationPairingProfile
  have hsub : a - 2 * (j + 1) = a - 2 * j - 2 := by omega
  have hposA : 0 < a - 2 * j := by omega
  have hposA1 : 0 < a - 2 * j - 1 := by omega
  have hfacj : (Nat.factorial (j + 1) : ℚ) =
      (j + 1 : ℚ) * Nat.factorial j := by
    rw [Nat.factorial_succ]
    norm_num
  have hfacA :
      (Nat.factorial (a - 2 * j) : ℚ) =
        ((a - 2 * j : ℕ) : ℚ) * ((a - 2 * j - 1 : ℕ) : ℚ) *
          (Nat.factorial (a - 2 * j - 2) : ℚ) := by
    rw [show a - 2 * j = (a - 2 * j - 2) + 2 by omega]
    simp [Nat.factorial_succ]
    ring
  have hfacJ :
      (Nat.factorial (N / 2 - a + (j + 1)) : ℚ) =
        ((N / 2 - a + j + 1 : ℕ) : ℚ) *
          (Nat.factorial (N / 2 - a + j) : ℚ) := by
    rw [show N / 2 - a + (j + 1) = (N / 2 - a + j) + 1 by omega,
      Nat.factorial_succ]
    norm_num
  rw [hsub, hfacj, hfacA, hfacJ]
  have hfacj0 : (Nat.factorial j : ℚ) ≠ 0 := by positivity
  have hfacA0 : (Nat.factorial (a - 2 * j - 2) : ℚ) ≠ 0 := by positivity
  have hfacN0 : (Nat.factorial (N - a) : ℚ) ≠ 0 := by positivity
  have hpow0 : (2 : ℚ) ^ j ≠ 0 := by positivity
  have hpow1 : (2 : ℚ) ^ (N / 2 - a + j) ≠ 0 := by positivity
  have hstep0 : (j + 1 : ℚ) ≠ 0 := by positivity
  have hden0 : ((N / 2 - a + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hfacj0, hfacA0, hfacN0, hpow0, hpow1, hstep0, hden0]
  norm_num [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- The ratio `(a-2j)(a-2j-1) / (4 (j+1) (m-a+j+1))` of adjacent factorial profiles
(`configurationPairingProfile_succ_div`, with `m = N / 2`). -/
def configurationPairingRatio (m a j : ℕ) : ℚ :=
  (((a - 2 * j : ℕ) : ℚ) * ((a - 2 * j - 1 : ℕ) : ℚ)) /
    (4 * ((j + 1 : ℕ) : ℚ) * ((m - a + j + 1 : ℕ) : ℚ))

/-- For `a ≤ m` and `2j + 4 ≤ a`, the adjacent-profile ratio is nonincreasing in the number `j` of
internal pairs. -/
theorem configurationPairingRatio_succ_le
    {m a j : ℕ} (ha : a ≤ m) (hstep : 2 * j + 4 ≤ a) :
    configurationPairingRatio m a (j + 1) ≤ configurationPairingRatio m a j := by
  unfold configurationPairingRatio
  have hA : a - 2 * (j + 1) = a - 2 * j - 2 := by omega
  have hB : a - 2 * j - 2 - 1 = a - 2 * j - 3 := by omega
  have hD : m - a + (j + 1) + 1 = m - a + j + 2 := by omega
  rw [hA, hB, hD]
  have hposD : 0 < m - a + j + 1 := by omega
  have hden1 : ((4 * (j + 1) * (m - a + j + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have hden2 : ((4 * (j + 2) * (m - a + j + 2) : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hden1, hden2]
  have hcastA : ((a - 2 * j : ℕ) : ℚ) = (a : ℚ) - 2 * (j : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcastB : ((a - 2 * j - 1 : ℕ) : ℚ) =
      (a : ℚ) - 2 * (j : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hcastA2 : ((a - 2 * j - 2 : ℕ) : ℚ) =
      (a : ℚ) - 2 * (j : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hcastB2 : ((a - 2 * j - 3 : ℕ) : ℚ) =
      (a : ℚ) - 2 * (j : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hcastD : ((m - a + j + 1 : ℕ) : ℚ) =
      (m : ℚ) - (a : ℚ) + (j : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub ha]
    norm_num
  have hcastD2 : ((m - a + j + 2 : ℕ) : ℚ) =
      (m : ℚ) - (a : ℚ) + (j : ℚ) + 2 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub ha]
    norm_num
  rw [hcastA, hcastB, hcastA2, hcastB2, hcastD, hcastD2]
  norm_num [Nat.cast_add, Nat.cast_one]
  have hstepQ : (4 : ℚ) ≤ (a : ℚ) - 2 * (j : ℚ) := by
    have hstepQ' : (2 * (j : ℚ) + 4) ≤ (a : ℚ) := by
      exact_mod_cast hstep
    linarith
  have hjaQ : (0 : ℚ) ≤ (j : ℚ) := by positivity
  have hmaQ : (a : ℚ) ≤ (m : ℚ) := by exact_mod_cast ha
  have hnum :
      ((a : ℚ) - 2 * (j : ℚ) - 2) * ((a : ℚ) - 2 * (j : ℚ) - 3) ≤
        ((a : ℚ) - 2 * (j : ℚ)) * ((a : ℚ) - 2 * (j : ℚ) - 1) := by
    nlinarith
  have hden :
      ((j : ℚ) + 1) * ((m : ℚ) - (a : ℚ) + (j : ℚ) + 1) ≤
        ((j : ℚ) + 2) * ((m : ℚ) - (a : ℚ) + (j : ℚ) + 2) := by
    nlinarith
  have hnum_nonneg :
      0 ≤ ((a : ℚ) - 2 * (j : ℚ)) * ((a : ℚ) - 2 * (j : ℚ) - 1) := by
    nlinarith
  have hden_nonneg :
      0 ≤ ((j : ℚ) + 1) * ((m : ℚ) - (a : ℚ) + (j : ℚ) + 1) := by
    positivity
  have hfinal :
      (((a : ℚ) - 2 * (j : ℚ) - 2) * ((a : ℚ) - 2 * (j : ℚ) - 3)) *
          (((j : ℚ) + 1) * ((m : ℚ) - (a : ℚ) + (j : ℚ) + 1)) ≤
        (((a : ℚ) - 2 * (j : ℚ)) * ((a : ℚ) - 2 * (j : ℚ) - 1)) *
          (((j : ℚ) + 2) * ((m : ℚ) - (a : ℚ) + (j : ℚ) + 2)) := by
    calc
      _ ≤ (((a : ℚ) - 2 * (j : ℚ)) * ((a : ℚ) - 2 * (j : ℚ) - 1)) *
          (((j : ℚ) + 1) * ((m : ℚ) - (a : ℚ) + (j : ℚ) + 1)) := by
            exact mul_le_mul_of_nonneg_right hnum hden_nonneg
      _ ≤ _ := by
            exact mul_le_mul_of_nonneg_left hden hnum_nonneg
  have hj : (j : ℚ) + 1 + 1 = (j : ℚ) + 2 := by ring
  rw [hj]
  simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal

end
end
end Games.FeigeKilian
