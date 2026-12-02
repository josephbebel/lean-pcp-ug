import PCP.GoldreichSudan.Theorem57.StageTwoRate
import PCP.GoldreichSudan.Headline

/-!
# Goldreich--Sudan Theorem 5.7: balanced final-length arithmetic

This file combines the two rate estimates immediately preceding the last asymptotic comparison
in GS §5.4: Stage 2 has polynomial encoding and proof length, and the collision-aware regularized
outer tester has `n * poly(ell)` coins. Footnote 13's balancing then keeps the total block length
of the composed code linear in the outer length and polynomial in `ell`, and
`balanced_theorem57_rate` turns this into the bound `exp((log K)^c) · K` of Theorem 5.7.
-/

namespace PCP.GoldreichSudan
section

open Filter

noncomputable section

/-! ## The final exponent gap -/

/-- A fixed multiple of `S^c₀` is eventually absorbed by `S^c` whenever `c₀<c`.  This is the
last asymptotic operation in Theorem 5.7 after the fixed polynomial in the symbol width has been
placed on the logarithmic scale. -/
theorem eventually_const_mul_rpow_le_rpow (B c₀ c : ℝ) (hgap : c₀ < c) :
    ∀ᶠ S : ℝ in atTop, B * S ^ c₀ ≤ S ^ c := by
  have hpow : Tendsto (fun S : ℝ => S ^ (c - c₀)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  filter_upwards [hpow.eventually_ge_atTop B, eventually_gt_atTop (1 : ℝ)] with S hSB hS
  have hSpos : 0 < S := by linarith
  calc
    B * S ^ c₀ ≤ S ^ (c - c₀) * S ^ c₀ :=
      mul_le_mul_of_nonneg_right hSB (Real.rpow_nonneg hSpos.le _)
    _ = S ^ c := by
      rw [← Real.rpow_add hSpos]
      congr 1
      ring

/-- The affine version used by the final logarithmic length estimate. -/
theorem eventually_affine_rpow_le_rpow
    (D B c₀ c : ℝ) (hD : 0 ≤ D) (hc₀ : 0 < c₀) (hgap : c₀ < c) :
    ∀ᶠ S : ℝ in atTop, D + B * S ^ c₀ ≤ S ^ c := by
  have h := eventually_const_mul_rpow_le_rpow (D + B) c₀ c hgap
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with S hS hSone
  have hDscale : D ≤ D * S ^ c₀ := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hSone hc₀.le) hD
  calc
    D + B * S ^ c₀ ≤ D * S ^ c₀ + B * S ^ c₀ :=
      add_le_add hDscale le_rfl
    _ = (D + B) * S ^ c₀ := by ring
    _ ≤ S ^ c := hS

/-- In the binary parameter-one field window, the paper's alphabet estimate controls the bit
width `ell = (m^m+1)k` itself, not only the logarithm of the field cardinality. -/
theorem binary_symbolWidth_le_two_mul_exp
    {m k : ℕ} (c₀ : ℝ)
    (halphabet :
      (((m ^ m : ℕ) : ℝ) + 1) * Real.log (2 ^ k : ℕ) ≤
        Real.exp ((Real.log (messageLength m (m ^ m))) ^ c₀)) :
    ((((m ^ m + 1) * k : ℕ) : ℝ)) ≤
      2 * Real.exp ((Real.log (messageLength m (m ^ m))) ^ c₀) := by
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlogPow :
      Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hkBound :
      (k : ℝ) ≤ 2 * Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [hlogPow]
    have hkNonneg : (0 : ℝ) ≤ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlogTwo hkNonneg]
  push_cast
  calc
    ((m : ℝ) ^ m + 1) * k ≤
        ((m : ℝ) ^ m + 1) * (2 * Real.log ((2 ^ k : ℕ) : ℝ)) := by
      gcongr
    _ = 2 * (((m : ℝ) ^ m + 1) * Real.log ((2 ^ k : ℕ) : ℝ)) := by ring
    _ ≤ 2 * Real.exp ((Real.log (messageLength m (m ^ m))) ^ c₀) := by
      gcongr
      simpa only [Nat.cast_pow] using halphabet

/-- **The balanced final length in the proof of Theorem 5.7.**

Suppose the Stage-2 verifier has `V.n,V.N <= ell^A`, where `ell = (m^m+1)k`, and the
characteristic-two field lies in the selected upper window. Then the block length of the
footnote-13 balanced code is the outer length `n` times an explicit fixed polynomial in `ell`.
The leading `n` occurs only once. -/
theorem balanced_theorem57_length_le_symbolWidthPolynomial
    {F : Type*} [Fintype F] [Field F] [DecidableEq F]
    {n m k ell A : ℕ} {δ γ : ℝ}
    (C : ℝ) (hC : 0 < C) (hn : 0 < n) (hm : 1 ≤ m)
    (hk : k ≠ 0) (hell : ell = (m ^ m + 1) * k)
    (hfield : Fintype.card F < 16384 * m ^ m)
    (hnUpper : (n : ℝ) ≤ truncLength C (Fintype.card F) m + 1)
    (V : LinearInnerVerifier (ZMod 2) 2 ell 25 1 δ γ)
    (hnV : V.n ≤ ell ^ A) (hNV : V.N ≤ ell ^ A) :
    let dataLength := n * V.n
    let proofLength := Fintype.card (PaperRegularizedTruncRand F n m) * V.N
    let E := 16384 * ell
    (Prop53.balanceReplicas dataLength proofLength * dataLength + proofLength : ℝ) ≤
      (n : ℝ) * ell ^ A *
        (1 + 2 * E * ((3 / 2 : ℝ) * C * E ^ 2 + 5 / 2)) := by
  subst ell
  dsimp only
  push_cast
  have hbalanceNat := Prop53.balancedLength_le_data_add_two_mul_proof
    (n * V.n) (Fintype.card (PaperRegularizedTruncRand F n m) * V.N)
  have hbalance :
      (Prop53.balanceReplicas
          (n * V.n) (Fintype.card (PaperRegularizedTruncRand F n m) * V.N) : ℝ) *
          ((n : ℝ) * V.n) +
        Fintype.card (PaperRegularizedTruncRand F n m) * V.N ≤
      (n : ℝ) * V.n +
        2 * (Fintype.card (PaperRegularizedTruncRand F n m) * V.N : ℝ) := by
    exact_mod_cast hbalanceNat
  have hnVR : (V.n : ℝ) ≤ (((m ^ m + 1) * k : ℕ) : ℝ) ^ A := by
    exact_mod_cast hnV
  have hNVR : (V.N : ℝ) ≤ (((m ^ m + 1) * k : ℕ) : ℝ) ^ A := by
    exact_mod_cast hNV
  push_cast at hnVR hNVR
  have hcard := card_paperRegularizedTruncRand_le_symbolWidthPolynomial
    C hC hn hm hk hfield hnUpper
  push_cast at hcard
  calc
    (Prop53.balanceReplicas
          (n * V.n) (Fintype.card (PaperRegularizedTruncRand F n m) * V.N) : ℝ) *
          ((n : ℝ) * V.n) +
        Fintype.card (PaperRegularizedTruncRand F n m) * V.N
        ≤ (n : ℝ) * V.n +
          2 * (Fintype.card (PaperRegularizedTruncRand F n m) * V.N : ℝ) := hbalance
    _ ≤ (n : ℝ) * (((m : ℝ) ^ m + 1) * k) ^ A +
        2 * (((n : ℝ) * (16384 * (((m : ℝ) ^ m + 1) * k)) *
          ((3 / 2 : ℝ) * C * (16384 * (((m : ℝ) ^ m + 1) * k)) ^ 2 + 5 / 2)) *
          (((m : ℝ) ^ m + 1) * k) ^ A) := by
          gcongr
    _ = (n : ℝ) * (((m : ℝ) ^ m + 1) * k) ^ A *
        (1 + 2 * (16384 * (((m : ℝ) ^ m + 1) * k)) *
          ((3 / 2 : ℝ) * C * (16384 * (((m : ℝ) ^ m + 1) * k)) ^ 2 + 5 / 2)) := by
            ring

/-- **Theorem 5.7's final rate calculation (GS, proof of Theorem 5.7).**

For every fixed Stage-2 polynomial exponent `A` and every `c>1/2`, the block length of the
balanced code built in the characteristic-two parameter-one window is eventually at most
`exp((log Kbits)^c) Kbits`, where the binary message length is
`Kbits = choose(m+m^m,m) * k`. This is the family-level bound used after applying
`balanced_theorem57_length_le_symbolWidthPolynomial`; it is stated for `Kbits` itself, not for a
normalized real approximation of it. -/
theorem balanced_theorem57_rate
    (A : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 1 / 2 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k n : ℕ, k ≠ 0 →
      8192 * m ^ m ≤ 2 ^ k → 2 ^ k < 16384 * m ^ m →
      (n : ℝ) ≤ truncLength C (2 ^ k) m + 1 →
      let ell := (m ^ m + 1) * k
      let E := 16384 * ell
      (n : ℝ) * ell ^ A *
          (1 + 2 * E * ((3 / 2 : ℝ) * C * E ^ 2 + 5 / 2)) ≤
        Real.exp ((Real.log (Nat.choose (m + m ^ m) m * k)) ^ c) *
          (Nat.choose (m + m ^ m) m * k : ℕ) := by
  let c₀ : ℝ := (c + 1 / 2) / 2
  have hc₀half : 1 / 2 < c₀ := by
    dsimp [c₀]
    linarith
  have hc₀ : 0 < c₀ := by linarith
  have hgap : c₀ < c := by
    dsimp [c₀]
    linarith
  obtain ⟨B, hB, houter⟩ := parameterSetting_one_window C hC
  have hgrowthBase := theorem22_part1_subcritical_growth B c₀ hB hc₀half
  have hgrowth := theorem22_part1_logK_tendsto.eventually hgrowthBase
  have halphabet := theorem22_part1_alphabet_bound c₀ hc₀half
  let Dbase : ℝ := 1 + 3 * C * (16384 : ℝ) ^ 3 + 5 * 16384
  let D : ℝ := 2 * Dbase * 2 ^ (A + 3)
  have hDbaseOne : 1 ≤ Dbase := by
    dsimp [Dbase]
    have hnonneg : 0 ≤ 3 * C * (16384 : ℝ) ^ 3 + 5 * 16384 := by positivity
    linarith
  have hDOne : 1 ≤ D := by
    dsimp [D]
    have hpow : (1 : ℝ) ≤ 2 ^ (A + 3) := one_le_pow₀ (by norm_num)
    nlinarith
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hDOne
  have hA4 : 0 < (A : ℝ) + 4 := by positivity
  have habsorbBase := eventually_affine_rpow_le_rpow
    (Real.log D) ((A : ℝ) + 4) c₀ c hlogD hc₀ hgap
  have habsorb := theorem22_part1_logK_tendsto.eventually habsorbBase
  have hSlarge := theorem22_part1_logK_tendsto.eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [houter, hgrowth, halphabet, habsorb, hSlarge,
    eventually_ge_atTop 2] with m houterM hgrowthM halphabetM habsorbM hSone hm2
  intro k n hk hqLower hqUpper hn
  dsimp only
  let S : ℝ := Real.log (messageLength m (m ^ m))
  let ell : ℕ := (m ^ m + 1) * k
  let L : ℝ := (ell : ℝ)
  have hqUpperLe : 2 ^ k ≤ 16384 * m ^ m := Nat.le_of_lt hqUpper
  have houterBound := houterM (2 ^ k) hm2 hqLower hqUpperLe
  have hgrowthBound :
      B * Real.sqrt S * Real.log S ≤ S ^ c₀ := by
    simpa [S] using hgrowthM
  have halphabetBound :
      (((m ^ m : ℕ) : ℝ) + 1) * Real.log (2 ^ k : ℕ) ≤ Real.exp (S ^ c₀) := by
    simpa [S] using halphabetM (2 ^ k) hm2 hqLower hqUpperLe
  have hLBound : L ≤ 2 * Real.exp (S ^ c₀) := by
    simpa [L, ell, S] using binary_symbolWidth_le_two_mul_exp c₀ halphabetBound
  have hkOne : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hellOne : 1 ≤ ell := by
    dsimp [ell]
    have hmPow : 1 ≤ m ^ m := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hLOne : 1 ≤ L := by
    change (1 : ℝ) ≤ (ell : ℝ)
    exact_mod_cast hellOne
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hLOne
  have hSone' : 1 ≤ S := by simpa [S] using hSone
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hSone'
  have hKpos : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hKone : 1 ≤ messageLength m (m ^ m) := by
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp S := Real.exp_le_exp.mpr (by linarith)
      _ = messageLength m (m ^ m) := by
        change Real.exp (Real.log (messageLength m (m ^ m))) = _
        rw [Real.exp_log hKpos]
  have hExpGrowth :
      Real.exp (B * Real.sqrt S * Real.log S) ≤ Real.exp (S ^ c₀) :=
    Real.exp_le_exp.mpr hgrowthBound
  have hnBound :
      (n : ℝ) ≤ 2 * Real.exp (S ^ c₀) * messageLength m (m ^ m) := by
    have houterBound' :
        truncLength C (2 ^ k) m ≤
          Real.exp (B * Real.sqrt S * Real.log S) * messageLength m (m ^ m) := by
      simpa [S] using houterBound
    have hmainOne :
        1 ≤ Real.exp (S ^ c₀) * messageLength m (m ^ m) := by
      have hexpOne : 1 ≤ Real.exp (S ^ c₀) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (Real.rpow_nonneg hSpos.le _)
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Real.exp (S ^ c₀) * messageLength m (m ^ m) :=
          mul_le_mul hexpOne hKone (by norm_num) (by positivity)
    calc
      (n : ℝ) ≤ truncLength C (2 ^ k) m + 1 := hn
      _ ≤ Real.exp (B * Real.sqrt S * Real.log S) *
          messageLength m (m ^ m) + 1 := add_le_add houterBound' le_rfl
      _ ≤ Real.exp (S ^ c₀) * messageLength m (m ^ m) + 1 := by
        gcongr
      _ ≤ 2 * Real.exp (S ^ c₀) * messageLength m (m ^ m) := by
        nlinarith
  have hLcubeOne : 1 ≤ L ^ 3 := one_le_pow₀ hLOne
  have hLleCube : L ≤ L ^ 3 := by
    calc
      L = L * 1 := by ring
      _ ≤ L * L ^ 2 := by
        gcongr
        exact one_le_pow₀ hLOne
      _ = L ^ 3 := by ring
  have hpoly :
      1 + 2 * (16384 * L) *
          ((3 / 2 : ℝ) * C * (16384 * L) ^ 2 + 5 / 2) ≤
        Dbase * L ^ 3 := by
    dsimp [Dbase]
    calc
      1 + 2 * (16384 * L) *
          ((3 / 2 : ℝ) * C * (16384 * L) ^ 2 + 5 / 2) =
          1 + (3 * C * (16384 : ℝ) ^ 3) * L ^ 3 + (5 * 16384) * L := by
        ring
      _ ≤ L ^ 3 + (3 * C * (16384 : ℝ) ^ 3) * L ^ 3 +
          (5 * 16384) * L ^ 3 := by
        gcongr
      _ = (1 + 3 * C * (16384 : ℝ) ^ 3 + 5 * 16384) * L ^ 3 := by
        ring
  have hLpow : L ^ (A + 3) ≤
      (2 * Real.exp (S ^ c₀)) ^ (A + 3) :=
    pow_le_pow_left₀ (by positivity) hLBound (A + 3)
  have hcarrier :
      (n : ℝ) * L ^ A *
          (1 + 2 * (16384 * L) *
            ((3 / 2 : ℝ) * C * (16384 * L) ^ 2 + 5 / 2)) ≤
        D * Real.exp (((A : ℝ) + 4) * S ^ c₀) *
          messageLength m (m ^ m) := by
    calc
      (n : ℝ) * L ^ A *
          (1 + 2 * (16384 * L) *
            ((3 / 2 : ℝ) * C * (16384 * L) ^ 2 + 5 / 2)) ≤
          (2 * Real.exp (S ^ c₀) * messageLength m (m ^ m)) *
            L ^ A * (Dbase * L ^ 3) := by
        gcongr
      _ = 2 * Dbase * Real.exp (S ^ c₀) *
          L ^ (A + 3) * messageLength m (m ^ m) := by
        rw [pow_add]
        ring
      _ ≤ 2 * Dbase * Real.exp (S ^ c₀) *
          (2 * Real.exp (S ^ c₀)) ^ (A + 3) *
            messageLength m (m ^ m) := by
        gcongr
      _ = D * Real.exp (((A : ℝ) + 4) * S ^ c₀) *
          messageLength m (m ^ m) := by
        dsimp [D]
        rw [mul_pow, ← Real.exp_nat_mul]
        push_cast
        calc
          2 * Dbase * Real.exp (S ^ c₀) *
              (2 ^ (A + 3) * Real.exp (((A : ℝ) + 3) * S ^ c₀)) *
                messageLength m (m ^ m) =
              2 * Dbase * 2 ^ (A + 3) *
                (Real.exp (S ^ c₀) * Real.exp (((A : ℝ) + 3) * S ^ c₀)) *
                  messageLength m (m ^ m) := by ring
          _ = 2 * Dbase * 2 ^ (A + 3) *
              Real.exp (((A : ℝ) + 4) * S ^ c₀) *
                messageLength m (m ^ m) := by
            rw [← Real.exp_add]
            congr 3
            ring
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hDOne
  have habsorbM' :
      Real.log D + ((A : ℝ) + 4) * S ^ c₀ ≤ S ^ c := by
    simpa [S] using habsorbM
  have hrateExp :
      D * Real.exp (((A : ℝ) + 4) * S ^ c₀) ≤ Real.exp (S ^ c) := by
    calc
      D * Real.exp (((A : ℝ) + 4) * S ^ c₀) =
          Real.exp (Real.log D + ((A : ℝ) + 4) * S ^ c₀) := by
        rw [Real.exp_add, Real.exp_log hDpos]
      _ ≤ Real.exp (S ^ c) := Real.exp_le_exp.mpr habsorbM'
  have hKbits :
      ((Nat.choose (m + m ^ m) m * k : ℕ) : ℝ) =
        messageLength m (m ^ m) * L := by
    unfold messageLength
    dsimp [L, ell]
    push_cast
    have hden : ((m : ℝ) ^ m + 1) ≠ 0 := by positivity
    field_simp
  have hKleKbits :
      messageLength m (m ^ m) ≤
        ((Nat.choose (m + m ^ m) m * k : ℕ) : ℝ) := by
    rw [hKbits]
    exact le_mul_of_one_le_right hKpos.le hLOne
  have hlogK :
      S ≤ Real.log ((Nat.choose (m + m ^ m) m * k : ℕ) :ℝ) := by
    simpa [S] using Real.log_le_log hKpos hKleKbits
  have hcNonneg : 0 ≤ c := by linarith
  have hpowK :
      S ^ c ≤ (Real.log ((Nat.choose (m + m ^ m) m * k : ℕ) : ℝ)) ^ c :=
    Real.rpow_le_rpow hSpos.le hlogK hcNonneg
  have hpowKcast :
      S ^ c ≤ (Real.log ((Nat.choose (m + m ^ m) m : ℝ) * (k : ℝ))) ^ c := by
    simpa only [Nat.cast_mul] using hpowK
  change
    (n : ℝ) * (ell : ℝ) ^ A *
        (1 + 2 * (((16384 * ell : ℕ) : ℝ)) *
          ((3 / 2 : ℝ) * C * (((16384 * ell : ℕ) : ℝ)) ^ 2 + 5 / 2)) ≤
      Real.exp ((Real.log (Nat.choose (m + m ^ m) m * k)) ^ c) *
        (Nat.choose (m + m ^ m) m * k : ℕ)
  calc
    (n : ℝ) * (ell : ℝ) ^ A *
        (1 + 2 * (((16384 * ell : ℕ) : ℝ)) *
          ((3 / 2 : ℝ) * C * (((16384 * ell : ℕ) : ℝ)) ^ 2 + 5 / 2)) =
        (n : ℝ) * L ^ A *
          (1 + 2 * (16384 * L) *
            ((3 / 2 : ℝ) * C * (16384 * L) ^ 2 + 5 / 2)) := by
      simp only [L, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ D * Real.exp (((A : ℝ) + 4) * S ^ c₀) *
        messageLength m (m ^ m) := hcarrier
    _ ≤ Real.exp (S ^ c) * messageLength m (m ^ m) := by
      gcongr
    _ ≤ Real.exp ((Real.log (Nat.choose (m + m ^ m) m * k)) ^ c) *
        (Nat.choose (m + m ^ m) m * k : ℕ) := by
      rw [hKbits]
      exact mul_le_mul (Real.exp_le_exp.mpr hpowKcast)
        (le_mul_of_one_le_right hKpos.le hLOne) (by positivity) (by positivity)

end

end
end PCP.GoldreichSudan
