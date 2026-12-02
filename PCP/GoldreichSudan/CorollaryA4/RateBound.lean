import PCP.BGHSV04.Claim85.LineSection
import PCP.GoldreichSudan.Theorem22.OuterLines
import PCP.GoldreichSudan.BSVW.Theorem52
import PCP.GoldreichSudan.BSVW.Theorem52Rate

namespace PCP.GoldreichSudan

open scoped BigOperators
open scoped Topology

noncomputable section

private theorem hSixScratch : 6 ≤ (6 : ℕ) := by omega

/-!
The exact finite reduction used below keeps the selected outer `E` carrier, the complete outer
randomness carrier, and the inner polynomial exponent separate.  It is the direct specialization
of `bsvw_balancedCarrier_length_le`; no rate hypothesis is packaged as data.
-/

theorem bsvwBinaryBlockLength_le_rate_arithmetic_scratch
    {k : ℕ} :
    (bsvwBinaryBlockLength k : ℕ) ≤
      2 * (bsvwMessageBits 6 (bsvwSelectedIndex 6 hSixScratch k + 1) *
          ((bsvwSeedBound 6 (bsvwSelectedIndex 6 hSixScratch k + 1) + 2) *
            (2 * 6) ^ bsvwSelectedIndex 6 hSixScratch k) +
        2 * (2 * 6 * (bsvwSelectedIndex 6 hSixScratch k + 1) *
            bsvwDegree (bsvwSelectedIndex 6 hSixScratch k + 1)) ^
              (bsvwSelectedIndex 6 hSixScratch k + 1) *
          bsvwSeedBound 6 (bsvwSelectedIndex 6 hSixScratch k + 1) ^ 2) *
        bsvwBinaryAlphabetBits k ^ bsvwBinaryResourceExponent := by
  let n := bsvwSelectedIndex 6 hSixScratch k
  let V := bsvwBinaryInnerVerifier k
  have hn : 1 ≤ n := by
    exact (bsvwConstructionThreshold_one_le 6 hSixScratch).trans
      (Nat.le_add_right (bsvwConstructionThreshold 6 hSixScratch)
        (bsvwTailIndex 6 hSixScratch k))
  have hVspec := bsvwBinaryInnerVerifier_spec k
  have hlen := bsvw_balancedCarrier_length_le
    (C := 6) (n := n) (K := bsvwBinaryAlphabetBits k)
    (A := bsvwBinaryResourceExponent) (hC := by norm_num) hn
    (pivot := (BSVWBinaryConstruction k).pivot)
    (hY := (BSVWBinaryConstruction k).seed_card_le)
    (V := V) hVspec.2.1 hVspec.2.2.1
  letI : Fintype (GaloisField 2 (bsvwFieldExponent 6 (n + 1))) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 (bsvwFieldExponent 6 (n + 1))) := Classical.decEq _
  convert hlen using 1 <;> simp [n, V, bsvwBinaryBlockLength, bsvwBinaryReplicas,
    bsvwBinaryOuterLength, BSVWBinaryOuterRand, Nat.card_eq_fintype_card,
    Fintype.card_sum, PCP.BGHSV04.card_canonicalLineCarrier]

theorem bsvwBinaryBlockLength_le_tail_arithmetic_scratch
    {k : ℕ} (hk : k ∈ Set.range (bsvwTailMessage 6 hSixScratch)) :
    (bsvwBinaryBlockLength k : ℕ) ≤
      2 * (k * ((bsvwSeedBound 6 (bsvwSelectedIndex 6 hSixScratch k + 1) + 2) *
            (2 * 6) ^ bsvwSelectedIndex 6 hSixScratch k) +
        2 * (2 * 6 * (bsvwSelectedIndex 6 hSixScratch k + 1) *
            bsvwDegree (bsvwSelectedIndex 6 hSixScratch k + 1)) ^
              (bsvwSelectedIndex 6 hSixScratch k + 1) *
          bsvwSeedBound 6 (bsvwSelectedIndex 6 hSixScratch k + 1) ^ 2) *
        bsvwBinaryAlphabetBits k ^ bsvwBinaryResourceExponent := by
  have hraw := bsvwBinaryBlockLength_le_rate_arithmetic_scratch (k := k)
  have heq := bsvwTailIndex_spec hSixScratch hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits 6 (bsvwSelectedIndex 6 hSixScratch k + 1) = k at heq
  simpa [heq] using hraw

/-!
The remaining rate target is now exactly the following statement, with
`n = bsvwSelectedIndex 6 hSixScratch k` and
`ell = bsvwBinaryAlphabetBits k`:

```text
2 * (k * ((seed(n+1) + 2) * 12^n)
  + 2 * (12 * (n+1) * degree(n+1))^(n+1) * seed(n+1)^2) * ell^A
  <= k * 2^(C * sqrtLog(k) * log(sqrtLog(k)+2)^c).
```

`bsvwBinaryBlockLength_le_tail_arithmetic_scratch` proves the left-hand
side from the exact balanced replica formula.  The imported rate modules do
not yet contain the needed estimate for the separate outer-randomness term
`2 * (12 * (n+1) * degree(n+1))^(n+1) * seed(n+1)^2` relative to `k`; proving
that comparison is the remaining paper-level endpoint, so no conditional
rate wrapper is introduced here.
-/

theorem exists_parameter_two_paperScale_good_binary_rate_scratch
    (c γ : ℝ) (hc : 1 < c) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ e : ℕ, 1 < e ∧
      ∀ᶠ h : ℕ in Filter.atTop,
        ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
          letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
          ∃ n : ℕ, ∃ R : Fin n → Line (GaloisField 2 k'') (h ^ 2),
            (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ ∧
              (Fintype.card
                  ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                    (Fin k'' → ZMod 2)) : ℝ) <
                ((Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) * k'' : ℕ) : ℝ) ^ c := by
  have hdelta : 0 < c - 1 := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 / (c - 1) < N := exists_nat_gt (3 / (c - 1))
  let e : ℕ := N + 2
  have he : 1 < e := by dsimp [e]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfrac : 3 / ((N : ℝ) + 1) < c - 1 := by
    apply (div_lt_iff₀ hNpos).2
    have hmul := (div_lt_iff₀ hdelta).1 hN
    norm_num at hmul ⊢
    nlinarith
  have hmargin : ((e : ℝ) + 2) / ((e : ℝ) - 1) < c := by
    have heCast : (e : ℝ) = (N : ℝ) + 2 := by dsimp [e]; norm_num
    rw [heCast]
    have hden : (N : ℝ) + 2 - 1 = (N : ℝ) + 1 := by ring
    rw [hden]
    have hsplit : ((N : ℝ) + 2 + 2) / ((N : ℝ) + 1) =
        1 + 3 / ((N : ℝ) + 1) := by
      field_simp
      ring
    rw [hsplit]
    linarith
  refine ⟨e, he, ?_⟩
  have hC : 0 < 320 / γ := by positivity
  filter_upwards
      [eventually_binary_output_rate_corrected_window c (320 / γ) hC e he hmargin,
        eventually_galoisField_parameter_two_paperScale_good_truncTester
          e he γ hγ hγ1,
        Filter.eventually_ge_atTop 2] with h hrate hselector hhTwo
  obtain ⟨k'', hk'', hqLower, hqUpper, _hinner, _hsize, _hdegree, hdimensions⟩ := hselector
  obtain ⟨n, _hnpos, htruncOne, _hnLower, hnUpper, R, hR⟩ :=
    hdimensions (h ^ 2) le_rfl
  letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  refine ⟨k'', hk'', n, R, hR.1, ?_⟩
  have hm2 : 2 ≤ h ^ 2 := by
    calc
      2 ≤ h := hhTwo
      _ ≤ h ^ 2 := by nlinarith
  have hcore := hrate (Fintype.card (GaloisField 2 k'')) n hm2
    hqLower hqUpper htruncOne hnUpper
  have hcard :
      (Fintype.card
          ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
            (Fin k'' → ZMod 2)) : ℝ) =
        (n : ℝ) * (Fintype.card (GaloisField 2 k'') : ℝ) ^ (2 * e * h + 1) := by
    rw [card_binaryIndex_eq_field_power (gfBasis k'' hk'')]
    push_cast
    rfl
  have hkOne : 1 ≤ k'' := Nat.one_le_iff_ne_zero.mpr hk''
  have hmsgBase :
      (Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) : ℝ) ≤
        ((Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) * k'' : ℕ) : ℝ) := by
    have hnat := Nat.mul_le_mul_left
      (Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2)) hkOne
    have hnat' :
        Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) ≤
          Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) * k'' := by
      simpa using hnat
    exact_mod_cast hnat'
  rw [hcard]
  exact hcore.trans_le (Real.rpow_le_rpow (by positivity) hmsgBase (by linarith))

end
end PCP.GoldreichSudan
