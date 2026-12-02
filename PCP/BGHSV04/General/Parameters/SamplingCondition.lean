import PCP.BGHSV04.General.Parameters.FieldAtExponent

/-!
# The Claim 8.5 sampling condition at an arbitrary extra exponent

`PCP.BGHSV04.General.Parameters.SamplingNumerics` derives the Claim 8.5 sampling condition over
the §6.2 field from Theorem 3.1's size hypothesis `generalSizeConstant m ≤ u³·2^{blockHeight m n}`.
As with the field lemmas of `PCP.BGHSV04.General.Parameters.FieldAtExponent`, the argument never
uses the value of the extra exponent: `generalSampling_core` is stated for an abstract field factor
`Q`, and `generalSizeConstant m = 8868372480·2^m·(2^{blockFieldExponent m})^{m-1}` is that factor
raised to `m - 1`.

This file restates the two consequences (`blockExpField_sampling_pow_le` and
`blockExpField_lineDensity_of_size`) at an arbitrary exponent `e`, against

`blockExpSizeConstant m e = 8868372480·2^m·(2^e)^{m-1}`,

so that they hold over the enlarged window field.  This is where enlarging the exponent costs
something: the size constant grows like `(2^e)^{m-1}`, so at `e = blockWindowFieldExponent m ε` it
contains `(131072·m²·⌈1/ε⌉)^{m-1}` in place of `(32768·m)^{m-1}`.  Both are `m^{Θ(m)}` for fixed
`ε`, which is what the paper's `n^{1/m} ≥ m^{cm}/(γδ)³` allows; the `⌈1/ε⌉` does not depend on `n`
and is absorbed into the universal constant `c`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The size constant `8868372480·2^m·(2^e)^{m-1}` of the §6.2 size hypothesis at an arbitrary
extra field exponent `e`.  At `e = blockFieldExponent m` this is `generalSizeConstant m`. -/
def blockExpSizeConstant (m e : ℕ) : ℕ := 8868372480 * 2 ^ m * (2 ^ e) ^ (m - 1)

theorem blockExpSizeConstant_eq_generalSizeConstant (m : ℕ) :
    blockExpSizeConstant m (blockFieldExponent m) = generalSizeConstant m := rfl

/-- **The Claim 8.5 field-side bound at an arbitrary extra exponent.**

Exponent-generic form of `blockMainConstruct_sampling_pow_le`: for `m, e, n > 0`, the size
hypothesis `blockExpSizeConstant m e ≤ u³·2^{blockHeight m n}` (a discretized form of
`n^{1/m} ≥ m^{cm}/(γδ)³`) gives `10077696·|F|^{m-1} ≤ (u/2)³·n` over `blockExpField m n e`. -/
theorem blockExpField_sampling_pow_le {m e n : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n) {u : ℝ}
    (hsize : (blockExpSizeConstant m e : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    10077696 * (Fintype.card (blockExpField m n e) : ℝ) ^ (m - 1) ≤ (u / 2) ^ 3 * (n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set Q : ℝ := ((2 ^ e : ℕ) : ℝ) with hQdef
  set H : ℝ := ((2 ^ blockHeight (k + 1) n : ℕ) : ℝ) with hHdef
  have hQpos : (0 : ℝ) < Q := by
    rw [hQdef]; exact_mod_cast Nat.two_pow_pos _
  have hHpos : (0 : ℝ) < H := by
    rw [hHdef]; exact_mod_cast Nat.two_pow_pos _
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard : (Fintype.card (blockExpField (k + 1) n e) : ℝ) = Q * H := by
    rw [blockExpField_card he, hQdef, hHdef]
    push_cast
    rw [pow_add]
    ring
  have hblock := pow_blockHeight_pow_lt hm n
  have hblockR : H ^ (k + 1) ≤ 2 ^ (k + 1) * (110 * (n : ℝ)) := by
    have hcast : H ^ (k + 1) ≤ ((2 : ℝ)) ^ (k + 1) * (5 * (3 * (n : ℝ) + 19)) := by
      have := (Nat.cast_le (α := ℝ)).2 hblock.le
      rw [hHdef]
      push_cast at this ⊢
      linarith
    have hstep : (5 : ℝ) * (3 * (n : ℝ) + 19) ≤ 110 * (n : ℝ) := by linarith
    calc H ^ (k + 1) ≤ 2 ^ (k + 1) * (5 * (3 * (n : ℝ) + 19)) := hcast
      _ ≤ 2 ^ (k + 1) * (110 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
  have hsizeR : 8868372480 * 2 ^ (k + 1) * Q ^ k ≤ u ^ 3 * H := by
    have hcast : ((blockExpSizeConstant (k + 1) e : ℕ) : ℝ) =
        8868372480 * 2 ^ (k + 1) * Q ^ k := by
      unfold blockExpSizeConstant
      rw [hQdef]
      push_cast
      ring
    rw [hcast] at hsize
    exact hsize
  have hcore := generalSampling_core (Q := Q) (H := H) (nR := (n : ℝ)) (u := u) (k := k)
    hQpos hHpos hnR hblockR hsizeR
  rw [hcard]
  simpa using hcore

/-- **The per-line input count at an arbitrary extra exponent.**

Exponent-generic form of `blockMainConstructField_lineDensity_of_size`: the size hypothesis gives
`10077696 ≤ (u/2)³ · (N / |F|^d)`, the `hline` hypothesis of the window and base thresholds at
`samplingDelta = u/2`. -/
theorem blockExpField_lineDensity_of_size {d e N : ℕ} (he : 0 < e) (hN : 0 < N) {u : ℝ}
    (hsize : (blockExpSizeConstant (d + 1) e : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ)) :
    10077696 ≤ (u / 2) ^ 3 *
      ((N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d) := by
  have hpow := blockExpField_sampling_pow_le (m := d + 1) (e := e) (n := N)
    (Nat.succ_pos d) he hN hsize
  have hk : d + 1 - 1 = d := by omega
  rw [hk] at hpow
  have hFpos : (0 : ℝ) < (Fintype.card (blockExpField (d + 1) N e) : ℝ) := by
    exact_mod_cast blockExpField_card_pos (d + 1) N e
  have hden : (0 : ℝ) < (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hden]
  linarith

end

end
end PCP.BGHSV04
