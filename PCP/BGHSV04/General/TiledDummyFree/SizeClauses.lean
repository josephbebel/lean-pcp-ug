import PCP.BGHSV04.General.TiledDummyFree.QueryClause
import PCP.BGHSV04.General.RandomTapeCard

/-!
# Proof-length and randomness bounds for the tiled Main Construct

`exists_generalMainConstructFixed` (the fixed-exponent form of the Main Construct, Theorem 3.1 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding*) states a bound on the query count only: the proof length `proofLen`
appears as a type index and the random-string type `Rand` as an existential witness. The
randomness accounting of Theorem 2.6 needs bounds on both, since its randomness
`rIn = max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉` mentions each.

This file proves those two bounds for the binary verifier of the tiled construction:

* the proof length
  `binaryProofLength bundleBits (bundledProofLength F m) = |F|^m·(bundleBits + ECC)`
  (`baseTiled_proofLen_le`), and
* the number of random strings
  `|GeneralTestRandom F Y (5·blockedRouteDimension m n) (m-1) |H| pivot|`
  (`baseTiled_randCard_le`)

are bounded by `X` and by `10·m·blockedRouteDimension m n·X⁶` respectively, where
`X = generalMainConstructFixedQueryConstant c m n γ δ ^ m · (2^m · 5(3n+19))` is the right-hand
side of the query bound `queryCount ^ m < X` of `exists_generalMainConstructFixed`. The inputs
are the power bound on the field exponent (`pow_baseTiledFieldExponent_le_pow_base`) and the
bound on the width of the §8.2 bundle (`baseTiledWidth_le_pow_base`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- If `|F| = 2^{blockHeight m n + e}` and `2^e ≤ base^k`, then `|F|^m ≤ 2^m·5(3n+19)·base^{k·m}`:
the block height contributes the factor depending on `n`, the field exponent a fixed power. -/
theorem pow_card_blockField_le {m n e k : ℕ} (hm : 0 < m) (F : Type*) [Field F] [Fintype F]
    {γ δ : ℝ} (hF : Fintype.card F = 2 ^ (blockHeight m n + e))
    (hfe : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k) :
    Fintype.card F ^ m ≤
      2 ^ m * (5 * (3 * n + 19)) * generalMainConstructQueryBase m n γ δ ^ (k * m) := by
  have hsplit : Fintype.card F ^ m = (2 ^ blockHeight m n) ^ m * (2 ^ e) ^ m := by
    rw [hF, ← mul_pow, ← pow_add]
  have hblock : (2 ^ blockHeight m n) ^ m ≤ 2 ^ m * (5 * (3 * n + 19)) :=
    (pow_blockHeight_pow_lt hm n).le
  have hexp : (2 ^ e) ^ m ≤ generalMainConstructQueryBase m n γ δ ^ (k * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hfe m
  rw [hsplit]
  exact Nat.mul_le_mul hblock hexp

/-- Exponent arithmetic for the proof-length bound: the field power `k` is counted once per
coordinate and the power `3 + (kE + (k+6))` of the §8.2 width once in total, so any
`c ≥ 2k + kE + 9` covers both for every `m ≥ 1`. -/
theorem exponent_sum_le {k kE m c : ℕ} (hm : 0 < m) (hc : 2 * k + kE + 9 ≤ c) :
    k * m + (3 + (kE + (k + 6))) ≤ c * m := by
  have h1 : 3 + (kE + (k + 6)) ≤ (k + kE + 9) * m := by
    have h2 : k + kE + 9 ≤ (k + kE + 9) * m := Nat.le_mul_of_pos_right _ hm
    omega
  calc k * m + (3 + (kE + (k + 6))) ≤ k * m + (k + kE + 9) * m := by omega
    _ = (2 * k + kE + 9) * m := by ring
    _ ≤ c * m := Nat.mul_le_mul_right _ hc

/-- **Proof-length bound.** `binaryProofLength bundleBits (bundledProofLength F m)` is at most
`Q^m·2^m·5(3n+19)` with `Q = generalMainConstructFixedQueryConstant c m n γ δ = base^c`, given
`|F| = 2^{blockHeight m n + e}`, `2^e ≤ base^k`, `bundleBits + eccBlockLength bundleBits ≤ base^K`
and `k·m + K ≤ c·m`.

The binary proof length is the §8.2 bundle length `|F|^m` times the binary width
`bundleBits + eccBlockLength bundleBits` of each position, and both factors are fixed powers of
the base. -/
theorem baseTiled_proofLen_le {m n e c k K bundleBits : ℕ} (hm : 0 < m)
    (F : Type*) [Field F] [Fintype F] {γ δ : ℝ}
    (hF : Fintype.card F = 2 ^ (blockHeight m n + e))
    (hfe : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hbb : bundleBits + eccBlockLength bundleBits ≤ generalMainConstructQueryBase m n γ δ ^ K)
    (hc : k * m + K ≤ c * m) :
    binaryProofLength bundleBits (bundledProofLength F m) ≤
      generalMainConstructFixedQueryConstant c m n γ δ ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hone : 1 ≤ generalMainConstructQueryBase m n γ δ :=
    by unfold generalMainConstructQueryBase; omega
  have hlen : bundledProofLength F m = Fintype.card F ^ m := bundledProofLength_eq m
  have hcard := pow_card_blockField_le (m := m) (n := n) (e := e) (k := k) hm F (γ := γ) (δ := δ)
    hF hfe
  have hprod : bundledProofLength F m * (bundleBits + eccBlockLength bundleBits) ≤
      (2 ^ m * (5 * (3 * n + 19)) * generalMainConstructQueryBase m n γ δ ^ (k * m)) *
        generalMainConstructQueryBase m n γ δ ^ K := by
    rw [hlen]
    exact Nat.mul_le_mul hcard hbb
  have hpow : (2 ^ m * (5 * (3 * n + 19)) * generalMainConstructQueryBase m n γ δ ^ (k * m)) *
      generalMainConstructQueryBase m n γ δ ^ K =
      generalMainConstructQueryBase m n γ δ ^ (k * m + K) * (2 ^ m * (5 * (3 * n + 19))) := by
    rw [pow_add]; ring
  have hmono : generalMainConstructQueryBase m n γ δ ^ (k * m + K) ≤
      generalMainConstructFixedQueryConstant c m n γ δ ^ m := by
    rw [generalMainConstructFixedQueryConstant, ← pow_mul]
    exact Nat.pow_le_pow_right hone hc
  calc binaryProofLength bundleBits (bundledProofLength F m)
      = bundledProofLength F m * (bundleBits + eccBlockLength bundleBits) := rfl
    _ ≤ generalMainConstructQueryBase m n γ δ ^ (k * m + K) * (2 ^ m * (5 * (3 * n + 19))) := by
        rw [← hpow]; exact hprod
    _ ≤ generalMainConstructFixedQueryConstant c m n γ δ ^ m * (2 ^ m * (5 * (3 * n + 19))) :=
        Nat.mul_le_mul_right _ hmono

/-- **Randomness bound.** If `|F| = 2^{blockHeight m n + e}`, `2^e ≤ base^k`, `k ≤ c` and
`|Y| ≤ |F|^m` (`m = d + 1`), the number of random strings of the general-`m` test with
`l = 5·blockedRouteDimension m n` is at most `10·m·blockedRouteDimension m n·(Q^m·2^m·5(3n+19))⁶`
with `Q = generalMainConstructFixedQueryConstant c m n γ δ`.

By `card_generalTestRandom_le` the count is at most `2·m·l·(|F|^m)⁶`. The hypothesis on `|Y|` is
what `blockExpBsvw_cardY_le` provides for the small-bias seed set. -/
theorem baseTiled_randCard_le {d n e c k : ℕ} {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] {γ δ : ℝ} (pivot : Y → Fin (d + 1))
    (hF : Fintype.card F = 2 ^ (blockHeight (d + 1) n + e))
    (hY : Fintype.card Y ≤ Fintype.card F ^ (d + 1))
    (hfe : 2 ^ e ≤ generalMainConstructQueryBase (d + 1) n γ δ ^ k)
    (hc : k * (d + 1) ≤ c * (d + 1)) (h : ℕ) :
    Fintype.card (GeneralTestRandom F Y (5 * blockedRouteDimension (d + 1) n) d h pivot) ≤
      10 * (d + 1) * blockedRouteDimension (d + 1) n *
        (generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) *
          (2 ^ (d + 1) * (5 * (3 * n + 19)))) ^ 6 := by
  have hone : 1 ≤ generalMainConstructQueryBase (d + 1) n γ δ :=
    by unfold generalMainConstructQueryBase; omega
  have hcard := card_generalTestRandom_le (5 * blockedRouteDimension (d + 1) n) d h pivot hY
  have hFbound : Fintype.card F ^ (d + 1) ≤
      generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) *
        (2 ^ (d + 1) * (5 * (3 * n + 19))) := by
    have hstep := pow_card_blockField_le (m := d + 1) (n := n) (e := e) (k := k)
      (Nat.succ_pos d) F (γ := γ) (δ := δ) hF hfe
    have hmono : generalMainConstructQueryBase (d + 1) n γ δ ^ (k * (d + 1)) ≤
        generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) := by
      rw [generalMainConstructFixedQueryConstant, ← pow_mul]
      exact Nat.pow_le_pow_right hone hc
    refine le_trans hstep ?_
    calc 2 ^ (d + 1) * (5 * (3 * n + 19)) *
          generalMainConstructQueryBase (d + 1) n γ δ ^ (k * (d + 1))
        ≤ 2 ^ (d + 1) * (5 * (3 * n + 19)) *
            generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) :=
          Nat.mul_le_mul_left _ hmono
      _ = generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) *
            (2 ^ (d + 1) * (5 * (3 * n + 19))) := by ring
  refine le_trans hcard ?_
  have hsix : (Fintype.card F ^ (d + 1)) ^ 6 ≤
      (generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) *
        (2 ^ (d + 1) * (5 * (3 * n + 19)))) ^ 6 := Nat.pow_le_pow_left hFbound 6
  calc 2 * (d + 1) * (5 * blockedRouteDimension (d + 1) n) * (Fintype.card F ^ (d + 1)) ^ 6
      = 10 * (d + 1) * blockedRouteDimension (d + 1) n * (Fintype.card F ^ (d + 1)) ^ 6 := by ring
    _ ≤ 10 * (d + 1) * blockedRouteDimension (d + 1) n *
          (generalMainConstructFixedQueryConstant c (d + 1) n γ δ ^ (d + 1) *
            (2 ^ (d + 1) * (5 * (3 * n + 19)))) ^ 6 := Nat.mul_le_mul_left _ hsix

end

end
end PCP.BGHSV04
