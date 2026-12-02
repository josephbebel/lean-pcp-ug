import PCP.BGHSV04.General.Window.PCPP
import PCP.BGHSV04.Verifier.BalancedArity

/-!
# The query complexity of the general-`m` window verifier

Theorem 3.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*,
promises query complexity `n^{1/m} · poly(log n, 1/δ)`.
`PCP.BGHSV05.mainConstructBase_queryCount_ge_factorial` shows that the `m = 1` verifier makes at
least `(245760·n)!` queries, for two independent reasons:

1. the number of query slots is at least `|F| = 16384·2^B` with `2^B ≥ 5(3n+19)`, i.e. linear in
   `n`;
2. the arity uniformization `factorialQueryCount M = M !`.

This file does the same count for the general-`m` window verifier
(`exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep`):

* **The first reason disappears.** `bundledPhysicalGeneralFullQueryCountRep_pow_lt_of_blockHeight`
  is the analogue of `bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight` with the `rep`
  repeated input slots included: over the field of §6.2 the slot count
  `M = bundledPhysicalGeneralFullQueryCountRep rep F h` satisfies
  `M^m < ((8 + rep)·2^c)^m · (2^m · 5(3n+19))`, i.e. `M = O_m(n^{1/m})`.
* **The second reason remains under factorial uniformization.**
  `generalWindowBinaryQueryCount_ge_factorial`: the binary query count
  `binaryQueryCount bundleBits (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat)`
  of that verifier is at least `M! ≥ |F|!`, super-exponential in `n^{1/m}`.  Such a count cannot be
  used in `PCP.BGHSV05.exists_theorem26_basicIngredients`, which needs `d bound ≪ bound`.
* **Balanced uniformization removes the second reason.** `balancedQueryCount` (in
  `PCP.BGHSV04.Verifier.BalancedArity`) repeats every slot `⌊Q/N⌋` times and points the
  `Q % N < N` leftover reads at slot `0`, instead of repeating every slot equally often (which
  forces `N ∣ Q` for every attainable arity `N ≤ M`, hence `Q ≥ Nat.lcm (1,…,M)`).  The common
  count drops from `M !` to `balancedQueryCount M L = M * L`, and the distance to the accepting set
  changes by at most `1/L` (`balancedQueryCount_distanceToCode_abs_sub_le`).  Section 3 shows that
  the resulting `n^{1/m}` bound survives the weighting and the binary encoding.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The slot count is `O_m(n^{1/m})` -/

/-- The seed-independent slot count is `(7 + rep)·|F| + h`. -/
theorem bundledPhysicalGeneralFullQueryCountRep_eq
    (rep : ℕ) (F : Type*) [Fintype F] (h : ℕ) :
    bundledPhysicalGeneralFullQueryCountRep rep F h = (7 + rep) * Fintype.card F + h := by
  unfold bundledPhysicalGeneralFullQueryCountRep
  rw [bundledPhysicalGeneralQueryCount_eq]
  ring

/-- `|F|` is at most the slot count, so a factorial query count is at least `|F|!`. -/
theorem card_le_bundledPhysicalGeneralFullQueryCountRep
    (rep : ℕ) (F : Type*) [Fintype F] (h : ℕ) :
    Fintype.card F ≤ bundledPhysicalGeneralFullQueryCountRep rep F h := by
  rw [bundledPhysicalGeneralFullQueryCountRep_eq]
  have : Fintype.card F ≤ (7 + rep) * Fintype.card F :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **Theorem 3.1's `n^{1/m}` bound for the slot count of the general-`m` window verifier.**

If `|F| = 2^{blockHeight m n + c}`, then `M^m < ((8 + rep)·2^c)^m · (2^m · 5(3n+19))` for
`M = bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n)`.  Compared with
`bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight`, adding the Proximity input slots and their
`rep` repetitions only changes the constant `7` to `8 + rep`. -/
theorem bundledPhysicalGeneralFullQueryCountRep_pow_lt_of_blockHeight
    {m c n rep : ℕ} (hm : 0 < m) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + c)) :
    bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) ^ m <
      ((8 + rep) * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hhF : blockHeight m n ≤ Fintype.card F := by
    rw [hF]
    calc blockHeight m n ≤ 2 ^ blockHeight m n := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (blockHeight m n + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) ≤
      (8 + rep) * Fintype.card F := by
    rw [bundledPhysicalGeneralFullQueryCountRep_eq]
    have hmul : (7 + rep) * Fintype.card F + Fintype.card F = (8 + rep) * Fintype.card F := by
      ring
    omega
  have hpow : bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) ^ m ≤
      ((8 + rep) * Fintype.card F) ^ m := Nat.pow_le_pow_left hq m
  have hcard : ((8 + rep) * Fintype.card F) ^ m =
      ((8 + rep) * 2 ^ c) ^ m * (2 ^ blockHeight m n) ^ m := by
    rw [hF, ← Nat.mul_pow]
    congr 1
    rw [pow_add]
    ring
  have hblock : (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) :=
    pow_blockHeight_pow_lt hm n
  have hpos : 0 < ((8 + rep) * 2 ^ c) ^ m := Nat.pow_pos (by positivity)
  calc bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) ^ m
      ≤ ((8 + rep) * Fintype.card F) ^ m := hpow
    _ = ((8 + rep) * 2 ^ c) ^ m * (2 ^ blockHeight m n) ^ m := hcard
    _ < ((8 + rep) * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by gcongr

/-! ### 2. The binary query count under factorial uniformization is at least `|F|!` -/

/-- The binary query count of the general-`m` window verifier under factorial uniformization, in
closed form. -/
theorem generalWindowBinaryQueryCount_eq
    (rep h bundleBits inputRepeat proofRepeat : ℕ) (F : Type*) [Fintype F] :
    binaryQueryCount bundleBits
        (weightedQueryCount
          (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))
          inputRepeat proofRepeat) =
      Nat.factorial (bundledPhysicalGeneralFullQueryCountRep rep F h) *
        (inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits) := by
  rfl

/-- **Under factorial uniformization the general-`m` window verifier makes at least `|F|!`
queries.**

The analogue of `PCP.BGHSV05.mainConstructBase_queryCount_ge_factorial` for the query count in the
conclusion of `exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep`.  Over the field
of §6.2, `|F| = 2^{blockHeight m n + blockFieldExponent m} = Θ(n^{1/m}·m²)`, so the bound is
`exp(Θ̃(n^{1/m}))`: far smaller than the `(245760·n)!` of the case `m = 1`, but still not
`n^{1/m}·poly(log n, 1/δ)`.

The cause is `factorialQueryCount`, the arity uniformization of `PCP.BGHSV04.Verifier.ArityReindex`,
which pads every random tape's query multiset to the common length `M !`; Section 3 replaces it by
the balanced uniformization. -/
theorem generalWindowBinaryQueryCount_ge_factorial
    (rep h bundleBits inputRepeat proofRepeat : ℕ) (F : Type*) [Fintype F]
    (hbits : 0 < bundleBits) (hweight : 0 < inputRepeat + proofRepeat) :
    Nat.factorial (Fintype.card F) ≤
      binaryQueryCount bundleBits
        (weightedQueryCount
          (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))
          inputRepeat proofRepeat) := by
  rw [generalWindowBinaryQueryCount_eq]
  have hfac : Nat.factorial (Fintype.card F) ≤
      Nat.factorial (bundledPhysicalGeneralFullQueryCountRep rep F h) :=
    Nat.factorial_le (card_le_bundledPhysicalGeneralFullQueryCountRep rep F h)
  have hstep : Nat.factorial (bundledPhysicalGeneralFullQueryCountRep rep F h) ≤
      Nat.factorial (bundledPhysicalGeneralFullQueryCountRep rep F h) *
        (inputRepeat + proofRepeat) := Nat.le_mul_of_pos_right _ hweight
  have hlast : Nat.factorial (bundledPhysicalGeneralFullQueryCountRep rep F h) *
      (inputRepeat + proofRepeat) ≤
      Nat.factorial (bundledPhysicalGeneralFullQueryCountRep rep F h) *
        (inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ### 3. Balanced uniformization keeps the `n^{1/m}` bound for the binary query count -/

/-- Any multiplier `k` independent of `n` keeps the `n^{1/m}` bound on the slot count `M`: it only
scales the constant `(8 + rep)·2^c` to `(8 + rep)·2^c·k`.  This fails for `M !`, whose multiplier
`(M-1)!` grows with `n`. -/
theorem bundledPhysicalGeneralFullQueryCountRep_mul_pow_lt_of_blockHeight
    {m c n rep k : ℕ} (hm : 0 < m) (hk : 0 < k) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + c)) :
    (bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) * k) ^ m <
      ((8 + rep) * 2 ^ c * k) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hbase := bundledPhysicalGeneralFullQueryCountRep_pow_lt_of_blockHeight (rep := rep) hm F hF
  have hkm : 0 < k ^ m := Nat.pow_pos hk
  calc (bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) * k) ^ m
      = bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) ^ m * k ^ m := by
        rw [Nat.mul_pow]
    _ < (((8 + rep) * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19)))) * k ^ m :=
        Nat.mul_lt_mul_of_lt_of_le hbase le_rfl hkm
    _ = ((8 + rep) * 2 ^ c * k) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
        rw [Nat.mul_pow ((8 + rep) * 2 ^ c) k]
        ring

/-- **Balanced uniformization keeps the query count at `O_m(n^{1/m})`.**

The analogue of `bundledPhysicalGeneralFullQueryCountRep_pow_lt_of_blockHeight` for the uniformized
count: replacing `factorialQueryCount M` by `balancedQueryCount M L = M · L` only multiplies the
constant by `L`, which does not depend on `n`. -/
theorem balancedGeneralWindowQueryCount_pow_lt_of_blockHeight
    {m c n rep L : ℕ} (hm : 0 < m) (hL : 0 < L) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + c)) :
    balancedQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n)) L ^ m <
      ((8 + rep) * 2 ^ c * L) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  rw [balancedQueryCount_eq]
  exact bundledPhysicalGeneralFullQueryCountRep_mul_pow_lt_of_blockHeight hm hL F hF

/-- The binary query count of the general-`m` window verifier under balanced uniformization, in
closed form. -/
theorem balancedGeneralWindowBinaryQueryCount_eq
    (rep h bundleBits inputRepeat proofRepeat L : ℕ) (F : Type*) [Fintype F] :
    binaryQueryCount bundleBits
        (weightedQueryCount
          (balancedQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) L)
          inputRepeat proofRepeat) =
      bundledPhysicalGeneralFullQueryCountRep rep F h * L *
        (inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits) :=
  rfl

/-- **The `n^{1/m}` bound holds for the binary query count.**

Compare `generalWindowBinaryQueryCount_ge_factorial`: under balanced uniformization, after the
weighting and the binary (error-correcting) encoding, the query count `Q` satisfies
`Q^m < ((8 + rep)·2^c·L·(inputRepeat + proofRepeat)·(bundleBits + eccBlockLength bundleBits))^m ·
2^m · 5(3n+19)`, i.e. `Q = O_m(n^{1/m})` with a constant polynomial in `L`,
`inputRepeat + proofRepeat` and `bundleBits + eccBlockLength bundleBits`.  This is the form
Theorem 3.1 promises and the form `PCP.BGHSV05.chainQuery` can iterate. -/
theorem balancedGeneralWindowBinaryQueryCount_pow_lt_of_blockHeight
    {m c n rep L inputRepeat proofRepeat bundleBits : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hweight : 0 < inputRepeat + proofRepeat)
    (hbits : 0 < bundleBits + eccBlockLength bundleBits)
    (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + c)) :
    binaryQueryCount bundleBits
        (weightedQueryCount
          (balancedQueryCount
            (bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n)) L)
          inputRepeat proofRepeat) ^ m <
      ((8 + rep) * 2 ^ c *
        (L * ((inputRepeat + proofRepeat) *
          (bundleBits + eccBlockLength bundleBits)))) ^ m *
        (2 ^ m * (5 * (3 * n + 19))) := by
  have hk : 0 < L * ((inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits)) :=
    Nat.mul_pos hL (Nat.mul_pos hweight hbits)
  have hmain :=
    bundledPhysicalGeneralFullQueryCountRep_mul_pow_lt_of_blockHeight (rep := rep)
      (k := L * ((inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits)))
      hm hk F hF
  have hcount : binaryQueryCount bundleBits
      (weightedQueryCount
        (balancedQueryCount
          (bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n)) L)
        inputRepeat proofRepeat) =
      bundledPhysicalGeneralFullQueryCountRep rep F (blockHeight m n) *
        (L * ((inputRepeat + proofRepeat) *
          (bundleBits + eccBlockLength bundleBits))) := by
    rw [balancedGeneralWindowBinaryQueryCount_eq]
    ring
  rw [hcount]
  exact hmain

end

end
end PCP.BGHSV04
