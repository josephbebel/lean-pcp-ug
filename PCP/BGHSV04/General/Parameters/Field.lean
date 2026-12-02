import PCP.BGHSV04.Fanout.BlockPadding
import PCP.BGHSV04.Claim85.AGHPBinary

/-!
# The general-`m` Main Construct field

The `m = 1` construction fixes `mainConstructField n = GaloisField 2 (uniformRouteDimension n + 14)`
(`PCP.BGHSV04.MainConstruct.Parameters`), whose size is `2^14 · 2^{uniformRouteDimension n} = Θ(n)`,
because `twoIndexInputLocation` packs the entire routing word into one field coordinate.

`PCP.BGHSV04.Fanout.BlockRegrouping` and `PCP.BGHSV04.Fanout.BlockPadding` avoid this: the routing
word is spread over `m` coordinates of height `blockHeight m n = ⌈uniformRouteDimension n / m⌉`, so
the field only has to hold **one block**.  This file fixes the corresponding field

`blockMainConstructField m n = GaloisField 2 (blockHeight m n + blockFieldExponent m)`,

with the extra dimension `blockFieldExponent m = 14 + ⌈log₂ m⌉` chosen so that the §8.2 low-degree
condition `constraintDegree / |F| ≤ 1/100` still holds when the constraint degree acquires the
paper's factor `m` (total degree `m · 2^h` in `m` variables); this is
`blockMainConstruct_rootBound`, the general-`m` form of `mainConstruct_rootBound`.

Two consequences are proved here: `|F| = O_m(n^{1/m})` (`blockMainConstructField_card_pow_lt`) and,
via `bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight`, Theorem 3.1's query bound
`q = O_m(n^{1/m})` over this field (`blockMainConstructField_queryCount_pow_lt`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### The extra field dimension -/

/-- The `𝔽₂`-dimension the §6.2 field has **on top of** one name block, `14 + ⌈log₂ m⌉`.

`14` is the margin of the `m = 1` construction (it gives `117 · 2^h / (2^14 · 2^h) ≤ 1/100`); the
extra `⌈log₂ m⌉` pays for the factor `m` that the paper's total degree `m · 2^h` introduces at
ambient dimension `m`. -/
def blockFieldExponent (m : ℕ) : ℕ := 14 + Nat.clog 2 m

theorem blockFieldExponent_pos (m : ℕ) : 0 < blockFieldExponent m := by
  unfold blockFieldExponent
  omega

theorem pow_blockFieldExponent_ge (m : ℕ) :
    16384 * m ≤ 2 ^ blockFieldExponent m := by
  have hm' : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have hsplit : (2 : ℕ) ^ blockFieldExponent m = 16384 * 2 ^ Nat.clog 2 m := by
    unfold blockFieldExponent
    rw [pow_add]
    norm_num
  rw [hsplit]
  exact Nat.mul_le_mul_left 16384 hm'

/-! ### The field -/

/-- **The general-`m` Main Construct field.**  Its `𝔽₂`-dimension is one §6.2 name block plus the
degree margin, so `|F| = 2^{blockFieldExponent m} · |H|` with `|H| = 2^{blockHeight m n}`, matching
the paper's `|F| = c_F · m² · |H|` up to the shape of the constant. -/
abbrev blockMainConstructField (m n : ℕ) : Type :=
  GaloisField 2 (blockHeight m n + blockFieldExponent m)

noncomputable instance blockMainConstructFieldDecEq (m n : ℕ) :
    DecidableEq (blockMainConstructField m n) := Classical.decEq _

theorem blockMainConstructField_dim_ne_zero (m n : ℕ) :
    blockHeight m n + blockFieldExponent m ≠ 0 := by
  have := blockFieldExponent_pos m
  omega

/-- The `ZMod 2`-basis the binary answer alphabet of the general-`m` §8.2 verifier is read off. -/
def blockMainConstructBasis (m n : ℕ) :
    Module.Basis (Fin (blockHeight m n + blockFieldExponent m)) (ZMod 2)
      (blockMainConstructField m n) :=
  Module.finBasisOfFinrankEq (ZMod 2) (blockMainConstructField m n)
    (GaloisField.finrank 2 (blockMainConstructField_dim_ne_zero m n))

theorem blockMainConstructField_card (m n : ℕ) :
    Fintype.card (blockMainConstructField m n) =
      2 ^ (blockHeight m n + blockFieldExponent m) :=
  PCP.BGHSV04.galoisField_binary_card (blockMainConstructField_dim_ne_zero m n)

theorem blockMainConstructField_finrank (m n : ℕ) :
    Module.finrank (ZMod 2) (blockMainConstructField m n) =
      blockHeight m n + blockFieldExponent m :=
  GaloisField.finrank 2 (blockMainConstructField_dim_ne_zero m n)

/-- **The §6.2 embedding hypothesis holds over this field.**

`twoIndexInputLocationBlocked` (`PCP.BGHSV04.Fanout.BlockRegrouping`) needs only that one name block
fits inside the field's `𝔽₂`-dimension, whereas the `m = 1` construction needs the whole routing
word to fit, which forces `|F| = Θ(n)`. -/
theorem blockHeight_le_blockMainConstructField_finrank (m n : ℕ) :
    blockHeight m n ≤ Module.finrank (ZMod 2) (blockMainConstructField m n) := by
  rw [blockMainConstructField_finrank]
  omega

/-! ### The degree condition -/

/-- **The general-`m` low-degree condition:** `117·(m·P) / (2^{blockFieldExponent m}·P) ≤ 1/100`
for `m > 0` and `P ≥ 1`.

At ambient dimension `m` the assignment and constraint polynomials have individual degree `< 2^h`
in each of the `m` variables, hence total degree `< m · 2^h`, so the §8.2 constraint degree is
`117 · m · 2^h` in place of the `m = 1` value `117 · 2^h`.  With `P = 2^h`, this says that over
`blockMainConstructField m n`, where `|F| = 2^{blockFieldExponent m} · 2^h`, the condition
`constraintDegree / |F| ≤ 1/100` still holds.

This is the general-`m` form of `mainConstruct_rootBound` (`PCP.BGHSV04.MainConstruct.Parameters`),
which is the case `m = 1`, `blockFieldExponent 1 = 14`. -/
theorem blockMainConstruct_rootBound {m : ℕ} (hm : 0 < m) {P : ℝ} (hP : 1 ≤ P) :
    117 * ((m : ℝ) * P) / (((2 ^ blockFieldExponent m : ℕ) : ℝ) * P) ≤ 1 / 100 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : (16384 : ℝ) * (m : ℝ) ≤ ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by
    exact_mod_cast pow_blockFieldExponent_ge m
  have hPpos : (0 : ℝ) < P := by linarith
  have hden : (0 : ℝ) < ((2 ^ blockFieldExponent m : ℕ) : ℝ) * P := by
    have : (0 : ℝ) < ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by nlinarith
    positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  nlinarith [hpow, hPpos, hmR]

/-! ### The `n^{1/m}` bounds -/

/-- **`|F| = O_m(n^{1/m})`.**  The general-`m` field is polynomially smaller than the `Θ(n)` field
of the `m = 1` construction: `|F|^m < (2^{blockFieldExponent m})^m · 2^m · 5·(3n + 19)`, a
constant depending on `m` only times the padded node count `5·(3n + 19)`. -/
theorem blockMainConstructField_card_pow_lt {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Fintype.card (blockMainConstructField m n) ^ m <
      (2 ^ blockFieldExponent m) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hcard := blockMainConstructField_card m n
  have hsplit : Fintype.card (blockMainConstructField m n) ^ m =
      (2 ^ blockFieldExponent m) ^ m * (2 ^ blockHeight m n) ^ m := by
    rw [hcard, ← Nat.mul_pow, pow_add]
    ring_nf
  rw [hsplit]
  have hpos : 0 < (2 ^ blockFieldExponent m) ^ m := Nat.pow_pos (Nat.two_pow_pos _)
  have hblock := pow_blockHeight_pow_lt hm n
  gcongr

/-- **Theorem 3.1's query bound over the general-`m` field.**

`bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight` instantiated at
`blockMainConstructField m n`: the bundled physical verifier's query count `q` satisfies
`q^m < (6·2^{blockFieldExponent m})^m · 2^m · (5·(3n + 19))`, i.e. `q = O_m(n^{1/m})`. -/
theorem blockMainConstructField_queryCount_pow_lt {m : ℕ} (hm : 0 < m) (n : ℕ) :
    bundledPhysicalAlgebraicQueryCount (blockMainConstructField m n) (blockHeight m n) ^ m <
      (6 * 2 ^ blockFieldExponent m) ^ m * (2 ^ m * (5 * (3 * n + 19))) :=
  bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight hm
    (blockMainConstructField m n) (blockMainConstructField_card m n)

end

end
end PCP.BGHSV04
