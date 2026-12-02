import PCP.BGHSV04.General.Parameters.SamplingNumerics

/-!
# The §6.2 field at an arbitrary extra exponent

`PCP.BGHSV04.General.Parameters.Field` fixes the general-`m` field at one particular extra
dimension, `blockFieldExponent m = 14 + ⌈log₂ m⌉`, and
`PCP.BGHSV04.General.Parameters.SamplingNumerics` derives the field-level numerics over it.
`blockMainConstructField_generalWindow_rootZero_infeasible`
(`PCP.BGHSV04.General.Parameters.WindowFieldTooSmall`) shows that exponent is too small for the
general-`m` window verifier, so the numerics are needed at a larger one.

None of them uses the value `14 + ⌈log₂ m⌉`: they use only `|F| = 2^{h + e}` with `0 < e`.  This
file therefore defines the field at an arbitrary extra exponent `e`,

`blockExpField m n e = GaloisField 2 (blockHeight m n + e)`,

and proves the field facts those numerics use: its cardinality and dimension, the §6.2 embedding
hypothesis, `blockHeight ≤ |F|`, and the bound `5·(3N + 19) ≤ |F|^m` on the padded node count.
Since `blockExpField` and `blockMainConstructField` are both `abbrev`s,
`blockExpField m n (blockFieldExponent m)` is reducibly the §6.2 field, and the enlarged window
field is the instance `e = blockWindowFieldExponent m ε`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- **The §6.2 field with an arbitrary extra dimension `e`:** `GaloisField 2 (blockHeight m n + e)`,
one §6.2 name block of height `blockHeight m n` plus `e` further `𝔽₂`-coordinates of degree
margin. -/
abbrev blockExpField (m n e : ℕ) : Type := GaloisField 2 (blockHeight m n + e)

noncomputable instance blockExpFieldDecEq (m n e : ℕ) : DecidableEq (blockExpField m n e) :=
  Classical.decEq _

theorem blockExpField_dim_ne_zero {e : ℕ} (he : 0 < e) (m n : ℕ) :
    blockHeight m n + e ≠ 0 := by omega

theorem blockExpField_card {e : ℕ} (he : 0 < e) (m n : ℕ) :
    Fintype.card (blockExpField m n e) = 2 ^ (blockHeight m n + e) :=
  PCP.BGHSV04.galoisField_binary_card (blockExpField_dim_ne_zero he m n)

theorem blockExpField_finrank {e : ℕ} (he : 0 < e) (m n : ℕ) :
    Module.finrank (ZMod 2) (blockExpField m n e) = blockHeight m n + e :=
  GaloisField.finrank 2 (blockExpField_dim_ne_zero he m n)

/-- The `ZMod 2`-basis the binary answer alphabet of the §8.2 verifier is read off. -/
def blockExpFieldBasis {e : ℕ} (he : 0 < e) (m n : ℕ) :
    Module.Basis (Fin (blockHeight m n + e)) (ZMod 2) (blockExpField m n e) :=
  Module.finBasisOfFinrankEq (ZMod 2) (blockExpField m n e) (blockExpField_finrank he m n)

/-- The §6.2 embedding hypothesis: one name block fits inside the field's `𝔽₂`-dimension. -/
theorem blockHeight_le_blockExpField_finrank {e : ℕ} (he : 0 < e) (m n : ℕ) :
    blockHeight m n ≤ Module.finrank (ZMod 2) (blockExpField m n e) := by
  rw [blockExpField_finrank he]
  omega

theorem blockExpField_card_pos (m n e : ℕ) : 0 < Fintype.card (blockExpField m n e) :=
  Fintype.card_pos

/-- The `hh` hypothesis of every base-threshold theorem: the interpolation-node count fits below
the field size. -/
theorem blockHeight_le_blockExpField_card {e : ℕ} (he : 0 < e) (m n : ℕ) :
    blockHeight m n ≤ Fintype.card (blockExpField m n e) := by
  have hcard := blockExpField_card he m n
  have h1 : blockHeight m n < 2 ^ blockHeight m n := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ blockHeight m n ≤ 2 ^ (blockHeight m n + e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `5·(3N + 19) ≤ |blockExpField m N e|^m`: the `m`-th power of the field dominates the padded node
count, because `m` name blocks hold the whole routing word.  Exponent-generic form of
`size_le_blockMainConstructField_card_pow`. -/
theorem size_le_blockExpField_card_pow {m e : ℕ} (hm : 0 < m) (he : 0 < e) (N : ℕ) :
    5 * (3 * N + 19) ≤ Fintype.card (blockExpField m N e) ^ m := by
  have hclog : 5 * (3 * N + 19) ≤ 2 ^ uniformRouteDimension N := Nat.le_pow_clog (by norm_num) _
  have hexp : uniformRouteDimension N ≤ m * (blockHeight m N + e) := by
    have h1 := uniformRouteDimension_le_blockedRouteDimension hm N
    have h2 : blockedRouteDimension m N = m * blockHeight m N := rfl
    have h3 : m * blockHeight m N ≤ m * (blockHeight m N + e) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmono : (2 : ℕ) ^ uniformRouteDimension N ≤ 2 ^ (m * (blockHeight m N + e)) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hcard : Fintype.card (blockExpField m N e) ^ m = 2 ^ (m * (blockHeight m N + e)) := by
    rw [blockExpField_card he, ← pow_mul, Nat.mul_comm]
  omega

/-- The slot-count hypothesis at an arbitrary extra exponent: if the number `K` of embedded input
locations is at most the padded node count `5·(3N + 19)`, then `K ≤ 3 · |F|^m`. -/
theorem blockExpField_slotC_bound {m e N K : ℕ} (hm : 0 < m) (he : 0 < e)
    (hK : K ≤ 5 * (3 * N + 19)) :
    (K : ℝ) ≤ 3 * (Fintype.card (blockExpField m N e) : ℝ) ^ m := by
  have hnat : K ≤ Fintype.card (blockExpField m N e) ^ m :=
    le_trans hK (size_le_blockExpField_card_pow hm he N)
  have hcast : (K : ℝ) ≤ ((Fintype.card (blockExpField m N e) ^ m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hnn : (0 : ℝ) ≤ (Fintype.card (blockExpField m N e) : ℝ) ^ m := by positivity
  push_cast at hcast
  linarith

end

end
end PCP.BGHSV04
