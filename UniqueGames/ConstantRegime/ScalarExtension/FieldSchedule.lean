import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Large characteristic-two field schedule (note Part I)

For any `δ > 0` there is a finite field `F` of characteristic two whose cardinality meets the DHK
large-field budgets `1/|F| ≤ δ⁸/16`, `1/|F| ≤ δ¹³/16`, and `|F| ≥ 2`.  Take `F = GF(2^e)` with `e`
large enough; powers of two are unbounded.

This resolves the binary/large-field budget half of the note: the DHK supported sampler's
`1/|F| ≤ δ¹³/16` requirement is satisfiable in characteristic two (the field needed for scalar
extension of a binary outer instance).

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace ScalarExtension

noncomputable section

local instance instFactNatPrimeTwo_fieldSchedule : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- A finite characteristic-two field meeting the DHK large-field budgets for parameter `δ`. -/
structure LargeCharTwoFieldSchedule (δ : ℝ) where
  carrier : Type
  instField : Field carrier
  instFinite : Finite carrier
  instCharTwo : CharP carrier 2
  card_budget_8 : (1 : ℝ) / (Nat.card carrier : ℝ) ≤ δ ^ 8 / 16
  card_budget_13 : (1 : ℝ) / (Nat.card carrier : ℝ) ≤ δ ^ 13 / 16
  card_ge_two : 2 ≤ Nat.card carrier

/-- Budget helper: `16/p ≤ x` (with `x, p > 0`) gives `1/x ≤ p/16`. -/
theorem one_div_le_of_budget {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (h : 16 / p ≤ x) :
    1 / x ≤ p / 16 := by
  rw [div_le_iff₀ hp] at h
  rw [div_le_div_iff₀ hx (by norm_num : (0 : ℝ) < 16)]
  nlinarith [h]

/--
**Theorem I.1 — existence of a large characteristic-two field.** -/
theorem nonempty_largeCharTwoFieldSchedule (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (LargeCharTwoFieldSchedule δ) := by
  classical
  have hδ8 : (0 : ℝ) < δ ^ 8 := by positivity
  have hδ13 : (0 : ℝ) < δ ^ 13 := by positivity
  -- a natural number cardinality target dominating all three budgets
  set B : ℝ := max 2 (max (16 / δ ^ 8) (16 / δ ^ 13)) with hB
  set e : ℕ := ⌈B⌉₊ with he
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hBe : B ≤ (e : ℝ) := Nat.le_ceil B
  have hlt : (e : ℝ) < (2 : ℝ) ^ e := by
    have := Nat.lt_two_pow_self (n := e)
    calc (e : ℝ) < ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast this
      _ = (2 : ℝ) ^ e := by push_cast; ring
  have hBlt : B < (2 : ℝ) ^ e := lt_of_le_of_lt hBe hlt
  -- `e ≠ 0` since `2^e > B ≥ 2 > 1 = 2^0`
  have he0 : e ≠ 0 := by
    intro h
    rw [h, pow_zero] at hBlt
    have : (2 : ℝ) ≤ B := le_max_left _ _
    linarith
  -- the concrete field `GF(2^e)`
  let Fld := GaloisField 2 e
  have hcard : (Nat.card Fld : ℝ) = (2 : ℝ) ^ e := by
    have hc : Nat.card Fld = 2 ^ e := GaloisField.card 2 e he0
    rw [hc]; push_cast; ring
  have hcardpos : (0 : ℝ) < (Nat.card Fld : ℝ) := by rw [hcard]; positivity
  have h8 : 16 / δ ^ 8 ≤ (Nat.card Fld : ℝ) := by
    rw [hcard]; exact le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBlt)
  have h13 : 16 / δ ^ 13 ≤ (Nat.card Fld : ℝ) := by
    rw [hcard]
    exact le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hBlt)
  have hge2 : 2 ≤ Nat.card Fld := by
    have : (2 : ℝ) ≤ (Nat.card Fld : ℝ) := by
      rw [hcard]; exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hBlt)
    exact_mod_cast this
  exact ⟨{
    carrier := Fld
    instField := inferInstance
    instFinite := inferInstance
    instCharTwo := inferInstance
    card_budget_8 := one_div_le_of_budget hcardpos hδ8 h8
    card_budget_13 := one_div_le_of_budget hcardpos hδ13 h13
    card_ge_two := hge2 }⟩

end

end ScalarExtension
end UniqueGames.ConstantRegime
