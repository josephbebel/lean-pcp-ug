import Mathlib.Data.Nat.Log

namespace PCP.MRTwoQuery

/-- The upper half of `b^clog_b(Δ) = Θ(Δ)`: for `Δ ≥ 1`, the ceiling-log power
is at most `b·Δ`. -/
theorem pow_clog_le_mul_self {b Δ : ℕ} (hb : 1 < b) (hΔ : 1 ≤ Δ) :
    b ^ Nat.clog b Δ ≤ b * Δ := by
  by_cases hsmall : Δ ≤ 1
  · have hΔeq : Δ = 1 := le_antisymm hsmall hΔ
    subst hΔeq
    rw [Nat.clog_one_right, Nat.pow_zero]
    omega
  · have hΔgt : 1 < Δ := Nat.lt_of_not_ge hsmall
    have hrpos : 0 < Nat.clog b Δ := Nat.clog_pos hb hΔgt
    have hpred : b ^ (Nat.clog b Δ).pred < Δ := Nat.pow_pred_clog_lt_self b hΔgt
    have hsucc : Nat.clog b Δ = (Nat.clog b Δ).pred + 1 :=
      (Nat.succ_pred_eq_of_pos hrpos).symm
    have hpoweq : b ^ Nat.clog b Δ = b ^ ((Nat.clog b Δ).pred + 1) := by
      exact congrArg (fun e => b ^ e) hsucc
    calc b ^ Nat.clog b Δ
        = b ^ ((Nat.clog b Δ).pred + 1) := hpoweq
      _ = b * b ^ (Nat.clog b Δ).pred := by
          rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ b * Δ := Nat.mul_le_mul_left b hpred.le

end PCP.MRTwoQuery
