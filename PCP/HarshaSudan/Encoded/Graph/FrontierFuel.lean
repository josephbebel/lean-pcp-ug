import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! The unary budget for the source graph search. -/

namespace PCP.HarshaSudan

/-- If `1 < Q`, `mm ≤ ⌈log₂ Q⌉` and `mm · e < ⌈log₂ Q⌉ + mm`, then the number `2^(mm e) · 5 mm e`
of extended de Bruijn vertices of dimension `mm · e` with layer below `5 mm e` is at most `40 Q³`.
-/
theorem graphCensus_of_routeBounds (Q mm e : ℕ) (hQ : 1 < Q)
    (hmm : mm ≤ Nat.clog 2 Q) (hpad : mm * e < Nat.clog 2 Q + mm) :
    2 ^ (mm * e) * (5 * (mm * e)) ≤ 40 * Q ^ 3 := by
  let L := Nat.clog 2 Q
  have hL : 0 < L := Nat.clog_pos (by norm_num) hQ
  have hD : mm * e ≤ 2 * L := by
    change mm * e < L + mm at hpad
    change mm ≤ L at hmm
    omega
  have hpred : 2 ^ (L - 1) < Q :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow : 2 ^ L ≤ 2 * Q := by
    have heq : L = (L - 1) + 1 := by omega
    rw [heq, pow_succ]
    omega
  have hvertices : 2 ^ (mm * e) ≤ 4 * Q ^ 2 := by
    have h := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hD
    have hs := Nat.pow_le_pow_left hpow 2
    rw [Nat.mul_comm 2 L, pow_mul 2 L 2] at h
    nlinarith
  have hlayers : 5 * (mm * e) ≤ 10 * Q := by
    have hc : L ≤ Q := by
      apply Nat.clog_le_of_le_pow
      exact (Nat.lt_two_pow_self (n := Q)).le
    omega
  have h := Nat.mul_le_mul hvertices hlayers
  nlinarith

/-- The unary word of length `40 (C (2|z| + 3))³`, used as the number of steps of the graph search
on the encoded 3SAT input `z`. -/
def graphSourceFuelProgram (C : ℕ) (z : List Bool) : List Bool :=
  List.replicate (40 * (C * (2 * z.length + 3)) ^ 3) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem graphSourceFuelProgram_length_computableInPolyTime (C : ℕ) :
    ComputableInPolyTime (fun z => (graphSourceFuelProgram C z).length) encBits encUnary := by
  have hq := unary_mul' (const C) (unary_add' (unary_mul' (const 2) length_bits) (const 3))
  have h := unary_mul' (const 40) ((unary_pow 3).comp hq)
  exact h.of_enc_eq fun _ => by simp [graphSourceFuelProgram, Function.comp_def]

end PCP.HarshaSudan
