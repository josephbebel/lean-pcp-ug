import Hardness.BhangaleKhot.SplitMult.FrontierParity
import Hardness.BhangaleKhot.SplitMult.Correct

namespace Hardness.BhangaleKhot.Poly

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Scan zero bits from the least significant end, stopping on an odd number or zero. -/
def lowBitStep (s : ℕ × ℕ) : ℕ × ℕ :=
  if 0 < s.1 ∧ s.1 % 2 ≠ 1 then (s.1 / 2, s.2 + 1) else s

theorem lowBitStep_computableInPolyTime :
    ComputableInPolyTime lowBitStep (encPair encUnary encUnary) (encPair encUnary encUnary) := by
  have hx := fst encUnary encUnary
  have hc := snd encUnary encUnary
  have hodd := unary_eq' (unary_mod' hx (const 2)) (const 1)
  have heven : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 % 2 ≠ 1))
      (encPair encUnary encUnary) encBool :=
    (bool_not.comp hodd).of_enc_eq fun _ => congrArg encBool _root_.decide_not
  have htest := bool_and' (unary_lt' (const 0) hx) heven
  exact ite_decide htest ((unary_div' hx (const 2)).prod (unary_add' hc (const 1))) id'

theorem lowBitStep_iterate (fuel x c : ℕ) :
    (lowBitStep^[fuel] (x, c)).2 = c + lowBitAux fuel x := by
  induction fuel generalizing x c with
  | zero => simp [lowBitAux]
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : 0 < x ∧ x % 2 ≠ 1
    · simp only [lowBitStep, ite_eq_left h, ih, lowBitAux,
        ite_eq_right h.1.ne', ite_eq_right h.2]
      omega
    · have hfix : lowBitStep (x, c) = (x, c) := by
        exact ite_eq_right h
      rw [hfix, Function.iterate_fixed hfix]
      by_cases hx : x = 0
      · simp [lowBitAux, hx]
      · have hodd : x % 2 = 1 := by
          by_contra ho
          exact h ⟨Nat.pos_of_ne_zero hx, ho⟩
        simp [lowBitAux, hx, hodd]

theorem lowBit_computableInPolyTime {X : Type} {enc : X ↪ List Bool} {x : X → ℕ}
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun s => lowBit (x s)) enc encUnary := by
  have hloop := iterate_of_bounded_growth hx (hx.prod (const 0))
    lowBitStep_computableInPolyTime (growth := 1) (by
      intro s
      unfold lowBitStep
      split
      · simp only [length_encPair, encUnary_apply, List.length_replicate]
        have h := Nat.div_le_self s.1 2
        omega
      · omega)
  exact ((snd encUnary encUnary).comp hloop).of_enc_eq fun a => by
    simp [lowBitStep_iterate, lowBit]

theorem lowBitPower_computableInPolyTime {X : Type} {enc : X ↪ List Bool} {x : X → ℕ}
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun s => 2 ^ lowBit (x s)) enc encUnary := by
  have hp := binary_two_pow.comp (lowBit_computableInPolyTime hx)
  have hbound := unary_add' hx (const 1)
  apply binary_to_unary_bounded hp hbound
  intro s
  by_cases h : x s = 0
  · simp [h, lowBit, lowBitAux]
  · exact (Nat.ge_two_pow_of_testBit (testBit_lowBit h)).trans (Nat.le_succ _)

theorem ins_computableInPolyTime {X : Type} {enc : X ↪ List Bool} {x i : X → ℕ} {b : X → Bool}
    (hx : ComputableInPolyTime x enc encUnary) (hb : ComputableInPolyTime b enc encBool)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun s => ins (x s) (b s) (i s)) enc encUnary := by
  have hp := lowBitPower_computableInPolyTime hx
  have hzero := unary_add'
    (unary_mul' (unary_div' hi hp) (unary_mul' (const 2) hp)) (unary_mod' hi hp)
  have hz : ComputableInPolyTime (fun s => insZero (lowBit (x s)) (i s)) enc encUnary :=
    hzero.of_enc_eq fun s => by rw [insZero_eq]
  have hflip := bool_xor.comp (hb.prod (par_computableInPolyTime hx hz))
  exact unary_add' hz (ite hflip hp (const 0))

end Hardness.BhangaleKhot.Poly
