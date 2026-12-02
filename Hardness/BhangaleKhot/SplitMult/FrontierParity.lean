import Hardness.BhangaleKhot.SplitMult.Defs
import UniqueGames.DKKMS.Weighted.UnaryVectorReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace Hardness.BhangaleKhot.Poly

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Strip one bit from both numbers and accumulate the parity of their common set bits. -/
def parityStep (s : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (s.1 / 2, s.2.1 / 2, xor s.2.2 (decide (s.1 % 2 = 1 ∧ s.2.1 % 2 = 1)))

theorem parityStep_computableInPolyTime :
    ComputableInPolyTime parityStep (encPair encUnary (encPair encUnary encBool))
      (encPair encUnary (encPair encUnary encBool)) := by
  have hx := fst encUnary (encPair encUnary encBool)
  have htail := snd encUnary (encPair encUnary encBool)
  have hy := (fst encUnary encBool).comp htail
  have hb := (snd encUnary encBool).comp htail
  have hxbit := unary_eq' (unary_mod' hx (const 2)) (const 1)
  have hybit := unary_eq' (unary_mod' hy (const 2)) (const 1)
  exact (unary_div' hx (const 2)).prod ((unary_div' hy (const 2)).prod
    (bool_xor.comp (hb.prod (bool_and' hxbit hybit))))

theorem parAux_zero_left (fuel y : ℕ) : parAux fuel 0 y = false := by
  cases fuel <;> simp [parAux]

theorem parityStep_iterate (fuel x y : ℕ) (b : Bool) :
    (parityStep^[fuel] (x, y, b)).2.2 = xor b (parAux fuel x y) := by
  induction fuel generalizing x y b with
  | zero => simp [parAux]
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    change (parityStep^[f] (x / 2, y / 2,
      xor b (decide (x % 2 = 1 ∧ y % 2 = 1)))).2.2 = _
    rw [ih]
    by_cases hx : x = 0
    · subst x
      simp [parAux_zero_left]
    · simp [parAux, hx]

theorem par_computableInPolyTime {X : Type} {enc : X ↪ List Bool} {x y : X → ℕ}
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun s => par (x s) (y s)) enc encBool := by
  have hstate := iterate_of_bounded_growth hx (hx.prod (hy.prod (const false)))
    parityStep_computableInPolyTime (growth := 0) (by
      intro s
      simp only [parityStep, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_cons, List.length_nil, Nat.add_zero]
      have h₁ := Nat.div_le_self s.1 2
      have h₂ := Nat.div_le_self s.2.1 2
      omega)
  have h := ((snd encUnary encBool).comp (snd encUnary (encPair encUnary encBool))).comp hstate
  exact h.of_enc_eq fun a => by
    simp [Function.comp_def, parityStep_iterate, par]

end Hardness.BhangaleKhot.Poly
