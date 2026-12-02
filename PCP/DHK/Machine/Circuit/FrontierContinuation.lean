import PCP.DHK.Machine.Circuit.Continuation
import PCP.DHK.Machine.Circuit.FrontierVariable

/-! Return transitions for a Frontier circuit evaluator with an explicit stack. -/

namespace PCP.DHK.Encoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A frame tag and its natural-number payload. -/
abbrev CircuitFrame := ℕ × ℕ

/-- The next mode, stack, environment and current value. A true mode evaluates the next node. -/
abbrev CircuitReturn := Bool × List CircuitFrame × List ℕ × ℕ

def circuitReturnStep (p : ℕ) (frame : CircuitFrame) (stack : List CircuitFrame)
    (env : List ℕ) (value : ℕ) : Option CircuitReturn :=
  match frame.1 with
  | 1 => some (true, (3, value) :: stack, env, 0)
  | 2 => some (true, (4, value) :: stack, env, 0)
  | 3 => some (false, stack, env, (frame.2 + value) % p)
  | 4 => some (false, stack, env, (frame.2 * value) % p)
  | 5 => some (false, stack, env.take frame.2, value)
  | 6 => some (true, (5, env.length) :: stack, env ++ [value], 0)
  | _ => none

/-- Interpret the step without executing the remaining circuit. -/
def circuitReturnMeaning (p width : ℕ) (bits : List Bool)
    (state : CircuitReturn) : Option (ℕ × List Bool) :=
  let (enter, stack, env, value) := state
  if enter then
    (evalAlgCircuit p width env.length (fun i => env[i.val]) bits).bind fun q =>
      evalCircuitContinuation p width stack env q.1 q.2
  else
    evalCircuitContinuation p width stack env value bits

theorem circuitReturnStep_sound (p width : ℕ) (frame : CircuitFrame) (stack : List CircuitFrame)
    (env : List ℕ) (value : ℕ) (bits : List Bool) :
    (circuitReturnStep p frame stack env value).bind (circuitReturnMeaning p width bits) =
      evalCircuitContinuation p width (frame :: stack) env value bits := by
  obtain ⟨tag, payload⟩ := frame
  rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
  all_goals simp [circuitReturnStep, circuitReturnMeaning, evalCircuitContinuation, bind]

theorem circuitReturn_add_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) % x.1)
      (encPair encNat (encPair encNat encNat)) encNat := by
  have h := snd encNat (encPair encNat encNat)
  exact binary_mod' (binary_add' h.fst' h.snd') (fst encNat (encPair encNat encNat))

theorem circuitReturn_mul_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.2.1 * x.2.2) % x.1)
      (encPair encNat (encPair encNat encNat)) encNat := by
  let pair := encPair encNat encNat
  exact binary_mod' (binary_mul.comp (snd encNat pair)) (fst encNat pair)

abbrev encCircuitFrame : CircuitFrame ↪ List Bool :=
  encPair encUnary encNat

abbrev encCircuitReturn : CircuitReturn ↪ List Bool :=
  encPair encBool (encPair (encList encCircuitFrame) (encPair (encList encNat) encNat))

abbrev CircuitReturnInput := ℕ × CircuitFrame × List CircuitFrame × List ℕ × ℕ

abbrev encCircuitReturnInput : CircuitReturnInput ↪ List Bool :=
  encPair encNat (encPair encCircuitFrame
    (encPair (encList encCircuitFrame) (encPair (encList encNat) encNat)))

theorem circuitReturnStep_computableInPolyTime :
    ComputableInPolyTime
      (fun x : CircuitReturnInput => circuitReturnStep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encCircuitReturnInput (encOption encCircuitReturn) := by
  let stack := encList encCircuitFrame
  let env := encList encNat
  let data := encPair stack (encPair env encNat)
  let tail := encPair encCircuitFrame data
  have hp := fst encNat tail
  have htail := snd encNat tail
  have htag := htail.fst'.fst'
  have hpayload := htail.fst'.snd'
  have hs := htail.snd'.fst'
  have he := htail.snd'.snd'.fst'
  have hv := htail.snd'.snd'.snd'
  have make (mode : Bool)
      {s : CircuitReturnInput → List CircuitFrame} {e : CircuitReturnInput → List ℕ}
      {v : CircuitReturnInput → ℕ}
      (hs' : ComputableInPolyTime s encCircuitReturnInput stack)
      (he' : ComputableInPolyTime e encCircuitReturnInput env)
      (hv' : ComputableInPolyTime v encCircuitReturnInput encNat) :=
    (optionSome encCircuitReturn).comp ((const mode).prod (hs'.prod (he'.prod hv')))
  have push (tag : ℕ) {v : CircuitReturnInput → ℕ}
      (hv' : ComputableInPolyTime v encCircuitReturnInput encNat) :=
    (cons encCircuitFrame).comp (((const tag).prod hv').prod hs)
  have harith := hp.prod (hpayload.prod hv)
  have hent := (listAppend encNat).comp
    (he.prod ((cons encNat).comp (hv.prod (const []))))
  have hlen := (length encNat).comp he
  have hrestore := listTakeWithInput he (cappedBinaryNat_computableInPolyTime.comp
    (hpayload.prod hlen))
  have choose (tag : ℕ) := unary_eq' htag (const tag)
  apply (ite' (choose 1) (make true (push 3 hv) he (const 0))
    (ite' (choose 2) (make true (push 4 hv) he (const 0))
      (ite' (choose 3) (make false hs he (circuitReturn_add_computableInPolyTime.comp harith))
        (ite' (choose 4) (make false hs he (circuitReturn_mul_computableInPolyTime.comp harith))
          (ite' (choose 5) (make false hs hrestore hv)
            (ite' (choose 6) (make true (push 5 (unary_to_binary.comp hlen)) hent (const 0))
              (const none))))))).of_enc_eq
  rintro ⟨p, ⟨tag, payload⟩, frames, environment, value⟩
  rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
  all_goals simp [circuitReturnStep, Function.comp_apply, ← List.take_take]

end PCP.DHK.Encoding
