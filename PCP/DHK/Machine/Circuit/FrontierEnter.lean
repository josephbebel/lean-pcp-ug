import PCP.DHK.Machine.Circuit.FrontierContinuation
import PCP.DHK.Machine.CircuitLoop.BinarySemantics
import PCP.DHK.Machine.CircuitLoop.LetSemantics

/-! Entry transitions for the Frontier circuit evaluator. -/

namespace PCP.DHK.Encoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open PCP.HPS.QuadEq (readUnary readUnary_computableInPolyTime)

abbrev CircuitPosition := CircuitReturn × List Bool

abbrev encCircuitPosition : CircuitPosition ↪ List Bool :=
  encPair encCircuitReturn encBits

abbrev CircuitEnterInput := ℕ × ℕ × List CircuitFrame × List ℕ × ℕ × List Bool

abbrev encCircuitEnterInput : CircuitEnterInput ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encList encCircuitFrame)
    (encPair (encList encNat) (encPair encUnary encBits))))

/-- Interpret a decoded node tag and advance to its first child or return its leaf value. -/
def circuitEnterTagged (x : CircuitEnterInput) : Option CircuitPosition :=
  let (p, width, stack, env, tag, bits) := x
  let result := fun q : ℕ × List Bool => ((false, stack, env, q.1), q.2)
  let descend := fun frame : ℕ => some ((true, (frame, 0) :: stack, env, 0), bits)
  match tag with
  | 0 => (evalCircuitVariable p env bits).map result
  | 1 => (evalCircuitConstant p width bits).map result
  | 2 => descend 1
  | 3 => descend 2
  | 4 => descend 6
  | _ => none

theorem circuitEnterTagged_computableInPolyTime :
    ComputableInPolyTime circuitEnterTagged encCircuitEnterInput (encOption encCircuitPosition) := by
  let stack := encList encCircuitFrame
  let env := encList encNat
  let rest := encPair env (encPair encUnary encBits)
  let tail := encPair encNat (encPair stack rest)
  have hp := fst encNat tail
  have ht := snd encNat tail
  have hw := ht.fst'
  have hs := ht.snd'.fst'
  have he := ht.snd'.snd'.fst'
  have htag := ht.snd'.snd'.snd'.fst'
  have hb := ht.snd'.snd'.snd'.snd'
  let value := encPair encNat encBits
  have hx := fst encCircuitEnterInput value
  have hq := snd encCircuitEnterInput value
  have hresult : ComputableInPolyTime
      (fun q : CircuitEnterInput × (ℕ × List Bool) =>
        ((false, q.1.2.2.1, q.1.2.2.2.1, q.2.1), q.2.2))
      (encPair encCircuitEnterInput value) encCircuitPosition :=
    ((const false).prod ((hs.comp hx).prod ((he.comp hx).prod hq.fst'))).prod hq.snd'
  have leaf {f : CircuitEnterInput → Option (ℕ × List Bool)}
      (hf : ComputableInPolyTime f encCircuitEnterInput (encOption value)) :=
    optionMapWithInput (f := fun x q => ((false, x.2.2.1, x.2.2.2.1, q.1), q.2)) hf hresult
  have descend (tag : ℕ) :=
    (optionSome encCircuitPosition).comp
      (((const true).prod (((cons encCircuitFrame).comp ((const (tag, 0)).prod hs)).prod
        (he.prod (const 0)))).prod hb)
  have hv := leaf (evalCircuitVariable_computableInPolyTime.comp (hp.prod (he.prod hb)))
  have hc := leaf (evalCircuitConstant_computableInPolyTime.comp (hp.prod (hw.prod hb)))
  have choose (tag : ℕ) := unary_eq' htag (const tag)
  apply (ite' (choose 0) hv (ite' (choose 1) hc
    (ite' (choose 2) (descend 1) (ite' (choose 3) (descend 2)
      (ite' (choose 4) (descend 6) (const none)))))).of_enc_eq
  rintro ⟨p, width, frames, environment, tag, bits⟩
  rcases tag with _ | _ | _ | _ | _ | tag
  all_goals simp [circuitEnterTagged, Function.comp_apply]

abbrev CircuitNodeInput := ℕ × ℕ × List CircuitFrame × List ℕ × List Bool

abbrev encCircuitNodeInput : CircuitNodeInput ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encList encCircuitFrame)
    (encPair (encList encNat) encBits)))

def circuitEnterStep (x : CircuitNodeInput) : Option CircuitPosition :=
  (readUnary x.2.2.2.2).bind fun q =>
    circuitEnterTagged (x.1, x.2.1, x.2.2.1, x.2.2.2.1, q)

theorem circuitEnterStep_computableInPolyTime :
    ComputableInPolyTime circuitEnterStep encCircuitNodeInput (encOption encCircuitPosition) := by
  let env := encList encNat
  let frames := encList encCircuitFrame
  let tail := encPair encNat (encPair frames (encPair env encBits))
  let tag := encPair encUnary encBits
  have hx := fst encCircuitNodeInput tag
  have hdecode := readUnary_computableInPolyTime.comp (snd encNat tail).snd'.snd'.snd'
  have hrest := (snd encNat tail).comp hx
  have hpack : ComputableInPolyTime (fun q : CircuitNodeInput × (ℕ × List Bool) =>
      (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.2))
      (encPair encCircuitNodeInput tag) encCircuitEnterInput :=
    ((fst encNat tail).comp hx).prod (hrest.fst'.prod
      (hrest.snd'.fst'.prod (hrest.snd'.snd'.fst'.prod (snd encCircuitNodeInput tag))))
  have h := hdecode.optionElimWithInput (body := fun x q =>
    circuitEnterTagged (x.1, x.2.1, x.2.2.1, x.2.2.2.1, q)) (const none)
    (circuitEnterTagged_computableInPolyTime.comp hpack)
  apply h.of_enc_eq
  intro x
  cases hd : readUnary x.2.2.2.2 <;> simp [circuitEnterStep, Function.comp_apply, hd]

theorem circuitEnterStep_sound (p width : ℕ) (stack : List CircuitFrame) (env : List ℕ)
    (bits : List Bool) (hp : p ≠ 0) :
    (circuitEnterStep (p, width, stack, env, bits)).bind
      (fun pos => circuitReturnMeaning p width pos.2 pos.1) =
    (evalAlgCircuit p width env.length (fun i => env[i.val]) bits).bind
      (fun q => evalCircuitContinuation p width stack env q.1 q.2) := by
  cases h : readUnary bits with
  | none =>
    simp [circuitEnterStep, evalAlgCircuit, evalAlgCircuitAux, hp, h, bind]
  | some header =>
    obtain ⟨tag, rest⟩ := header
    have he := (PCP.HPS.QuadEq.readUnary_eq_some_iff _ _ _).mp h
    simp only [circuitEnterStep, h, Option.bind_some]
    rcases tag with _ | _ | _ | _ | _ | tag
    · rw [evalAlgCircuit, ite_eq_right hp, evalAlgCircuitAux_variable h]
      cases hv : evalCircuitVariable p env rest <;>
        simp [circuitEnterTagged, circuitReturnMeaning, hv]
    · rw [evalAlgCircuit, ite_eq_right hp, evalAlgCircuitAux_constant h]
      cases hv : evalCircuitConstant p width rest <;>
        simp [circuitEnterTagged, circuitReturnMeaning, hv]
    · rw [he, evalCircuitContinuation_binaryPrefix p width 2 0 stack env rest hp (Or.inl rfl)]
      rfl
    · rw [he, evalCircuitContinuation_binaryPrefix p width 3 0 stack env rest hp (Or.inr rfl)]
      rfl
    · rw [he, evalCircuitContinuation_letPrefix p width 0 stack env rest hp]
      rfl
    · simp [circuitEnterTagged, evalAlgCircuit, evalAlgCircuitAux, h, hp, bind]

end PCP.DHK.Encoding
