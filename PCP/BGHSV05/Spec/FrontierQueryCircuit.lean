import PCP.BGHSV05.Spec.QueryCircuitComposition
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

/-! Compile shared verifier query circuits to Frontier's De Morgan circuits. -/

namespace PCP.BGHSV05

open Cslib.Circuits Cslib.Circuits.Boolean

namespace BoolCircuit

/-- A single De Morgan gate with its arguments supplied by the primary inputs. -/
def frontierGate (op : Op) : Cslib.Circuits.Circuit signature (signature.Arity op) 1 :=
  ⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩

@[simp] theorem frontierGate_eval (op : Op) (input : Fin (signature.Arity op) → Bool)
    (out : Fin 1) :
    (frontierGate op).eval interpretation input out = interpretation op input := rfl

/-- Interpret each source gate as one De Morgan gate. At a binding, pass the original
inputs and the bound wire to the body, so every use of the bound value shares that wire. -/
def toFrontier : {n : ℕ} → BoolCircuit n → Cslib.Circuits.Circuit signature n 1
  | _, .var i => Cslib.Circuits.Circuit.wiring signature (fun _ => i)
  | _, .const b => (frontierGate (.const b)).mapInputs Fin.elim0
  | _, .not a => (frontierGate .not).comp (toFrontier a)
  | _, .and a b => (frontierGate .and).comp ((toFrontier a).append (toFrontier b))
  | n, .letIn e b =>
    (toFrontier b).comp ((Cslib.Circuits.Circuit.id signature n).append (toFrontier e))

theorem toFrontier_size_le {n : ℕ} (c : BoolCircuit n) : c.toFrontier.size ≤ c.size := by
  induction c with
  | var i => simp [toFrontier, size]
  | const b => simp [toFrontier, size, frontierGate]
  | not a ih =>
    simpa [toFrontier, size, frontierGate] using Nat.succ_le_succ ih
  | and a b iha ihb =>
    simpa [toFrontier, size, frontierGate] using Nat.succ_le_succ (Nat.add_le_add iha ihb)
  | letIn e b ihe ihb =>
    simpa [toFrontier, size] using Nat.add_le_add ihe ihb

theorem toFrontier_eval {n : ℕ} (c : BoolCircuit n) (input : Fin n → Bool) :
    c.toFrontier.eval interpretation input 0 = c.eval input := by
  induction c with
  | var i => simp [toFrontier, eval]
  | const b => rfl
  | not a ih =>
    simpa [toFrontier, eval, interpretation] using congrArg Bool.not (ih input)
  | and a b iha ihb =>
    simp only [toFrontier, Cslib.Circuits.Circuit.eval_comp,
      Cslib.Circuits.Circuit.eval_append, frontierGate_eval,
      interpretation, eval]
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
      Fin.append_left, Fin.append_right, iha, ihb]
  | letIn e b ihe ihb =>
    simp only [toFrontier, Cslib.Circuits.Circuit.eval_comp,
      Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_wiring, eval]
    rw [Fin.append_right_eq_snoc, ihe]
    exact ihb _

open Turing.MultiTapeTM in
/-- A polynomial-time evaluator for a compiled verifier query circuit with padded input. -/
theorem computableInPolyTime_eval_bits {n : ℕ} (c : BoolCircuit n) :
    ComputableInPolyTime (fun bits : List Bool => c.eval (Cslib.BitString.ofList n bits))
      encBits encBool := by
  exact (computableInPolyTime_evalCircuit
    (c := fun _ : List Bool => ⟨n, c.toFrontier⟩)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id').of_enc_eq
      fun bits => congrArg encBool (c.toFrontier_eval (Cslib.BitString.ofList n bits)).symm

end BoolCircuit

namespace BinaryQueryCircuit

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {Alphabet : Type*} [Fintype Alphabet] {N k w : ℕ}

/-- The compiled circuit family in the order expected by the query target codec. -/
def frontierQueryCircuitAt (C : BinaryQueryCircuit Alphabet N k w) (i : ℕ) :
    Σ n, Cslib.Circuits.Circuit signature n 1 :=
  (List.ofFn (fun j => ⟨w, (C.bits j).toFrontier⟩)).getD i
    ⟨w, (C.bits 0).toFrontier⟩

theorem frontierQueryCircuitAt_fin (C : BinaryQueryCircuit Alphabet N k w) (i : Fin (w + 1)) :
    C.frontierQueryCircuitAt i.val = ⟨w, (C.bits i).toFrontier⟩ := by
  unfold frontierQueryCircuitAt
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

/-- Evaluate every output bit on the same padded input word. -/
def frontierQueryBits (C : BinaryQueryCircuit Alphabet N k w) (bits : List Bool) : List Bool :=
  (List.range (w + 1)).map fun j =>
    let c := C.frontierQueryCircuitAt j
    c.2.eval interpretation (Cslib.BitString.ofList c.1 bits) 0

theorem frontierQueryBits_computableInPolyTime (C : BinaryQueryCircuit Alphabet N k w) :
    ComputableInPolyTime C.frontierQueryBits encBits encBits := by
  have hcodes : ComputableInPolyTime
      (fun _ : List Bool × ℕ => List.ofFn (fun j => ⟨w, (C.bits j).toFrontier⟩))
      (encPair encBits encUnary) (encList (encCircuit 1)) := const _
  have hread : ComputableInPolyTime
      (fun x : List Bool × ℕ => C.frontierQueryCircuitAt x.2)
      (encPair encBits encUnary) (encCircuit 1) :=
    listGetDWithInput hcodes (snd encBits encUnary) ⟨w, (C.bits 0).toFrontier⟩
  exact mapToBitsWithInput (unary_range' (const (w + 1)))
    (computableInPolyTime_evalCircuit hread (fst encBits encUnary))

theorem frontierQueryBits_eq (C : BinaryQueryCircuit Alphabet N k w) (bits : List Bool) :
    C.frontierQueryBits bits =
      List.ofFn (fun j => (C.bits j).eval (Cslib.BitString.ofList w bits)) := by
  apply List.ext_getElem
  · simp [frontierQueryBits]
  · intro j hj _
    have hj' : j < w + 1 := by simpa [frontierQueryBits] using hj
    simp only [frontierQueryBits, List.getElem_map, List.getElem_ofFn]
    rw [List.getElem_range, frontierQueryCircuitAt_fin C ⟨j, hj'⟩]
    exact BoolCircuit.toFrontier_eval _ _

theorem frontierQueryBits_decode (C : BinaryQueryCircuit Alphabet N k w) (i : Fin k) :
    C.outputEncoding.decode (Cslib.BitString.ofList (w + 1)
      (C.frontierQueryBits (List.ofFn (C.inputEncoding.encode i)))) = C.eval i := by
  rw [frontierQueryBits_eq, Cslib.BitString.ofList_ofFn, Cslib.BitString.ofList_ofFn]
  rfl

theorem frontierQueryCircuit_size_le (C : BinaryQueryCircuit Alphabet N k w) :
    (∑ j : Fin (w + 1), (C.bits j).toFrontier.size) ≤ ∑ j : Fin (w + 1), (C.bits j).size :=
  Finset.sum_le_sum fun j _ => (C.bits j).toFrontier_size_le

end BinaryQueryCircuit

end PCP.BGHSV05
