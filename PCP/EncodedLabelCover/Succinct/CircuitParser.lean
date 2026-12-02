import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

namespace PCP.Succinct

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Write a gate count or wire reference as a terminated unary field. -/
def writeCircuitUnary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

theorem writeCircuitUnary_computableInPolyTime :
    ComputableInPolyTime writeCircuitUnary encUnary encBits :=
  bitsAppend (bitsReplicate true) (const [false])

/-- The length of the leading run, the terminator check, and the remaining bits. -/
def readCircuitUnary (bits : List Bool) : ℕ × (Bool × List Bool) :=
  let n := (bits.takeWhile id).length
  (n, decide (n < bits.length), bits.drop (n + 1))

theorem readCircuitUnary_computableInPolyTime :
    ComputableInPolyTime readCircuitUnary encBits (encPair encUnary (encPair encBool encBits)) := by
  have hprefix := length_bits.comp (listToBits.comp
    (takeWhileWithInput (pred := fun _ b => b) bitsToList (snd encBits encBool)))
  have hok := unary_lt' hprefix length_bits
  have hrest := bitsDropWithInput id' (unary_add' hprefix (const 1))
  exact (hprefix.prod (hok.prod hrest)).of_enc_eq (fun _ => rfl)

theorem readCircuitUnary_write (n : ℕ) (rest : List Bool) :
    readCircuitUnary (writeCircuitUnary n ++ rest) = (n,true,rest) := by
  have htake :
      ((List.replicate n true ++ false :: rest).takeWhile id).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [List.replicate_succ, List.cons_append, List.takeWhile_cons, id_eq, ite_true,
        List.length_cons] using congrArg (· + 1) ih
  have hdrop : (List.replicate n true ++ false :: rest).drop (n + 1) = rest := by
    clear htake
    induction n with
    | zero => rfl
    | succ n ih => simpa only [List.replicate_succ, List.cons_append, List.drop_succ_cons] using ih
  have hlt : n < (List.replicate n true ++ false :: rest).length := by simp
  rw [show writeCircuitUnary n ++ rest = List.replicate n true ++ false :: rest by
    simp [writeCircuitUnary, List.append_assoc]]
  simp only [readCircuitUnary, htake, hlt, decide_true, hdrop]

/-- Serialize an AND/OR gate with optional input negations. -/
def writeCircuitGate (isAnd neg₀ neg₁ : Bool) (a b : ℕ) : List Bool :=
  [isAnd, neg₀, neg₁] ++ writeCircuitUnary a ++ writeCircuitUnary b

/-- The two wire indices, the unconsumed stream, and a flag for a complete gate header
and both reference terminators. The three gate flags are the first bits of the input. -/
def readCircuitGate (bits : List Bool) : (ℕ × ℕ) × (List Bool × Bool) :=
  let a := readCircuitUnary (bits.drop 3)
  let b := readCircuitUnary a.2.2
  ((a.1, b.1), (b.2.2, decide (3 ≤ bits.length) && (a.2.1 && b.2.1)))

theorem readCircuitGate_computableInPolyTime :
    ComputableInPolyTime readCircuitGate encBits
      (encPair (encPair encUnary encUnary) (encPair encBits encBool)) := by
  have ha := readCircuitUnary_computableInPolyTime.comp (bitsDropWithInput id' (const 3))
  have hb := readCircuitUnary_computableInPolyTime.comp ha.snd'.snd'
  have hok := bool_and' (unary_le' (const 3) length_bits) (bool_and' ha.snd'.fst' hb.snd'.fst')
  exact ((ha.fst'.prod hb.fst').prod (hb.snd'.snd'.prod hok)).of_enc_eq (fun _ => rfl)

theorem readCircuitGate_write (isAnd neg₀ neg₁ : Bool) (a b : ℕ) (rest : List Bool) :
    readCircuitGate (writeCircuitGate isAnd neg₀ neg₁ a b ++ rest) = ((a,b),(rest,true)) := by
  unfold writeCircuitGate readCircuitGate
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero, readCircuitUnary_write, List.length_cons]
  have h : 3 ≤ (writeCircuitUnary a ++ (writeCircuitUnary b ++ rest)).length + 1 + 1 + 1 := by omega
  simp only [h, decide_true, Bool.and_self]

/-- Remaining gate bits, the wire values in order, and a flag that is cleared on failure. -/
abbrev CircuitScanState := (List Bool × List Bool) × Bool

def circuitScanStep (s : CircuitScanState) : CircuitScanState :=
  let bits := s.1.1
  let wires := s.1.2
  let p := readCircuitGate bits
  let a := (bits[1]?.getD false).xor (wires[p.1.1]?.getD false)
  let b := (bits[2]?.getD false).xor (wires[p.1.2]?.getD false)
  let output := if bits[0]?.getD false then a && b else a || b
  if s.2 && (p.2.2 && (decide (p.1.1 < wires.length) && decide (p.1.2 < wires.length))) then
    ((p.2.1, wires ++ [output]), true)
  else (s.1, false)

def circuitScanEncoding : CircuitScanState ↪ List Bool :=
  encPair (encPair encBits encBits) encBool

theorem circuitScanStep_write (isAnd neg₀ neg₁ : Bool) (a b : ℕ) (rest wires : List Bool)
    (ha : a < wires.length) (hb : b < wires.length) :
    let x := neg₀.xor wires[a]
    let y := neg₁.xor wires[b]
    circuitScanStep ((writeCircuitGate isAnd neg₀ neg₁ a b ++ rest,wires),true) =
      ((rest,wires ++ [if isAnd then x && y else x || y]),true) := by
  simp only [circuitScanStep, readCircuitGate_write, ha, hb, decide_true, Bool.and_self,
    ite_true, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some]
  rfl

theorem circuitScanStep_computableInPolyTime :
    ComputableInPolyTime circuitScanStep circuitScanEncoding circuitScanEncoding := by
  let enc := encPair encBits encBits
  have hpair := fst enc encBool
  have hbits := hpair.fst'
  have hwires := hpair.snd'
  have hp := readCircuitGate_computableInPolyTime.comp hbits
  have ha := hp.fst'.fst'
  have hb := hp.fst'.snd'
  have hw := length_bits.comp hwires
  have hvalid := bool_and' (snd enc encBool) (bool_and' hp.snd'.snd'
    (bool_and' (unary_lt' ha hw) (unary_lt' hb hw)))
  have flag (n : ℕ) := bitsGetDWithInput hbits (const n) false
  have value (n : ℕ) {i : CircuitScanState → ℕ}
      (hi : ComputableInPolyTime i circuitScanEncoding encUnary) :=
    bool_xor.comp ((flag n).prod (bitsGetDWithInput hwires hi false))
  have hv₀ := value 1 ha
  have hv₁ := value 2 hb
  have ho := ComputableInPolyTime.ite (flag 0) (bool_and' hv₀ hv₁) (bool_or.comp (hv₀.prod hv₁))
  have singleton : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    of_eq (fun _ => rfl)
  have hbit := singleton.comp ho
  have hnext := (hp.snd'.fst'.prod (bitsAppend hwires hbit)).prod (const (encOut := encBool) true)
  apply (ComputableInPolyTime.ite hvalid hnext (hpair.prod (const (encOut := encBool) false))).of_enc_eq
  exact fun _ => rfl

theorem circuitScanStep_growth (s : CircuitScanState) :
    (circuitScanEncoding (circuitScanStep s)).length ≤ (circuitScanEncoding s).length + 2 := by
  have htail (bits : List Bool) : (readCircuitUnary bits).2.2.length ≤ bits.length := by
    unfold readCircuitUnary
    rw [List.length_drop]
    exact Nat.sub_le _ _
  have hrest : (readCircuitGate s.1.1).2.1.length ≤ s.1.1.length :=
    (htail _).trans ((htail _).trans (by simp))
  dsimp only [circuitScanStep]
  split <;>
    simp only [circuitScanEncoding, length_encPair, encBits_apply, encBool_apply,
      List.length_cons, List.length_nil, List.length_append] <;> omega

section

attribute [local irreducible] circuitScanStep

theorem circuitScan_computableInPolyTime :
    ComputableInPolyTime
      (fun p : CircuitScanState × ℕ => (List.range p.2).foldl (fun s _ => circuitScanStep s) p.1)
      (encPair circuitScanEncoding encUnary) circuitScanEncoding := by
  have hstep := circuitScanStep_computableInPolyTime.comp
    ((snd encUnary circuitScanEncoding).comp (fst (encPair encUnary circuitScanEncoding) encUnary))
  exact foldlWith_of_bounded_growth (step := fun (_ : ℕ) s (_ : ℕ) => circuitScanStep s)
    (growth := fun _ => 2) (const (encOut := encUnary) 0)
    (unary_range' (snd circuitScanEncoding encUnary)) (fst circuitScanEncoding encUnary)
    hstep (const (encOut := encUnary) 2).polyBounded (fun _ s _ _ => circuitScanStep_growth s)

end

/-- Accept a positive-arity circuit only when its nonempty gate stream is consumed exactly. -/
def circuitBodyAccept (p : List Bool × List Bool) : Bool :=
  let header := readCircuitUnary p.1
  let out := (List.range header.1).foldl (fun s _ => circuitScanStep s)
    ((header.2.2, p.2), header.2.1)
  decide (0 < header.1) && (out.2 && (out.1.1.isEmpty &&
    out.1.2[p.2.length + header.1 - 1]?.getD false))

theorem circuitBodyAccept_computableInPolyTime :
    ComputableInPolyTime circuitBodyAccept (encPair encBits encBits) encBool := by
  have hinput := snd encBits encBits
  have h := readCircuitUnary_computableInPolyTime.comp (fst encBits encBits)
  have hinit := (h.snd'.snd'.prod hinput).prod h.snd'.fst'
  have hscan := circuitScan_computableInPolyTime.comp (hinit.prod h.fst')
  have hi := unary_sub' (unary_add' (length_bits.comp hinput) h.fst') (const 1)
  exact (bool_and' (unary_lt' (const 0) h.fst') (bool_and' hscan.snd'
    (bool_and' (bitsIsEmpty.comp hscan.fst'.fst')
      (bitsGetDWithInput hscan.fst'.snd' hi false)))).of_enc_eq (fun _ => rfl)


def circuitFamilyAccept (p : List Bool × List Bool) : Bool :=
  if p.2.isEmpty then decide (p.1 = [false, true])
  else p.1[0]?.getD false && circuitBodyAccept (p.1.drop 1, p.2)

theorem circuitFamilyAccept_computableInPolyTime :
    ComputableInPolyTime circuitFamilyAccept (encPair encBits encBits) encBool := by
  have hc := fst encBits encBits
  have hx := snd encBits encBits
  have hbody := circuitBodyAccept_computableInPolyTime.comp
    ((bitsDropWithInput hc (const 1)).prod hx)
  exact (ComputableInPolyTime.ite (bitsIsEmpty.comp hx) (decide_eq' hc (const [false, true]))
    (bool_and' (bitsGetDWithInput hc (const 0) false) hbody)).of_enc_eq (fun _ => rfl)

end PCP.Succinct
