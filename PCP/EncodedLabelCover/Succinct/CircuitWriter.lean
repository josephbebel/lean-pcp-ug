import PCP.EncodedLabelCover.Succinct.CircuitParser
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Encoding.Layer

namespace PCP.Succinct

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Write one Frontier gate in the succinct format, which represents negation on wires. -/
def writeFrontierGate (cap : ℕ) (g : Op × List ℕ) : List Bool :=
  let a := min cap (g.2.getD 0 0)
  let b := min cap (g.2.getD 1 0)
  match g.1 with
  | .const bit => writeCircuitGate (!bit) false true 0 0
  | .not => writeCircuitGate true true true a a
  | .and => writeCircuitGate true false false a b
  | .or => writeCircuitGate false false false a b

theorem writeFrontierGate_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × (Op × List ℕ) => writeFrontierGate p.1 p.2)
      (encPair encUnary encGate) encBits := by
  have hcap := fst encUnary encGate
  have hgate := snd encUnary encGate
  have hop := hgate.fst'
  have href (i : ℕ) := writeCircuitUnary_computableInPolyTime.comp
    (binary_min_unary' hcap (listGetDWithInput hgate.snd' (const i) 0))
  have hand := bitsAppend (const [true,false,false]) (bitsAppend (href 0) (href 1))
  have hor := bitsAppend (const [false,false,false]) (bitsAppend (href 0) (href 1))
  have hnot := bitsAppend (const [true,true,true]) (bitsAppend (href 0) (href 0))
  have h := ComputableInPolyTime.ite (decide_eq' hop (const (.const false)))
    (const (writeCircuitGate true false true 0 0))
    (ComputableInPolyTime.ite (decide_eq' hop (const (.const true)))
      (const (writeCircuitGate false false true 0 0))
      (ComputableInPolyTime.ite (decide_eq' hop (const .not)) hnot
        (ComputableInPolyTime.ite (decide_eq' hop (const .and)) hand hor)))
  apply h.of_enc_eq
  rintro ⟨cap, op, args⟩
  cases op with
  | const bit => cases bit <;> rfl
  | not | and | or => simp [writeFrontierGate, writeCircuitGate]

theorem circuitScanStep_writeFrontierGate (cap : ℕ) (g : Op × List ℕ)
    (rest wires : List Bool) (hpos : 0 < wires.length) (hcap : wires.length ≤ cap)
    (harity : g.2.length = signature.Arity g.1)
    (hargs : ∀ i ∈ g.2, i < wires.length) :
    circuitScanStep ((writeFrontierGate cap g ++ rest,wires),true) =
      ((rest,evalCodeStep interpretation false (wires,g)),true) := by
  rcases g with ⟨op, args⟩
  cases op with
  | const bit =>
    cases bit <;> simp [writeFrontierGate, circuitScanStep_write _ _ _ _ _ _ _ hpos hpos,
      evalCodeStep, interpretation]
  | not =>
    have h : args.length = 1 := harity
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    have ha : a < wires.length := hargs a (by simp)
    simp [writeFrontierGate, Nat.min_eq_right (ha.le.trans hcap),
      circuitScanStep_write _ _ _ _ _ _ _ ha ha, evalCodeStep, interpretation,
      List.getD, List.getElem?_eq_getElem ha]
  | and | or =>
    have h : args.length = 2 := harity
    match args with
    | [a,b] =>
      have ha : a < wires.length := hargs a (by simp)
      have hb : b < wires.length := hargs b (by simp)
      simp [writeFrontierGate, Nat.min_eq_right (ha.le.trans hcap),
        Nat.min_eq_right (hb.le.trans hcap), circuitScanStep_write _ _ _ _ _ _ _ ha hb,
        evalCodeStep, interpretation, List.getD, List.getElem?_eq_getElem ha,
        List.getElem?_eq_getElem hb]
    | [] | [_] | _ :: _ :: _ :: _ => simp at h

/-- Serialize an ordered Frontier program and append a gate copying its first output wire. -/
def writeFrontierCircuit (p : ℕ × (List (Op × List ℕ) × List ℕ)) : List Bool :=
  let cap := p.1 + p.2.1.length
  let output := min cap (p.2.2.getD 0 0)
  writeCircuitUnary (p.2.1.length + 1) ++
    (p.2.1.flatMap (writeFrontierGate cap) ++ writeCircuitGate true false false output output)

section

attribute [local irreducible] writeFrontierGate

theorem writeFrontierCircuit_computableInPolyTime :
    ComputableInPolyTime writeFrontierCircuit (encPair encUnary encCode) encBits := by
  let input := encPair encUnary encCode
  have hgates := (snd encUnary encCode).fst'
  have houtputs := (snd encUnary encCode).snd'
  have hlen := (length_list encGate).comp hgates
  have hcap := unary_add' (fst encUnary encCode) hlen
  have hheader := writeCircuitUnary_computableInPolyTime.comp (unary_add' hlen (const 1))
  have hbody := flatMapToBitsWithInput
    (f := fun (p : ℕ × (List (Op × List ℕ) × List ℕ)) g =>
      writeFrontierGate (p.1 + p.2.1.length) g) hgates
    (writeFrontierGate_computableInPolyTime.comp
      ((hcap.comp (fst input encGate)).prod (snd input encGate)))
  have ho := writeCircuitUnary_computableInPolyTime.comp
    (binary_min_unary' hcap (listGetDWithInput houtputs (const 0) 0))
  have hlast := bitsAppend (const [true,false,false]) (bitsAppend ho ho)
  apply (bitsAppend hheader (bitsAppend hbody hlast)).of_enc_eq
  intro p
  simp only [writeFrontierCircuit, writeCircuitGate, Function.comp_def, List.append_assoc]

end

/-- Write a tagged positive-arity circuit from the family indexed by the width word's length. -/
def writeFrontierCircuitFamily (circuits : (n : ℕ) → Circuit signature n 1)
    (width : List Bool) : List Bool :=
  true :: writeFrontierCircuit (width.length, (circuits width.length).code)

theorem circuitScan_writeFrontierGates {n k : ℕ} (gates : List (Op × List ℕ))
    (hcode : Program.IsCodeFrom signature n k gates) (hn : 0 < n)
    (cap : ℕ) (hcap : n + k + gates.length ≤ cap) (rest wires : List Bool)
    (hwires : wires.length = n + k) :
    (List.range gates.length).foldl (fun s _ => circuitScanStep s)
      ((gates.flatMap (writeFrontierGate cap) ++ rest,wires),true) =
      ((rest,evalCode interpretation false wires gates),true) := by
  induction gates generalizing k wires with
  | nil => rfl
  | cons g gates ih =>
    obtain ⟨⟨harity,hargs⟩,htail⟩ := hcode
    simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      List.flatMap_cons, List.append_assoc]
    rw [circuitScanStep_writeFrontierGate cap g _ wires
      (by omega) (by simp only [List.length_cons] at hcap; omega) harity
      (fun i hi => by rw [hwires]; exact hargs i hi)]
    exact ih htail (by simp only [List.length_cons] at hcap; omega) _
      (by simp [evalCodeStep, hwires, Nat.add_assoc])

theorem writeFrontierCircuitFamily_computableInPolyTime
    (circuits : (n : ℕ) → Circuit signature n 1)
    (h : ComputableInPolyTime (fun n => (circuits n).code) encUnary encCode) :
    ComputableInPolyTime (writeFrontierCircuitFamily circuits) encBits encBits :=
  bitsAppend (const [true]) (writeFrontierCircuit_computableInPolyTime.comp
    (length_bits.prod (h.comp length_bits)))

theorem writeFrontierCircuitFamily_eval (circuits : (n : ℕ) → Circuit signature n 1)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    circuitFamilyAccept (writeFrontierCircuitFamily circuits (List.replicate n true), List.ofFn x) =
      (circuits n).eval interpretation x 0 := by
  let c := circuits n
  let cap := n + c.code.1.length
  let values := evalCode interpretation false (List.ofFn x) c.code.1
  let output := (c.outputs 0).toNat
  have hlen : values.length = cap := by simp [values,cap]
  have hout : output < values.length := hlen ▸ c.toNat_outputs_lt 0
  have hget : c.code.2.getD 0 0 = output := by simp [Circuit.code,output]
  let copy := writeCircuitGate true false false output output
  have hscan := circuitScan_writeFrontierGates c.code.1 c.isCodeFrom_code hn cap
    (by simp [cap]) copy (List.ofFn x) (by simp)
  have hlast := circuitScanStep_write true false false output output [] values hout hout
  have hnonempty : (List.ofFn x).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (by intro h; have := congrArg List.length h; simp at this; omega)
  suffices circuitBodyAccept (writeFrontierCircuit (n,c.code), List.ofFn x) =
      c.eval interpretation x 0 by
    have hwidth : writeFrontierCircuitFamily circuits (List.replicate n true) =
        true :: writeFrontierCircuit (n,c.code) := by
      unfold writeFrontierCircuitFamily
      rw [List.length_replicate]
    simpa only [circuitFamilyAccept, hnonempty, Bool.false_eq_true, ite_false,
      hwidth, List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero, Option.getD_some,
      Bool.true_and, c] using this
  rw [c.eval_eq_getD interpretation false x 0]
  have hcopy : min cap (c.code.2.getD 0 0) = output := by
    rw [hget, Nat.min_eq_right (hout.le.trans_eq hlen)]
  dsimp only [cap] at hcopy hscan
  dsimp only [copy] at hscan
  simp only [circuitBodyAccept, writeFrontierCircuit, hcopy, readCircuitUnary_write,
    List.range_succ, List.foldl_append, hscan, List.foldl_cons, List.foldl_nil]
  simp only [List.append_nil] at hlast
  rw [hlast]
  simp only [Bool.false_xor, Bool.and_self, ite_true, List.isEmpty_nil, List.length_ofFn,
    Nat.zero_lt_succ, decide_true, Bool.true_and]
  have hi : n + (c.code.1.length + 1) - 1 = values.length := by
    rw [hlen]
    dsimp only [cap]
    omega
  rw [hi]
  change (values ++ [values[output]])[values.length]?.getD false = values.getD output false
  simp [List.getElem?_eq_getElem hout]

end PCP.Succinct
