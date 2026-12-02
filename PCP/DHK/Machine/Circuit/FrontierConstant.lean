import PCP.DHK.Machine.Circuit.PacketEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Polynomial-time evaluation of a fixed-width circuit constant. -/

namespace PCP.DHK.Encoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Convert a binary width to unary only up to the length of its input word. -/
theorem cappedBinaryNat_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => min x.1 x.2)
      (encPair encNat encUnary) encUnary := by
  let input := encPair encNat encUnary
  have hlen := snd encNat encUnary
  have htest : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => decide (x.2 < x.1.1))
      (encPair input encUnary) encBool :=
    binary_lt' (unary_to_binary.comp (snd input encUnary))
      ((fst encNat encUnary).comp (fst input encUnary))
  have h := countPWithInput (test := fun x k => decide (k < x.1)) (unary_range' hlen) htest
  apply h.of_enc_eq
  rintro ⟨width, n⟩
  apply congrArg encUnary
  change min width n = (List.range n).countP (fun k => decide (k < width))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ← ih]
    by_cases hn : n < width
    · rw [Nat.min_eq_right (by omega : n + 1 ≤ width),
        Nat.min_eq_right (by omega : n ≤ width)]
      simp [hn]
    · have hw : width ≤ n := by omega
      rw [Nat.min_eq_left (by omega : width ≤ n + 1), Nat.min_eq_left hw]
      simp [hn]

theorem cappedCircuitWidth_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => min x.1 x.2.length)
      (encPair encNat encBits) encUnary :=
  cappedBinaryNat_computableInPolyTime.comp
    ((fst encNat encBits).prod (length_bits.comp (snd encNat encBits)))

def evalCircuitConstant (p width : ℕ) (bits : List Bool) : Option (ℕ × List Bool) :=
  if width ≤ bits.length then
    some (Cslib.BitString.binaryValue (bits.take width) % p, bits.drop width)
  else none

theorem evalAlgCircuitAux_constant {fuel p width n : ℕ} {env : Fin n → ℕ}
    {bits rest : List Bool} (h : PCP.HPS.QuadEq.readUnary bits = some (1, rest)) :
    evalAlgCircuitAux (fuel + 1) p width n env bits = evalCircuitConstant p width rest := by
  simp [evalAlgCircuitAux, evalCircuitConstant, h, bind]

theorem evalCircuitConstant_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => evalCircuitConstant x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encNat encBits)) (encOption (encPair encNat encBits)) := by
  let tail := encPair encNat encBits
  have hp := fst encNat tail
  have ht := snd encNat tail
  have hw := ht.fst'
  have hb := ht.snd'
  have hcut := cappedCircuitWidth_computableInPolyTime.comp ht
  have hvalid := binary_le' hw (unary_to_binary.comp (length_bits.comp hb))
  have hval := bitsBinaryValue.comp (bitsTakeWithInput hb hcut)
  have hrest := ComputableInDegree.bitsDrop.computableInPolyTime.comp (hb.prod hcut)
  apply (ite' hvalid ((optionSome _).comp ((binary_mod' hval hp).prod hrest)) (const none)).of_enc_eq
  intro x
  by_cases h : x.2.1 ≤ x.2.2.length
  · simp [evalCircuitConstant, h, Function.comp_apply]
  · simp [evalCircuitConstant, h, Function.comp_apply]

end PCP.DHK.Encoding
