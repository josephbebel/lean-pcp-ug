import PCP.HarshaSudan.Encoded.FrontierTableRead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace PCP.HarshaSudan

/-- The per-prover table in answer order, with enumeration bounded by the full tape. -/
def frontierComposedARow (prover : ℕ) (tape : List Bool) (r a : ℕ) : List Bool :=
  (List.range (min tape.length (2 ^ a))).map fun j =>
    frontierComposedFsBit (tape.drop r) ((List.range a).map (Nat.testBit j)) prover

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedARow_computableInPolyTime (prover : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => frontierComposedARow prover x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary))
      encBits := by
  let rest := Turing.MultiTapeTM.encPair encUnary encUnary
  let input := Turing.MultiTapeTM.encPair encBits rest
  let rowInput := Turing.MultiTapeTM.encPair input encUnary
  have ht := fst encBits rest
  have hr := snd encBits rest
  have hc := binary_min_unary' (length_bits.comp ht) (binary_two_pow.comp hr.snd')
  have hx := fst input encUnary
  have hj := snd input encUnary
  have hinner := bitsDropWithInput ht hr.fst'
  have hbit := unary_testBit' (hj.comp (fst rowInput encUnary)) (snd rowInput encUnary)
  have hword := mapToBitsWithInput (f := fun x i => x.2.testBit i)
    (range.comp (hr.snd'.comp hx)) hbit
  simpa only [frontierComposedARow, Function.comp_def] using
    mapToBitsWithInput (range.comp hc) (frontierComposedFsBit_computableInPolyTime.comp
      ((hinner.comp hx).prod (hword.prod (const prover))))

/-- Normalize an A row so that its first entry is false, retaining the flip bit. -/
def frontierFoldARow (bits : List Bool) : List Bool × Bool :=
  let flip := bits.getD 0 false
  (bits.map (fun b => Bool.xor b flip), flip)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierFoldARow_computableInPolyTime :
    ComputableInPolyTime frontierFoldARow encBits (Turing.MultiTapeTM.encPair encBits encBool) := by
  have hf := bitsGetDWithInput (id' (encIn := encBits)) (const 0) false
  have hrow := mapToBitsWithInput (f := fun bits b => Bool.xor b (bits.getD 0 false))
    bitsToList (by
      have h := bool_xor.comp ((snd encBits encBool).prod (hf.comp (fst encBits encBool)))
      simpa only [Function.comp_def] using h)
  unfold frontierFoldARow
  simpa only [Function.comp_def] using hrow.prod hf

end PCP.HarshaSudan
