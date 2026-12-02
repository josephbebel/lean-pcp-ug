import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace PCP.HarshaSudan.HSVanishingProduct

open PCP.HarshaSudan.BinaryPolynomial

/-- Multiply the distance factors for all grid nodes other than the indicated index. -/
def frontierHSGridProduct (lower y : List Bool) (size skip : ℕ) : List Bool :=
  (List.range size).foldl (fun acc i =>
    let node := (Cslib.BitString.lowBits lower.length i).reverse
    let factor := if i = skip then [true] else Cslib.AffineDisperser.Li.polyAdd y node
    frontierGraphModularMul lower acc factor) [true]

open Turing.MultiTapeTM in
abbrev frontierHSGridProductEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary encUnary)

attribute [local irreducible] frontierGraphModularMul frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSGridProduct_computableInPolyTime :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ =>
      frontierHSGridProduct x.1.1 x.1.2 x.2.1 x.2.2) frontierHSGridProductEncoding encBits := by
  let input := frontierHSGridProductEncoding
  let state := Turing.MultiTapeTM.encPair input encBits
  have hp := fst state encUnary
  have hi := snd state encUnary
  have hl := hp.fst'.fst'.fst'
  have hy := hp.fst'.fst'.snd'
  have hn := bitsReverse.comp (bitsLow (length_bits.comp hl) (unary_to_binary.comp hi))
  have ha := frontierPolyAdd_computableInPolyTime.comp (hy.prod hn)
  have hf := ComputableInPolyTime.ite (unary_eq' hi hp.fst'.snd'.snd') (const [true]) ha
  have h := frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hp.snd'.prod hf))
  have ho := length_bits.comp (id' (encIn := input)).fst'.fst'
  unfold frontierHSGridProduct
  refine foldlWith_of_bounded_growth (id' (encIn := input))
    (range.comp (id' (encIn := input)).snd'.fst') (const (encOut := encBits) [true])
    (by simpa only [Function.comp_def, decide_eq_true_eq] using h) ho.polyBounded_length ?_
  intro p acc i _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  unfold frontierGraphModularMul
  exact (frontierRemainder_length_le p.1.1 _).trans (Nat.le_add_left _ _)

/-- Evaluate the vanishing product at the sampled tuple. -/
def frontierHSVanishing (r : ℕ) (lower tape : List Bool) (size : ℕ) : List Bool :=
  (List.range r).foldl (fun acc i =>
    frontierGraphModularMul lower acc
      (frontierHSGridProduct lower (frontierFieldSlot lower.length tape i) size size)) [true]

attribute [local irreducible] frontierHSGridProduct

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSVanishing_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool × ℕ =>
      frontierHSVanishing r x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary))
      encBits := by
  let input := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary)
  let state := Turing.MultiTapeTM.encPair input encBits
  have hp := fst state encUnary
  have hi := snd state encUnary
  have hl := hp.fst'.fst'
  have hn := hp.fst'.snd'.snd'
  have hy := frontierFieldSlot_computableInPolyTime.comp
    ((length_bits.comp hl).prod (hp.fst'.snd'.fst'.prod hi))
  have hf := frontierHSGridProduct_computableInPolyTime.comp ((hl.prod hy).prod (hn.prod hn))
  have h := frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hp.snd'.prod hf))
  have ho := length_bits.comp (id' (encIn := input)).fst'
  unfold frontierHSVanishing
  refine foldlWith_of_bounded_growth (id' (encIn := input))
    (const (encOut := encList encUnary) (List.range r)) (const (encOut := encBits) [true])
    (by simpa only [Function.comp_def] using h) ho.polyBounded_length ?_
  intro p acc i _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  unfold frontierGraphModularMul
  exact (frontierRemainder_length_le p.1 _).trans (Nat.le_add_left _ _)

end PCP.HarshaSudan.HSVanishingProduct
