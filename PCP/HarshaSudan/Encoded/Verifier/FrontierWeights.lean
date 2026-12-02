import PCP.HarshaSudan.Encoded.Verifier.FrontierVanishing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace PCP.HarshaSudan.HSArbitraryGridProduct

open PCP.HarshaSudan.BinaryPolynomial

/-- A Lagrange basis value on the coefficient-ordered grid. -/
def frontierHSGridLagrange (lower y : List Bool) (size index : ℕ) : List Bool :=
  let node := (Cslib.BitString.lowBits lower.length (index % size)).reverse
  let numerator := HSVanishingProduct.frontierHSGridProduct lower y size index
  let denominator := HSVanishingProduct.frontierHSGridProduct lower node size index
  frontierGraphModularMul lower numerator (frontierModularInverse lower denominator)

attribute [local irreducible] HSVanishingProduct.frontierHSGridProduct
  frontierGraphModularMul frontierModularInverse

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSGridLagrange_computableInPolyTime :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ =>
      frontierHSGridLagrange x.1.1 x.1.2 x.2.1 x.2.2)
      HSVanishingProduct.frontierHSGridProductEncoding encBits := by
  let input := HSVanishingProduct.frontierHSGridProductEncoding
  have hx := id' (encIn := input)
  have hl := hx.fst'.fst'
  have hn := bitsReverse.comp (bitsLow (length_bits.comp hl)
    (unary_to_binary.comp (unary_mod' hx.snd'.snd' hx.snd'.fst')))
  have hnum := HSVanishingProduct.frontierHSGridProduct_computableInPolyTime
  have hden := hnum.comp ((hl.prod hn).prod hx.snd')
  have hinv := frontierModularInverse_computableInPolyTime.comp (hl.prod hden)
  unfold frontierHSGridLagrange
  simpa only [Function.comp_def] using
    frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hnum.prod hinv))

/-- Tensor interpolation weight for a prefix of the sampled coordinates. -/
def frontierHSTensorWeight (lower tape : List Bool) (size rank : ℕ) : ℕ → List Bool
  | 0 => [true]
  | i + 1 => frontierGraphModularMul lower (frontierHSTensorWeight lower tape size rank i)
      (frontierHSGridLagrange lower (frontierFieldSlot lower.length tape i)
        size (rank / size ^ i % size))

attribute [local irreducible] frontierHSGridLagrange frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSTensorWeight_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ × ℕ =>
      frontierHSTensorWeight x.1.1 x.1.2 x.2.1 x.2.2 r)
      HSVanishingProduct.frontierHSGridProductEncoding encBits := by
  let input := HSVanishingProduct.frontierHSGridProductEncoding
  have hx := id' (encIn := input)
  have hl := hx.fst'.fst'
  have hw := length_bits.comp hl
  have ht := hx.fst'.snd'
  have hs := hx.snd'.fst'
  have hr := hx.snd'.snd'
  induction r with
  | zero => exact const [true]
  | succ i ih =>
    have hy := frontierFieldSlot_computableInPolyTime.comp (hw.prod (ht.prod (const i)))
    have hd := unary_mod' (unary_div' hr ((unary_pow i).comp hs)) hs
    have hb := frontierHSGridLagrange_computableInPolyTime.comp ((hl.prod hy).prod (hs.prod hd))
    simpa only [frontierHSTensorWeight, Function.comp_def] using
      frontierGraphModularMul_computableInPolyTime.comp (hl.prod (ih.prod hb))

/-- Interpolate one column of the query matrix at the sampled tuple. -/
def frontierHSWeightedColumn (r : ℕ) (lower tape matrix : List Bool)
    (size rows stride column : ℕ) : List Bool :=
  (List.range rows).foldl (fun acc i =>
    let value := frontierFieldSlot lower.length matrix (i * stride + column)
    let weight := frontierHSTensorWeight lower tape size i r
    let term := frontierGraphModularMul lower value weight
    Cslib.AffineDisperser.Li.polyMod (Cslib.AffineDisperser.Li.polyAdd acc term)
      (lower ++ [true])) []

open Turing.MultiTapeTM in
abbrev frontierHSWeightedColumnEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits
    (Turing.MultiTapeTM.encPair encBits encBits))
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary
      (Turing.MultiTapeTM.encPair encUnary encUnary)))

attribute [local irreducible] frontierHSTensorWeight

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSWeightedColumn_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun x : (List Bool × List Bool × List Bool) × ℕ × ℕ × ℕ × ℕ =>
      frontierHSWeightedColumn r x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      frontierHSWeightedColumnEncoding encBits := by
  let input := frontierHSWeightedColumnEncoding
  let state := Turing.MultiTapeTM.encPair input encBits
  have hp := fst state encUnary
  have hi := snd state encUnary
  have hx := hp.fst'
  have hl := hx.fst'.fst'
  have hw := length_bits.comp hl
  have hstride := hx.snd'.snd'.snd'.fst'
  have hcolumn := hx.snd'.snd'.snd'.snd'
  have hpos := unary_add' (unary_mul' hi hstride) hcolumn
  have hv := frontierFieldSlot_computableInPolyTime.comp (hw.prod (hx.fst'.snd'.snd'.prod hpos))
  have ht := (frontierHSTensorWeight_computableInPolyTime r).comp
    ((hl.prod hx.fst'.snd'.fst').prod (hx.snd'.fst'.prod hi))
  have hm := frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hv.prod ht))
  have ha := frontierPolyAdd_computableInPolyTime.comp (hp.snd'.prod hm)
  have hs := frontierPolyMod_computableInPolyTime.comp (ha.prod (bitsAppend hl (const [true])))
  have hinput := id' (encIn := input)
  have hwidth := length_bits.comp hinput.fst'.fst'
  unfold frontierHSWeightedColumn
  refine foldlWith_of_bounded_growth hinput (range.comp hinput.snd'.snd'.fst')
    (const (encOut := encBits) []) (by simpa only [Function.comp_def] using hs)
    hwidth.polyBounded_length ?_
  intro p acc i _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  exact (frontierRemainder_length_le p.1.1 _).trans (Nat.le_add_left _ _)

/-- Interpolate every column and concatenate the fixed-width field words. -/
def frontierHSWeightedVector (r : ℕ) (lower tape matrix : List Bool) (size rows m : ℕ) :
    List Bool :=
  (List.range m).flatMap fun i =>
    let v := frontierHSWeightedColumn r lower tape matrix size rows m i
    (v ++ List.replicate lower.length false).take lower.length

open Turing.MultiTapeTM in
abbrev frontierHSWeightedVectorEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits
    (Turing.MultiTapeTM.encPair encBits encBits))
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))

attribute [local irreducible] frontierHSWeightedColumn

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSWeightedVector_computableInPolyTime (r : ℕ) :
    ComputableInPolyTime (fun x : (List Bool × List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierHSWeightedVector r x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
      frontierHSWeightedVectorEncoding encBits := by
  let input := frontierHSWeightedVectorEncoding
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hw := length_bits.comp hx.fst'.fst'
  have hp := (frontierHSWeightedColumn_computableInPolyTime r).comp
    (hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod (hx.snd'.snd'.snd'.prod hi))))
  have hv := bitsTakeWithInput (bitsAppend hp ((bitsReplicate false).comp hw)) hw
  unfold frontierHSWeightedVector
  exact flatMapToBitsWithInput (range.comp (id' (encIn := input)).snd'.snd'.snd')
    (by simpa only [Function.comp_def] using hv)

end PCP.HarshaSudan.HSArbitraryGridProduct
