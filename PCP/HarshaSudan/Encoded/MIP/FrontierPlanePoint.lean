import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic

namespace PCP.HarshaSudan.BinaryPolynomial

open Cslib.AffineDisperser.Li in
/-- The `i`-th coordinate of the sampled point, in a fixed-width field word. -/
def frontierPlanePointCoordinate (lower tape : List Bool) (m i : ℕ) : List Bool :=
  let slot := frontierFieldSlot lower.length tape
  let p₀ := frontierGraphModularMul lower (slot (3 * m)) (slot (m + i))
  let p₁ := frontierGraphModularMul lower (slot (3 * m + 1)) (slot (2 * m + i))
  let residue := Cslib.AffineDisperser.Li.polyMod (polyAdd (polyAdd (slot i) p₀) p₁)
    (lower ++ [true])
  (residue ++ List.replicate lower.length false).take lower.length

attribute [local irreducible] frontierFieldSlot frontierGraphModularMul

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPlanePointCoordinate_computableInPolyTime :
    ComputableInPolyTime (fun x : (List Bool × List Bool × ℕ) × ℕ =>
      frontierPlanePointCoordinate x.1.1 x.1.2.1 x.1.2.2 x.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits
        (Turing.MultiTapeTM.encPair encBits encUnary)) encUnary) encBits := by
  let args := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary)
  have hx := fst args encUnary
  have hi := snd args encUnary
  have hl := hx.fst'
  have hw := length_bits.comp hl
  have ht := hx.snd'.fst'
  have hm := hx.snd'.snd'
  have hbase := unary_mul' (const 3) hm
  have hslot {j} (hj : ComputableInPolyTime j (Turing.MultiTapeTM.encPair args encUnary)
      encUnary) := frontierFieldSlot_computableInPolyTime.comp (hw.prod (ht.prod hj))
  have hp₀ := frontierGraphModularMul_computableInPolyTime.comp
    (hl.prod ((hslot hbase).prod (hslot (unary_add' hm hi))))
  have hp₁ := frontierGraphModularMul_computableInPolyTime.comp
    (hl.prod ((hslot (unary_add' hbase (const 1))).prod
      (hslot (unary_add' (unary_mul' (const 2) hm) hi))))
  have hs := frontierPolyAdd_computableInPolyTime.comp
    ((frontierPolyAdd_computableInPolyTime.comp ((hslot hi).prod hp₀)).prod hp₁)
  have hv := frontierPolyMod_computableInPolyTime.comp (hs.prod (bitsAppend hl (const [true])))
  unfold frontierPlanePointCoordinate
  simpa only [Function.comp_def] using
    bitsTakeWithInput (bitsAppend hv ((bitsReplicate false).comp hw)) hw

/-- The sampled plane point in coordinate order. -/
def frontierPlanePointVector (lower tape : List Bool) (m : ℕ) : List Bool :=
  ((List.range m).map (frontierPlanePointCoordinate lower tape m)).flatten

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPlanePointVector_computableInPolyTime :
    ComputableInPolyTime (fun x : List Bool × List Bool × ℕ =>
      frontierPlanePointVector x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary))
      encBits := by
  have hm := (snd encBits (Turing.MultiTapeTM.encPair encBits encUnary)).snd'
  unfold frontierPlanePointVector
  exact (mapWithInput (f := fun x i => frontierPlanePointCoordinate x.1 x.2.1 x.2.2 i)
    (range.comp hm) frontierPlanePointCoordinate_computableInPolyTime).bitsFlatten

end PCP.HarshaSudan.BinaryPolynomial
