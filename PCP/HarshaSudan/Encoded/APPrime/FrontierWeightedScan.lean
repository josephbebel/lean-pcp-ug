import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierTH

/-! Frontier interpolation and the weighted scan of the inner grid. -/

namespace PCP.HarshaSudan

section
namespace BinaryPolynomial

open Cslib.AffineDisperser.Li in
/-- Evaluate one Lagrange factor using an explicit cap on the inner field cardinality. -/
def frontierLagrangeBasis (outer beta h x : List Bool) (degree cap : ℕ) : List Bool :=
  let delta := polyAdd x (frontierEval outer beta h)
  let power := (frontierGraphModularMul outer delta)^[min cap (2 ^ degree) - 1] [true]
  polyMod (polyAdd [true] power) (outer ++ [true])

open Turing.MultiTapeTM in
abbrev frontierLagrangeEncoding :=
  Turing.MultiTapeTM.encPair
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
      (Turing.MultiTapeTM.encPair encBits encBits))
    (Turing.MultiTapeTM.encPair encUnary encUnary)

attribute [local irreducible] frontierGraphModularMul

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.AffineDisperser.Li in
theorem frontierLagrangeBasis_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ) =>
        frontierLagrangeBasis p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      frontierLagrangeEncoding encBits := by
  have hp := id' (encIn := frontierLagrangeEncoding)
  have ho := hp.fst'.fst'.fst'
  have hf := frontierEval_computableInPolyTime.comp (hp.fst'.fst'.prod hp.fst'.snd'.fst')
  have hdelta := frontierPolyAdd_computableInPolyTime.comp (hp.fst'.snd'.snd'.prod hf)
  have hn := unary_sub'
    (binary_min_unary' hp.snd'.snd' (binary_pow' (const 2) hp.snd'.fst')) (const 1)
  have hpower := frontierLagrangePower_computableInPolyTime.comp ((ho.prod hdelta).prod hn)
  have hsum := frontierPolyAdd_computableInPolyTime.comp ((const [true]).prod hpower)
  exact frontierPolyMod_computableInPolyTime.comp (hsum.prod (bitsAppend ho (const [true])))

end BinaryPolynomial
end

section
open BinaryPolynomial

/-- Evaluate the tensor factor at the two grid ranks, using the selected field geometry. -/
def frontierSelectedTensor (outer beta : List Bool) (degree cap dim tupleRank pointRank : ℕ) :
    List Bool :=
  (List.range dim).foldl (fun acc i =>
    let h := (Cslib.BitString.lowBits degree (tupleRank >>> (degree * i))).reverse
    let x := (Cslib.BitString.lowBits outer.length (pointRank >>> (outer.length * i))).reverse
    frontierGraphModularMul outer acc (frontierLagrangeBasis outer beta h x degree cap)) [true]

open Turing.MultiTapeTM in
abbrev frontierTensorEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))))

attribute [local irreducible] frontierLagrangeBasis frontierGraphModularMul

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSelectedTensorFactor_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        let outer := p.1.1.1
        let degree := p.1.2.1
        let h := (Cslib.BitString.lowBits degree (p.1.2.2.2.2.1 >>> (degree * p.2))).reverse
        let x := (Cslib.BitString.lowBits outer.length (p.1.2.2.2.2.2 >>> (outer.length * p.2))).reverse
        frontierLagrangeBasis outer p.1.1.2 h x degree p.1.2.2.1)
      (Turing.MultiTapeTM.encPair frontierTensorEncoding encUnary) encBits := by
  have hp := fst frontierTensorEncoding encUnary
  have hi := snd frontierTensorEncoding encUnary
  have hd := hp.snd'.fst'
  have ho := length_bits.comp hp.fst'.fst'
  have hr := hp.snd'.snd'.snd'.snd'
  have h := bitsReverse.comp (bitsLow hd
    (binary_shiftRight' (unary_to_binary.comp hr.fst')
      (unary_to_binary.comp (unary_mul' hd hi))))
  have x := bitsReverse.comp (bitsLow ho
    (binary_shiftRight' (unary_to_binary.comp hr.snd')
      (unary_to_binary.comp (unary_mul' ho hi))))
  exact frontierLagrangeBasis_computableInPolyTime.comp
    ((hp.fst'.prod (h.prod x)).prod (hd.prod hp.snd'.snd'.fst'))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSelectedTensor_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ × ℕ × ℕ × ℕ × ℕ =>
        frontierSelectedTensor p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      frontierTensorEncoding encBits := by
  let input := frontierTensorEncoding
  let state := Turing.MultiTapeTM.encPair input encBits
  have hp := fst state encUnary
  have hi := snd state encUnary
  have hf := frontierSelectedTensorFactor_computableInPolyTime.comp (hp.fst'.prod hi)
  have hstep := frontierGraphModularMul_computableInPolyTime.comp
    (hp.fst'.fst'.fst'.prod (hp.snd'.prod hf))
  have hd := (id' (encIn := input)).snd'.snd'.snd'.fst'
  have ho := length_bits.comp (id' (encIn := input)).fst'.fst'
  unfold frontierSelectedTensor
  refine foldlWith_of_bounded_growth (id' (encIn := input)) (range.comp hd)
    (const (encOut := encBits) [true]) hstep ho.polyBounded_length ?_
  intro p acc i _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  unfold frontierGraphModularMul
  exact (frontierRemainder_length_le p.1.1 _).trans (Nat.le_add_left _ _)

end

def apPrimeGraphConstantGridFuel (C : ℕ) (z : List Bool) : List Bool :=
  List.replicate (16 * (C * (2 * z.length + 3)) ^ 4) false

namespace BinaryPolynomial

open Cslib.AffineDisperser.Li in
/-- Add one Frontier interpolation term in the selected outer quotient. -/
def frontierWeightedScanStep (C scale u : ℕ) (source : List Bool)
    (pointRank : ℕ) (acc : List Bool) (tupleRank : ℕ) : List Bool :=
  let fields := frontierSourceModuli C scale u source
  let beta := frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length
  let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
  let color := frontierSourceTHWordAtRank C scale u source tupleRank
  let factor := frontierSelectedTensor fields.1 beta fields.2.length
    (sourceCapProgram C scale source).length dim tupleRank pointRank
  polyAdd acc (frontierGraphModularMul fields.1 color factor)

/-- Evaluate the weighted sum at the given outer grid rank. -/
def frontierWeightedScan (C scale u : ℕ) (source : List Bool) (pointRank : ℕ) : List Bool :=
  let e := frontierSourceE C scale (frontierTotalSourceSize source)
  let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
  let count := min (apPrimeGraphConstantGridFuel C source).length (2 ^ (e * dim))
  (List.range count).foldl (frontierWeightedScanStep C scale u source pointRank) []

attribute [local irreducible] frontierSourceModuli frontierRootSearch frontierSourceTHWordAtRank
  frontierSelectedTensor frontierGraphModularMul frontierSourceMM frontierSourceE frontierTotalSourceSize

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierWeightedScanStep_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime
      (fun p : ((List Bool × ℕ) × List Bool) × ℕ =>
        frontierWeightedScanStep C scale u p.1.1.1 p.1.1.2 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair encBits encUnary) encBits) encUnary) encBits := by
  let args := Turing.MultiTapeTM.encPair encBits encUnary
  let state := Turing.MultiTapeTM.encPair args encBits
  have hp := fst state encUnary
  have hi := snd state encUnary
  have hs := hp.fst'.fst'
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hb := frontierRootSearch_computableInPolyTime.comp (hf.prod hc)
  have hd := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 2)
  have hg := (sourceCapProgram_length_computableInPolyTime C scale).comp hs
  have hcolor := (frontierSourceTHWordAtRank_computableInPolyTime C scale u).comp (hs.prod hi)
  have hfactor := frontierSelectedTensor_computableInPolyTime.comp
    ((hf.fst'.prod hb).prod ((length_bits.comp hf.snd').prod
      (hg.prod (hd.prod (hi.prod hp.fst'.snd')))))
  have hprod := frontierGraphModularMul_computableInPolyTime.comp
    (hf.fst'.prod (hcolor.prod hfactor))
  exact frontierPolyAdd_computableInPolyTime.comp (hp.snd'.prod hprod)

attribute [local irreducible] frontierWeightedScanStep

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.AffineDisperser.Li in
theorem frontierWeightedScan_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierWeightedScan C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hs := fst encBits encUnary
  have hsize := frontierTotalSourceSize_computableInPolyTime.comp hs
  have he := (frontierSourceE_computableInPolyTime C scale).comp hsize
  have hd := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp hsize) (const 2)
  have hlen := length_bits.comp hs
  have hcap : ComputableInPolyTime (fun p : List Bool × ℕ => (apPrimeGraphConstantGridFuel C p.1).length)
      input encUnary := by
    simpa only [apPrimeGraphConstantGridFuel, List.length_replicate, Function.comp_apply] using
      unary_mul' (const 16) ((unary_pow 4).comp
        (unary_mul' (const C) (unary_add' (unary_mul' (const 2) hlen) (const 3))))
  have hn := binary_min_unary' hcap (binary_pow' (const 2) (unary_mul' he hd))
  have ho := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  unfold frontierWeightedScan
  refine foldlWith_of_bounded_growth (id' (encIn := input)) (range.comp hn)
    (const (encOut := encBits) []) (frontierWeightedScanStep_computableInPolyTime C scale u)
    ho.polyBounded_length ?_
  intro p acc i _
  simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
  unfold frontierWeightedScanStep
  refine (length_polyAdd_le _ _).trans (max_le ?_ ?_)
  · exact Nat.le_add_right _ _
  · unfold frontierGraphModularMul
    exact (frontierRemainder_length_le _ _).trans (Nat.le_add_left _ _)

open Cslib Cslib.AffineDisperser.Li in
theorem frontierWeightedScan_length_le (C scale u : ℕ) (source : List Bool) (pointRank : ℕ) :
    (frontierWeightedScan C scale u source pointRank).length ≤
      (frontierSourceModuli C scale u source).1.length := by
  dsimp only [frontierWeightedScan]
  generalize min (apPrimeGraphConstantGridFuel C source).length
    (2 ^ (frontierSourceE C scale (frontierTotalSourceSize source) *
      (frontierSourceMM C scale (frontierTotalSourceSize source) + 2))) = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [frontierWeightedScanStep]
    apply (length_polyAdd_le _ _).trans (max_le ih ?_)
    unfold frontierGraphModularMul
    exact frontierRemainder_length_le _ _

open scoped BigOperators in
open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierWeightedScan_value (C scale u : ℕ) (source : List Bool) (pointRank : ℕ) :
    let fields := frontierSourceModuli C scale u source
    let beta := frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length
    let e := frontierSourceE C scale (frontierTotalSourceSize source)
    let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
    let count := min (apPrimeGraphConstantGridFuel C source).length (2 ^ (e * dim))
    let φ := fun w => AdjoinRoot.mk (modulus fields.1) (decode w)
    φ (frontierWeightedScan C scale u source pointRank) =
      ∑ i ∈ Finset.range count, φ (frontierSourceTHWordAtRank C scale u source i) *
        φ (frontierSelectedTensor fields.1 beta fields.2.length
          (sourceCapProgram C scale source).length dim i pointRank) := by
  dsimp only
  dsimp only [frontierWeightedScan]
  generalize min (apPrimeGraphConstantGridFuel C source).length
    (2 ^ (frontierSourceE C scale (frontierTotalSourceSize source) *
      (frontierSourceMM C scale (frontierTotalSourceSize source) + 2))) = n
  unfold frontierWeightedScanStep
  dsimp only
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_add, ih]
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]

end BinaryPolynomial
end PCP.HarshaSudan
