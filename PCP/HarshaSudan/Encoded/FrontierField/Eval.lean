import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.HarshaSudan.BinaryPolynomial

open Polynomial

open Cslib.AffineDisperser.Li in
/-- A bounded Horner step over GF(2), with the leading modulus coefficient implicit. -/
def frontierEvalStep (outer beta state : List Bool) (bit : Bool) : List Bool :=
  (polyMod (polyAdd (polyMul beta state) [bit]) (outer ++ [true])).take outer.length

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEvalStep_computableInPolyTime :
    ComputableInPolyTime (fun p : ((List Bool × List Bool) × List Bool) × Bool =>
      frontierEvalStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair encBits encBits) encBits) encBool) encBits := by
  let control := Turing.MultiTapeTM.encPair encBits encBits
  let work := Turing.MultiTapeTM.encPair control encBits
  have hp := fst work encBool
  have ho := hp.fst'.fst'
  have hm := bitsAppend ho (const [true])
  have hb := bitsCons (snd work encBool) (const [])
  have hmul := frontierPolyMul_computableInPolyTime.comp (hp.fst'.snd'.prod hp.snd')
  have hadd := frontierPolyAdd_computableInPolyTime.comp (hmul.prod hb)
  exact bitsTakeWithInput (frontierPolyMod_computableInPolyTime.comp (hadd.prod hm)) (length_bits.comp ho)

/-- Evaluate a little-endian coefficient word at `beta` modulo the monic modulus. -/
def frontierEval (outer beta inner : List Bool) : List Bool :=
  inner.reverse.foldl (frontierEvalStep outer beta) []

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEval_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      frontierEval p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits) encBits := by
  let control := Turing.MultiTapeTM.encPair encBits encBits
  have hp := fst control encBits
  have ho := hp.fst'
  have hs := bitsReverse.comp (snd control encBits)
  apply foldlWith (step := fun p => frontierEvalStep p.1 p.2) hp hs
    (const []) frontierEvalStep_computableInPolyTime (B := fun p => p.1.1.length)
    ho.polyBounded_length
  rintro ⟨⟨outer, beta⟩, inner⟩ i _
  change (((inner.reverse.take i).foldl (frontierEvalStep outer beta) [])).length ≤ outer.length
  generalize inner.reverse.take i = bits
  induction bits using List.reverseRecOn with
  | nil => simp
  | append_singleton tail b ih =>
    simp [List.foldl_append, frontierEvalStep]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEvalPadded_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      let r := frontierEval p.1.1 p.1.2 p.2
      r ++ List.replicate (p.1.1.length - r.length) false)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits) encBits :=
  bitsAppend frontierEval_computableInPolyTime ((bitsReplicate false).comp
    (unary_sub' (length_bits.comp (fst (Turing.MultiTapeTM.encPair encBits encBits) encBits |>.fst'))
      (length_bits.comp frontierEval_computableInPolyTime)))

open Cslib Cslib.AffineDisperser.Li in
theorem frontierEvalStep_reflect (outer beta state : List Bool) (b : Bool) :
    AdjoinRoot.mk (modulus outer) (decode (frontierEvalStep outer beta state b)) =
      AdjoinRoot.mk (modulus outer) (decode beta) *
        AdjoinRoot.mk (modulus outer) (decode state) +
      algebraMap (ZMod 2) (AdjoinRoot (modulus outer)) (bit b) := by
  have hm : polyOfBits (outer ++ [true]) = modulus outer := by
    rw [frontierPolyOfBits_eq_decode, decode_append]
    simp [modulus, decode, bit, add_comm]
  have hne : polyOfBits (outer ++ [true]) ≠ 0 := hm ▸ (modulus_monic outer).ne_zero
  let input := polyAdd (polyMul beta state) [b]
  obtain ⟨he, hlen, _, _⟩ := polyOfBits_polyDivMod_spec (a := input) hne
  have htrim := length_polyTrim_le (outer ++ [true])
  have hs : (polyMod input (outer ++ [true])).length ≤ outer.length := by
    simp only [List.length_append, List.length_singleton] at htrim
    omega
  unfold frontierEvalStep
  rw [List.take_of_length_le hs]
  have hr := congrArg (AdjoinRoot.mk (modulus outer)) he
  simp only [hm, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add] at hr
  rw [← frontierPolyOfBits_eq_decode, hr]
  dsimp only [input]
  rw [polyOfBits_polyAdd, polyOfBits_polyMul, map_add, map_mul]
  simp only [frontierPolyOfBits_eq_decode]
  simp [decode, AdjoinRoot.mk_C]

theorem frontierEval_reflect (outer beta inner : List Bool) :
    AdjoinRoot.mk (modulus outer) (decode (frontierEval outer beta inner)) =
      aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (decode inner) := by
  induction inner with
  | nil => simp [frontierEval, decode]
  | cons b bs ih =>
    simp only [frontierEval, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change AdjoinRoot.mk (modulus outer)
      (decode (frontierEvalStep outer beta (frontierEval outer beta bs) b)) = _
    rw [frontierEvalStep_reflect, ih]
    simp [decode, aeval_def, add_comm]

theorem frontierEval_length_le (outer beta inner : List Bool) :
    (frontierEval outer beta inner).length ≤ outer.length := by
  cases inner with
  | nil => simp [frontierEval]
  | cons b bs =>
    simp [frontierEval, List.reverse_cons, List.foldl_append, frontierEvalStep]

theorem decode_append_false (word : List Bool) (n : ℕ) :
    decode (word ++ List.replicate n false) = decode word := by
  have hz : decode (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, decode, bit, ih]
  simp [decode_append, hz]

theorem padded_eq_of_mk_decode_eq {outer lhs rhs : List Bool}
    (hl : lhs.length ≤ outer.length) (hr : rhs.length ≤ outer.length)
    (hq : AdjoinRoot.mk (modulus outer) (decode lhs) = AdjoinRoot.mk (modulus outer) (decode rhs)) :
    lhs ++ List.replicate (outer.length - lhs.length) false =
      rhs ++ List.replicate (outer.length - rhs.length) false := by
  have hpoly := decode_eq_of_mk_eq_of_length hl hr hq
  let lpad := lhs ++ List.replicate (outer.length - lhs.length) false
  let rpad := rhs ++ List.replicate (outer.length - rhs.length) false
  have hpad : decode lpad = decode rpad := by
    simpa [lpad, rpad, decode_append_false] using hpoly
  change lpad = rpad
  apply List.ext_getElem
  · simp only [lpad, rpad, List.length_append, List.length_replicate]
    omega
  · intro i hi hj
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) hpad
    rw [decode_coeff, decode_coeff, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hc
    cases hli : lpad[i] <;> cases hri : rpad[i] <;> simp_all [bit]

end PCP.HarshaSudan.BinaryPolynomial
