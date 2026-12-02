import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.BinaryField.RootPower

/-! Embedded vertex coordinates and their Frontier runtime bounds. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Tail-first evaluation of the map `φ` of Claim 19 on a bit list: returns the weighted sum of the
bits and the next Horner weight, as coefficient words over `GF(2)`. -/
def galoisWordState (lower : List Bool) : List Bool → List Bool × List Bool
  | [] => ([], [true])
  | b :: bs =>
    let st := galoisWordState lower bs
    (add st.1 (if b then st.2 else []),
      add (false :: st.2) [lower.getD (lower.length - 1 - bs.length) false])

theorem galoisWordState_lengths (lower xs : List Bool) :
    (galoisWordState lower xs).1.length ≤ xs.length ∧
      (galoisWordState lower xs).2.length = xs.length + 1 := by
  induction xs with
  | nil => simp [galoisWordState]
  | cons b bs ih =>
    obtain ⟨hs, hw⟩ := ih
    cases b <;> simp only [galoisWordState, Bool.false_eq_true, ite_false, ite_true,
      length_add, List.length_nil, List.length_cons, hw]
    all_goals constructor <;> omega

def frontierInterleaveBlock (m j k : ℕ) (word : List Bool) : List Bool :=
  (List.range k).map fun t => word.getD (j + m * t) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierInterleaveBlock_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List Bool =>
      frontierInterleaveBlock p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary
        (Turing.MultiTapeTM.encPair encUnary encBits))) encBits := by
  let tail := Turing.MultiTapeTM.encPair encUnary encBits
  let rest := Turing.MultiTapeTM.encPair encUnary tail
  let input := Turing.MultiTapeTM.encPair encUnary rest
  have hp := fst input encUnary
  have ht := snd input encUnary
  have hm := hp.fst'
  have hj := hp.snd'.fst'
  have hw := hp.snd'.snd'.snd'
  have hi := unary_add' hj (unary_mul' hm ht)
  exact mapToBitsWithInput (f := fun (p : ℕ × ℕ × ℕ × List Bool) t =>
    p.2.2.2.getD (p.2.1 + p.1 * t) false)
    (range.comp (snd encUnary rest |>.snd'.fst')) (bitsGetDWithInput hw hi false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRootPowerWord_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierRootPowerWord p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBits := by
  have hl := fst encBits encUnary
  have hj := snd encBits encUnary
  have ha := bitsAppend ((bitsReplicate false).comp hj) (const [true])
  have hm := bitsAppend hl (const [true])
  exact (frontierPolyMod_computableInPolyTime.comp (ha.prod hm)).of_enc_eq fun _ => rfl

theorem frontierCoefficientAdd_getD (a b : List Bool) (i : ℕ) :
    (add a b).getD i false = (a.getD i false ^^ b.getD i false) := by
  induction a generalizing b i with
  | nil => simp [add, List.getD_eq_getElem?_getD]
  | cons x xs ih =>
    cases b with
    | nil => simp [add, List.getD_eq_getElem?_getD]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCoefficientAdd_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => add p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hp := fst input encUnary
  have hi := snd input encUnary
  have ha := bitsGetDWithInput hp.fst' hi false
  have hb := bitsGetDWithInput hp.snd' hi false
  have hn := unary_max.comp ((length_bits.comp (fst encBits encBits)).prod
    (length_bits.comp (snd encBits encBits)))
  have h := mapToBitsWithInput (f := fun (p : List Bool × List Bool) i =>
    p.1.getD i false ^^ p.2.getD i false) (range.comp hn) (bool_xor.comp (ha.prod hb))
  refine h.of_enc_eq fun ⟨a, b⟩ => congrArg encBits ?_
  apply List.ext_getElem
  · simp [length_add, Function.comp_def]
  · intro i hi hj
    rw [← List.getD_eq_getElem _ false hi, frontierCoefficientAdd_getD]
    simp [Function.comp_def]

/-- Consume a coefficient from the high end, keeping the accumulated value and next weight. -/
def frontierGaloisStep (lower : List Bool) (state : List Bool × List Bool) (b : Bool) :
    List Bool × List Bool :=
  let coeff := lower.getD (lower.length - state.2.length) false
  (add state.1 (if b then state.2 else []), add (false :: state.2) [coeff])

theorem frontierGaloisFold_eq (lower bits : List Bool) :
    bits.foldl (frontierGaloisStep lower) ([], [true]) = galoisWordState lower bits.reverse := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton bits b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, frontierGaloisStep, galoisWordState,
      (galoisWordState_lengths lower bits.reverse).2]
    rw [show lower.length - (bits.reverse.length + 1) =
      lower.length - 1 - bits.reverse.length by omega]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGaloisState_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => galoisWordState p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) (Turing.MultiTapeTM.encPair encBits encBits) := by
  let state := Turing.MultiTapeTM.encPair encBits encBits
  let context := Turing.MultiTapeTM.encPair encBits state
  have hctx := fst context encBool
  have hl := hctx.fst'
  have hs := hctx.snd'.fst'
  have hw := hctx.snd'.snd'
  have hb := snd context encBool
  have hi := unary_sub' (length_bits.comp hl) (length_bits.comp hw)
  have hc := bitsGetDWithInput hl hi false
  have hleft := frontierCoefficientAdd_computableInPolyTime.comp
    (hs.prod (ComputableInPolyTime.ite hb hw (const [])))
  have hright := frontierCoefficientAdd_computableInPolyTime.comp
    ((bitsCons (const false) hw).prod (bitsCons hc (const [])))
  have hstep : ComputableInPolyTime (fun p : (List Bool × (List Bool × List Bool)) × Bool =>
      frontierGaloisStep p.1.1 p.1.2 p.2) (Turing.MultiTapeTM.encPair context encBool) state :=
    hleft.prod hright
  have hbits := bitsReverse.comp (snd encBits encBits)
  have hsize := unary_add' (unary_mul' (const 3) (length_bits.comp (snd encBits encBits))) (const 2)
  have hfold := foldlWith (fst encBits encBits) hbits (const ([], [true])) hstep
    hsize.polyBounded_length (fun p i _ => by
      simp only [state, Function.comp_apply, frontierGaloisFold_eq, Turing.MultiTapeTM.encUnary_apply,
        List.length_replicate, Turing.MultiTapeTM.length_encPair, encBits_apply]
      have h := galoisWordState_lengths p.1 (p.2.reverse.take i).reverse
      simp only [List.length_reverse, List.length_take] at h
      omega)
  exact hfold.of_enc_eq fun p => congrArg state
    ((List.reverse_reverse p.2 ▸ frontierGaloisFold_eq p.1 p.2.reverse).symm)

/-- Compute a homogeneous graph coordinate using the interleaved block and layer monomial. -/
def frontierHomogeneousCoordinate (lower : List Bool) (m i layer : ℕ) (word : List Bool) : List Bool :=
  let power := frontierRootPowerWord lower layer
  if m ≤ i then power
  else
    let block := frontierInterleaveBlock m i lower.length word
    frontierGraphModularMul lower power (galoisWordState lower block).1

open Turing.MultiTapeTM in
abbrev frontierHomogeneousCoordinateEncoding :=
  Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encBits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHomogeneousCoordinate_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ × ℕ × List Bool =>
      frontierHomogeneousCoordinate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      frontierHomogeneousCoordinateEncoding encBits := by
  have hx : ComputableInPolyTime (fun x => x)
      frontierHomogeneousCoordinateEncoding frontierHomogeneousCoordinateEncoding := id'
  have hd := hx.fst'
  have hm := hx.snd'.fst'
  have hi := hx.snd'.snd'.fst'
  have hl := hx.snd'.snd'.snd'.fst'
  have hw := hx.snd'.snd'.snd'.snd'
  have hp := frontierRootPowerWord_computableInPolyTime.comp (hd.prod hl)
  have hb := frontierInterleaveBlock_computableInPolyTime.comp
    (hm.prod (hi.prod ((length_bits.comp hd).prod hw)))
  have hphi := (frontierGaloisState_computableInPolyTime.comp (hd.prod hb)).fst'
  have hc := frontierGraphModularMul_computableInPolyTime.comp (hd.prod (hp.prod hphi))
  exact (ComputableInPolyTime.ite (unary_le' hm hi) hp hc).of_enc_eq
    fun _ => by simp [frontierHomogeneousCoordinate, Function.comp_def]

/-- Compute an outer-field coordinate word directly from the encoded graph vertex. -/
def frontierEmbeddedHomogeneousCoordinate (outer beta inner : List Bool)
    (m i layer : ℕ) (word : List Bool) : List Bool :=
  let coord := frontierHomogeneousCoordinate inner m i layer word
  let value := frontierEval outer beta coord
  value ++ List.replicate (outer.length - value.length) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEmbeddedHomogeneousCoordinate_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × ℕ × ℕ × ℕ × List Bool) =>
        frontierEmbeddedHomogeneousCoordinate p.1.1 p.1.2
          p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
        frontierHomogeneousCoordinateEncoding) encBits := by
  let outer := Turing.MultiTapeTM.encPair encBits encBits
  have hv := frontierHomogeneousCoordinate_computableInPolyTime.comp
    (snd outer frontierHomogeneousCoordinateEncoding)
  exact (frontierEvalPadded_computableInPolyTime.comp
    ((fst outer frontierHomogeneousCoordinateEncoding).prod hv)).of_enc_eq fun _ => rfl

/-- Flatten the outer-field coordinates of a vertex in coordinate order. -/
def frontierEmbeddedVector (outer beta inner : List Bool)
    (m layer : ℕ) (word : List Bool) : List Bool :=
  (List.range (m + 1)).flatMap fun i =>
    frontierEmbeddedHomogeneousCoordinate outer beta inner m i layer word

open Turing.MultiTapeTM in
abbrev frontierEmbeddedVectorEncoding :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encBits
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encBits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierEmbeddedVector_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ × ℕ × List Bool =>
        frontierEmbeddedVector p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      frontierEmbeddedVectorEncoding encBits := by
  let input := frontierEmbeddedVectorEncoding
  have hp := fst input encUnary
  have hi := snd input encUnary
  have hinner := hp.snd'.fst'
  have hm := hp.snd'.snd'.fst'
  have hrest := hp.snd'.snd'.snd'
  have hcoord := frontierEmbeddedHomogeneousCoordinate_computableInPolyTime.comp
    (hp.fst'.prod (hinner.prod (hm.prod (hi.prod hrest))))
  have hm0 : ComputableInPolyTime (fun p => p.2.2.1) input encUnary := (id' (encIn := input)).snd'.snd'.fst'
  exact flatMapToBitsWithInput
    (f := fun (p : (List Bool × List Bool) × List Bool × ℕ × ℕ × List Bool) i =>
      frontierEmbeddedHomogeneousCoordinate p.1.1 p.1.2 p.2.1 p.2.2.1 i p.2.2.2.1 p.2.2.2.2)
    (range.comp (unary_add' hm0 (const 1))) hcoord

end PCP.HarshaSudan.BinaryPolynomial
