import PCP.HarshaSudan.Encoded.CNF.FrontierCube
import PCP.HarshaSudan.Encoded.CNF.FrontierTree
import PCP.BenSassonSudan.Theorem9.CnfLayout
import UniqueGames.DKKMS.WirePair

/-! The fanout and tree columns of the Frontier source layout. -/

namespace PCP.HarshaSudan

/-- Read the fanout selector after rotating the word to the source block coordinates. -/
def frontierFanoutSelector (C scale : ℕ) (source : List Bool) (r : ℕ) (word : List Bool) : Bool :=
  let k := frontierSourceCubeDimension C scale source
  let cut := k - r
  let rotated := word.drop cut ++ word.take cut
  let leaf := Cslib.BitString.boundedBinaryValue (2 ^ k) rotated
  decide (r < k - frontierSourceBlockExponent source leaf) && word.getD 0 false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierFanoutSelector_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierFanoutSelector C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hw := hq.snd'
  have hr := hq.fst'
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have hn := (frontierSourceCubeCount_computableInPolyTime C scale).comp hs
  have hcut := unary_sub' hk hr
  have hrot := bitsAppend (bitsDropWithInput hw hcut) (bitsTakeWithInput hw hcut)
  have hleaf := bitsBoundedBinaryValueWithInput hn hrot
  have he := frontierSourceBlockExponent_computableInPolyTime.comp (hs.prod hleaf)
  exact (bool_and' (unary_lt' hr (unary_sub' hk he)) (bitsGetDWithInput hw (const 0) false)).of_enc_eq
    fun _ => rfl

/-- The local copy rule given the selectors of the two predecessor addresses. -/
def frontierCopyRule (selector0 selector1 last a t0 t1 : Bool) : Bool :=
  if selector1 = last then (if last then t0 else t1) == a
  else (if last then t1 else t0) ==
    (if selector0 then (if last then a else t1) else (if last then t0 else a))

/-- Evaluate the fanout copy rule on a cube address. -/
def frontierFanoutRuleBit (C scale : ℕ) (a t0 t1 : Bool) (source : List Bool)
    (r : ℕ) (word : List Bool) : Bool :=
  let cut := frontierSourceCubeDimension C scale source - 1
  let tail := word.take cut
  frontierCopyRule (frontierFanoutSelector C scale source r (false :: tail))
    (frontierFanoutSelector C scale source r (true :: tail)) (word.getD cut false) a t0 t1

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierFanoutRuleBit_computableInPolyTime (C scale : ℕ) (a t0 t1 : Bool) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierFanoutRuleBit C scale a t0 t1 p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  let bits := Turing.MultiTapeTM.encPair encBool (Turing.MultiTapeTM.encPair encBool encBool)
  have hs := fst encBits query
  have hq := snd encBits query
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have hc := unary_sub' hk (const 1)
  have ht := bitsTakeWithInput hq.snd' hc
  have hl := bitsGetDWithInput hq.snd' hc false
  have hsel (b : Bool) := (frontierFanoutSelector_computableInPolyTime C scale).comp
    (hs.prod (hq.fst'.prod (bitsCons (const b) ht)))
  have h := of_finite (encIn := bits) (encOut := encBool)
    (fun p : Bool × Bool × Bool => frontierCopyRule p.1 p.2.1 p.2.2 a t0 t1)
  exact (h.comp ((hsel false).prod ((hsel true).prod hl))).of_enc_eq fun _ => rfl

/-- Compute the bit emitted by a tree column. -/
def frontierTreeRuleBit (C scale : ℕ) (a t0 t1 : Bool) (source : List Bool)
    (j : ℕ) (word : List Bool) : Bool :=
  let k := frontierSourceCubeDimension C scale source
  let level := j + 1
  let node := Cslib.BitString.boundedBinaryValue (2 ^ k) (false :: word.take (k - 1))
  let size := 2 ^ min k level
  t1 == if word.getD (k - 1) false then frontierTreeGate source level size node t0 a else a

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTreeRuleBit_computableInPolyTime (C scale : ℕ) (a t0 t1 : Bool) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierTreeRuleBit C scale a t0 t1 p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hw := hq.snd'
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have hn := (frontierSourceCubeCount_computableInPolyTime C scale).comp hs
  have hi := unary_add' hq.fst' (const 1)
  have hc := unary_sub' hk (const 1)
  have hshift := bitsCons (const false) (bitsTakeWithInput hw hc)
  have hnode := bitsBoundedBinaryValueWithInput hn hshift
  have hsize := binary_to_unary_bounded
    (binary_pow' (const 2) (unary_min.comp (hk.prod hi))) hn
    (fun _ => Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
  have hgate := frontierTreeGate_computableInPolyTime.comp
    (hs.prod (hi.prod (hsize.prod (hnode.prod ((const t0).prod (const a))))))
  have hval := ComputableInPolyTime.ite (bitsGetDWithInput hw hc false) hgate (const a)
  have heq := of_finite (encIn := encBool) (encOut := encBool) (fun b : Bool => t1 == b)
  exact (heq.comp hval).of_enc_eq fun _ => by simp [frontierTreeRuleBit]

/-- Serialize the three cube tags and an eight-entry copy-rule truth table. -/
def frontierCopyRulePorts (word : List Bool) (bit : Bool → Bool → Bool → Bool) : List Bool :=
  UniqueGames.DKKMS.wirePair [false, word.getD 0 false, word.reverse.getD 0 false]
    [bit false false false, bit false false true, bit false true false, bit false true true,
      bit true false false, bit true false true, bit true true false, bit true true true]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCopyRulePorts_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {word : X → List Bool} {bit : Bool → Bool → Bool → X → Bool}
    (hw : ComputableInPolyTime word enc encBits)
    (hb : ∀ a t0 t1, ComputableInPolyTime (bit a t0 t1) enc encBool) :
    ComputableInPolyTime (fun x => frontierCopyRulePorts (word x) (fun a t0 t1 => bit a t0 t1 x))
      enc encBits := by
  have hfirst := bitsGetDWithInput hw (const 0) false
  have hlast := bitsGetDWithInput (bitsReverse.comp hw) (const 0) false
  have htags := bitsCons (const false) (bitsCons hfirst (bitsCons hlast (const [])))
  have htable :=
    bitsCons (hb false false false) (bitsCons (hb false false true)
      (bitsCons (hb false true false) (bitsCons (hb false true true)
        (bitsCons (hb true false false) (bitsCons (hb true false true)
          (bitsCons (hb true true false) (bitsCons (hb true true true) (const []))))))))
  exact (UniqueGames.DKKMS.wirePair_computableInPolyTime.comp (htags.prod htable)).of_enc_eq
    fun _ => rfl

/-- Emit the fanout rule ports at absolute layer `i`. -/
def frontierSourceFanoutColumn (C scale : ℕ) (source : List Bool) (i : ℕ)
    (word : List Bool) : List Bool :=
  let r := frontierSourceCubeDimension C scale source - (i + 1)
  frontierCopyRulePorts word (fun a t0 t1 => frontierFanoutRuleBit C scale a t0 t1 source r word)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceFanoutColumn_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceFanoutColumn C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have hr := unary_sub' hk (unary_add' hq.fst' (const 1))
  exact frontierCopyRulePorts_computableInPolyTime hq.snd' (fun a t0 t1 =>
    (frontierFanoutRuleBit_computableInPolyTime C scale a t0 t1).comp (hs.prod (hr.prod hq.snd')))

/-- Emit the tree rule ports at absolute circuit layer `i`. -/
def frontierSourceTreeColumn (C scale : ℕ) (source : List Bool) (i : ℕ)
    (word : List Bool) : List Bool :=
  let k := frontierSourceCubeDimension C scale source
  let j := i - (k + (3 * k - 2))
  frontierCopyRulePorts word (fun a t0 t1 => frontierTreeRuleBit C scale a t0 t1 source j word)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceTreeColumn_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceTreeColumn C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have hp := unary_add' hk (unary_sub' (unary_mul' (const 3) hk) (const 2))
  have hj := unary_sub' hq.fst' hp
  exact frontierCopyRulePorts_computableInPolyTime hq.snd' (fun a t0 t1 =>
    (frontierTreeRuleBit_computableInPolyTime C scale a t0 t1).comp (hs.prod (hj.prod hq.snd')))

/-- As a list, the de Bruijn successor `upB b u` is `b` followed by the first `k - 1` bits of
`u`. -/
theorem ofFn_upB {k : ℕ} [NeZero k] (b : Bool) (u : Fin k → Bool) :
    [b] ++ (List.ofFn u).take (k - 1) = List.ofFn (PCP.BenSassonSudan.upB b u) := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_singleton, List.length_take, List.length_ofFn]
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    omega
  · intro j hj1 hj2
    rw [List.getElem_ofFn]
    by_cases hj : j = 0
    · subst j
      simp [PCP.BenSassonSudan.upB, PCP.BenSassonSudan.firstBit]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_ofFn]
      simp [PCP.BenSassonSudan.upB, PCP.BenSassonSudan.firstBit, Fin.ext_iff, hj]

/-- Moving the last `r` bits of a word to the front is the rotation `wrot r`. -/
theorem ofFn_wrot {k : ℕ} (r : ℕ) (hr : r ≤ k) (u : Fin k → Bool) :
    (List.ofFn u).drop (k - r) ++ (List.ofFn u).take (k - r) =
      List.ofFn (PCP.BenSassonSudan.wrot r u) := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_drop, List.length_take, List.length_ofFn]
    omega
  · intro j hj1 hj2
    have hlen : ((List.ofFn u).drop (k - r)).length = r := by
      simp only [List.length_drop, List.length_ofFn]
      omega
    rw [List.getElem_ofFn]
    by_cases hjr : j < r
    · rw [List.getElem_append_left (by omega), List.getElem_drop, List.getElem_ofFn]
      simp only [PCP.BenSassonSudan.wrot, hjr, dite_true]
      congr 1
      apply Fin.ext
      simp [Nat.add_comm]
    · rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_ofFn]
      simp only [PCP.BenSassonSudan.wrot, hjr, dite_false, hlen]

theorem rootRuleTags {k : ℕ} [NeZero k] (u : Fin k → Bool) :
    [false, (List.ofFn u).headD false, (List.ofFn u).reverse.headD false] =
      List.ofFn ![false, u PCP.BenSassonSudan.firstBit, u PCP.BenSassonSudan.lastBit] := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  simp [List.head?_eq_getElem?,
    PCP.BenSassonSudan.firstBit, PCP.BenSassonSudan.lastBit, hkpos]

end PCP.HarshaSudan
