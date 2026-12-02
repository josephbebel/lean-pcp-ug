import PCP.HarshaSudan.Encoded.FrontierTableRead
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.FinCases

namespace PCP.HarshaSudan

/-- The parity of the per-prover table cells at the selected answer tuple. -/
def frontierComposedFsProduct (p : ℕ) (tape : List Bool) (a : ℕ) (word : List Bool) : Bool :=
  (List.finRange p).foldr (fun i acc =>
    Bool.xor (frontierComposedFsBit tape ((word.drop (i.val * a)).take a) i.val) acc) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedFsProduct_computableInPolyTime (p : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × List Bool =>
      frontierComposedFsProduct p x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let rest := Turing.MultiTapeTM.encPair encUnary encBits
  have ht := fst encBits rest
  have hr := snd encBits rest
  have hbit (i : Fin p) := frontierComposedFsBit_computableInPolyTime.comp
    (ht.prod ((bitsTakeWithInput (bitsDropWithInput hr.snd'
      (unary_mul' (const i.val) hr.fst')) hr.fst').prod (const i.val)))
  unfold frontierComposedFsProduct
  generalize List.finRange p = indices
  induction indices with
  | nil => exact const false
  | cons i indices ih =>
      simpa only [List.foldr_cons, Function.comp_def] using bool_xor.comp ((hbit i).prod ih)

/-- Evaluate one of the seven B queries on the given answer tuple. -/
def frontierComposedBQueryBit (p : ℕ) (k : Fin 7) (tape : List Bool) (a : ℕ)
    (word : List Bool) : Bool :=
  let base := frontierComposedBsBit p tape a word
  let proj := frontierComposedFsProduct p tape a word
  ![base 0, base 1, base 2, base 3, base 4,
    Bool.xor (base 0) (Bool.xor (base 1 && base 2) proj),
    Bool.xor (base 0) (Bool.xor (base 3 && base 4) proj)] k

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedBQueryBit_computableInPolyTime (p : ℕ) (k : Fin 7) :
    ComputableInPolyTime (fun x : List Bool × ℕ × List Bool =>
      frontierComposedBQueryBit p k x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let rest := Turing.MultiTapeTM.encPair encUnary encBits
  have ht := fst encBits rest
  have hr := snd encBits rest
  have hb (j : ℕ) := (frontierComposedBsBit_computableInPolyTime p).comp
    (ht.prod (hr.fst'.prod (hr.snd'.prod (const j))))
  have hp := frontierComposedFsProduct_computableInPolyTime p
  have hx (i j : ℕ) := bool_xor.comp ((hb 0).prod (bool_xor.comp
    ((bool_and' (hb i) (hb j)).prod hp)))
  fin_cases k
  · exact hb 0
  · exact hb 1
  · exact hb 2
  · exact hb 3
  · exact hb 4
  · exact hx 1 2
  · exact hx 3 4

/-- Enumerate the bits of a single B query over the capped answer table. -/
def frontierComposedBRow (p : ℕ) (k : Fin 7) (tape : List Bool) (r a : ℕ) : List Bool :=
  let inner := tape.drop r
  (List.range (min tape.length (2 ^ (p * a)))).map fun j =>
    frontierComposedBQueryBit p k inner a ((List.range (p * a)).map (Nat.testBit j))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedBRow_computableInPolyTime (p : ℕ) (k : Fin 7) :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ => frontierComposedBRow p k x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary))
      encBits := by
  let rest := Turing.MultiTapeTM.encPair encUnary encUnary
  let input := Turing.MultiTapeTM.encPair encBits rest
  let rowInput := Turing.MultiTapeTM.encPair input encUnary
  have ht := fst encBits rest
  have hr := snd encBits rest
  have hb := unary_mul' (const p) hr.snd'
  have hc := binary_min_unary' (length_bits.comp ht) (binary_two_pow.comp hb)
  have hx := fst input encUnary
  have hj := snd input encUnary
  have hinner := bitsDropWithInput ht hr.fst'
  have hbit := unary_testBit' (hj.comp (fst rowInput encUnary)) (snd rowInput encUnary)
  have hword := mapToBitsWithInput (f := fun x i => x.2.testBit i) (range.comp (hb.comp hx))
    hbit
  simpa only [frontierComposedBRow, Function.comp_def] using
    mapToBitsWithInput (range.comp hc) ((frontierComposedBQueryBit_computableInPolyTime p k).comp
      ((hinner.comp hx).prod ((hr.snd'.comp hx).prod hword)))

/-- Tabulate the outer verdict in little-endian answer order, bounded by the input tape length. -/
def frontierComposedPredicateRow (p : ℕ) (width randomWidth : List Bool → ℕ)
    (decision : List Bool → List Bool → List Bool → Bool) (source tape : List Bool) : List Bool :=
  let bits := p * width source
  let outer := tape.take (randomWidth source)
  (List.range (min tape.length (2 ^ bits))).map fun j =>
    decision source outer ((List.range bits).map (Nat.testBit j))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedPredicateRow_computableInPolyTime (p : ℕ)
    {width randomWidth : List Bool → ℕ}
    {decision : List Bool → List Bool → List Bool → Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime randomWidth encBits encUnary)
    (hd : ComputableInPolyTime (fun x : List Bool × List Bool × List Bool =>
      decision x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) encBool) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierComposedPredicateRow p width randomWidth decision x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hb := unary_mul' (const p) (hw.comp hs)
  have hc := binary_min_unary' (length_bits.comp ht) (binary_two_pow.comp hb)
  have hx := fst input encUnary
  have hj := snd input encUnary
  have houter := bitsTakeWithInput ht (hr.comp hs)
  let rowInput := Turing.MultiTapeTM.encPair input encUnary
  have hbit := unary_testBit' (hj.comp (fst rowInput encUnary)) (snd rowInput encUnary)
  have hword := mapToBitsWithInput (f := fun x i => x.2.testBit i) (range.comp (hb.comp hx))
    hbit
  simpa only [frontierComposedPredicateRow, Function.comp_def] using
    mapToBitsWithInput (range.comp hc) (hd.comp ((hs.comp hx).prod ((houter.comp hx).prod hword)))

/-- Read the query bit at the first accepted tuple, or return false when none is accepted. -/
def frontierComposedFirstSatBit (flags bits : List Bool) : Bool :=
  let i := flags.idxOf true
  flags.getD i false && bits.getD i false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedFirstSatBit_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierComposedFirstSatBit p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  have hf := fst encBits encBits
  have hb := snd encBits encBits
  have hi := idxOfWithInput (bitsToList.comp hf) (const true)
  exact bool_and' (bitsGetDWithInput hf hi false) (bitsGetDWithInput hb hi false)

open UniqueGames.DKKMS in
/-- Tabulate the source verifier's Boolean verdicts on the capped answer tuples. -/
def frontierSourcePredicateRow (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  frontierComposedPredicateRow p width (fun s => (ruler s).length)
    (fun s t w => decide (decision (wirePair s (wirePair t w)) = [true]))
    (wirePairPrefix bits) (wirePairSuffix bits)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierSourcePredicateRow_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (frontierSourcePredicateRow p width ruler decision) encBits encBits := by
  let input := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)
  have hs := fst encBits (Turing.MultiTapeTM.encPair encBits encBits)
  have ht := snd encBits (Turing.MultiTapeTM.encPair encBits encBits)
  have hp := wirePair_computableInPolyTime
  have hdecision := hd.comp (hp.comp (hs.prod (hp.comp (ht.fst'.prod ht.snd'))))
  have heq := bool_and' (unary_eq' (length_bits.comp hdecision) (const 1))
    (bitsGetDWithInput hdecision (const 0) false)
  let verdict := fun source tape word => decide (decision (wirePair source (wirePair tape word)) = [true])
  have hflag (w : List Bool) : decide (w = [true]) =
      (decide (w.length = 1) && w.getD 0 false) := by
    cases w with
    | nil => rfl
    | cons b w => cases w <;> cases b <;> rfl
  have heval : ComputableInPolyTime (fun x : List Bool × List Bool × List Bool =>
      verdict x.1 x.2.1 x.2.2) input encBool := by
    apply heq.of_enc_eq
    intro x
    simp only [verdict, Function.comp_def, hflag]
  have hrow := frontierComposedPredicateRow_computableInPolyTime p (decision := verdict)
    hw (length_bits.comp hr) heval
  exact hrow.comp (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)

namespace BinaryPolynomial

open UniqueGames.DKKMS

def frontierCanonicalBRow (flags bits : List Bool) : List Bool :=
  let flip := frontierComposedFirstSatBit flags bits
  (List.range flags.length).map fun i => flags.getD i false && Bool.xor (bits.getD i false) flip

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCanonicalBRow_computableInPolyTime :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierCanonicalBRow x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hf := fst encBits encBits
  have hb := snd encBits encBits
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hmask := bitsGetDWithInput (hf.comp hx) hi false
  have hvalue := bitsGetDWithInput (hb.comp hx) hi false
  have hbit := bool_and' hmask (bool_xor.comp
    (hvalue.prod (frontierComposedFirstSatBit_computableInPolyTime.comp hx)))
  unfold frontierCanonicalBRow
  exact mapToBitsWithInput (range.comp (length_bits.comp hf))
    (f := fun x i => x.1.getD i false &&
      Bool.xor (x.2.getD i false) (frontierComposedFirstSatBit x.1 x.2))
    (by simpa only [Function.comp_def] using hbit)

/-- Return the outer tape and canonical B row as a key, paired with the folding bit. -/
def frontierComposedBQuery (p : ℕ) (width : List Bool → ℕ)
    (ruler decision : List Bool → List Bool) (k : Fin 7) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let tape := wirePairSuffix bits
  let r := (ruler source).length
  let flags := frontierSourcePredicateRow p width ruler decision bits
  let row := frontierComposedBRow p k tape r (width source)
  wirePair (wirePair (tape.take r) (frontierCanonicalBRow flags row))
    [frontierComposedFirstSatBit flags row]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedBQuery_computableInPolyTime (p : ℕ) {width : List Bool → ℕ}
    {ruler decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) (k : Fin 7) :
    ComputableInPolyTime (frontierComposedBQuery p width ruler decision k) encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime
  have ht := wirePairSuffix_computableInPolyTime
  have houter := length_bits.comp (hr.comp hs)
  have hrows := (frontierSourcePredicateRow_computableInPolyTime p hw hr hd).prod
    ((frontierComposedBRow_computableInPolyTime p k).comp (ht.prod (houter.prod (hw.comp hs))))
  have hkey := wirePair_computableInPolyTime.comp ((bitsTakeWithInput ht houter).prod
    (frontierCanonicalBRow_computableInPolyTime.comp hrows))
  have hflag : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  apply (wirePair_computableInPolyTime.comp
    (hkey.prod (hflag.comp (frontierComposedFirstSatBit_computableInPolyTime.comp hrows)))).of_enc_eq
  intro bits
  simp only [frontierComposedBQuery, Function.comp_def]

end BinaryPolynomial

end PCP.HarshaSudan
