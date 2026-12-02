import ForMathlib.Complexity.UnaryGateShift
import PCP.HarshaSudan.Encoded.Circuit.FrontierReader
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# Hardwiring the fixed prefix of a serialized circuit

The binder adds constant gates for known inputs and copies the live inputs
before shifting the original gate references. It acts directly on unary
wire numbers and has a polynomial-time certificate for all bit words.
-/

namespace PCP.HarshaSudan

open ForMathlib.UnaryGateShift

open BinaryPolynomial in
theorem dropUnaryProgram_frontierUnaryCode (n : ℕ) (tail : List Bool) :
    dropUnaryProgram (frontierUnaryCode n ++ tail) = tail := by
  simp [dropUnaryProgram, frontierUnaryCode, List.append_assoc,
    List.takeWhile_append_of_pos, List.drop_append]

open BinaryPolynomial in
theorem dropGateProgram_unaryFields (b₀ b₁ b₂ : Bool) (x y : ℕ) (tail : List Bool) :
    dropGateProgram ([b₀, b₁, b₂] ++ frontierUnaryCode x ++ frontierUnaryCode y ++ tail) =
      tail := by
  simp only [dropGateProgram, List.append_assoc, List.cons_append, List.nil_append, List.drop,
    dropUnaryProgram_frontierUnaryCode]

/-- Skipping the first `i` complete gate records leaves any trailing data intact. -/
theorem dropGate_iterate_stream_append {Gate : Type} (encode : Gate → List Bool)
    (hdrop : ∀ gate tail, dropGateProgram (encode gate ++ tail) = tail)
    (gates : List Gate) (i : ℕ) (hi : i ≤ gates.length) (tail : List Bool) :
    (dropGateProgram^[i]) (gates.flatMap encode ++ tail) =
      (gates.drop i).flatMap encode ++ tail := by
  induction i generalizing gates with
  | zero => rfl
  | succ i ih =>
    cases gates with
    | nil => simp at hi
    | cons gate gates =>
      rw [Function.iterate_succ_apply]
      simp only [List.flatMap_cons, List.append_assoc, hdrop, List.drop_succ_cons]
      exact ih gates (Nat.le_of_succ_le_succ hi)

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Shifting gate references discards the extra prefix when reading each wire. -/
theorem frontierEvalCode_shift (extra inputs : List Bool) (gates : List (Op × List ℕ)) :
    evalCode interpretation false (extra ++ inputs)
        (gates.map fun gate => (gate.1, gate.2.map (extra.length + ·))) =
      extra ++ evalCode interpretation false inputs gates := by
  induction gates generalizing inputs with
  | nil => rfl
  | cons gate gates ih =>
    have hstep : evalCodeStep interpretation false
        (extra ++ inputs, gate.1, gate.2.map (extra.length + ·)) =
      extra ++ evalCodeStep interpretation false (inputs, gate) := by
      obtain ⟨op, refs⟩ := gate
      simp only [evalCodeStep, List.append_assoc, List.getElem?_map]
      congr 2
      apply congrArg (fun readings => [interpretation op readings])
      funext i
      cases h : refs[i.val]? with
      | none => rfl
      | some j =>
        simp only [Option.map_some, Option.elim_some, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        simp
    simp only [List.map_cons, evalCode, List.foldl_cons] at ⊢
    rw [hstep]
    exact ih _

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Evaluating a block of constant gates appends the specified values. -/
theorem frontierEvalCode_constants (fixed inputs : List Bool) :
    evalCode interpretation false inputs (fixed.map (fun b => (.const b, []))) =
      inputs ++ fixed := by
  induction fixed generalizing inputs with
  | nil => exact (List.append_nil inputs).symm
  | cons b fixed ih =>
    change evalCode interpretation false (inputs ++ [b])
      (fixed.map (fun b => (.const b, []))) = inputs ++ b :: fixed
    simpa only [List.append_assoc, List.singleton_append] using ih (inputs ++ [b])

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- A block of copy gates appends the indicated live input values. -/
theorem frontierEvalCode_copies (inputs acc : List Bool) (indices : List ℕ)
    (h : ∀ i ∈ indices, i < inputs.length) :
    evalCode interpretation false (inputs ++ acc) (indices.map (fun i => (.and, [i, i]))) =
      inputs ++ acc ++ indices.map (inputs.getD · false) := by
  induction indices generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons i indices ih =>
    have hi : i < inputs.length := h i (List.mem_cons_self ..)
    have htail (j : ℕ) (hj : j ∈ indices) : j < inputs.length :=
      h j (List.mem_cons_of_mem _ hj)
    have hstep : evalCodeStep interpretation false (inputs ++ acc, .and, [i, i]) =
        inputs ++ acc ++ [inputs.getD i false] := by
      change inputs ++ acc ++
        [(inputs ++ acc).getD i false && (inputs ++ acc).getD i false] = _
      rw [List.getD_append _ _ _ _ hi, Bool.and_self]
    change evalCode interpretation false
      (evalCodeStep interpretation false (inputs ++ acc, .and, [i, i]))
      (indices.map (fun j => (.and, [j, j]))) = _
    rw [hstep, List.append_assoc, ih _ htail]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- The constant and copy gates feed the relocated body the specified
prefix followed by the original live inputs. -/
theorem frontierEvalCode_bindPrefix (fixed inputs : List Bool) (gates : List (Op × List ℕ)) :
    evalCode interpretation false inputs
      (fixed.map (fun b => (.const b, [])) ++
        (List.range inputs.length).map (fun i => (.and, [i, i])) ++
        gates.map (fun gate => (gate.1, gate.2.map (inputs.length + ·)))) =
      inputs ++ evalCode interpretation false (fixed ++ inputs) gates := by
  rw [evalCode_append, evalCode_append, frontierEvalCode_constants, frontierEvalCode_copies,
    List.map_getD_range, List.append_assoc, frontierEvalCode_shift]
  exact fun _ hi => List.mem_range.mp hi

open Cslib.Circuits.Boolean BinaryPolynomial in
/-- Serialize a gate after adding the prefix width to its bounded wire references. -/
def frontierShiftedGateBits (cap width : ℕ) (gate : Op × List ℕ) : List Bool :=
  let i := frontierUnaryCode (width + min cap (gate.2.getD 0 0))
  let j := frontierUnaryCode (width + min cap (gate.2.getD 1 0))
  match gate.1 with
  | .const b => [!b, false, true] ++ (frontierUnaryCode width ++ frontierUnaryCode width)
  | .not => [true, true, true] ++ (i ++ i)
  | .and => [true, false, false] ++ (i ++ j)
  | .or => [false, false, false] ++ (i ++ j)

open Cslib.Circuits.Boolean BinaryPolynomial in
theorem gateShiftFold_frontierGateBits (cap width : ℕ) (gate : Op × List ℕ)
    (out : List Bool) :
    (frontierGateBits cap gate).foldl (gateShiftNext width) (0, out) =
      (0, out ++ frontierShiftedGateBits cap width gate) := by
  obtain ⟨op, refs⟩ := gate
  cases op with
  | const b => exact gateShiftFold_gate width (!b) false true 0 0 out
  | not => exact gateShiftFold_gate width true true true _ _ out
  | and => exact gateShiftFold_gate width true false false _ _ out
  | or => exact gateShiftFold_gate width false false false _ _ out

open Cslib.Circuits.Boolean BinaryPolynomial in
theorem gateShiftFold_frontierGateStream (cap width : ℕ) (gates : List (Op × List ℕ))
    (out : List Bool) :
    (gates.flatMap (frontierGateBits cap)).foldl (gateShiftNext width) (0, out) =
      (0, out ++ gates.flatMap (frontierShiftedGateBits cap width)) := by
  induction gates generalizing out with
  | nil => simp
  | cons gate gates ih =>
    simp only [List.flatMap_cons, List.foldl_append, gateShiftFold_frontierGateBits, ih,
      List.append_assoc]

open Cslib.Circuits.Boolean BinaryPolynomial in
/-- The existing reader skips a relocated gate, including the padding on
the unused fields of a constant gate. -/
theorem dropGateProgram_frontierShiftedGateBits (cap width : ℕ) (gate : Op × List ℕ)
    (tail : List Bool) :
    dropGateProgram (frontierShiftedGateBits cap width gate ++ tail) = tail := by
  obtain ⟨op, refs⟩ := gate
  cases op <;>
    simpa only [frontierShiftedGateBits, List.append_assoc] using
      dropGateProgram_unaryFields _ _ _ _ _ tail

open Cslib.Circuits.Boolean BinaryPolynomial in
/-- The existing Tseitin reader sees the same operation and the two
offset wire references in a relocated gate. -/
theorem frontierReadGateLiteral_frontierShiftedGateBits
    (cap width output : ℕ) (gate : Op × List ℕ) (cl j : Fin 3) (tail : List Bool) :
    frontierReadGateLiteral output cl j (frontierShiftedGateBits cap width gate ++ tail) =
      (tseitinClause gate.1 output (width + min cap (gate.2.getD 0 0))
        (width + min cap (gate.2.getD 1 0)) cl)[j.val]?.getD (0, false) := by
  have hlen (n : ℕ) (rest : List Bool) :
      ((frontierUnaryCode n ++ rest).takeWhile id).length = n := by
    simp [frontierUnaryCode, List.append_assoc, List.takeWhile_append_of_pos]
  obtain ⟨op, refs⟩ := gate
  cases op <;>
    simp only [frontierReadGateLiteral, frontierReadGateOp, frontierShiftedGateBits,
      List.append_assoc, List.cons_append, List.nil_append, List.drop, hlen,
      dropUnaryProgram_frontierUnaryCode]
  case const b => cases b <;> fin_cases cl <;> rfl
  all_goals first | rfl | (fin_cases cl <;> rfl)

/-- Bind fixed inputs in a unary gate stream prefixed by a terminated unary
gate count. The output starts with one constant per fixed bit and one copy
gate per live input, followed by the relocated body. -/
def frontierBindPrefix (fixed : List Bool) (live : ℕ) (code : List Bool) : List Bool :=
  let count := code.takeWhile id
  let body := code.drop (count.length + 1)
  let constants := fixed.flatMap fun b => [!b, false, true, false, false]
  let copies := (List.range live).flatMap fun i =>
    let ref := List.replicate i true ++ [false]
    [true, false, false] ++ (ref ++ ref)
  List.replicate fixed.length true ++ List.replicate live true ++ count ++ [false] ++
    constants ++ copies ++ gateShiftWord live body

open BinaryPolynomial in
theorem frontierBindPrefix_framed (fixed : List Bool) (live count : ℕ) (body : List Bool) :
    frontierBindPrefix fixed live (frontierUnaryCode count ++ body) =
      frontierUnaryCode (fixed.length + live + count) ++
        (fixed.flatMap fun b => [!b, false, true, false, false]) ++
        ((List.range live).flatMap fun i =>
          [true, false, false] ++ (frontierUnaryCode i ++ frontierUnaryCode i)) ++
        gateShiftWord live body := by
  have hcount : ((List.replicate count true ++ [false]) ++ body).takeWhile id =
      List.replicate count true := by
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  simp only [frontierBindPrefix, frontierUnaryCode, hcount, List.length_replicate,
    ← List.replicate_add]
  rw [show count + 1 = (List.replicate count true ++ [false]).length by simp,
    List.drop_append_length]

open Cslib.Circuits.Boolean BinaryPolynomial in
theorem frontierBindPrefix_circuitBits (fixed : List Bool) (live n : ℕ)
    (gates : List (Op × List ℕ)) (outputs : List ℕ) :
    let cap := n + gates.length
    let out := frontierUnaryCode (live + min cap (outputs.getD 0 0))
    frontierBindPrefix fixed live (frontierCircuitBits (n, gates, outputs)) =
      frontierUnaryCode (fixed.length + live + (gates.length + 1)) ++
        (fixed.flatMap fun b => [!b, false, true, false, false]) ++
        ((List.range live).flatMap fun i =>
          [true, false, false] ++ (frontierUnaryCode i ++ frontierUnaryCode i)) ++
        (gates.flatMap (frontierShiftedGateBits cap live) ++ [true, false, false] ++ (out ++ out)) := by
  dsimp only [frontierCircuitBits]
  rw [frontierBindPrefix_framed, gateShiftWord, List.foldl_append, gateShiftFold_frontierGateStream]
  have hout := gateShiftFold_gate live true false false
    (min (n + gates.length) (outputs.getD 0 0))
    (min (n + gates.length) (outputs.getD 0 0))
    (gates.flatMap (frontierShiftedGateBits (n + gates.length) live))
  simp only [frontierUnaryCode, List.nil_append, List.append_assoc] at hout ⊢
  rw [hout]

open Cslib.Circuits.Boolean BinaryPolynomial in
theorem frontierBindPrefix_circuitBits_gateCount (fixed : List Bool) (live n : ℕ)
    (gates : List (Op × List ℕ)) (outputs : List ℕ) :
    ((frontierBindPrefix fixed live (frontierCircuitBits (n, gates, outputs))).takeWhile id).length =
      fixed.length + live + (gates.length + 1) := by
  rw [frontierBindPrefix_circuitBits]
  simp only [frontierUnaryCode, List.append_assoc]
  rw [List.takeWhile_append_of_pos (by simp)]
  simp

open Cslib.Circuits.Boolean BinaryPolynomial in
/-- The gate reader can address the original body after the new constant
and copy gates, including the final gate that copies the output. -/
theorem frontierGateSuffix_frontierBindPrefix (fixed : List Bool) (live n : ℕ)
    (gates : List (Op × List ℕ)) (outputs : List ℕ) (index : ℕ) (hi : index ≤ gates.length) :
    let cap := n + gates.length
    let out := frontierUnaryCode (live + min cap (outputs.getD 0 0))
    frontierGateSuffix (fixed.length + live + index)
        (frontierBindPrefix fixed live (frontierCircuitBits (n, gates, outputs))) =
      (gates.drop index).flatMap (frontierShiftedGateBits cap live) ++
        ([true, false, false] ++ (out ++ out)) := by
  rw [frontierBindPrefix_circuitBits]
  dsimp only [frontierGateSuffix]
  simp only [List.append_assoc, dropUnaryProgram_frontierUnaryCode]
  rw [show fixed.length + live + index = index + (live + fixed.length) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply]
  let constants := fun b : Bool => [!b, false, true, false, false]
  let copies := fun i : ℕ =>
    [true, false, false] ++ (frontierUnaryCode i ++ frontierUnaryCode i)
  have hc : ∀ b tail, dropGateProgram (constants b ++ tail) = tail := fun b tail => by
    change dropGateProgram
      ([!b, false, true] ++ frontierUnaryCode 0 ++ frontierUnaryCode 0 ++ tail) = tail
    exact dropGateProgram_unaryFields (!b) false true 0 0 tail
  have hl : ∀ i tail, dropGateProgram (copies i ++ tail) = tail := fun i tail => by
    simpa only [copies, List.append_assoc] using
      dropGateProgram_unaryFields true false false i i tail
  have hfixed (tail : List Bool) :
      (dropGateProgram^[fixed.length]) (fixed.flatMap constants ++ tail) = tail := by
    simpa using dropGate_iterate_stream_append constants hc fixed fixed.length le_rfl tail
  have hlive (tail : List Bool) :
      (dropGateProgram^[live]) ((List.range live).flatMap copies ++ tail) = tail := by
    have h := dropGate_iterate_stream_append copies hl (List.range live) (List.range live).length
      le_rfl tail
    rwa [List.drop_length, List.flatMap_nil, List.nil_append, List.length_range] at h
  rw [hfixed, hlive]
  exact dropGate_iterate_stream_append _ (dropGateProgram_frontierShiftedGateBits _ _) gates index
    hi _

open Cslib.Circuits.Boolean BinaryPolynomial in
/-- On a hardwired stream, a native Tseitin literal of an original gate
uses its shifted output wire and relocated input references. -/
theorem frontierReadGateLiteral_frontierBindPrefix (fixed : List Bool) (live n : ℕ)
    (gates : List (Op × List ℕ)) (outputs : List ℕ) (index : Fin gates.length)
    (cl j : Fin 3) :
    let rank := fixed.length + live + index.val
    let cap := n + gates.length
    let gate := gates[index.val]
    frontierReadGateLiteral (live + rank) cl j
        (frontierGateSuffix rank
          (frontierBindPrefix fixed live (frontierCircuitBits (n, gates, outputs)))) =
      (tseitinClause gate.1 (live + rank) (live + min cap (gate.2.getD 0 0))
        (live + min cap (gate.2.getD 1 0)) cl)[j.val]?.getD (0, false) := by
  dsimp only
  rw [frontierGateSuffix_frontierBindPrefix fixed live n gates outputs index.val index.isLt.le,
    List.drop_eq_getElem_cons index.isLt, List.flatMap_cons, List.append_assoc,
    frontierReadGateLiteral_frontierShiftedGateBits]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierBindPrefix_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool => frontierBindPrefix p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := by
  let rest := encPair encUnary encBits
  have hf := fst encBits rest
  have hl := (snd encBits rest).fst'
  have hc := (snd encBits rest).snd'
  have hcount := (listToBits.comp (takeWhileWithInput (pred := fun _ b => b)
    bitsToList (snd encBits encBool))).comp hc
  have hb := bitsDropWithInput hc (unary_add' (length_bits.comp hcount) (const 1))
  have ruler := bitsReplicate true
  have hhead := bitsAppend (bitsAppend (bitsAppend (ruler.comp (length_bits.comp hf))
    (ruler.comp hl)) hcount) (const [false])
  let input := encPair encBits rest
  have hconst := flatMapToBitsWithInput
    (f := fun (_ : List Bool × ℕ × List Bool) b => [!b, false, true, false, false])
    (bitsToList.comp hf)
    (bitsCons (bool_not.comp (snd input encBool)) (const [false, true, false, false]))
  have href := bitsAppend (ruler.comp (snd input encUnary)) (const [false])
  have hcopy := flatMapToBitsWithInput
    (f := fun (_ : List Bool × ℕ × List Bool) i =>
      let ref := List.replicate i true ++ [false]
      [true, false, false] ++ (ref ++ ref))
    (range.comp hl) (bitsAppend (const [true, false, false]) (bitsAppend href href))
  have hshift := gateShiftWord_computableInPolyTime.comp (hl.prod hb)
  exact (bitsAppend (bitsAppend (bitsAppend hhead hconst) hcopy) hshift).of_enc_eq fun _ => rfl

/-- Bind the prefix of a circuit encoded as `wirePair fixed (wirePair live code)`,
where the length of `live` gives the number of unbound inputs. -/
def bindPrefixProgram (z : List Bool) : List Bool :=
  let fixed := UniqueGames.DKKMS.wirePairPrefix z
  let live := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let code := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z)
  frontierBindPrefix fixed live.length code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem bindPrefixProgram_computableInPolyTime :
    ComputableInPolyTime bindPrefixProgram encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hlive := head.comp tail
  have hcode := tail.comp tail
  exact (frontierBindPrefix_computableInPolyTime.comp
    (head.prod ((length_bits.comp hlive).prod hcode))).of_enc_eq fun _ => rfl

open UniqueGames.DKKMS in
theorem frontierBindPrefix_eq_program (fixed live code : List Bool) :
    frontierBindPrefix fixed live.length code = bindPrefixProgram (wirePair fixed (wirePair live code)) := by
  simp only [bindPrefixProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open UniqueGames.DKKMS in
/-- Generate the serialized circuit at the full input width and bind the
context, leaving the prescribed number of live inputs. -/
def frontierCircuitWithContext (context : List Bool → List Bool) (width : List Bool → ℕ)
    (gen : List Bool → List Bool) (bits : List Bool) : List Bool :=
  let fixed := wirePair (context bits) []
  let live := width bits
  frontierBindPrefix fixed live ((gen (List.replicate (fixed.length + live) true)).drop 1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierCircuitWithContext_computableInPolyTime
    {context : List Bool → List Bool} {width : List Bool → ℕ} {gen : List Bool → List Bool}
    (hc : ComputableInPolyTime context encBits encBits)
    (hw : ComputableInPolyTime width encBits encUnary)
    (hg : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (frontierCircuitWithContext context width gen) encBits encBits := by
  have hfixed := wirePair_computableInPolyTime.comp (hc.prod (const []))
  have hn := (bitsReplicate true).comp (unary_add' (length_bits.comp hfixed) hw)
  have hcode := bitsDropWithInput (hg.comp hn) (const 1)
  exact (frontierBindPrefix_computableInPolyTime.comp (hfixed.prod (hw.prod hcode))).of_enc_eq fun _ => rfl

end PCP.HarshaSudan
