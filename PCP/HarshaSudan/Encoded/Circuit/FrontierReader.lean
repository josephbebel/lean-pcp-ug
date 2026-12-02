import PCP.HarshaSudan.Encoded.Circuit.FrontierGenerator
import PCP.HarshaSudan.AroraSafra.FrontierTseitinCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

/-- Remove a unary field and its delimiter. -/
def dropUnaryProgram (bits : List Bool) : List Bool :=
  bits.drop ((bits.takeWhile id).length + 1)

/-- Remove the three header bits and two unary references of one gate. -/
def dropGateProgram (bits : List Bool) : List Bool :=
  dropUnaryProgram (dropUnaryProgram (bits.drop 3))

theorem dropGateProgram_length_le (bits : List Bool) :
    (dropGateProgram bits).length ≤ bits.length := by
  simp only [dropGateProgram, dropUnaryProgram, List.length_drop]
  omega

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem circuitLeadingOnes_computableInPolyTime :
    ComputableInPolyTime (fun bits : List Bool => bits.takeWhile id) encBits encBits := by
  exact (listToBits.comp (takeWhileWithInput (pred := fun _ b => b)
    bitsToList (snd encBits encBool))).of_enc_eq fun _ => rfl

theorem dropUnaryProgram_computableInPolyTime :
    ComputableInPolyTime dropUnaryProgram encBits encBits := by
  exact bitsDropWithInput (id' (encIn := encBits))
    (unary_add' (length_bits.comp circuitLeadingOnes_computableInPolyTime) (const 1))

theorem dropGateProgram_computableInPolyTime :
    ComputableInPolyTime dropGateProgram encBits encBits := by
  exact dropUnaryProgram_computableInPolyTime.comp
    (dropUnaryProgram_computableInPolyTime.comp (bitsDropWithInput (id' (encIn := encBits)) (const 3)))

/-- Skip the gate count and the first `index` gates of the circuit code. -/
def frontierGateSuffix (index : ℕ) (code : List Bool) : List Bool :=
  (dropGateProgram^[index]) (dropUnaryProgram code)

/-- Iterating the reader skips the corresponding number of serialized gates. -/
theorem dropGate_iterate_stream {Gate : Type} (encode : Gate → List Bool)
    (hdrop : ∀ gate tail, dropGateProgram (encode gate ++ tail) = tail)
    (gates : List Gate) (i : ℕ) :
    (dropGateProgram^[i]) (gates.flatMap encode) =
      (gates.drop i).flatMap encode := by
  induction i generalizing gates with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases gates with
    | nil => simpa [dropGateProgram, dropUnaryProgram] using ih []
    | cons gate gates =>
      simp only [List.flatMap_cons, hdrop, List.drop_succ_cons]
      exact ih gates

open BinaryPolynomial Cslib.Circuits.Boolean in
theorem dropGateProgram_frontierGateBits (cap : ℕ) (gate : Op × List ℕ) (tail : List Bool) :
    dropGateProgram (frontierGateBits cap gate ++ tail) = tail := by
  have hdrop (n : ℕ) (rest : List Bool) :
      dropUnaryProgram (frontierUnaryCode n ++ rest) = rest := by
    simp [dropUnaryProgram, frontierUnaryCode, List.append_assoc,
      List.takeWhile_append_of_pos, List.drop_append]
  obtain ⟨op, refs⟩ := gate
  cases op <;> simp [frontierGateBits, dropGateProgram, List.append_assoc, hdrop]
  rfl

open BinaryPolynomial Cslib.Circuits.Boolean in
/-- The reader leaves the output-copy gate in place when it skips the native gates. -/
theorem frontierGateSuffix_circuitBits (n : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (index : ℕ) (hi : index ≤ code.1.length) :
    let cap := n + code.1.length
    let output := frontierUnaryCode (min cap (code.2.getD 0 0))
    frontierGateSuffix index (frontierCircuitBits (n, code)) =
      (code.1.drop index).flatMap (frontierGateBits cap) ++
        ([true, false, false] ++ (output ++ output)) := by
  have hdrop (count : ℕ) (rest : List Bool) :
      dropUnaryProgram (frontierUnaryCode count ++ rest) = rest := by
    simp [dropUnaryProgram, frontierUnaryCode, List.append_assoc,
      List.takeWhile_append_of_pos, List.drop_append]
  simp only [frontierGateSuffix, frontierCircuitBits, hdrop]
  generalize n + code.1.length = cap
  generalize ([true, false, false] ++
    (frontierUnaryCode (min cap (code.2.getD 0 0)) ++
      frontierUnaryCode (min cap (code.2.getD 0 0)))) = tail
  generalize code.1 = gates at hi ⊢
  induction index generalizing gates with
  | zero => rfl
  | succ index ih =>
    cases gates with
    | nil => simp at hi
    | cons gate gates =>
      rw [Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
        dropGateProgram_frontierGateBits, List.drop_succ_cons]
      exact ih gates (by simpa using hi)

open BinaryPolynomial Cslib.Circuits.Boolean in
theorem frontierGateSuffix_circuitBits_atGate (n : ℕ)
    (code : List (Op × List ℕ) × List ℕ) (index : Fin code.1.length) :
    let cap := n + code.1.length
    let output := frontierUnaryCode (min cap (code.2.getD 0 0))
    frontierGateSuffix index.val (frontierCircuitBits (n, code)) =
      frontierGateBits cap code.1[index.val] ++
        ((code.1.drop (index.val + 1)).flatMap (frontierGateBits cap) ++
          ([true, false, false] ++ (output ++ output))) := by
  dsimp only
  rw [frontierGateSuffix_circuitBits n code index.val index.isLt.le,
    List.drop_eq_getElem_cons index.isLt, List.flatMap_cons, List.append_assoc]

open Cslib.Circuits.Boolean in
/-- Decode the operation in the three-bit header of a serialized Frontier gate. -/
def frontierReadGateOp (bits : List Bool) : Op :=
  let op := bits[0]?.getD false
  if bits[2]?.getD false then
    if bits[1]?.getD false then .not else .const (!op)
  else if op then .and else .or

open BinaryPolynomial Cslib.Circuits.Boolean in
theorem frontierReadGateOp_frontierGateBits (cap : ℕ) (gate : Op × List ℕ)
    (tail : List Bool) :
    frontierReadGateOp (frontierGateBits cap gate ++ tail) = gate.1 := by
  obtain ⟨op, refs⟩ := gate
  cases op <;> simp [frontierReadGateOp, frontierGateBits]

open Cslib.Circuits.Boolean in
/-- Read one literal from the native Tseitin table for a serialized gate. -/
def frontierReadGateLiteral (output : ℕ) (cl j : Fin 3) (bits : List Bool) : ℕ × Bool :=
  let refs := bits.drop 3
  let left := (refs.takeWhile id).length
  let right := ((dropUnaryProgram refs).takeWhile id).length
  (tseitinClause (frontierReadGateOp bits) output left right cl)[j.val]?.getD (0, false)

open BinaryPolynomial Cslib.Circuits.Boolean in
theorem frontierReadGateLiteral_frontierGateBits (cap output : ℕ) (gate : Op × List ℕ)
    (cl j : Fin 3) (tail : List Bool) :
    frontierReadGateLiteral output cl j (frontierGateBits cap gate ++ tail) =
      (tseitinClause gate.1 output (min cap (gate.2.getD 0 0))
        (min cap (gate.2.getD 1 0)) cl)[j.val]?.getD (0, false) := by
  have hlen (n : ℕ) (rest : List Bool) :
      ((frontierUnaryCode n ++ rest).takeWhile id).length = n := by
    simp [frontierUnaryCode, List.append_assoc, List.takeWhile_append_of_pos]
  have hdrop (n : ℕ) (rest : List Bool) :
      dropUnaryProgram (frontierUnaryCode n ++ rest) = rest := by
    simp [dropUnaryProgram, hlen, frontierUnaryCode, List.append_assoc, List.drop_append]
  simp only [frontierReadGateLiteral, frontierReadGateOp_frontierGateBits]
  obtain ⟨op, refs⟩ := gate
  cases op <;> simp only [frontierGateBits, List.append_assoc, List.cons_append,
    List.nil_append, List.drop, hlen, hdrop]
  all_goals first | rfl | (fin_cases cl <;> rfl)

/-- Read the native Tseitin literal at a cube rank from the emitter's bit format.
The header counts the extra output-copy gate, whose input names the designated output. -/
def frontierReadCircuitLiteral (n rank : ℕ) (j : Fin 3) (bits : List Bool) : ℕ × Bool :=
  let count := (bits.takeWhile id).length - 1
  let selected := rank % (3 * count + 1)
  if selected = 0 then
    (((frontierGateSuffix count bits).drop 3).takeWhile id |>.length, true)
  else
    let i := (selected - 1) / 3
    let cl : Fin 3 := ⟨(selected - 1) % 3, Nat.mod_lt _ (by decide)⟩
    frontierReadGateLiteral (n + i) cl j (frontierGateSuffix i bits)

open BinaryPolynomial Cslib.Circuits.Boolean in
theorem frontierReadCircuitLiteral_output (n rank : ℕ)
    (code : List (Op × List ℕ) × List ℕ) (j : Fin 3)
    (h : rank % (3 * code.1.length + 1) = 0) :
    frontierReadCircuitLiteral n rank j (frontierCircuitBits (n, code)) =
      (min (n + code.1.length) (code.2.getD 0 0), true) := by
  have hcount : ((frontierCircuitBits (n, code)).takeWhile id).length =
      code.1.length + 1 := by
    simp [frontierCircuitBits, frontierUnaryCode, List.append_assoc,
      List.takeWhile_append_of_pos]
  simp only [frontierReadCircuitLiteral, hcount, Nat.add_sub_cancel, h, ite_true]
  rw [frontierGateSuffix_circuitBits n code _ (Nat.le_refl _), List.drop_length]
  simp [frontierUnaryCode, List.append_assoc, List.takeWhile_append_of_pos]

open BinaryPolynomial Cslib.Circuits.Boolean in
theorem frontierReadCircuitLiteral_gate (n rank : ℕ)
    (code : List (Op × List ℕ) × List ℕ) (j : Fin 3)
    (h : rank % (3 * code.1.length + 1) ≠ 0) :
    let offset := rank % (3 * code.1.length + 1) - 1
    let i := offset / 3
    let gate := code.1[i]?.getD (.const false, [])
    let cap := n + code.1.length
    let cl : Fin 3 := ⟨offset % 3, Nat.mod_lt _ (by decide)⟩
    frontierReadCircuitLiteral n rank j (frontierCircuitBits (n, code)) =
      (tseitinClause gate.1 (n + i) (min cap (gate.2.getD 0 0))
        (min cap (gate.2.getD 1 0)) cl)[j.val]?.getD (0, false) := by
  have hcount : ((frontierCircuitBits (n, code)).takeWhile id).length =
      code.1.length + 1 := by
    simp [frontierCircuitBits, frontierUnaryCode, List.append_assoc,
      List.takeWhile_append_of_pos]
  let selected := rank % (3 * code.1.length + 1)
  have hs : selected < 3 * code.1.length + 1 := Nat.mod_lt _ (by omega)
  have hi : (selected - 1) / 3 < code.1.length := by omega
  simp only [frontierReadCircuitLiteral, hcount, Nat.add_sub_cancel, h, ite_false]
  rw [frontierGateSuffix_circuitBits_atGate n code ⟨_, hi⟩,
    frontierReadGateLiteral_frontierGateBits, List.getElem?_eq_getElem hi]
  rfl

open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierReadCircuitLiteral_code {n : ℕ} [NeZero n]
    (c : Circuit signature n 1) (rank : ℕ) (j : Fin 3) :
    frontierReadCircuitLiteral n rank j (frontierCircuitBits (n, c.code)) =
      AroraSafra.frontierCodeLiteralAtRank n c.code rank j := by
  have hv := (Circuit.isSome_ofCode_iff (n := n) (m := 1) (code := c.code)).mp (by simp)
  by_cases hz : rank % (3 * c.code.1.length + 1) = 0
  · rw [frontierReadCircuitLiteral_output n rank c.code j hz]
    simp only [AroraSafra.frontierCodeLiteralAtRank, hz, ite_true]
    have hout : c.code.2.getD 0 0 = (c.outputs 0).toNat := by
      simp [Circuit.code, List.ofFn_succ]
    have hhead : c.code.2.headD 0 = (c.outputs 0).toNat := by
      simp [Circuit.code, List.ofFn_succ]
    have ho := hv.2.2 (c.outputs 0).toNat (by simp [Circuit.code])
    rw [hout, hhead, min_eq_right ho.le]
  · rw [frontierReadCircuitLiteral_gate n rank c.code j hz]
    simp only [AroraSafra.frontierCodeLiteralAtRank, hz, ite_false]
    let selected := rank % (3 * c.code.1.length + 1)
    let i := (selected - 1) / 3
    have hs : selected < 3 * c.code.1.length + 1 := Nat.mod_lt _ (by omega)
    have hi : i < c.code.1.length := by dsimp [i]; omega
    have hi' : (rank % (3 * c.code.1.length + 1) - 1) / 3 < c.code.1.length := hi
    simp only [List.getElem?_eq_getElem hi', Option.getD_some]
    obtain ⟨_, hargs⟩ := hv.1.getElem i hi
    have href (k : ℕ) : c.code.1[i].2.getD k 0 ≤ n + c.code.1.length := by
      by_cases hk : k < c.code.1[i].2.length
      · rw [List.getD_eq_getElem _ _ hk]
        have h := hargs _ (List.getElem_mem hk)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
        exact Nat.zero_le _
    have hleft := min_eq_right (href 0)
    have hright := min_eq_right (href 1)
    dsimp only [i, selected] at hleft hright
    rw [hleft, hright]

open Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
theorem nativeTseitinClauseLiteral_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {output left right : α → ℕ}
    (ho : ComputableInPolyTime output enc encUnary)
    (hl : ComputableInPolyTime left enc encUnary)
    (hr : ComputableInPolyTime right enc encUnary)
    (op : Op) (cl j : Fin 3) :
    ComputableInPolyTime (fun a =>
      (tseitinClause op (output a) (left a) (right a) cl)[j.val]?.getD (0, false))
      enc (encPair encUnary encBool) := by
  cases op with
  | const b =>
    cases b <;> fin_cases cl <;> fin_cases j <;> simp [tseitinClause] <;> first
      | exact ho.prod (const true)
      | exact ho.prod (const false)
  | not =>
    fin_cases cl <;> fin_cases j <;> simp [tseitinClause] <;> first
      | exact ho.prod (const true)
      | exact ho.prod (const false)
      | exact hl.prod (const true)
      | exact hl.prod (const false)
  | and | or =>
    fin_cases cl <;> fin_cases j <;> simp [tseitinClause] <;> first
      | exact ho.prod (const true)
      | exact ho.prod (const false)
      | exact hl.prod (const true)
      | exact hl.prod (const false)
      | exact hr.prod (const true)
      | exact hr.prod (const false)

open Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierReadGateLiteral_computableInPolyTime (cl j : Fin 3) :
    ComputableInPolyTime (fun p : ℕ × List Bool => frontierReadGateLiteral p.1 cl j p.2)
      (encPair encUnary encBits) (encPair encUnary encBool) := by
  have ho := fst encUnary encBits
  have hb := snd encUnary encBits
  have href := bitsDropWithInput hb (const 3)
  have hlen := length_bits.comp circuitLeadingOnes_computableInPolyTime
  have hl := hlen.comp href
  have hr := hlen.comp (dropUnaryProgram_computableInPolyTime.comp href)
  have hbit (i : ℕ) := bitsGetDWithInput hb (const i) false
  have htable := nativeTseitinClauseLiteral_computableInPolyTime ho hl hr
  have h := ComputableInPolyTime.ite' (hbit 2)
    (ComputableInPolyTime.ite' (hbit 1) (htable .not cl j)
      (ComputableInPolyTime.ite' (hbit 0) (htable (.const false) cl j)
        (htable (.const true) cl j)))
    (ComputableInPolyTime.ite' (hbit 0) (htable .and cl j) (htable .or cl j))
  apply h.of_enc_eq
  rintro ⟨output, bits⟩
  simp only [frontierReadGateLiteral, frontierReadGateOp, List.getD_eq_getElem?_getD]
  cases h0 : bits[0]?.getD false <;>
    cases h1 : bits[1]?.getD false <;>
    cases h2 : bits[2]?.getD false <;>
    simp [h0, h1, h2, Function.comp_def]

theorem frontierGateSuffix_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => frontierGateSuffix p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hi := fst encUnary encBits
  have hb := dropUnaryProgram_computableInPolyTime.comp (snd encUnary encBits)
  exact iterateWith_of_bounded_growth (step := fun (_ : Bool) bits => dropGateProgram bits)
    (const (encOut := encBool) false) hi hb
    (dropGateProgram_computableInPolyTime.comp (snd encBool encBits)) (.const 0)
    (fun _ bits => by simpa only [encBits_apply, Nat.add_zero] using dropGateProgram_length_le bits)

open UniqueGames.DKKMS

open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierReadCircuitLiteral_computableInPolyTime (j : Fin 3) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List Bool => frontierReadCircuitLiteral p.1 p.2.1 j p.2.2)
      (encPair encUnary (encPair encUnary encBits)) (encPair encUnary encBool) := by
  have hn := fst encUnary (encPair encUnary encBits)
  have hp := snd encUnary (encPair encUnary encBits)
  have hr := (fst encUnary encBits).comp hp
  have hb := (snd encUnary encBits).comp hp
  have hlen := length_bits.comp circuitLeadingOnes_computableInPolyTime
  have hc := unary_sub' (hlen.comp hb) (const 1)
  have hs := unary_mod' hr (unary_add' (unary_mul' (const 3) hc) (const 1))
  have houtput := frontierGateSuffix_computableInPolyTime.comp (hc.prod hb)
  have hunit := (hlen.comp (bitsDropWithInput houtput (const 3))).prod
    (const (encOut := encBool) true)
  have hoff := unary_sub' hs (const 1)
  have hi := unary_div' hoff (const 3)
  have hcl := unary_mod' hoff (const 3)
  have hgate := frontierGateSuffix_computableInPolyTime.comp (hi.prod hb)
  have hargs := (unary_add' hn hi).prod hgate
  have hlit (cl : Fin 3) := (frontierReadGateLiteral_computableInPolyTime cl j).comp hargs
  have h := ComputableInPolyTime.ite' (unary_eq' hs (const 0)) hunit
    (ComputableInPolyTime.ite' (unary_eq' hcl (const 0)) (hlit 0)
      (ComputableInPolyTime.ite' (unary_eq' hcl (const 1)) (hlit 1) (hlit 2)))
  apply h.of_enc_eq
  rintro ⟨n, rank, bits⟩
  simp only [frontierReadCircuitLiteral, Function.comp_def, decide_eq_true_eq]
  split_ifs with hz h0 h1
  · rfl
  all_goals
    congr 2
    apply Fin.ext
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega

def frontierSelectHead (bits yes no : List Bool) : List Bool :=
  match bits with
  | [] => []
  | b :: _ => if b then yes else no

/-- Entry `(cl, j)` of the Tseitin table `rawTseitinLiteral` of the gate at the head of a gate
stream. The input is `wirePair outputRuler gateSuffix`; the output is `wirePair variable [polarity]`, with
the variable in unary. -/
def frontierTseitinGateLiteral (cl j : Fin 3) (z : List Bool) : List Bool :=
  let output := List.replicate (wirePairPrefix z).length true
  let bits := wirePairSuffix z
  let refs := bits.drop 3
  let left := refs.takeWhile id
  let right := (dropUnaryProgram refs).takeWhile id
  let neg0 := (bits.drop 1).take 1
  let neg1 := (bits.drop 2).take 1
  let inv0 := frontierSelectHead neg0 [false] [true]
  let inv1 := frontierSelectHead neg1 [false] [true]
  let conjunction := ![
    ![wirePair output [false], wirePair left inv0, wirePair left inv0],
    ![wirePair output [false], wirePair right inv1, wirePair right inv1],
    ![wirePair output [true], wirePair left neg0, wirePair right neg1]] cl j
  let disjunction := ![
    ![wirePair output [true], wirePair left neg0, wirePair left neg0],
    ![wirePair output [true], wirePair right neg1, wirePair right neg1],
    ![wirePair output [false], wirePair left inv0, wirePair right inv1]] cl j
  frontierSelectHead bits conjunction disjunction

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSelectHead_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {s x y : α → List Bool} (hs : ComputableInPolyTime s enc encBits)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => frontierSelectHead (s a) (x a) (y a)) enc encBits := by
  have h := ComputableInPolyTime.ite' (bitsIsEmpty.comp hs) (const [])
    (ComputableInPolyTime.ite' (bitsGetDWithInput hs (const 0) false) hx hy)
  apply h.of_enc_eq
  intro a
  cases he : s a with
  | nil => simp [frontierSelectHead, he]
  | cons b bs => cases b <;> simp [frontierSelectHead, he, List.getD]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierTseitinGateLiteral_computableInPolyTime (cl j : Fin 3) :
    ComputableInPolyTime (frontierTseitinGateLiteral cl j) encBits encBits := by
  have hs := wirePairSuffix_computableInPolyTime
  have hf := wirePairPrefix_computableInPolyTime
  have hp {x y : List Bool → List Bool} (hx : ComputableInPolyTime x encBits encBits)
      (hy : ComputableInPolyTime y encBits encBits) :=
    wirePair_computableInPolyTime.comp (hx.prod hy)
  have ho := (bitsReplicate true).comp (length_bits.comp hf)
  have href := bitsDropWithInput hs (const 3)
  have hl := circuitLeadingOnes_computableInPolyTime.comp href
  have hr := circuitLeadingOnes_computableInPolyTime.comp (dropUnaryProgram_computableInPolyTime.comp href)
  have hn0 := bitsTakeWithInput (bitsDropWithInput hs (const 1)) (const 1)
  have hn1 := bitsTakeWithInput (bitsDropWithInput hs (const 2)) (const 1)
  have hi0 := frontierSelectHead_computableInPolyTime hn0 (const [false]) (const [true])
  have hi1 := frontierSelectHead_computableInPolyTime hn1 (const [false]) (const [true])
  change ComputableInPolyTime (fun a => frontierTseitinGateLiteral cl j a) encBits encBits
  fin_cases cl <;> fin_cases j <;> dsimp only [frontierTseitinGateLiteral,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    apply frontierSelectHead_computableInPolyTime hs
  all_goals first
    | exact hp ho (const [false])
    | exact hp ho (const [true])
    | exact hp hl hn0
    | exact hp hl hi0
    | exact hp hr hn1
    | exact hp hr hi1

/-- Read a local Tseitin clause, or the final unit clause when the gate index is out of range. -/
def frontierTseitinQuery (j : Fin 3) (bits : List Bool) : List Bool :=
  let n := wirePairPrefix bits
  let rest := wirePairSuffix bits
  let code := wirePairPrefix rest
  let coords := wirePairSuffix rest
  let index := wirePairPrefix coords
  let cl := (wirePairSuffix coords).length
  let count := (code.takeWhile id).length
  if index.length < count then
    let data := wirePair (n ++ index) (frontierGateSuffix index.length code)
    frontierTseitinGateLiteral (if cl = 0 then 0 else if cl = 1 then 1 else 2) j data
  else
    wirePair (List.replicate (n.length + count - 1) true) [true]

theorem frontierTseitinQuery_computableInPolyTime (j : Fin 3) :
    ComputableInPolyTime (frontierTseitinQuery j) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hc := head.comp tail
  have hi := head.comp (tail.comp tail)
  have hindex := length_bits.comp hi
  have hcl := length_bits.comp (tail.comp (tail.comp tail))
  have hcount := length_bits.comp (circuitLeadingOnes_computableInPolyTime.comp hc)
  have hstream := frontierGateSuffix_computableInPolyTime.comp (hindex.prod hc)
  have hdata := pack.comp ((bitsAppend head hi).prod hstream)
  have hout := pack.comp (((bitsReplicate true).comp
    (unary_sub' (unary_add' (length_bits.comp head) hcount) (const 1))).prod (const [true]))
  have hlocal (cl : Fin 3) := (frontierTseitinGateLiteral_computableInPolyTime cl j).comp hdata
  have h := ComputableInPolyTime.ite' (unary_lt' hindex hcount)
    (ComputableInPolyTime.ite' (decide_eq' hcl (const 0)) (hlocal 0)
      (ComputableInPolyTime.ite' (decide_eq' hcl (const 1)) (hlocal 1) (hlocal 2))) hout
  exact h.of_enc_eq fun _ => by
    simp only [frontierTseitinQuery, Function.comp_def, decide_eq_true_eq]
    split_ifs <;> rfl

end PCP.HarshaSudan
