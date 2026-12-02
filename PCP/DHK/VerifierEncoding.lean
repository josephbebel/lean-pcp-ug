import PCP.DHK.QueryAddress
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-! Bit encodings for the DHK verifier interface. -/

namespace PCP.DHK.Encoding

/-- A self-delimiting unary encoding of a natural number. -/
def nat (n : ℕ) : List Bool :=
  List.replicate n false ++ [true]

/-- Prefix a Boolean block by its self-delimiting length. -/
def block (xs : List Bool) : List Bool :=
  nat xs.length ++ xs

/-- Parse one verifier block and preserve the unconsumed suffix. Reject a missing separator or
a payload shorter than the length announced by the unary header. -/
def decodeBlock? (input : List Bool) : Option (List Bool × List Bool) :=
  let width := (input.takeWhile (!·)).length
  let payload := input.drop (width + 1)
  if width < input.length ∧ width ≤ payload.length then
    some (payload.take width, payload.drop width)
  else none

@[simp] theorem decodeBlock?_block_append (word suffix : List Bool) :
    decodeBlock? (block word ++ suffix) = some (word, suffix) := by
  have hheader (n : ℕ) (tail : List Bool) :
      (List.replicate n false ++ true :: tail).takeWhile (!·) = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hdrop (n : ℕ) (tail : List Bool) :
      (List.replicate n false ++ true :: tail).drop (n + 1) = tail := by
    simp [List.drop_append]
  simp only [decodeBlock?, block, nat, List.append_assoc, List.singleton_append,
    List.cons_append, hheader, List.length_replicate, hdrop, List.length_append, List.length_cons]
  rw [ite_eq_left (by omega)]
  simp only [List.nil_append, List.take_left, List.drop_left]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Compile the verifier block parser, including its malformed-input checks. -/
theorem decodeBlock_computableInPolyTime :
    ComputableInPolyTime decodeBlock? encBits (encOption (encPair encBits encBits)) := by
  let width (input : List Bool) := (input.takeWhile (!·)).length
  let payload (input : List Bool) := input.drop (width input + 1)
  have hprefix := takeWhileWithInput (pred := fun (_ : List Bool) b => !b)
    (bitsToList.comp id') (by fun_prop)
  have hw : ComputableInPolyTime width encBits encUnary :=
    (length_list encBool).comp hprefix
  have hp : ComputableInPolyTime payload encBits encBits :=
    bitsDropWithInput id' (unary_succ.comp hw)
  have hsep := unary_lt' hw length_bits
  have hfit := unary_le' hw (length_bits.comp hp)
  have htest : ComputableInPolyTime
      (fun input => decide (width input < input.length ∧ width input ≤ (payload input).length))
      encBits encBool := by
    apply (bool_and.comp (hsep.prod hfit)).of_enc_eq
    intro input
    by_cases h₁ : width input < input.length <;>
      by_cases h₂ : width input ≤ (payload input).length <;>
      simp [Function.comp_apply, h₁, h₂]
  have hresult := (optionSome (encPair encBits encBits)).comp
    ((bitsTakeWithInput hp hw).prod (bitsDropWithInput hp hw))
  apply (ComputableInPolyTime.ite htest hresult (const none)).of_enc_eq
  intro input
  simp [decodeBlock?, width, payload, Function.comp_apply]

open Turing.MultiTapeTM in
/-- The verifier's self-delimiting block writer is computable by Frontier machines. -/
theorem block_computableInPolyTime : ComputableInPolyTime block encBits encBits := by
  have hlength : ComputableInPolyTime List.length encBits encUnary :=
    ComputableInO.lengthUnary.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
      (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
  have hzeros := (ComputableInPolyTime.bitsReplicate false).comp hlength
  have hprefix := ComputableInPolyTime.bitsAppend hzeros (ComputableInPolyTime.const [true])
  exact (ComputableInPolyTime.bitsAppend hprefix ComputableInPolyTime.id').of_enc_eq
    (fun _ => rfl)

/-- Fixed binary width sufficient to encode every member of `Fin n`. -/
def finWidth (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- A cardinality bound gives a fixed-width bound for the canonical encoding. -/
theorem finWidth_le_of_le_pow {n b : ℕ} (h : n ≤ 2 ^ b) :
    finWidth n ≤ b + 1 := by
  unfold finWidth
  have hlog := Nat.log_mono_right (b := 2) h
  have hpowlog : Nat.log 2 (2 ^ b) = b := Nat.log_pow (by norm_num) b
  rw [hpowlog] at hlog
  omega

/-- Encode a member of a finite initial segment in its canonical fixed binary width. -/
def fin {n : ℕ} (i : Fin n) : List Bool :=
  (Cslib.BitString.lowBits (finWidth n) i.val).reverse

/-- Encode a finite vector of finite indices. -/
def finVector {q m : ℕ} (v : Fin q → Fin m) : List Bool :=
  (List.ofFn fun i => fin (v i)).flatten

/-- Serialize a fixed-width random tape in coordinate order. -/
def randomTape {r : ℕ} (R : Fin r → Bool) : List Bool :=
  List.ofFn R

/-- Input supplied to the uniform query machine: the word and random string. -/
def queryInput {r : ℕ} (x : List Bool) (R : Fin r → Bool) : List Bool :=
  block x ++ randomTape R

/-- Parse the source and random tape, generate the query words, and emit their proof addresses. -/
def queryOutputOfWords (width : List Bool → ℕ)
    (queries : List Bool × List Bool → List (List Bool)) (input : List Bool) : List Bool :=
  (decodeBlock? input).elim [] fun p => queryWordsAddressVector (width p.1) (queries p)

@[simp] theorem queryOutputOfWords_queryInput {r : ℕ}
    (width : List Bool → ℕ) (queries : List Bool × List Bool → List (List Bool))
    (x : List Bool) (R : Fin r → Bool) :
    queryOutputOfWords width queries (queryInput x R) =
      queryWordsAddressVector (width x) (queries (x, randomTape R)) := by
  simp [queryOutputOfWords, queryInput]

section
open Turing.MultiTapeTM
attribute [local irreducible] ComputableInPolyTime

/-- Compile the query machine from a uniform generator of query words and address widths. -/
theorem queryOutputOfWords_computableInPolyTime {width : List Bool → ℕ}
    {queries : List Bool × List Bool → List (List Bool)}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hq : ComputableInPolyTime queries (encPair encBits encBits) (encList encBits)) :
    ComputableInPolyTime (queryOutputOfWords width queries) encBits encBits := by
  have hwidth : ComputableInPolyTime (fun p : List Bool × List Bool => width p.1)
      (encPair encBits encBits) encUnary :=
    hw.comp (ComputableInPolyTime.fst encBits encBits)
  have hrun : ComputableInPolyTime
      (fun p : List Bool × List Bool => queryWordsAddressVector (width p.1) (queries p))
      (encPair encBits encBits) encBits :=
    queryWordsAddressVector_computableInPolyTime hwidth hq
  have hbody : ComputableInPolyTime
      (fun p : List Bool × (List Bool × List Bool) =>
        queryWordsAddressVector (width p.2.1) (queries p.2))
      (encPair encBits (encPair encBits encBits)) encBits :=
    hrun.comp (ComputableInPolyTime.snd encBits (encPair encBits encBits))
  have hfallback : ComputableInPolyTime (fun _ : List Bool => ([] : List Bool)) encBits encBits :=
    ComputableInPolyTime.const []
  exact @ComputableInPolyTime.optionElimWithInput
    (α := List Bool) (β := List Bool × List Bool) (γ := List Bool)
    (encA := encBits) (encB := encPair encBits encBits) (encC := encBits)
    (value := decodeBlock?) (fallback := fun _ => [])
    (body := fun _ p => queryWordsAddressVector (width p.1) (queries p))
    decodeBlock_computableInPolyTime hfallback hbody

end

/--
Input supplied to the uniform predicate machine: the word, random string, and fixed-width encoded
answers in query order.
-/
def predicateInput {r q alphabetBits : ℕ} (x : List Bool) (R : Fin r → Bool)
    (answers : Fin q → Fin alphabetBits → Bool) : List Bool :=
  block x ++ randomTape R ++
    (List.ofFn fun i => block (List.ofFn (answers i))).flatten

open Turing.MultiTapeTM in
/-- Given the source and the random tape, serialize the exact query-machine input. -/
theorem queryInput_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => block p.1 ++ p.2)
      (encPair encBits encBits) encBits :=
  ComputableInPolyTime.bitsAppend
    (block_computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits))
    (ComputableInPolyTime.snd encBits encBits)

/-- Serialize a predicate packet from the source, random tape, and answer words in query order. -/
def predicateInputWords (input : (List Bool × List Bool) × List (List Bool)) : List Bool :=
  block input.1.1 ++ input.1.2 ++ input.2.flatMap block

theorem predicateInput_eq_predicateInputWords {r q alphabetBits : ℕ}
    (x : List Bool) (R : Fin r → Bool) (answers : Fin q → Fin alphabetBits → Bool) :
    predicateInput x R answers =
      predicateInputWords ((x, randomTape R), List.ofFn (fun i => List.ofFn (answers i))) := by
  unfold predicateInput predicateInputWords
  have h := congrArg List.flatten
    (List.map_ofFn (f := fun i => List.ofFn (answers i)) (g := block))
  rw [← show _ = (List.ofFn (fun i => block (List.ofFn (answers i)))).flatten from h]
  simp only [List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq]

open Turing.MultiTapeTM in
/-- The predicate writer compiles uniformly, including the framing of every answer word. -/
theorem predicateInputWords_computableInPolyTime :
    ComputableInPolyTime predicateInputWords
      (encPair (encPair encBits encBits) (encList encBits)) encBits := by
  have hqueries := queryInput_computableInPolyTime.comp
    (ComputableInPolyTime.fst (encPair encBits encBits) (encList encBits))
  have hanswers := ComputableInPolyTime.snd (encPair encBits encBits) (encList encBits)
  have hframes := ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ => block) hanswers
    (block_computableInPolyTime.comp
      (ComputableInPolyTime.snd
        (encPair (encPair encBits encBits) (encList encBits)) encBits))
  exact (ComputableInPolyTime.bitsAppend hqueries hframes).of_enc_eq (fun _ => rfl)

@[simp] theorem length_nat (n : ℕ) : (nat n).length = n + 1 := by
  simp [nat]

@[simp] theorem length_block (xs : List Bool) :
    (block xs).length = 2 * xs.length + 1 := by
  simp [block]
  omega

@[simp] theorem length_fin {n : ℕ} (i : Fin n) :
    (fin i).length = finWidth n := by
  simp [fin]

/-- The fixed-width proof-address encoding loses no address information. -/
theorem fin_injective {n : ℕ} : Function.Injective (@fin n) := by
  intro i j hij
  apply Fin.ext
  have hn : n < 2 ^ finWidth n := Nat.lt_pow_succ_log_self (by omega) n
  have decode (k : Fin n) :
      (fin k).reverse.foldr Nat.bit 0 = k.val := by
    rw [fin, List.reverse_reverse, Cslib.BitString.lowBits]
    exact Nat.foldr_bit_testBit (Nat.size_le.mpr (k.isLt.trans hn))
  rw [← decode i, ← decode j, hij]

/-- The canonical fixed-width encoding `fin i` as a function on `Fin (finWidth n)`. This is the
shape `MainPCPVerifier.encodeAlphabet` requires (`Fin bits → Bool`), whereas `fin` is
list-valued. -/
def finBits {n : ℕ} (i : Fin n) : Fin (finWidth n) → Bool :=
  fun j => (fin i)[j.val]'(by simp)

@[simp] theorem finBits_list {n : ℕ} (i : Fin n) :
    List.ofFn (finBits i) = fin i := by
  unfold finBits
  simpa [length_fin] using (@List.ofFn_getElem Bool (fin i))

theorem finBits_injective {n : ℕ} : Function.Injective (@finBits n) := by
  intro i j h
  have hlist : List.ofFn (finBits i) = List.ofFn (finBits j) := congrArg List.ofFn h
  rw [finBits_list, finBits_list] at hlist
  exact fin_injective hlist

/-- The canonical encoding of a finite alphabet `α` of the shape required by `MainPCPVerifier`:
enumerate `α` by `Fintype.equivFin`, then take the fixed-width bits of the index. It is
noncomputable only because `Fintype.equivFin` is. -/
noncomputable def canonicalAlphabetEncoding {α : Type} [Fintype α] :
    α → Fin (finWidth (Fintype.card α)) → Bool :=
  fun a => finBits (Fintype.equivFin α a)

theorem canonicalAlphabetEncoding_injective {α : Type} [Fintype α] :
    Function.Injective (@canonicalAlphabetEncoding α _) := by
  intro a b h
  apply (Fintype.equivFin α).injective
  exact finBits_injective h

theorem canonicalAlphabet_card_le {α : Type} [Fintype α] :
    @Fintype.card α _ ≤ 2 ^ finWidth (@Fintype.card α _) := by
  have hcard := Fintype.card_le_of_injective
    (canonicalAlphabetEncoding (α := α))
    (canonicalAlphabetEncoding_injective (α := α))
  calc
    @Fintype.card α _ ≤ Fintype.card (Fin (finWidth (@Fintype.card α _)) → Bool) := hcard
    _ = 2 ^ finWidth (@Fintype.card α _) := by simp

@[simp] theorem length_finVector {q m : ℕ} (v : Fin q → Fin m) :
    (finVector v).length = q * finWidth m := by
  simp [finVector, Function.comp_def, length_fin]

/-- Addresses in `Fin (2 ^ width)` have canonical width `width + 1`, the width used by the query
serializer. This is what lets the serialized tuple query be used in
`MainPCPVerifier.queryMachine_correct`. -/
@[simp] theorem finWidth_pow (width : ℕ) :
    finWidth (2 ^ width) = width + 1 := by
  unfold finWidth
  rw [Nat.log_pow (by norm_num)]

@[simp] theorem fin_queryWordAddress_eq_queryWordAddressBits
    (width : ℕ) (word : List Bool) :
    fin (queryWordAddress width word) = queryWordAddressBits width word := by
  unfold fin queryWordAddressBits
  rw [finWidth_pow]

/-- For a canonical query input, the compiled writer returns exactly the verifier's address
vector when the generator emits its query words in order. -/
theorem queryOutputOfWords_eq_finVector {r q : ℕ} (width : List Bool → ℕ)
    (queries : List Bool × List Bool → List (List Bool))
    (x : List Bool) (R : Fin r → Bool) (words : Fin q → List Bool)
    (hwords : queries (x, randomTape R) = List.ofFn words) :
    queryOutputOfWords width queries (queryInput x R) =
      finVector (fun i => queryWordAddress (width x) (words i)) := by
  rw [queryOutputOfWords_queryInput, hwords]
  simp only [queryWordsAddressVector, finVector, fin_queryWordAddress_eq_queryWordAddressBits]
  have h := congrArg List.flatten
    (List.map_ofFn (f := words) (g := queryWordAddressBits (width x)))
  simpa only [List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq] using h

end PCP.DHK.Encoding
