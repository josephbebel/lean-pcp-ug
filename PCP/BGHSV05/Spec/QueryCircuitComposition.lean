import PCP.BGHSV05.Core
import PCP.BGHSV05.CSP.Universality

/-!
# Composition of binary query circuits

This file builds the circuit-level composition of query circuits needed for the query-circuit part
of Lemma 7.3 (composition of verifier specifications) of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*. The circuit model is `BoolCircuit`:
`letIn` gives explicit sharing, and `BoolCircuit.mapVars` renames the wires of a subcircuit.

## Main definitions and results

* `CanonicalBitEncoding`, `TaggedQueryTargetEncoding`: little-endian binary encodings of finite
  types and of query targets `Fin N ⊕ Alphabet` (an oracle position or a constant symbol);
* `BoolCircuit.rippleAdd`, `BoolCircuit.rippleSub`, `BoolCircuit.ltConstant`: ripple-carry
  addition, subtraction and comparison with a constant;
* `BoolCircuit.substitute`: plugging circuits into the input wires of a circuit;
* `BinaryQueryCircuit`: a query circuit with `w`-bit input and a tagged `w + 1`-bit output;
* `BinaryQueryCircuit.compose` with `eval_compose` and `queryAnswers_compose`: composition of an
  outer and an inner query circuit, routing each outer query to a constant, through the inner
  circuit to the input oracle, or to the selected block of the inner proof;
* `MachineSpecQueryCircuit.graft`: substitution into every output bit of a semantic query
  circuit.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Canonical binary encodings -/

/-- A binary encoding of a finite type `α` in `bits` bits: an element is encoded by the
little-endian binary expansion of its index under `Fintype.equivFin`.

`fits` records that every index fits in the chosen width; `default` is the value returned by the
decoder on bit patterns that encode no element. -/
structure CanonicalBitEncoding (α : Type*) [Fintype α] where
  bits : ℕ
  fits : Fintype.card α ≤ 2 ^ bits
  default : α

namespace CanonicalBitEncoding

variable {α : Type*} [Fintype α]

/-- Encode a value as the little-endian binary expansion of its index. -/
def encode (E : CanonicalBitEncoding α) (a : α) : Fin E.bits → Bool :=
  natToDeBruijnBits E.bits (Fintype.equivFin α a).val

/-- Decode a bit pattern, using the encoding's default only outside the valid range. -/
def decode (E : CanonicalBitEncoding α) (b : Fin E.bits → Bool) : α :=
  if h : bitField b 0 E.bits < Fintype.card α then
    (Fintype.equivFin α).symm ⟨_, h⟩
  else E.default

@[simp] theorem decode_encode (E : CanonicalBitEncoding α) (a : α) :
    E.decode (E.encode a) = a := by
  have hval : (Fintype.equivFin α a).val < 2 ^ E.bits :=
    (Fin.castLE E.fits (Fintype.equivFin α a)).isLt
  have hfield :
      bitField (natToDeBruijnBits E.bits (Fintype.equivFin α a).val) 0 E.bits =
        (Fintype.equivFin α a).val :=
    bitField_natToDeBruijnBits_full E.bits _ hval
  have hcard :
      bitField (natToDeBruijnBits E.bits (Fintype.equivFin α a).val) 0 E.bits <
        Fintype.card α := by
    rw [hfield]
    exact (Fintype.equivFin α a).isLt
  rw [decode, encode, dite_eq_left hcard]
  have hfin :
      (⟨bitField (natToDeBruijnBits E.bits (Fintype.equivFin α a).val) 0 E.bits,
        hcard⟩ : Fin (Fintype.card α)) = Fintype.equivFin α a := by
    apply Fin.ext
    simp [hfield]
  rw [hfin, Equiv.symm_apply_apply]

/-- View a canonical encoding through the semantic bit-encoding interface of Definition 7.1. -/
def toBitEncoding (E : CanonicalBitEncoding α) : MachineSpecBitEncoding α E.bits where
  encode := E.encode
  decode := E.decode
  decode_encode := E.decode_encode

end CanonicalBitEncoding

/-- A tagged binary encoding of query targets `Fin N ⊕ Alphabet` in `width + 1` bits.

The final wire is the tag (`false` for an oracle index and `true` for a constant); the preceding
`width` wires are the zero-padded little-endian payload. Composition of query circuits inspects
the tag and routes the payload directly, without decoding an enumeration of the finite type. -/

structure TaggedQueryTargetEncoding (Alphabet : Type*) [Fintype Alphabet] (N width : ℕ) where
  /-- Oracle indices fit in the payload. Indices and alphabet symbols share the same `width` payload
wires. -/
  indexFits : Fintype.card (Fin N) ≤ 2 ^ width
  alphabetFits : Fintype.card Alphabet ≤ 2 ^ width
  indexDefault : Fin N
  alphabetDefault : Alphabet

namespace TaggedQueryTargetEncoding

variable {Alphabet : Type*} [Fintype Alphabet] {N width : ℕ}

/-- The `width`-bit little-endian encoding of an oracle index. -/
def indexEncode (i : Fin N) : Fin width → Bool :=
  natToDeBruijnBits width i.val

/-- Decode a `width`-bit pattern as an oracle index, returning `indexDefault` when its value is
at least `N`. -/
def indexDecode (E : TaggedQueryTargetEncoding Alphabet N width)
    (b : Fin width → Bool) : Fin N :=
  if h : bitField b 0 width < N then ⟨_, h⟩ else E.indexDefault

@[simp] theorem indexDecode_encode (E : TaggedQueryTargetEncoding Alphabet N width) (i : Fin N) :
    E.indexDecode (TaggedQueryTargetEncoding.indexEncode i) = i := by
  have hfit : N ≤ 2 ^ width := by
    simpa using E.indexFits
  have hi : i.val < 2 ^ width := by
    exact (Fin.castLE hfit i).isLt
  have hfield :
      bitField (natToDeBruijnBits width i.val) 0 width = i.val :=
    bitField_natToDeBruijnBits_full width i.val hi
  rw [indexDecode, indexEncode, dite_eq_left]
  · apply Fin.ext
    exact hfield
  · simp [hfield]

/-- The index part of the encoding as a `MachineSpecBitEncoding` of `Fin N`. -/
def indexEncoding (E : TaggedQueryTargetEncoding Alphabet N width) :
    MachineSpecBitEncoding (Fin N) width where
  encode := TaggedQueryTargetEncoding.indexEncode
  decode := E.indexDecode
  decode_encode := E.indexDecode_encode

/-- The alphabet part of the encoding as a `CanonicalBitEncoding` in `width` bits. -/
def alphabetEncoding (E : TaggedQueryTargetEncoding Alphabet N width) :
    CanonicalBitEncoding Alphabet where
  bits := width
  fits := E.alphabetFits
  default := E.alphabetDefault

/-- The `width`-bit little-endian encoding of an alphabet symbol (through `Fintype.equivFin`). -/
def alphabetEncode (a : Alphabet) :
    Fin width → Bool :=
  natToDeBruijnBits width (Fintype.equivFin Alphabet a).val

/-- Decode a `width`-bit pattern as an alphabet symbol, returning `alphabetDefault` when its value
is at least `Fintype.card Alphabet`. -/
def alphabetDecode (E : TaggedQueryTargetEncoding Alphabet N width)
    (b : Fin width → Bool) : Alphabet :=
  if h : bitField b 0 width < Fintype.card Alphabet then
    (Fintype.equivFin Alphabet).symm ⟨_, h⟩
  else E.alphabetDefault

@[simp] theorem alphabetDecode_encode (E : TaggedQueryTargetEncoding Alphabet N width)
    (a : Alphabet) : E.alphabetDecode (TaggedQueryTargetEncoding.alphabetEncode a) = a := by
  have hfit : Fintype.card Alphabet ≤ 2 ^ width := by
    exact E.alphabetFits
  have hval : (Fintype.equivFin Alphabet a).val < 2 ^ width :=
    (Fin.castLE hfit (Fintype.equivFin Alphabet a)).isLt
  have hfield :
      bitField (natToDeBruijnBits width (Fintype.equivFin Alphabet a).val) 0 width =
        (Fintype.equivFin Alphabet a).val :=
    bitField_natToDeBruijnBits_full width _ hval
  rw [alphabetDecode, alphabetEncode, dite_eq_left]
  · have hfin :
        (⟨bitField (natToDeBruijnBits width (Fintype.equivFin Alphabet a).val) 0 width,
          by simp [hfield]⟩ :
            Fin (Fintype.card Alphabet)) = Fintype.equivFin Alphabet a := by
      apply Fin.ext
      exact hfield
    rw [hfin, Equiv.symm_apply_apply]
  · simp [hfield]

/-- Encode a query target: the payload bits followed by the tag (`false` for an oracle index,
`true` for a constant symbol). -/
def encode :
    (Fin N ⊕ Alphabet) → Fin (width + 1) → Bool
  | Sum.inl i => Fin.snoc (TaggedQueryTargetEncoding.indexEncode i) false
  | Sum.inr a => Fin.snoc (TaggedQueryTargetEncoding.alphabetEncode a) true

/-- Decode a tagged `width + 1`-bit pattern: the last bit selects between a constant symbol and an
oracle index, decoded from the first `width` bits. -/
def decode (E : TaggedQueryTargetEncoding Alphabet N width)
    (b : Fin (width + 1) → Bool) : Fin N ⊕ Alphabet :=
  if b (Fin.last width) then
    Sum.inr (E.alphabetDecode (fun i => b (Fin.castSucc i)))
  else
    Sum.inl (E.indexDecode (fun i => b (Fin.castSucc i)))

@[simp] theorem decode_encode (E : TaggedQueryTargetEncoding Alphabet N width)
    (a : Fin N ⊕ Alphabet) : E.decode (TaggedQueryTargetEncoding.encode a) = a := by
  cases a with
  | inl i =>
      simp only [encode, decode, Fin.snoc_last, Bool.false_eq_true,
        ↓reduceIte, Fin.snoc_castSucc]
      exact congrArg Sum.inl (E.indexDecode_encode i)
  | inr a =>
      simp only [encode, decode, Fin.snoc_last,
        ↓reduceIte, Fin.snoc_castSucc]
      exact congrArg Sum.inr (E.alphabetDecode_encode a)

/-- The tagged encoding as a `MachineSpecBitEncoding` of `Fin N ⊕ Alphabet` in `width + 1`
bits. -/
def toBitEncoding (E : TaggedQueryTargetEncoding Alphabet N width) :
    MachineSpecBitEncoding (Fin N ⊕ Alphabet) (width + 1) where
  encode := TaggedQueryTargetEncoding.encode
  decode := E.decode
  decode_encode := E.decode_encode

end TaggedQueryTargetEncoding

/-! ## Little-endian bit values -/

namespace BinaryBits

/-- A bit as a natural number, `1` for `true` and `0` for `false`. -/
def boolNat (b : Bool) : ℕ := if b then 1 else 0

/-- The little-endian value `∑ᵢ bᵢ 2^i` of an `n`-bit word. -/
def value (n : ℕ) (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, boolNat (b i) * 2 ^ (i : ℕ)

lemma bitField_eq_sum {k lo n : ℕ} (b : Fin k → Bool) :
    bitField b lo n =
      ∑ i : Fin n,
        (if h : lo + (i : ℕ) < k then boolNat (b ⟨lo + i, h⟩) else 0) * 2 ^ (i : ℕ) := by
  induction n with
  | zero => simp [bitField]
  | succ n ih =>
      rw [bitField_succ, Fin.sum_univ_castSucc, ih]
      by_cases hlast : lo + n < k
      · rw [bitAt_of_lt b hlast]
        simp only [Fin.val_castSucc, Fin.val_last, hlast, ↓reduceDIte]
        simp [boolNat]
      · rw [bitAt, dite_eq_right hlast]
        simp only [Fin.val_castSucc, Fin.val_last, hlast, ↓reduceDIte]
        ring

lemma value_eq_bitField {n : ℕ} (b : Fin n → Bool) :
    value n b = bitField b 0 n := by
  rw [value, bitField_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [boolNat, i.isLt]

lemma value_natToDeBruijnBits {n k : ℕ} (h : n < 2 ^ k) :
    value k (natToDeBruijnBits k n) = n := by
  rw [value_eq_bitField]
  exact bitField_natToDeBruijnBits_full k n h

end BinaryBits

namespace BoolCircuit

/-! ## Small Boolean gates and ripple arithmetic -/

/-- Disjunction, built from `not` and `and`. -/
def or {n : ℕ} (a b : BoolCircuit n) : BoolCircuit n :=
  not (and (not a) (not b))

/-- Exclusive or. -/
def xor {n : ℕ} (a b : BoolCircuit n) : BoolCircuit n :=
  or (and a (not b)) (and (not a) b)

/-- The multiplexer `if c then yes else no`. -/
def mux {n : ℕ} (c yes no : BoolCircuit n) : BoolCircuit n :=
  or (and c yes) (and (not c) no)

/-- A full adder: the sum bit and the carry-out of `a + b + carry`. -/
def fullAdder {n : ℕ} (a b carry : BoolCircuit n) : BoolCircuit n × BoolCircuit n :=
  let ab := xor a b
  (xor ab carry, or (and a b) (and ab carry))

/-- A full subtractor: the difference bit and the borrow-out of `a - b - borrow`. -/
def fullSubtractor {n : ℕ} (a b borrow : BoolCircuit n) : BoolCircuit n × BoolCircuit n :=
  let ab := xor a b
  (xor ab borrow, or (and (not a) b) (and (not ab) borrow))

/-- The output of a ripple-carry circuit on `n`-bit words: the result bits and the final carry (or
borrow). -/
structure RippleResult (n m : ℕ) where
  bits : Fin n → BoolCircuit m
  carry : BoolCircuit m

/-- Ripple-carry addition of two little-endian `n`-bit words with carry-in `carry`. -/
def rippleAdd : (n : ℕ) → (Fin n → BoolCircuit m) → (Fin n → BoolCircuit m) →
    BoolCircuit m → RippleResult n m
  | 0, _, _, carry => ⟨Fin.elim0, carry⟩
  | n + 1, x, y, carry =>
      let r := rippleAdd n (fun i => x i.castSucc) (fun i => y i.castSucc) carry
      let h := fullAdder (x (Fin.last n)) (y (Fin.last n)) r.carry
      ⟨Fin.lastCases h.1 (fun i => r.bits i), h.2⟩

/-- Ripple-borrow subtraction `x - y - borrow` of two little-endian `n`-bit words; the final carry
is the borrow-out, which is set exactly when the true difference is negative. -/
def rippleSub : (n : ℕ) → (Fin n → BoolCircuit m) → (Fin n → BoolCircuit m) →
    BoolCircuit m → RippleResult n m
  | 0, _, _, borrow => ⟨Fin.elim0, borrow⟩
  | n + 1, x, y, borrow =>
      let r := rippleSub n (fun i => x i.castSucc) (fun i => y i.castSucc) borrow
      let h := fullSubtractor (x (Fin.last n)) (y (Fin.last n)) r.carry
      ⟨Fin.lastCases h.1 (fun i => r.bits i), h.2⟩

@[simp] theorem eval_or {n : ℕ} (a b : BoolCircuit n) (x : Fin n → Bool) :
    (or a b).eval x = (a.eval x || b.eval x) := by
  simp [or, eval]

@[simp] theorem eval_xor {n : ℕ} (a b : BoolCircuit n) (x : Fin n → Bool) :
    (xor a b).eval x = ((a.eval x && !(b.eval x)) || (!(a.eval x) && b.eval x)) := by
  simp [xor, or, eval]

@[simp] theorem eval_mux {n : ℕ} (c yes no : BoolCircuit n) (x : Fin n → Bool) :
    (mux c yes no).eval x = ((c.eval x && yes.eval x) || (!(c.eval x) && no.eval x)) := by
  simp [mux, or, eval]

@[simp] theorem eval_fullAdder {n : ℕ} (a b carry : BoolCircuit n) (x : Fin n → Bool) :
    ((fullAdder a b carry).1.eval x =
        (((a.eval x && !(b.eval x)) || (!(a.eval x) && b.eval x)) ^^ carry.eval x)) ∧
      ((fullAdder a b carry).2.eval x =
        ((a.eval x && b.eval x) ||
          ((((a.eval x && !(b.eval x)) || (!(a.eval x) && b.eval x))) && carry.eval x))) := by
  cases ha : a.eval x <;> cases hb : b.eval x <;> cases hc : carry.eval x <;>
    simp [fullAdder, xor, or, eval, ha, hb, hc]

@[simp] theorem eval_fullSubtractor {n : ℕ} (a b borrow : BoolCircuit n) (x : Fin n → Bool) :
    ((fullSubtractor a b borrow).1.eval x =
        (((a.eval x && !(b.eval x)) || (!(a.eval x) && b.eval x)) ^^ borrow.eval x)) ∧
      ((fullSubtractor a b borrow).2.eval x =
        ((!(a.eval x) && b.eval x) ||
          (!(((a.eval x && !(b.eval x)) || (!(a.eval x) && b.eval x))) && borrow.eval x))) := by
  cases ha : a.eval x <;> cases hb : b.eval x <;> cases hc : borrow.eval x <;>
    simp [fullSubtractor, xor, or, eval, ha, hb, hc]

lemma fullAdder_nat (a b carry : Bool) :
    BinaryBits.boolNat (((a && !b) || (!a && b)) ^^ carry) +
        2 * BinaryBits.boolNat ((a && b) || (((a && !b) || (!a && b)) && carry)) =
      BinaryBits.boolNat a + BinaryBits.boolNat b + BinaryBits.boolNat carry := by
  cases a <;> cases b <;> cases carry <;> rfl

lemma fullSubtractor_nat (a b borrow : Bool) :
    BinaryBits.boolNat a +
        2 * BinaryBits.boolNat ((!a && b) || (!((a && !b) || (!a && b)) && borrow)) =
      BinaryBits.boolNat b + BinaryBits.boolNat borrow +
        BinaryBits.boolNat (((a && !b) || (!a && b)) ^^ borrow) := by
  cases a <;> cases b <;> cases borrow <;> simp [BinaryBits.boolNat]

lemma value_lastCases {n : ℕ} (low : Fin n → Bool) (high : Bool) :
    BinaryBits.value (n + 1) (Fin.lastCases high low) =
      BinaryBits.value n low + BinaryBits.boolNat high * 2 ^ n := by
  rw [BinaryBits.value, Fin.sum_univ_castSucc]
  simp [BinaryBits.value, BinaryBits.boolNat]

lemma value_castSucc_last {n : ℕ} (b : Fin (n + 1) → Bool) :
    BinaryBits.value (n + 1) b =
      BinaryBits.value n (fun i => b i.castSucc) +
        BinaryBits.boolNat (b (Fin.last n)) * 2 ^ n := by
  have h : b = Fin.lastCases (b (Fin.last n)) (fun i : Fin n => b i.castSucc) := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  calc
    BinaryBits.value (n + 1) b =
        BinaryBits.value (n + 1)
          (Fin.lastCases (b (Fin.last n)) (fun i : Fin n => b i.castSucc)) := by
      exact congrArg (BinaryBits.value (n + 1)) h
    _ = BinaryBits.value n (fun i => b i.castSucc) +
          BinaryBits.boolNat (b (Fin.last n)) * 2 ^ n := by
      rw [value_lastCases]

theorem rippleAdd_value {n m : ℕ} (x y : Fin n → BoolCircuit m)
    (carry : BoolCircuit m) (ρ : Fin m → Bool) :
    let r := rippleAdd n x y carry
    BinaryBits.value n (fun i => (r.bits i).eval ρ) +
        2 ^ n * BinaryBits.boolNat (r.carry.eval ρ) =
      BinaryBits.value n (fun i => (x i).eval ρ) +
        BinaryBits.value n (fun i => (y i).eval ρ) +
          BinaryBits.boolNat (carry.eval ρ) := by
  induction n with
  | zero =>
      cases h : carry.eval ρ <;> simp [rippleAdd, BinaryBits.value, BinaryBits.boolNat, h]
  | succ n ih =>
      simp only [rippleAdd]
      rw [value_castSucc_last, value_castSucc_last, value_castSucc_last]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have hfull := eval_fullAdder (x (Fin.last n)) (y (Fin.last n))
        (rippleAdd n (fun i => x i.castSucc) (fun i => y i.castSucc) carry).carry ρ
      rw [hfull.1, hfull.2]
      have hih := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
      dsimp at hih
      have hadd := fullAdder_nat ((x (Fin.last n)).eval ρ) ((y (Fin.last n)).eval ρ)
        ((rippleAdd n (fun i => x i.castSucc) (fun i => y i.castSucc) carry).carry.eval ρ)
      rw [show 2 ^ (n + 1) = 2 ^ n * 2 by rw [pow_succ]]
      linear_combination hih + (2 ^ n) * hadd

theorem rippleSub_value {n m : ℕ} (x y : Fin n → BoolCircuit m)
    (borrow : BoolCircuit m) (ρ : Fin m → Bool) :
    let r := rippleSub n x y borrow
    BinaryBits.value n (fun i => (x i).eval ρ) +
        2 ^ n * BinaryBits.boolNat (r.carry.eval ρ) =
      BinaryBits.value n (fun i => (y i).eval ρ) +
        BinaryBits.value n (fun i => (r.bits i).eval ρ) +
          BinaryBits.boolNat (borrow.eval ρ) := by
  induction n with
  | zero =>
      cases h : borrow.eval ρ <;> simp [rippleSub, BinaryBits.value, BinaryBits.boolNat, h]
  | succ n ih =>
      simp only [rippleSub]
      rw [value_castSucc_last, value_castSucc_last, value_castSucc_last]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have hfull := eval_fullSubtractor (x (Fin.last n)) (y (Fin.last n))
        (rippleSub n (fun i => x i.castSucc) (fun i => y i.castSucc) borrow).carry ρ
      rw [hfull.1, hfull.2]
      have hih := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
      dsimp at hih
      have hsub := fullSubtractor_nat ((x (Fin.last n)).eval ρ) ((y (Fin.last n)).eval ρ)
        ((rippleSub n (fun i => x i.castSucc) (fun i => y i.castSucc) borrow).carry.eval ρ)
      rw [show 2 ^ (n + 1) = 2 ^ n * 2 by rw [pow_succ]]
      linear_combination hih + (2 ^ n) * hsub

lemma value_lt_pow_two {n : ℕ} (b : Fin n → Bool) :
    BinaryBits.value n b < 2 ^ n := by
  induction n with
  | zero => simp [BinaryBits.value]
  | succ n ih =>
      rw [value_castSucc_last, pow_succ]
      have hlow : BinaryBits.value n (fun i => b i.castSucc) < 2 ^ n := by
        apply ih
      cases hb : b (Fin.last n) <;>
        simp [BinaryBits.boolNat] <;> omega

lemma natToDeBruijnBits_value {n : ℕ} (b : Fin n → Bool) :
    natToDeBruijnBits n (BinaryBits.value n b) = b := by
  rw [BinaryBits.value_eq_bitField]
  exact natToDeBruijnBits_bitField b

/-- The constant circuits spelling the `w`-bit little-endian encoding of `n`. -/
def constantBits {w m : ℕ} (n : ℕ) : Fin w → BoolCircuit m :=
  fun i => .const (natToDeBruijnBits w n i)

/-- The comparison `x < n` with a constant, computed as the borrow-out of `x - n`. -/
def ltConstant {w m : ℕ} (x : Fin w → BoolCircuit m) (n : ℕ) : BoolCircuit m :=
  (rippleSub w x (constantBits (w := w) (m := m) n) (.const false)).carry

/-- Bitwise multiplexer of two words on a common selector `c`. -/
def muxBits {w m : ℕ} (c : BoolCircuit m) (yes no : Fin w → BoolCircuit m) :
    Fin w → BoolCircuit m :=
  fun i => mux c (yes i) (no i)

theorem eval_muxBits {w m : ℕ} (c : BoolCircuit m)
    (yes no : Fin w → BoolCircuit m) (ρ : Fin m → Bool) :
    (fun i => (muxBits c yes no i).eval ρ) =
      (fun i => (c.eval ρ && (yes i).eval ρ) || (!(c.eval ρ) && (no i).eval ρ)) := by
  funext i
  simp [muxBits]

@[simp] theorem eval_muxBits_apply {w m : ℕ} (c : BoolCircuit m)
    (yes no : Fin w → BoolCircuit m) (ρ : Fin m → Bool) (i : Fin w) :
    (muxBits c yes no i).eval ρ =
      ((c.eval ρ && (yes i).eval ρ) || (!(c.eval ρ) && (no i).eval ρ)) := by
  exact congrFun (eval_muxBits c yes no ρ) i

theorem eval_ltConstant {w m : ℕ} (x : Fin w → BoolCircuit m) (n : ℕ)
    (hn : n < 2 ^ w) (ρ : Fin m → Bool) :
    (ltConstant x n).eval ρ =
      decide (BinaryBits.value w (fun i => (x i).eval ρ) < n) := by
  unfold ltConstant
  have hs := rippleSub_value x (constantBits (w := w) (m := m) n) (.const false) ρ
  dsimp only at hs
  have hy : BinaryBits.value w
      (fun i => (constantBits (w := w) (m := m) n i).eval ρ) = n := by
    change BinaryBits.value w (natToDeBruijnBits w n) = n
    exact BinaryBits.value_natToDeBruijnBits hn
  rw [hy] at hs
  simp only [eval, BoolCircuit.eval, ] at hs
  have hd := value_lt_pow_two
    (fun i => ((rippleSub w x (constantBits (w := w) (m := m) n) (.const false)).bits i).eval ρ)
  cases hcarry : (rippleSub w x (constantBits (w := w) (m := m) n) (.const false)).carry.eval ρ <;>
    simp [BinaryBits.boolNat, hcarry] at hs ⊢ <;> omega

/-! ## Wire renaming -/

/-- Rename the free wires of a Boolean circuit, leaving a `letIn`-bound wire fresh. -/
def mapVars : {n n' : ℕ} → (Fin n → Fin n') → PCP.BGHSV05.BoolCircuit n →
    PCP.BGHSV05.BoolCircuit n'
  | _, _, f, .var i => .var (f i)
  | _, _, _, .const b => .const b
  | _, _, f, .not a => .not (mapVars f a)
  | _, _, f, .and a b => .and (mapVars f a) (mapVars f b)
  | _, n', f, .letIn e b =>
      .letIn (mapVars f e)
        (mapVars (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) b)

theorem eval_mapVars {n n' : ℕ} (f : Fin n → Fin n')
    (C : PCP.BGHSV05.BoolCircuit n) (x : Fin n' → Bool) :
    (mapVars f C).eval x = C.eval (x ∘ f) := by
  induction C generalizing n' with
  | var i => rfl
  | const b => rfl
  | not a ih => simp [mapVars, eval, ih]
  | and a b iha ihb => simp [mapVars, eval, iha, ihb]
  | letIn e b ihe ihb =>
      have hcomp :
          (Fin.snoc x ((mapVars f e).eval x) : Fin (n' + 1) → Bool) ∘
              (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) =
            Fin.snoc (x ∘ f) (e.eval (x ∘ f)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ihe]
        · intro j
          simp
      simp only [mapVars, eval, ihb, hcomp]

/-! ## Substitution / circuit grafting -/

/-- Substitute a circuit for each free input wire of a circuit.

The freshly bound wire in a `letIn` body remains fresh; all substituted circuits are shifted into
the old part of the extended scope. This is the circuit operation corresponding to plugging one
circuit into the input wires of another, rather than merely composing their denotations. -/
def substitute {n m : ℕ} (s : Fin n → PCP.BGHSV05.BoolCircuit m) :
    PCP.BGHSV05.BoolCircuit n → PCP.BGHSV05.BoolCircuit m
  | var i => s i
  | const b => const b
  | not a => not (substitute s a)
  | and a b => and (substitute s a) (substitute s b)
  | letIn e b =>
      let s' : Fin (n + 1) → PCP.BGHSV05.BoolCircuit (m + 1) :=
          Fin.lastCases (var (Fin.last m))
          (fun i => mapVars Fin.castSucc (s i))
      letIn (substitute s e) (substitute s' b)

theorem eval_substitute {n m : ℕ} (s : Fin n → PCP.BGHSV05.BoolCircuit m)
    (C : PCP.BGHSV05.BoolCircuit n)
    (x : Fin m → Bool) :
    (substitute s C).eval x = C.eval (fun i => (s i).eval x) := by
  induction C generalizing m with
  | var i => rfl
  | const b => rfl
  | not a ih => simp [substitute, eval, ih]
  | and a b iha ihb => simp [substitute, eval, iha, ihb]
  | letIn e b ihe ihb =>
      let s' : Fin (_ + 1) → PCP.BGHSV05.BoolCircuit (_ + 1) :=
        Fin.lastCases (var (Fin.last _))
          (fun i => mapVars Fin.castSucc (s i))
      simp only [substitute, eval]
      rw [ihb]
      have he : (substitute s e).eval x = e.eval (fun i => (s i).eval x) := ihe s x
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [eval, he, Fin.snoc_last]
      · intro j
        simp [eval_mapVars]

end BoolCircuit

/-! ## Uniform binary query circuits -/

/-- A query circuit with binary input and tagged binary output. It maps the `w`-bit little-endian
encoding of a query number `i < k` to the `w + 1` output wires `bits`, which are decoded by
`outputEncoding` as a target in `Fin N ⊕ Alphabet` (an oracle position or a constant symbol).
`inputDefault` is the query number assigned to input patterns of value `≥ k`. -/
structure BinaryQueryCircuit (Alphabet : Type*) [Fintype Alphabet]
    (N k w : ℕ) where
  inputFits : k ≤ 2 ^ w
  inputDefault : Fin k
  outputEncoding : TaggedQueryTargetEncoding Alphabet N w
  bits : Fin (w + 1) → BoolCircuit w

namespace BinaryQueryCircuit

variable {Alphabet : Type*} [Fintype Alphabet]

/-- The little-endian encoding of query numbers `Fin k` in `w` bits used as the circuit's input. -/
def inputEncoding {k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) :
    MachineSpecBitEncoding (Fin k) w where
  encode := fun i => natToDeBruijnBits w i.val
  decode := fun b =>
    if h : bitField b 0 w < k then ⟨_, h⟩ else C.inputDefault
  decode_encode := by
    intro i
    have hfit : k ≤ 2 ^ w := C.inputFits
    have hi : i.val < 2 ^ w := (Fin.castLE hfit i).isLt
    have hfield : bitField (natToDeBruijnBits w i.val) 0 w = i.val :=
      bitField_natToDeBruijnBits_full w i.val hi
    rw [dite_eq_left]
    · apply Fin.ext
      exact hfield
    · simp [hfield]

/-- The underlying `MachineSpecQueryCircuit`: the circuit description of the query map `Q` in
the output of a verifier specification (Definition 7.1). -/
def toMachine {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) :
    MachineSpecQueryCircuit Alphabet N k where
  inputBits := w
  outputBits := w + 1
  inputEncoding := C.inputEncoding
  outputEncoding := C.outputEncoding.toBitEncoding
  bits := C.bits

/-- The target of query `i`: the circuit evaluated on the encoding of `i`, then decoded. -/
def eval {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) (i : Fin k) :
    Fin N ⊕ Alphabet := C.toMachine.eval i

/-- The first `w` output wires: the payload of the tagged target. -/
def payload {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) :
    Fin w → BoolCircuit w :=
  fun b => C.bits (Fin.castSucc b)

/-- The last output wire: the tag (`true` for a constant target). -/
def tag {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) : BoolCircuit w :=
  C.bits (Fin.last w)

/-- Constant circuits spelling the encoding of the default oracle index of `E`. -/
def indexDefaultBits {N w : ℕ} (E : TaggedQueryTargetEncoding Alphabet N w) :
    Fin w → BoolCircuit w :=
  BoolCircuit.constantBits (w := w) (m := w) E.indexDefault.val

/-- Constant circuits spelling the encoding of the default alphabet symbol of `E`. -/
def alphabetDefaultBits {N w : ℕ} (E : TaggedQueryTargetEncoding Alphabet N w) :
    Fin w → BoolCircuit w :=
  BoolCircuit.constantBits (w := w) (m := w)
    (Fintype.equivFin Alphabet E.alphabetDefault).val

/-- Normalize a raw payload as an oracle index: keep it if its value is `< N`, otherwise replace it
by the default index. It computes `indexEncode (E.indexDecode raw)`
(`eval_normalizedIndexBits`). -/
def normalizedIndexBits {N w : ℕ} (E : TaggedQueryTargetEncoding Alphabet N w)
    (raw : Fin w → BoolCircuit w) : Fin w → BoolCircuit w :=
  BoolCircuit.muxBits (BoolCircuit.ltConstant raw N)
    raw (indexDefaultBits E)

/-- Normalize a raw payload as an alphabet symbol: keep it if its value is
`< Fintype.card Alphabet`, otherwise replace it by the default symbol. It computes
`alphabetEncode (E.alphabetDecode raw)` (`eval_normalizedAlphabetBits`). -/
def normalizedAlphabetBits {N w : ℕ} (E : TaggedQueryTargetEncoding Alphabet N w)
    (raw : Fin w → BoolCircuit w) :
    Fin w → BoolCircuit w :=
  BoolCircuit.muxBits
    (BoolCircuit.ltConstant raw (Fintype.card Alphabet))
    raw (alphabetDefaultBits E)

/-- The payload of `C` normalized as an oracle index. -/
def normalizedIndex {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) :
    Fin w → BoolCircuit w :=
  normalizedIndexBits C.outputEncoding C.payload

/-- The payload of `C` normalized as an alphabet symbol. -/
def normalizedAlphabet {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) :
    Fin w → BoolCircuit w :=
  normalizedAlphabetBits C.outputEncoding C.payload

/-- The payload of `C` normalized according to its tag: as an alphabet symbol for a constant
target, as an oracle index otherwise. -/
def normalizedIndexTarget {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w) :
    Fin w → BoolCircuit w :=
  BoolCircuit.muxBits (C.tag)
    (normalizedAlphabet C)
    (normalizedIndex C)

theorem eval_normalizedIndexBits {N w : ℕ}
    (E : TaggedQueryTargetEncoding Alphabet N w) (raw : Fin w → BoolCircuit w)
    (hN : N < 2 ^ w) (ρ : Fin w → Bool) :
    (fun i => (normalizedIndexBits E raw i).eval ρ) =
      TaggedQueryTargetEncoding.indexEncode (E.indexDecode (fun i => (raw i).eval ρ)) := by
  funext i
  by_cases h : BinaryBits.value w (fun i => (raw i).eval ρ) < N
  · have hfield := BinaryBits.value_eq_bitField (fun i => (raw i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value (fun i => (raw i).eval ρ)
    simp only [TaggedQueryTargetEncoding.indexDecode]
    rw [← hfield]
    simp [normalizedIndexBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hN, h]
    simpa [TaggedQueryTargetEncoding.indexEncode] using (congrFun hbits i).symm
  · have hfield := BinaryBits.value_eq_bitField (fun i => (raw i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value (fun i => (raw i).eval ρ)
    simp only [TaggedQueryTargetEncoding.indexDecode]
    rw [← hfield]
    simp [normalizedIndexBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hN, h]
    change natToDeBruijnBits w E.indexDefault.val i =
      natToDeBruijnBits w E.indexDefault.val i
    rfl

theorem eval_normalizedAlphabetBits {N w : ℕ}
    (E : TaggedQueryTargetEncoding Alphabet N w) (raw : Fin w → BoolCircuit w)
    (hα : Fintype.card Alphabet < 2 ^ w) (ρ : Fin w → Bool) :
    (fun i => (normalizedAlphabetBits E raw i).eval ρ) =
      TaggedQueryTargetEncoding.alphabetEncode (E.alphabetDecode (fun i => (raw i).eval ρ)) := by
  funext i
  by_cases h : BinaryBits.value w (fun i => (raw i).eval ρ) < Fintype.card Alphabet
  · have hfield := BinaryBits.value_eq_bitField (fun i => (raw i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value (fun i => (raw i).eval ρ)
    simp only [TaggedQueryTargetEncoding.alphabetDecode]
    rw [← hfield]
    simp [normalizedAlphabetBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hα, h,
      TaggedQueryTargetEncoding.alphabetEncode, hbits]
  · have hfield := BinaryBits.value_eq_bitField (fun i => (raw i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value (fun i => (raw i).eval ρ)
    simp only [TaggedQueryTargetEncoding.alphabetDecode]
    rw [← hfield]
    simp [normalizedAlphabetBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hα, h,
      TaggedQueryTargetEncoding.alphabetEncode]
    change natToDeBruijnBits w (Fintype.equivFin Alphabet E.alphabetDefault).val i =
      natToDeBruijnBits w (Fintype.equivFin Alphabet E.alphabetDefault).val i
    rfl

theorem eval_normalizedIndex {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w)
    (hN : N < 2 ^ w) (ρ : Fin w → Bool) :
    (fun i => (normalizedIndex C i).eval ρ) =
      TaggedQueryTargetEncoding.indexEncode
        (C.outputEncoding.indexDecode (fun i => (C.payload i).eval ρ)) := by
  funext i
  by_cases h : BinaryBits.value w (fun i => (C.payload i).eval ρ) < N
  · have hfield := BinaryBits.value_eq_bitField (fun i => (C.payload i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value
      (fun i => (C.payload i).eval ρ)
    change (normalizedIndexBits C.outputEncoding C.payload i).eval ρ = _
    simp only [TaggedQueryTargetEncoding.indexDecode]
    rw [← hfield]
    simp [normalizedIndexBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hN, h, ]
    simpa [TaggedQueryTargetEncoding.indexEncode] using (congrFun hbits i).symm
  · have hfield := BinaryBits.value_eq_bitField (fun i => (C.payload i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value
      (fun i => (C.payload i).eval ρ)
    change (normalizedIndexBits C.outputEncoding C.payload i).eval ρ = _
    simp only [TaggedQueryTargetEncoding.indexDecode]
    rw [← hfield]
    simp [normalizedIndexBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hN, h, ]
    rfl

theorem eval_normalizedAlphabet {N k w : ℕ} (C : BinaryQueryCircuit Alphabet N k w)
    (hα : Fintype.card Alphabet < 2 ^ w) (ρ : Fin w → Bool) :
    (fun i => (normalizedAlphabet C i).eval ρ) =
      TaggedQueryTargetEncoding.alphabetEncode
        (C.outputEncoding.alphabetDecode (fun i => (C.payload i).eval ρ)) := by
  funext i
  by_cases h : BinaryBits.value w (fun i => (C.payload i).eval ρ) < Fintype.card Alphabet
  · have hfield := BinaryBits.value_eq_bitField (fun i => (C.payload i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value
      (fun i => (C.payload i).eval ρ)
    change (normalizedAlphabetBits C.outputEncoding C.payload i).eval ρ = _
    simp only [TaggedQueryTargetEncoding.alphabetDecode, ]
    rw [← hfield]
    simp [normalizedAlphabetBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hα, h,
      TaggedQueryTargetEncoding.alphabetEncode, hbits]
  · have hfield := BinaryBits.value_eq_bitField (fun i => (C.payload i).eval ρ)
    have hbits := BoolCircuit.natToDeBruijnBits_value
      (fun i => (C.payload i).eval ρ)
    change (normalizedAlphabetBits C.outputEncoding C.payload i).eval ρ = _
    simp only [TaggedQueryTargetEncoding.alphabetDecode, ]
    rw [← hfield]
    simp [normalizedAlphabetBits, BoolCircuit.muxBits, BoolCircuit.eval_mux,
      BoolCircuit.eval_ltConstant, hα, h,
      TaggedQueryTargetEncoding.alphabetEncode]
    rfl

theorem eval_addConstant_value {w : ℕ} (x : Fin w → BoolCircuit w) (n : ℕ)
    (ρ : Fin w → Bool) (hn : n < 2 ^ w)
    (hsum : BinaryBits.value w (fun i => (x i).eval ρ) + n < 2 ^ w)
    :
    BinaryBits.value w
        (fun i =>
          ((BoolCircuit.rippleAdd w x (BoolCircuit.constantBits (w := w) (m := w) n)
            (.const false)).bits i).eval ρ) =
      BinaryBits.value w (fun i => (x i).eval ρ) + n := by
  have hs := BoolCircuit.rippleAdd_value x
    (BoolCircuit.constantBits (w := w) (m := w) n) (.const false) ρ
  dsimp only at hs
  have hy : BinaryBits.value w
      (fun i => (BoolCircuit.constantBits (w := w) (m := w) n i).eval ρ) = n := by
    change BinaryBits.value w (natToDeBruijnBits w n) = n
    exact BinaryBits.value_natToDeBruijnBits hn
  rw [hy] at hs
  have hd := BoolCircuit.value_lt_pow_two
    (fun i =>
      ((BoolCircuit.rippleAdd w x (BoolCircuit.constantBits (w := w) (m := w) n)
        (.const false)).bits i).eval ρ)
  cases hc : (BoolCircuit.rippleAdd w x
      (BoolCircuit.constantBits (w := w) (m := w) n) (.const false)).carry.eval ρ <;>
    simp [BoolCircuit.eval, BinaryBits.boolNat, hc] at hs ⊢ <;> omega

theorem eval_subConstant_value {w : ℕ} (x : Fin w → BoolCircuit w) (n : ℕ)
    (ρ : Fin w → Bool) (hn : n < 2 ^ w)
    (hle : n ≤ BinaryBits.value w (fun i => (x i).eval ρ))
    :
    BinaryBits.value w (fun i => (x i).eval ρ) =
      n + BinaryBits.value w
        (fun i =>
          ((BoolCircuit.rippleSub w x (BoolCircuit.constantBits (w := w) (m := w) n)
            (.const false)).bits i).eval ρ) := by
  have hs := BoolCircuit.rippleSub_value x
    (BoolCircuit.constantBits (w := w) (m := w) n) (.const false) ρ
  dsimp only at hs
  have hy : BinaryBits.value w
      (fun i => (BoolCircuit.constantBits (w := w) (m := w) n i).eval ρ) = n := by
    change BinaryBits.value w (natToDeBruijnBits w n) = n
    exact BinaryBits.value_natToDeBruijnBits hn
  rw [hy] at hs
  have hd := BoolCircuit.value_lt_pow_two
    (fun i =>
      ((BoolCircuit.rippleSub w x (BoolCircuit.constantBits (w := w) (m := w) n)
        (.const false)).bits i).eval ρ)
  cases hc : (BoolCircuit.rippleSub w x
      (BoolCircuit.constantBits (w := w) (m := w) n) (.const false)).carry.eval ρ <;>
    simp [BoolCircuit.eval, BinaryBits.boolNat, hc] at hs ⊢ <;> omega

/-- The target of query `i` of the composition of the inner circuit `C₁` with the outer circuit
`C₂`, whose oracle consists of the `k₁` answers of `C₁` followed by an inner proof of length
`ℓ₂`. A constant target of `C₂` is kept; a target `j < k₁` is replaced by the target of query `j`
of `C₁`; a target `j ≥ k₁` becomes position `N₁ + R₁ · ℓ₂ + (j - k₁)`, inside the `R₁`-th block
of length `ℓ₂` that follows the `N₁` input positions. -/
def composedTarget {N₁ k₁ k₂ ℓ₂ blockCount w : ℕ}
    (C₁ : BinaryQueryCircuit Alphabet N₁ k₁ w)
    (C₂ : BinaryQueryCircuit Alphabet (k₁ + ℓ₂) k₂ w)
    (R₁ : Fin blockCount) (i : Fin k₂) :
    Fin (N₁ + blockCount * ℓ₂) ⊕ Alphabet :=
  match C₂.eval i with
  | Sum.inr a => Sum.inr a
  | Sum.inl j =>
      if h : j.val < k₁ then
        match C₁.eval ⟨j.val, h⟩ with
        | Sum.inl p => Sum.inl ⟨p.val, by omega⟩
        | Sum.inr a => Sum.inr a
      else
        Sum.inl ⟨N₁ + R₁.val * ℓ₂ + (j.val - k₁), by
          have hu : j.val - k₁ < ℓ₂ := by omega
          have hblock : R₁.val + 1 ≤ blockCount := Nat.succ_le_of_lt R₁.isLt
          have hprod : R₁.val * ℓ₂ + (j.val - k₁) < blockCount * ℓ₂ := by
            calc
              R₁.val * ℓ₂ + (j.val - k₁) < R₁.val * ℓ₂ + ℓ₂ :=
                Nat.add_lt_add_left hu _
              _ = (R₁.val + 1) * ℓ₂ := by simp [Nat.add_mul]
              _ ≤ blockCount * ℓ₂ := Nat.mul_le_mul_right ℓ₂ hblock
          omega⟩

/-- The position of the `u`-th symbol in the proof block selected by `R₁`. -/
def blockIndex {blockCount ℓ₂ : ℕ} (R₁ : Fin blockCount) (u : Fin ℓ₂) :
    Fin (blockCount * ℓ₂) :=
  ⟨R₁.val * ℓ₂ + u.val, by
    have hblock : R₁.val + 1 ≤ blockCount := Nat.succ_le_of_lt R₁.isLt
    have hu : u.val < ℓ₂ := u.isLt
    calc
      R₁.val * ℓ₂ + u.val < R₁.val * ℓ₂ + ℓ₂ := Nat.add_lt_add_left hu _
      _ = (R₁.val + 1) * ℓ₂ := by simp [Nat.add_mul]
      _ ≤ blockCount * ℓ₂ := Nat.mul_le_mul_right ℓ₂ hblock⟩

/-- The composition of query circuits used in Lemma 7.3: a single `BinaryQueryCircuit` computing
`composedTarget C₁ C₂ R₁`, with output encoding `E`. The circuits of `C₁` are substituted into
the normalized index payload of `C₂`, and the three cases are selected by multiplexers on the tag
of `C₂` and on the comparison with `k₁` (`eval_compose`). -/
def compose {N₁ k₁ k₂ ℓ₂ w : ℕ} (C₁ : BinaryQueryCircuit Alphabet N₁ k₁ w)
    (C₂ : BinaryQueryCircuit Alphabet (k₁ + ℓ₂) k₂ w)
    (R₁ : Fin blockCount) (E : TaggedQueryTargetEncoding Alphabet
      (N₁ + blockCount * ℓ₂) w) :
    BinaryQueryCircuit Alphabet (N₁ + blockCount * ℓ₂) k₂ w where
  inputFits := C₂.inputFits
  inputDefault := C₂.inputDefault
  outputEncoding := E
  bits := fun b =>
    let q₂Payload := C₂.payload
    let q₂Tag := C₂.tag
    let q₂Index := normalizedIndexBits C₂.outputEncoding q₂Payload
    let q₂Alphabet := normalizedAlphabetBits C₂.outputEncoding q₂Payload
    let less₁ := BoolCircuit.ltConstant q₂Index k₁
    let inner := BoolCircuit.and (BoolCircuit.not q₂Tag) (BoolCircuit.not less₁)
    let q₁Payload := fun p => BoolCircuit.substitute q₂Index (C₁.bits (Fin.castSucc p))
    let q₁Tag := BoolCircuit.substitute q₂Index (C₁.tag)
    let q₁Index := normalizedIndexBits C₁.outputEncoding q₁Payload
    let q₁Alphabet := normalizedAlphabetBits C₁.outputEncoding q₁Payload
    let q₁Target := BoolCircuit.muxBits q₁Tag q₁Alphabet q₁Index
    let difference :=
      (BoolCircuit.rippleSub w q₂Index (BoolCircuit.constantBits (w := w)
        (m := w) k₁) (.const false)).bits
    let offset := N₁ + R₁.val * ℓ₂
    let innerIndex :=
      (BoolCircuit.rippleAdd w difference
        (BoolCircuit.constantBits (w := w) (m := w) offset) (.const false)).bits
    let indexBranch := BoolCircuit.muxBits inner innerIndex q₁Target
    let branchTag := BoolCircuit.mux inner (.const false) q₁Tag
    let finalPayload := BoolCircuit.muxBits q₂Tag q₂Alphabet indexBranch
    let finalTag := BoolCircuit.mux q₂Tag (.const true) branchTag
    Fin.lastCases finalTag finalPayload b

/-- The composed circuit computes `composedTarget`, provided all oracle lengths and the alphabet
size are below `2 ^ w`. -/
theorem eval_compose {N₁ k₁ k₂ ℓ₂ blockCount w : ℕ}
    (C₁ : BinaryQueryCircuit Alphabet N₁ k₁ w)
    (C₂ : BinaryQueryCircuit Alphabet (k₁ + ℓ₂) k₂ w)
    (hN₁ : N₁ < 2 ^ w) (hN₂ : k₁ + ℓ₂ < 2 ^ w)
    (hα : Fintype.card Alphabet < 2 ^ w)
    (hN : N₁ + blockCount * ℓ₂ < 2 ^ w)
    (R₁ : Fin blockCount) (E : TaggedQueryTargetEncoding Alphabet
      (N₁ + blockCount * ℓ₂) w) (i : Fin k₂) :
    (compose C₁ C₂ R₁ E).eval i = composedTarget C₁ C₂ R₁ i := by
  let ρ : Fin w → Bool := natToDeBruijnBits w i.val
  change E.decode (fun b => ((compose C₁ C₂ R₁ E).bits b).eval ρ) = _
  cases h2 : C₂.eval i with
  | inr a =>
      have h2decode :
          C₂.outputEncoding.decode (fun b => (C₂.bits b).eval ρ) = Sum.inr a := by
        simpa [BinaryQueryCircuit.eval, BinaryQueryCircuit.toMachine,
          MachineSpecQueryCircuit.eval, BinaryQueryCircuit.inputEncoding,
          TaggedQueryTargetEncoding.toBitEncoding, ρ] using h2
      have htag : C₂.tag.eval ρ = true := by
        cases ht : C₂.tag.eval ρ with
        | false =>
            have htBits : (C₂.bits (Fin.last w)).eval ρ = false := ht
            have hfalse : False := by
              simp [TaggedQueryTargetEncoding.decode, htBits] at h2decode
            exact hfalse.elim
        | true => rfl
      have htagBits : (C₂.bits (Fin.last w)).eval ρ = true := by
        exact htag
      have halpha : C₂.outputEncoding.alphabetDecode
          (fun b => (C₂.payload b).eval ρ) = a := by
        have hdecoded := h2decode
        simp only [TaggedQueryTargetEncoding.decode, htagBits, ↓reduceIte] at hdecoded
        exact Sum.inr.inj hdecoded
      have hq2alpha := eval_normalizedAlphabetBits C₂.outputEncoding C₂.payload hα ρ
      rw [halpha] at hq2alpha
      have hbits :
          (fun b => ((compose C₁ C₂ R₁ E).bits b).eval ρ) =
            TaggedQueryTargetEncoding.encode (N := N₁ + blockCount * ℓ₂) (Sum.inr a) := by
        funext b
        refine Fin.lastCases ?_ ?_ b
        · simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
              BoolCircuit.eval_mux,
            BoolCircuit.eval, htagBits]
        · intro p
          simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
             BoolCircuit.muxBits, BoolCircuit.eval_mux,
            htagBits]
          simpa only [TaggedQueryTargetEncoding.alphabetEncode] using congrFun hq2alpha p
      rw [hbits]
      simp [TaggedQueryTargetEncoding.decode_encode, composedTarget, h2]
  | inl j =>
      have h2decode :
          C₂.outputEncoding.decode (fun b => (C₂.bits b).eval ρ) = Sum.inl j := by
        simpa [BinaryQueryCircuit.eval, BinaryQueryCircuit.toMachine,
          MachineSpecQueryCircuit.eval, BinaryQueryCircuit.inputEncoding,
          TaggedQueryTargetEncoding.toBitEncoding, ρ] using h2
      have htag : C₂.tag.eval ρ = false := by
        cases ht : C₂.tag.eval ρ with
        | false => rfl
        | true =>
            have htBits : (C₂.bits (Fin.last w)).eval ρ = true := ht
            have hfalse : False := by
              simp [TaggedQueryTargetEncoding.decode, htBits] at h2decode
            exact hfalse.elim
      have htagBits : (C₂.bits (Fin.last w)).eval ρ = false := by
        exact htag
      have hindex : C₂.outputEncoding.indexDecode
          (fun b => (C₂.payload b).eval ρ) = j := by
        have hdecoded := h2decode
        simp only [TaggedQueryTargetEncoding.decode, htagBits, Bool.false_eq_true,
          ↓reduceIte] at hdecoded
        exact Sum.inl.inj hdecoded
      have hq2index := eval_normalizedIndexBits C₂.outputEncoding C₂.payload hN₂ ρ
      rw [hindex] at hq2index
      have hk₁ : k₁ < 2 ^ w := by omega
      have hjpow : j.val < 2 ^ w := by omega
      have hjvalue : BinaryBits.value w
          (fun p => (normalizedIndexBits C₂.outputEncoding C₂.payload p).eval ρ) =
            j.val := by
        rw [hq2index]
        exact BinaryBits.value_natToDeBruijnBits hjpow
      have hless := BoolCircuit.eval_ltConstant
        (normalizedIndexBits C₂.outputEncoding C₂.payload) k₁ hk₁ ρ
      rw [hjvalue] at hless
      by_cases houter : j.val < k₁
      · let j₁ : Fin k₁ := ⟨j.val, houter⟩
        let ρ₁ : Fin w → Bool := TaggedQueryTargetEncoding.indexEncode j
        have hq1wire : ∀ b : Fin (w + 1),
            (BoolCircuit.substitute
              (normalizedIndexBits C₂.outputEncoding C₂.payload) (C₁.bits b)).eval ρ =
              (C₁.bits b).eval ρ₁ := by
          intro b
          rw [BoolCircuit.eval_substitute]
          apply congrArg (fun z : Fin w → Bool => (C₁.bits b).eval z)
          funext p
          exact congrFun hq2index p
        let q₁Payload : Fin w → BoolCircuit w := fun p =>
          BoolCircuit.substitute
            (normalizedIndexBits C₂.outputEncoding C₂.payload) (C₁.bits (Fin.castSucc p))
        have hq1raw : (fun p => (q₁Payload p).eval ρ) =
            (fun p => (C₁.bits (Fin.castSucc p)).eval ρ₁) := by
          funext p
          exact hq1wire (Fin.castSucc p)
        have h1decode :
            C₁.outputEncoding.decode (fun b => (C₁.bits b).eval ρ₁) = C₁.eval j₁ := by
          rfl
        cases h1 : C₁.eval j₁ with
        | inr a₁ =>
            have h1decode' :
                C₁.outputEncoding.decode (fun b => (C₁.bits b).eval ρ₁) = Sum.inr a₁ := by
              simpa [h1] using h1decode
            have h1tag : C₁.tag.eval ρ₁ = true := by
              cases ht : C₁.tag.eval ρ₁ with
              | false =>
                  have htBits : (C₁.bits (Fin.last w)).eval ρ₁ = false := ht
                  have hfalse : False := by
                    simp [TaggedQueryTargetEncoding.decode, htBits] at h1decode'
                  exact hfalse.elim
              | true => rfl
            have h1tagBits : (C₁.bits (Fin.last w)).eval ρ₁ = true := h1tag
            have h1alpha : C₁.outputEncoding.alphabetDecode
                (fun p => (C₁.payload p).eval ρ₁) = a₁ := by
              have hdecoded := h1decode'
              simp only [TaggedQueryTargetEncoding.decode, h1tagBits, ↓reduceIte] at hdecoded
              exact Sum.inr.inj hdecoded
            have hq1alpha := eval_normalizedAlphabetBits C₁.outputEncoding q₁Payload hα ρ
            rw [hq1raw] at hq1alpha
            have h1alpha' : C₁.outputEncoding.alphabetDecode
                (fun p => (C₁.bits (Fin.castSucc p)).eval ρ₁) = a₁ := by
              simpa [BinaryQueryCircuit.payload] using h1alpha
            rw [h1alpha'] at hq1alpha
            have hless' :
                (BoolCircuit.ltConstant
                  (normalizedIndexBits C₂.outputEncoding C₂.payload) k₁).eval ρ = true := by
              simpa [houter] using hless
            have hbits :
                (fun b => ((compose C₁ C₂ R₁ E).bits b).eval ρ) =
                  TaggedQueryTargetEncoding.encode (N := N₁ + blockCount * ℓ₂) (Sum.inr a₁) := by
              funext b
              refine Fin.lastCases ?_ ?_ b
              · simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
                   BoolCircuit.eval_mux, BoolCircuit.eval,
                  htagBits, hless', h1tagBits, hq1wire (Fin.last w)]
              · intro p
                simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
                  BoolCircuit.muxBits, BoolCircuit.eval_mux, BoolCircuit.eval,
                  htagBits, hless', h1tagBits, hq1wire (Fin.last w)]
                simpa only [TaggedQueryTargetEncoding.alphabetEncode] using congrFun hq1alpha p
            rw [hbits]
            simp [TaggedQueryTargetEncoding.decode_encode, composedTarget, h2, houter, j₁, h1]
        | inl p₁ =>
            have h1decode' :
                C₁.outputEncoding.decode (fun b => (C₁.bits b).eval ρ₁) = Sum.inl p₁ := by
              simpa [h1] using h1decode
            have h1tag : C₁.tag.eval ρ₁ = false := by
              cases ht : C₁.tag.eval ρ₁ with
              | false => rfl
              | true =>
                  have htBits : (C₁.bits (Fin.last w)).eval ρ₁ = true := ht
                  have hfalse : False := by
                    simp [TaggedQueryTargetEncoding.decode, htBits] at h1decode'
                  exact hfalse.elim
            have h1tagBits : (C₁.bits (Fin.last w)).eval ρ₁ = false := h1tag
            have h1index : C₁.outputEncoding.indexDecode
                (fun p => (C₁.payload p).eval ρ₁) = p₁ := by
              have hdecoded := h1decode'
              simp only [TaggedQueryTargetEncoding.decode, h1tagBits,
                Bool.false_eq_true, ↓reduceIte] at hdecoded
              exact Sum.inl.inj hdecoded
            have hq1index := eval_normalizedIndexBits C₁.outputEncoding q₁Payload hN₁ ρ
            rw [hq1raw] at hq1index
            have h1index' : C₁.outputEncoding.indexDecode
                (fun p => (C₁.bits (Fin.castSucc p)).eval ρ₁) = p₁ := by
              simpa [BinaryQueryCircuit.payload] using h1index
            rw [h1index'] at hq1index
            have hless' :
                (BoolCircuit.ltConstant
                  (normalizedIndexBits C₂.outputEncoding C₂.payload) k₁).eval ρ = true := by
              simpa [houter] using hless
            have hbits :
                (fun b => ((compose C₁ C₂ R₁ E).bits b).eval ρ) =
                  TaggedQueryTargetEncoding.encode (Alphabet := Alphabet)
                    (N := N₁ + blockCount * ℓ₂)
                    (Sum.inl ⟨p₁.val, by omega⟩) := by
              funext b
              refine Fin.lastCases ?_ ?_ b
              · simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
                   BoolCircuit.eval_mux, BoolCircuit.eval,
                  htagBits, hless', h1tagBits, hq1wire (Fin.last w)]
              · intro p
                simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
                  BoolCircuit.muxBits, BoolCircuit.eval_mux, BoolCircuit.eval,
                  htagBits, hless', h1tagBits, hq1wire (Fin.last w)]
                simpa only [TaggedQueryTargetEncoding.indexEncode] using congrFun hq1index p
            rw [hbits]
            simp [TaggedQueryTargetEncoding.decode_encode, composedTarget, h2, houter, j₁, h1]
      · have hle : k₁ ≤ j.val := by omega
        let difference : Fin w → BoolCircuit w :=
          (BoolCircuit.rippleSub w
            (normalizedIndexBits C₂.outputEncoding C₂.payload)
            (BoolCircuit.constantBits (w := w) (m := w) k₁) (.const false)).bits
        let offset : ℕ := N₁ + R₁.val * ℓ₂
        let innerIndex : Fin w → BoolCircuit w :=
          (BoolCircuit.rippleAdd w difference
            (BoolCircuit.constantBits (w := w) (m := w) offset) (.const false)).bits
        have hu : j.val - k₁ < ℓ₂ := by omega
        have hblock : R₁.val + 1 ≤ blockCount := Nat.succ_le_of_lt R₁.isLt
        have hprod : R₁.val * ℓ₂ + (j.val - k₁) < blockCount * ℓ₂ := by
          calc
            R₁.val * ℓ₂ + (j.val - k₁) < R₁.val * ℓ₂ + ℓ₂ :=
              Nat.add_lt_add_left hu _
            _ = (R₁.val + 1) * ℓ₂ := by simp [Nat.add_mul]
            _ ≤ blockCount * ℓ₂ := Nat.mul_le_mul_right ℓ₂ hblock
        have hprod0 : R₁.val * ℓ₂ ≤ blockCount * ℓ₂ := by
          exact Nat.mul_le_mul_right ℓ₂ (Nat.le_of_lt R₁.isLt)
        have hoff : offset < 2 ^ w := by
          dsimp [offset]
          omega
        have hfinalBound : offset + (j.val - k₁) < N₁ + blockCount * ℓ₂ := by
          dsimp [offset]
          omega
        have hfinalPow : offset + (j.val - k₁) < 2 ^ w := by
          omega
        have hle' : k₁ ≤ BinaryBits.value w
            (fun p => (normalizedIndexBits C₂.outputEncoding C₂.payload p).eval ρ) := by
          rw [hjvalue]
          exact hle
        have hdiff := eval_subConstant_value
          (normalizedIndexBits C₂.outputEncoding C₂.payload) k₁ ρ hk₁ hle'
        have hdiff' : BinaryBits.value w
            (fun p => (difference p).eval ρ) = j.val - k₁ := by
          dsimp [difference]
          rw [hjvalue] at hdiff
          omega
        have hsum : BinaryBits.value w (fun p => (difference p).eval ρ) + offset < 2 ^ w := by
          rw [hdiff']
          simpa [Nat.add_comm] using hfinalPow
        have hadd := eval_addConstant_value difference offset ρ hoff hsum
        have hinnerVal : BinaryBits.value w
            (fun p => (innerIndex p).eval ρ) = offset + (j.val - k₁) := by
          dsimp [innerIndex]
          rw [hdiff'] at hadd
          omega
        have hinnerBits :
            (fun p => (innerIndex p).eval ρ) =
              TaggedQueryTargetEncoding.indexEncode ⟨offset + (j.val - k₁), hfinalBound⟩ := by
          have hbits := BoolCircuit.natToDeBruijnBits_value
            (fun p => (innerIndex p).eval ρ)
          rw [hinnerVal] at hbits
          funext p
          simpa only [TaggedQueryTargetEncoding.indexEncode] using (congrFun hbits p).symm
        have hless' :
            (BoolCircuit.ltConstant
              (normalizedIndexBits C₂.outputEncoding C₂.payload) k₁).eval ρ = false := by
          simpa [houter] using hless
        have hbits :
            (fun b => ((compose C₁ C₂ R₁ E).bits b).eval ρ) =
              TaggedQueryTargetEncoding.encode (Alphabet := Alphabet)
                (N := N₁ + blockCount * ℓ₂)
                (Sum.inl ⟨offset + (j.val - k₁), hfinalBound⟩) := by
          funext b
          refine Fin.lastCases ?_ ?_ b
          · simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
               BoolCircuit.eval_mux, BoolCircuit.eval,
              htagBits, hless',  offset, ]
          · intro p
            simp [compose, TaggedQueryTargetEncoding.encode, BinaryQueryCircuit.tag,
              BoolCircuit.muxBits, BoolCircuit.eval_mux, BoolCircuit.eval,
              htagBits, hless',  offset, ]
            simpa only [TaggedQueryTargetEncoding.indexEncode] using congrFun hinnerBits p
        rw [hbits]
        simp [TaggedQueryTargetEncoding.decode_encode, composedTarget, h2, houter, offset]

/-- **Answers of the composed circuit.** If the inner proof `π` is the `R₁`-th block of `tail`,
then reading the composed circuit on the oracle `(y, tail)` gives the same answers as reading
`C₂` on the oracle formed by the answers of `C₁` on `y` followed by `π`. -/
theorem queryAnswers_compose {N₁ k₁ k₂ ℓ₂ blockCount w : ℕ}
    (C₁ : BinaryQueryCircuit Alphabet N₁ k₁ w)
    (C₂ : BinaryQueryCircuit Alphabet (k₁ + ℓ₂) k₂ w)
    (hN₁ : N₁ < 2 ^ w) (hN₂ : k₁ + ℓ₂ < 2 ^ w)
    (hα : Fintype.card Alphabet < 2 ^ w)
    (hN : N₁ + blockCount * ℓ₂ < 2 ^ w)
    (R₁ : Fin blockCount) (E : TaggedQueryTargetEncoding Alphabet
      (N₁ + blockCount * ℓ₂) w) (y : Fin N₁ → Alphabet)
    (π : Fin ℓ₂ → Alphabet) (tail : Fin (blockCount * ℓ₂) → Alphabet)
    (hπ : ∀ u, π u = tail (blockIndex R₁ u)) (i : Fin k₂) :
    machineSpecQueryAnswers (Fin.append y tail)
        (compose C₁ C₂ R₁ E).toMachine i =
      machineSpecQueryAnswers
        (Fin.append (machineSpecQueryAnswers y C₁.toMachine) π) C₂.toMachine i := by
  change Sum.elim (Fin.append y tail) id
      ((compose C₁ C₂ R₁ E).eval i) =
    Sum.elim (Fin.append (machineSpecQueryAnswers y C₁.toMachine) π) id
      (C₂.eval i)
  rw [eval_compose C₁ C₂ hN₁ hN₂ hα hN R₁ E i]
  cases h2 : C₂.eval i with
  | inr a =>
      simp [composedTarget, h2]
  | inl j =>
      by_cases houter : j.val < k₁
      · let j₁ : Fin k₁ := ⟨j.val, houter⟩
        have hj : j = Fin.castAdd ℓ₂ j₁ := by
          apply Fin.ext
          rfl
        cases h1 : C₁.eval j₁ with
        | inr a =>
            have hC₁answer :
                machineSpecQueryAnswers y C₁.toMachine j₁ = a := by
              change Sum.elim y id (C₁.eval j₁) = a
              rw [h1]
              rfl
            have htarget : composedTarget C₁ C₂ R₁ i = Sum.inr a := by
              simp [composedTarget, h2, houter, j₁, h1]
            have houterAnswer :
                Fin.append (machineSpecQueryAnswers y C₁.toMachine) π j = a := by
              rw [hj, Fin.append_left]
              exact hC₁answer
            rw [htarget]
            change a = Fin.append (machineSpecQueryAnswers y C₁.toMachine) π j
            exact houterAnswer.symm
        | inl p =>
            have hC₁answer :
                machineSpecQueryAnswers y C₁.toMachine j₁ = y p := by
              change Sum.elim y id (C₁.eval j₁) = y p
              rw [h1]
              rfl
            have htarget : composedTarget C₁ C₂ R₁ i =
                Sum.inl ⟨p.val, by omega⟩ := by
              simp [composedTarget, h2, houter, j₁, h1]
            have hp : (⟨p.val, by omega⟩ : Fin (N₁ + blockCount * ℓ₂)) =
                Fin.castAdd (blockCount * ℓ₂) p := by
              apply Fin.ext
              rfl
            have houterAnswer :
                Fin.append (machineSpecQueryAnswers y C₁.toMachine) π j = y p := by
              rw [hj, Fin.append_left]
              exact hC₁answer
            rw [htarget]
            simp only [Sum.elim]
            rw [hp, Fin.append_left, houterAnswer]
      · let u : Fin ℓ₂ := ⟨j.val - k₁, by omega⟩
        have hj : j = Fin.natAdd k₁ u := by
          apply Fin.ext
          dsimp [u]
          omega
        have htail :
            (⟨N₁ + R₁.val * ℓ₂ + u.val, by
              have hu : u.val < ℓ₂ := u.isLt
              have hblock : R₁.val + 1 ≤ blockCount :=
                Nat.succ_le_of_lt R₁.isLt
              have hprod : R₁.val * ℓ₂ + u.val < blockCount * ℓ₂ := by
                calc
                  R₁.val * ℓ₂ + u.val < R₁.val * ℓ₂ + ℓ₂ :=
                    Nat.add_lt_add_left hu _
                  _ = (R₁.val + 1) * ℓ₂ := by simp [Nat.add_mul]
                  _ ≤ blockCount * ℓ₂ := Nat.mul_le_mul_right ℓ₂ hblock
              omega⟩ : Fin (N₁ + blockCount * ℓ₂)) =
              Fin.natAdd N₁ (blockIndex R₁ u) := by
          apply Fin.ext
          dsimp [blockIndex]
          omega
        have hC₂answer :
            Sum.elim (Fin.append (machineSpecQueryAnswers y C₁.toMachine) π) id
              (Sum.inl j) = π u := by
          change (Fin.append (machineSpecQueryAnswers y C₁.toMachine) π) j = π u
          rw [hj, Fin.append_right]
        simp [composedTarget, h2, houter, u, htail, hC₂answer, hπ]

end BinaryQueryCircuit

/-! ## Grafting a query circuit -/

namespace MachineSpecQueryCircuit

/-- Plug a family of Boolean circuits into the input wires of every output-bit circuit.

The output encoding is unchanged; only the input representation is replaced, by the new encoding
`inputEncoding` in `m` bits. This is the operation needed when an outer query circuit reads the
payload bits computed by an inner query circuit. -/
def graft {Alphabet : Type*} {N k m : ℕ}
    (C : MachineSpecQueryCircuit Alphabet N k)
    (inputEncoding : MachineSpecBitEncoding (Fin k) m)
    (s : Fin C.inputBits → BoolCircuit m) : MachineSpecQueryCircuit Alphabet N k where
  inputBits := m
  outputBits := C.outputBits
  inputEncoding := inputEncoding
  outputEncoding := C.outputEncoding
  bits := fun b => BoolCircuit.substitute s (C.bits b)

/-- Evaluation law for `graft`: if each substituted circuit computes the old encoded wire, the
decoded query target is unchanged. -/
theorem eval_graft {Alphabet : Type*} {N k m : ℕ}
    (C : MachineSpecQueryCircuit Alphabet N k)
    (inputEncoding : MachineSpecBitEncoding (Fin k) m)
    (s : Fin C.inputBits → BoolCircuit m)
    (hwire : ∀ (i : Fin k) (j : Fin C.inputBits),
      (s j).eval (inputEncoding.encode i) = C.inputEncoding.encode i j) (i : Fin k) :
    (graft C inputEncoding s).eval i = C.eval i := by
  unfold graft MachineSpecQueryCircuit.eval
  apply congrArg C.outputEncoding.decode
  funext b
  rw [BoolCircuit.eval_substitute]
  congr 1
  funext j
  exact hwire i j

end MachineSpecQueryCircuit

end

end
end PCP.BGHSV05
