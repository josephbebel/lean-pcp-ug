import Codes.Spielman.Circuit.TaggedBlocks
import PCP.BGHSV05.FieldCircuit.ArithmeticDecision
import PCP.BGHSV05.FieldCSP.Assembly
import PCP.BGHSV05.MainConstruct.Ingredient
import PCP.BGHSV05.FieldCircuit.RSBaseAccept
import PCP.BGHSV05.ConstraintCircuit.ColoringPredicate

/-!
# Decision circuits for pieces of the algebraic CSP predicate

This module verifies circuits for mixed-answer tags, conversion from the explicit
basis encoding, Reed–Solomon base checks, tail equations, and designated input
conditions. The field arithmetic and its size bound use the supplied sparse-modulus
witness. These pieces support the verifier construction for Theorem 2.6.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV05.FieldCSP
open PCP.BGHSV05.ColoringPredicateBoolCircuit
open PCP.BenSassonSudan

noncomputable section

/-! ## §1: decoding against the raw wire format

The field case of `decodeMixedFieldAnswer` is `fieldSymbolDecode (Fin.ofBits bits)`, and
`fieldSymbolDecode`/`fieldSymbolEncode` are matched by
`PCP.BGHSV04.fieldSymbolDecode_encode`/`fieldSymbolEncode_decode_of_some`. So decoding against
the raw `fieldSymbolEncode` wire format needs no further work; the conversion to the basis
encoding the arithmetic circuits need is §2. -/

/-- Decoding succeeds against the raw wire encoding exactly when the wire's payload is the
canonical bits of `encodeFieldAnswer`, by `fieldSymbolDecode_encode` and
`fieldSymbolEncode_decode_of_some`. -/
theorem decodeMixedFieldAnswer_inr_eq_some_iff
    {F : Type} [Field F] [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (bits : Fin answerBits → Bool) (v : F) :
    decodeMixedFieldAnswer (F := F) (answerBits := answerBits) (Sum.inr bits) = some v ↔
      bits = PCP.BGHSV04.symbolBits (PCP.BGHSV04.fieldSymbolEncode hcard v) := by
  show PCP.BGHSV04.fieldSymbolDecode (Fin.ofBits bits) = some v ↔ _
  constructor
  · intro h
    have h2 := PCP.BGHSV04.fieldSymbolEncode_decode_of_some hcard h
    have h3 := congrArg PCP.BGHSV04.symbolBits h2
    rw [PCP.BGHSV04.symbolBits_ofBits] at h3
    exact h3.symm
  · intro h
    subst h
    rw [PCP.BGHSV04.ofBits_symbolBits]
    exact PCP.BGHSV04.fieldSymbolDecode_encode hcard v

/-! ## §2: Conversion for the explicit-equivalence encoding

Instantiating the wire encoding at the equivalence determined by a binary basis
makes its low bits exactly the basis coordinates. The conversion is a wire
reindexing and uses zero gates. -/

/-- The identifying equivalence built directly from a `ZMod 2`-basis, for use with
`PCP.BGHSV04.fieldSymbolEncodeWith`/`fieldSymbolDecodeWith` in place of `Fintype.equivFin F`. -/
noncomputable def fieldBasisWithEquiv
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    F ≃ Fin (Fintype.card F) :=
  (fieldBasisBitsEquiv basis).trans (bitsFinPowEquiv f) |>.trans
    (finCongr (fieldBasisBitsEquiv_card basis))

/-- A binary basis' coordinate count never exceeds an alphabet wide enough to encode the field. -/
theorem basisWidth_le_answerBits_of_card_le
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {answerBits f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    f ≤ answerBits := by
  have h2 : (2 : ℕ) ^ f ≤ 2 ^ answerBits := (fieldBasisBitsEquiv_card basis) ▸ hcard
  exact (Nat.pow_le_pow_iff_right (le_refl 2)).mp h2

/-- **The conversion circuit for the explicit-equivalence encoding**: a reindexing, with no
gates. -/
noncomputable def symbolToBasisConversionCircuitWith
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {answerBits f : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (basis : Module.Basis (Fin f) (ZMod 2) F) :
    SharedBinaryEncoderCircuit answerBits f :=
  wireCircuit (fun j : Fin f => Fin.castLE (basisWidth_le_answerBits_of_card_le basis hcard) j)

/-- **Size bound: zero gates.** This concerns the explicit-equivalence encoding only. -/
theorem symbolToBasisConversionCircuitWith_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {answerBits f : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (symbolToBasisConversionCircuitWith hcard basis).size = 0 :=
  wireCircuit_size _

/-- **Correctness**: converting the `fieldSymbolEncodeWith (fieldBasisWithEquiv basis)`-format wire
payload of a decoded field value recovers exactly its `fieldBasisBitsEquiv basis` coordinates. -/
theorem symbolToBasisConversionCircuitWith_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {answerBits f : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (basis : Module.Basis (Fin f) (ZMod 2) F) (v : F) :
    (symbolToBasisConversionCircuitWith hcard basis).evalOutputs
        (PCP.BGHSV04.symbolBits
          (PCP.BGHSV04.fieldSymbolEncodeWith (fieldBasisWithEquiv basis) hcard v)) =
      fieldBasisBitsEquiv basis v := by
  funext j
  rw [symbolToBasisConversionCircuitWith, wireCircuit_evalOutputs]
  simp only [PCP.BGHSV04.fieldSymbolEncodeWith, fieldBasisWithEquiv, Equiv.trans_apply, finCongr_apply,
    bitsFinPowEquiv]
  exact congrFun (PCP.BGHSV04.symbolBits_ofBits (fieldBasisBitsEquiv basis v)) j

/-! ## §3: Mixed-answer tags -/

/-- One mixed-query answer's flat `answerBits + 1`-bit encoding: bit `0` is a tag (`true` for
`Sum.inr`, i.e. "this is a field answer"), bits `1..answerBits` are the field payload (`Sum.inl`'s
payload is discarded, encoded as all-`false`). -/
def mixedAnswerBits {answerBits : ℕ} : PCP.BGHSV04.MixedQueryAnswer answerBits → Fin (answerBits + 1) → Bool
  | Sum.inl _ => Fin.cons false (fun _ => false)
  | Sum.inr bits => Fin.cons true bits

theorem mixedAnswerBits_zero {answerBits : ℕ} (a : PCP.BGHSV04.MixedQueryAnswer answerBits) :
    mixedAnswerBits a 0 = true ↔ ∃ bits, a = Sum.inr bits := by
  cases a with
  | inl b => simp [mixedAnswerBits]
  | inr bits => simp [mixedAnswerBits]

theorem mixedAnswerBits_succ {answerBits : ℕ} (bits : Fin answerBits → Bool) (j : Fin answerBits) :
    mixedAnswerBits (Sum.inr bits : PCP.BGHSV04.MixedQueryAnswer answerBits) j.succ =
      bits j := by
  simp [mixedAnswerBits]

/-- Read the tag bit of each selected slot and take their conjunction. -/
noncomputable def fieldChildTagCheckCircuit (answerBits : ℕ) {q n : ℕ} (position : Fin q → Fin n) :
    SharedBinaryEncoderCircuit (n * (answerBits + 1)) 1 :=
  selectedTagsCircuit answerBits position

theorem fieldChildTagCheckCircuit_eval_eq_true_iff (answerBits : ℕ) {q n : ℕ}
    (position : Fin q → Fin n) (w : Fin (n * (answerBits + 1)) → Bool) :
    (fieldChildTagCheckCircuit answerBits position).evalOutputs w 0 = true ↔
      ∀ i, w (finProdFinEquiv (position i, (0 : Fin (answerBits + 1)))) = true :=
  selectedTagsCircuit_eval_iff answerBits position w

theorem fieldChildTagCheckCircuit_size_le (answerBits : ℕ) {q n : ℕ} (position : Fin q → Fin n) :
    (fieldChildTagCheckCircuit answerBits position).size ≤ q + 1 :=
  selectedTagsCircuit_size_le answerBits position

/-! ## §4: circuits for `acceptA`/`acceptB`

`fieldChildAcceptSharedCircuit` (§3) is generic in the accept-circuit it is given; applying it to
`acceptA`/`acceptB` needs a circuit for the Reed–Solomon PCPP `accept` predicate.

A statement of the form "some circuit of size `≤ cAccept` decides `accept`", with `cAccept`
quantified after `accept : (Fin qC → GaloisField 2 f) → Prop`, is vacuous: the domain is finite, so
a lookup table always exists, with no relation to the PCPP. The Reed–Solomon PCPP content is
therefore split into three statements with explicit size bounds:

* `exists_rsBaseAcceptCircuit` (below): the base case `PCP.BenSassonSudan.rsBaseAccept`,
  quasi-linear (the bound of `rsBaseSyndromeSumListSharedCircuit_size_le` is
  `f + terms.length * (f + qlMulBound k s + f)`, with no `f²` term and `terms.length ≤ 64`).
* `exists_vanishingAcceptCircuit` (module `PCP.BGHSV05.FieldCircuit.RSPCPPAccept`): the
  composition-level check `PCP.BenSassonSudan.vanishingAccept`, generic in a caller-supplied
  circuit for the child verifier's `accept` (an unconstrained structure field, so a hypothesis, as
  `UniAlgCSP.extract` is in §6), composed with a quasi-linear circuit for the extra field equation
  `a(inputCheckSlot) = c * a(quotientCheckSlot)` with `c` a fixed field constant.
* `exists_structuredRecursiveAcceptCircuit` (module `PCP.BGHSV05.FieldCircuit.RSPCPPAccept`): the
  recursive row/column dispatch `PCP.BenSassonSudan.structuredRecursiveAccept`. The dispatching
  randomness is a fixed parameter of the predicate rather than an encoded wire, so the dispatch
  needs no gates; the output circuit is whichever of the two caller-supplied row/column circuits
  the fixed randomness selects.

Composing them into one circuit covering the recursion depth used at the level-`0` instance is not
done here. -/

/-- A circuit for the Reed–Solomon PCPP base-case predicate `rsBaseAccept`, with an explicit size
bound.

It takes the sparse-modulus witness data (`θ`/`p`/`hgen`/`hproot`/`s`/`hsparse`) that
`rsBaseAcceptDecisionSharedCircuit` needs, the same data the quasi-linear multiplication circuits
take everywhere (whether such data exists with small weight for every `f` is discussed in the
module docstring). The size bound comes from `rsBaseAcceptDecisionSharedCircuit_size_le`. Here
`qC` is `S.card`, the query count of the base case; the vanishing check and the recursive
dispatch are separate (§4). -/
theorem exists_rsBaseAcceptCircuit {f : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (S : Finset (GaloisField 2 f)) (d : ℕ) :
    ∃ C : SharedBinaryEncoderCircuit (S.card * f) 1,
      (∀ answers : Fin S.card → GaloisField 2 f,
          C.evalOutputs
              (fun q => fieldBasisBitsEquiv basis (answers (finProdFinEquiv.symm q).1)
                (finProdFinEquiv.symm q).2) 0 = true ↔
            PCP.BenSassonSudan.rsBaseAccept S d answers) ∧
      C.size ≤ (S.card - d) * (f + S.card * (f + qlMulBound k s + f)) +
        (2 * (f * (S.card - d)) + 1) :=
  ⟨rsBaseAcceptDecisionSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S d,
    fun answers =>
      rsBaseAcceptDecisionSharedCircuit_eval_eq_true_iff hf k hk hfk θ hgen p hpdeg hproot s
        hsparse basis hbasis S d answers,
    rsBaseAcceptDecisionSharedCircuit_size_le hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
      S d⟩

/-! ## §5: the tail-equation size, unfolded

A corollary of `fieldConstraintTailEquationSharedCircuitQL_size_le_of_degree` that makes the absence
of an `f²` term explicit. -/

/-- The size of the tail-equation circuit, unfolded one step further than
`fieldConstraintTailEquationSharedCircuitQL_size_le_of_degree`: every summand is either linear in
`f` or a multiple of `qlMulBound k s`, with no `f * f` product, unlike the bound
`fieldPolynomialTermCostBound f D = Θ(D * f^3)` inside
`fieldConstraintTailEquationSharedCircuit_size_le_of_degree` (built on `fieldMulSharedCircuit`). -/
theorem fieldConstraintTailEquationSharedCircuitQL_size_le_of_degree_expanded
    {f k d D : ℕ} (hf : f ≠ 0) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (modulus : Polynomial (ZMod 2)) (hmoduledeg : modulus.natDegree = f)
    (hmoduleroot : Polynomial.aeval θ modulus = 0) (s : ℕ) (hsparse : modulus.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (poly : MvPolynomial (Fin (d + 1)) (GaloisField 2 f)) (hD : poly.totalDegree ≤ D) :
    (fieldConstraintTailEquationSharedCircuitQL hf hk hfk θ modulus hmoduledeg hmoduleroot s
        hsparse basis poly).size ≤
      f + (D + 1) ^ (d + 1) * ((f + D * qlMulBound k s) + (f + qlMulBound k s) + f) + (3 * f + 1) := by
  have h := fieldConstraintTailEquationSharedCircuitQL_size_le_of_degree hf hk hfk θ modulus
    hmoduledeg hmoduleroot s hsparse basis poly hD
  rwa [fieldPolynomialTermCostBoundQL] at h

/-! ## §6: `fullFieldInputCondition` at the concrete CSP

For a fully arbitrary `UniAlgCSP t d`, `fullFieldInputCondition` has no small circuit in general,
for two independent reasons:

1. `P.I : Fin (2 ^ t) ≃ {x // x - Soffset ∈ Slin}` is unconstrained structure data. The two
   existentials `∃ i : Fin K, (P.I ⟨i.1,_⟩).1 = x` and `∃ k : Fin (2 ^ t), (P.I k).1 = x` of
   `fullFieldInputCondition` test membership in the image of an arbitrary family under `P.I`; a
   circuit for that test needs `Θ(K)`/`Θ(2 ^ t)` gates in general, and `K`, `t` are not bounded by
   `f`.
2. `P.extract : 𝔽 → Option Bool` is likewise unconstrained; a circuit for an arbitrary `extract` on
   a domain of size `2 ^ f` needs `Θ(2 ^ f)` gates by a Shannon counting argument.

(A statement that lets the size bound be chosen after `P`, `f` and `basis` are fixed would be
provable by a lookup table, since `P.𝔽 × P.𝔽 × Bool` is finite, without saying anything about
`P.I` or `P.extract`.) The circuit below is therefore built under hypotheses describing the
concrete CSP.

**`Fintype.card P.Color` at the concrete CSP is a constant.** The concrete construction
`exists_uniAlgCSP_of_coloring`/`exists_uniAlgCSP_of_coloring_proper`
(module `PCP.BGHSV05.CSP.Universality`) sets `extract := extractValue`, with
`extractValue z = extractFromBits (bitsOf z)` and
`extractFromBits b = match payloadFromBits b with | some c => if b tag then none else P.extract c
| none => none`, where `P : GeneralizedDeBruijnGraphColoring` is the input coloring. At the
instantiation used (`theorem6_2`, applied to `l47Coloring Mach`), `P.Color = L47Color Q =
ConfigTriple TapeAlphabet Q × (Fin 5 × Fin 5) × (Fin 8 → BasicValue Q) × Bool`
(module `PCP.BGHSV05.Coloring.DeBruijnEmbedding`), a type built from the machine
`Mach : BHMachine Q` and the fixed `TapeAlphabet` alone. Its cardinality is a constant once `Mach`
is fixed, independent of `t`. The hypothesis `hC : Fintype.card P.Color ≤ 2 ^ cBits` used in
`PCP.BGHSV05.CSP.Universality` (with `cBits := Fintype.card P.Color + 1 ≤ q.natDegree = f`)
only says the colour fits in the codeword width `f`. So an `extract` given by a lookup over the
`Color`-many values costs `O(1)` in `f`, as in `coloringAllowedCircuit`.

**`P.I` at the concrete CSP is an explicit affine map.** There `P.I` is `uniInputEquiv`:
`i ↦ Soffset + Σ_j boolCoefficient (reversedNatBits t i j) • uniDirection q s t j`, and
`uniDirection q s t j = rootPowerDirection q s (frameTailPosition t j)` is the ambient power-basis
vector at coordinate `frameTailPosition t j = ⟨3 + j, _⟩`. So the basis of `uniSlin` is a subset of
the coordinates of the ambient basis that `fieldBasisBitsEquiv` exposes, and `∃ i, P.I i = x`
reduces to (a) every non-designated coordinate of `x` matching a fixed pattern (coset membership)
and (b) the designated coordinates, read in a fixed order, encoding a number in the right range:
`O(t)`-size Boolean conditions (`designatedPrefixCircuitShifted`).

**Results.** The module `PCP.BGHSV05.ConstraintCircuit.ColoringPredicate` builds the primitives
`designatedPrefixCircuitShifted` (the coset-plus-prefix membership test, `O(f + t)`) and
`extractSomeCircuit`/`extractNoneCircuit` (lookups over `Color`, `O(Fintype.card Color · f)`).
`exists_fullFieldInputConditionCircuit_of_designatedPrefix` composes them into a circuit for
`fullFieldInputCondition`, under hypotheses `hI` (describing `P.I` as a designated-coordinate affine
map) and `hextractSome`/`hextractNone` (describing `P.extract` as a `Color` lookup).
`uniInputEquiv_satisfies_hI` proves `hI` for `uniInputEquiv`, and `l47Extract_satisfies_hextract`
proves the `extract` hypotheses for the concrete CSP built from `l47Coloring Mach`. -/

/-- `if h : p then a else if h : q then b else True` unfolds to the disjunctive normal form a
single Boolean circuit can compute directly. -/
theorem dite_ite_iff {p q a b : Prop} [Decidable p] [Decidable q] :
    (if _ : p then a else if _ : q then b else True) ↔ (p ∧ a) ∨ (¬ p ∧ q ∧ b) ∨ (¬ p ∧ ¬ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Re-expresses `fullFieldInputCondition`'s `Fin K`-bounded existential as a bound on the index
into the full `Fin (2 ^ t)` family, matching `designatedPrefixCircuit`'s own `K`-bounded shape. -/
theorem finK_reindex {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t) (x : P.𝔽) :
    (∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = x) ↔
      ∃ i' : Fin (2 ^ t), i'.1 < K ∧ (P.I i').1 = x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hK⟩, i.isLt, hi⟩
  · rintro ⟨i', hi'lt, hi'⟩
    exact ⟨⟨i'.1, hi'lt⟩, hi'⟩

/-- Re-expresses `fullFieldInputCondition`'s `Fin (2 ^ t)` existential the same way, with the
(always-true) bound `i'.1 < 2 ^ t`. -/
theorem fin2t_reindex {t d : ℕ} (P : UniAlgCSP t d) (x : P.𝔽) :
    (∃ k : Fin (2 ^ t), (P.I k).1 = x) ↔ ∃ i' : Fin (2 ^ t), i'.1 < 2 ^ t ∧ (P.I i').1 = x :=
  ⟨fun ⟨k, hk⟩ => ⟨k, k.isLt, hk⟩, fun ⟨i', _, hi'⟩ => ⟨i', hi'⟩⟩

/-- `fullFieldInputCondition` unfolded to its disjunctive normal form directly (by `by_cases` and
`simp`), avoiding a `rw` through the `Decidable` instance fixed inside the `dite`. -/
theorem fullFieldInputCondition_iff {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t)
    (x : P.fieldCarrier) (value : P.𝔽) (bit : Bool) :
    fullFieldInputCondition P hK x value bit ↔
      ((∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽)) ∧
          P.extract value = some bit) ∨
        ((¬ ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽)) ∧
            (∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽)) ∧ P.extract value = none) ∨
        ((¬ ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽)) ∧
            ¬ ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽)) := by
  unfold fullFieldInputCondition
  by_cases h1 : ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽) <;>
    by_cases h2 : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽) <;> simp [h1, h2]

/-- **A circuit for `fullFieldInputCondition`** at a CSP shaped like the concrete one: `P.I` a
designated-coordinate affine map (`hI`) and `P.extract` a `Color` lookup
(`hextractSome`/`hextractNone`). The size bound is an explicit polynomial in `f`, `t` and
`Fintype.card Color`. -/
theorem exists_fullFieldInputConditionCircuit_of_designatedPrefix
    {t d K f : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t) [Algebra (ZMod 2) P.𝔽]
    (basis : Module.Basis (Fin f) (ZMod 2) P.𝔽)
    (pos : Fin t → Fin f) (offsetBits : Fin f → Bool)
    (hI : ∀ (x : P.𝔽) (m : ℕ),
        (∃ i' : Fin (2 ^ t), i'.1 < m ∧ (P.I i').1 = x) ↔
          (∀ j : Fin f, j ∉ Set.range pos → fieldBasisBitsEquiv basis x j = offsetBits j) ∧
            ((boolsToNat t (fun k => fieldBasisBitsEquiv basis x (pos (revIdx t k))) ≠ 0 ∧
                boolsToNat t (fun k => fieldBasisBitsEquiv basis x (pos (revIdx t k))) ≤ m) ∨
              (boolsToNat t (fun k => fieldBasisBitsEquiv basis x (pos (revIdx t k))) = 0 ∧
                2 ^ t ≤ m)))
    (Color : Type) [Fintype Color] (code : Color → Fin f → Bool) (tag : Fin f)
    (extractC : Color → Option Bool)
    (hextractSome : ∀ (value : P.𝔽) (bit : Bool), P.extract value = some bit ↔
        ∃ c : Color, (∀ i, fieldBasisBitsEquiv basis value i = code c i) ∧
          fieldBasisBitsEquiv basis value tag = false ∧ extractC c = some bit)
    (hextractNone : ∀ value : P.𝔽, P.extract value = none ↔
        (¬ ∃ c : Color, ∀ i, fieldBasisBitsEquiv basis value i = code c i) ∨
          ((∃ c : Color, ∀ i, fieldBasisBitsEquiv basis value i = code c i) ∧
            fieldBasisBitsEquiv basis value tag = true)) :
    ∃ C : BoolCircuit (f + (f + 1)),
      (∀ (x value : P.𝔽) (bit : Bool),
          C.eval (Fin.append (fieldBasisBitsEquiv basis x)
              (Fin.append (fieldBasisBitsEquiv basis value) (fun _ : Fin 1 => bit))) = true ↔
            fullFieldInputCondition P hK ⟨x, by simp [UniAlgCSP.fieldCarrier]⟩ value bit) ∧
      C.size ≤ Fintype.card Color * (3 * f + 8) + 4 * Fintype.card Color + 1 +
          (2 * (Fintype.card Color * (3 * f + 1) + 4 * Fintype.card Color + 1) + 8) +
          5 * (4 * f + 14 * t + 13) + 15 := by
  classical
  set n := f + (f + 1) with hn
  let xBlk : Fin f → Fin n := Fin.castAdd (f + 1)
  let vBitBlk : Fin (f + 1) → Fin n := Fin.natAdd f
  let vBlk : Fin f → Fin n := fun i => vBitBlk (Fin.castAdd 1 i)
  let m1 : BoolCircuit n :=
    BoolCircuit.mapVar xBlk (designatedPrefixCircuitShifted t pos offsetBits K)
  let m2 : BoolCircuit n :=
    BoolCircuit.mapVar xBlk (designatedPrefixCircuitShifted t pos offsetBits (2 ^ t))
  let es : BoolCircuit n := BoolCircuit.mapVar vBitBlk (extractSomeCircuit code tag extractC)
  let en : BoolCircuit n := BoolCircuit.mapVar vBlk (extractNoneCircuit code tag)
  refine ⟨orGate (BoolCircuit.and m1 es)
      (orGate (BoolCircuit.and (BoolCircuit.and (BoolCircuit.not m1) m2) en)
        (BoolCircuit.and (BoolCircuit.not m1) (BoolCircuit.not m2))), ?_, ?_⟩
  · intro x value bit
    set w : Fin n → Bool := Fin.append (fieldBasisBitsEquiv basis x)
      (Fin.append (fieldBasisBitsEquiv basis value) (fun _ : Fin 1 => bit)) with hw
    have hxEval : w ∘ xBlk = fieldBasisBitsEquiv basis x := by
      funext i; simp [w, xBlk, Fin.append_left]
    have hvBitEval : w ∘ vBitBlk =
        Fin.append (fieldBasisBitsEquiv basis value) (fun _ : Fin 1 => bit) := by
      funext i; simp [w, vBitBlk, Fin.append_right]
    have hvEval : w ∘ vBlk = fieldBasisBitsEquiv basis value := by
      funext i; simp [w, vBlk, vBitBlk, Function.comp, Fin.append_right, Fin.append_left]
    have hm1 : m1.eval w = true ↔
        (∃ i' : Fin (2 ^ t), i'.1 < K ∧ (P.I i').1 = x) := by
      show
        (BoolCircuit.mapVar xBlk (designatedPrefixCircuitShifted t pos offsetBits K)).eval w =
          true ↔ _
      rw [BoolCircuit.eval_mapVar, hxEval, eval_designatedPrefixCircuitShifted, ← hI x K]
    have hm2 : m2.eval w = true ↔
        (∃ i' : Fin (2 ^ t), i'.1 < 2 ^ t ∧ (P.I i').1 = x) := by
      show
        (BoolCircuit.mapVar xBlk
          (designatedPrefixCircuitShifted t pos offsetBits (2 ^ t))).eval w = true ↔ _
      rw [BoolCircuit.eval_mapVar, hxEval, eval_designatedPrefixCircuitShifted, ← hI x (2 ^ t)]
    have hes : es.eval w = true ↔ P.extract value = some bit := by
      show (BoolCircuit.mapVar vBitBlk (extractSomeCircuit code tag extractC)).eval w = true ↔ _
      rw [BoolCircuit.eval_mapVar, hvBitEval, eval_extractSomeCircuit]
      simp only [blockOf, extraBit, Fin.append_left, Fin.append_right]
      exact (hextractSome value bit).symm
    have hen : en.eval w = true ↔ P.extract value = none := by
      show (BoolCircuit.mapVar vBlk (extractNoneCircuit code tag)).eval w = true ↔ _
      rw [BoolCircuit.eval_mapVar, hvEval, eval_extractNoneCircuit]
      exact (hextractNone value).symm
    show (orGate (BoolCircuit.and m1 es)
        (orGate (BoolCircuit.and (BoolCircuit.and (BoolCircuit.not m1) m2) en)
          (BoolCircuit.and (BoolCircuit.not m1) (BoolCircuit.not m2)))).eval w = true ↔ _
    rw [fullFieldInputCondition_iff, finK_reindex P hK x, fin2t_reindex P x, ← hm1, ← hm2, ← hes,
      ← hen]
    by_cases h1 : m1.eval w = true <;> by_cases h2 : m2.eval w = true <;>
      simp [eval_orGate, BoolCircuit.eval, h1, h2]
  · simp only [BoolCircuit.size, size_orGate]
    have h1 : m1.size ≤ 4 * f + 14 * t + 13 := by
      show
        (BoolCircuit.mapVar xBlk (designatedPrefixCircuitShifted t pos offsetBits K)).size ≤ _
      rw [BoolCircuit.size_mapVar]; exact size_designatedPrefixCircuitShifted t pos offsetBits K
    have h2 : m2.size ≤ 4 * f + 14 * t + 13 := by
      show
        (BoolCircuit.mapVar xBlk
          (designatedPrefixCircuitShifted t pos offsetBits (2 ^ t))).size ≤ _
      rw [BoolCircuit.size_mapVar]
      exact size_designatedPrefixCircuitShifted t pos offsetBits (2 ^ t)
    have h3 : es.size ≤ Fintype.card Color * (3 * f + 8) + 4 * Fintype.card Color + 1 := by
      show (BoolCircuit.mapVar vBitBlk (extractSomeCircuit code tag extractC)).size ≤ _
      rw [BoolCircuit.size_mapVar]; exact size_extractSomeCircuit code tag extractC
    have h4 : en.size ≤
        2 * (Fintype.card Color * (3 * f + 1) + 4 * Fintype.card Color + 1) + 8 := by
      show (BoolCircuit.mapVar vBlk (extractNoneCircuit code tag)).size ≤ _
      rw [BoolCircuit.size_mapVar]; exact size_extractNoneCircuit code tag
    omega

/-! ### Reading the designated bits directly does not work

`hI` reads the designated bits in the order `revIdx` and compares against a cyclically shifted
index. The direct reading, which compares `boolsToNat t (fun k => coord x (pos k))` against `m`, is
false for `uniInputEquiv`. The coordinate of `uniDirectionVector` at the designated position
`pos j = s + j.val + 4` is `reversedNatBits t i' j = natBits t (finRotate (2 ^ t) i') ⟨t - 1 -
j.val, _⟩`: the binary digits of `i'`, both bit-reversed and shifted by the `+1` of `finRotate`. The
direct reading would need `boolsToNat t (fun k => coord x (pos k)) < m ↔ i'.1 < m` for
`x = uniPoint i'` and every `m`, which forces `boolsToNat t (reversedNatBits t i' ·)` to equal
`i'.1` up to a fixed XOR mask (from the designated bits of `uniOffset`).
`reversedNatBits_boolsToNat_no_mask_id` checks by `decide` that no such mask exists already at
`t = 2`: bit reversal permutes bit positions and `finRotate` is a carry-propagating `+1`, and
neither is undone by an XOR mask. `uniInputEquiv_hI_false` derives that mask from the direct
reading, using only
`uniDirectionVector_coe`/`uniDirectionVector_injective`/`fieldBasisBitsEquiv_add` and the two
coordinate lemmas below, so the direct reading fails for every valid instantiation with `t = 2`. -/

/-- The output of `fieldBasisBitsEquiv` is `zmodTwoToBool` applied to the coordinate given by
`Module.Basis.repr`; compare `fieldBasisBitsEquiv_add`/`_zero`. -/
theorem fieldBasisBitsEquiv_eq_zmodTwoToBool_repr
    {F : Type} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (x : F) (j : Fin f) :
    fieldBasisBitsEquiv basis x j = PCP.BenSassonSudan.zmodTwoToBool (basis.repr x j) := by
  rw [fieldBasisBitsEquiv, ForMathlib.binaryBasisBitsEquiv_apply]
  have h : ∀ a : ZMod 2, finTwoEquiv ((ZMod.finEquiv 2).symm a) = PCP.BenSassonSudan.zmodTwoToBool a := by
    decide +kernel
  exact h _

/-- **The coefficient lemma**: for a polynomial of degree below the degree of the field, the
power-basis coordinate of its `AdjoinRoot.mk`-image is its coefficient. No reduction modulo `q`
occurs, so this is `Polynomial.aeval_eq_sum_range'` plus reading off a `Module.Basis.repr`
coordinate. -/
theorem fieldBasisBitsEquiv_mk_of_natDegree_lt
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (basis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, basis i = AdjoinRoot.root q ^ (i : ℕ))
    (p : Polynomial (ZMod 2)) (hp : p.natDegree < q.natDegree) (j : Fin q.natDegree) :
    fieldBasisBitsEquiv basis (AdjoinRoot.mk q p) j = PCP.BenSassonSudan.zmodTwoToBool (p.coeff j) := by
  rw [fieldBasisBitsEquiv_eq_zmodTwoToBool_repr]
  congr 1
  have hsum : AdjoinRoot.mk q p = ∑ i : Fin q.natDegree, p.coeff (i : ℕ) • basis i := by
    have h1 : AdjoinRoot.mk q p =
        ∑ i ∈ Finset.range q.natDegree, p.coeff i • (AdjoinRoot.root q) ^ i := by
      rw [← AdjoinRoot.aeval_eq p]
      exact Polynomial.aeval_eq_sum_range' hp _
    rw [h1, Finset.sum_range (fun i => p.coeff i • (AdjoinRoot.root q) ^ i)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hbasis i])
  have hrepr : basis.repr (AdjoinRoot.mk q p) =
      ∑ i : Fin q.natDegree, p.coeff (i : ℕ) • basis.repr (basis i) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
  simp only [Module.Basis.repr_self] at hrepr
  rw [hrepr, Finset.sum_apply', Finset.sum_eq_single j]
  · simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hij
    simp only [Finsupp.smul_apply, Finsupp.single_apply]
    simp [hij, hij.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **The core combinatorial obstruction**: no fixed Boolean mask turns `reversedNatBits`'s
bit-reversed, `finRotate`-shifted encoding into the identity on `Fin (2 ^ t)`, already at
`t = 2`. -/
theorem reversedNatBits_boolsToNat_no_mask_id :
    ¬ ∃ o : Fin 2 → Bool, ∀ i : Fin (2 ^ 2),
      boolsToNat 2 (fun k => xor (o k) (reversedNatBits 2 i k)) = i.val := by decide

/-- **The direct reading of the designated bits is false for `uniInputEquiv`**, at `t = 2`, for
every `q`/`S`/`s`/`fBasis`/`pos` satisfying the hypotheses. The proof derives `False` from the
conclusion alone. -/
theorem uniInputEquiv_hI_false
    {q S : Polynomial (ZMod 2)} {s : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (2 + 3) < q.natDegree)
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    (pos : Fin 2 → Fin q.natDegree) (hpos : ∀ j : Fin 2, (pos j : ℕ) = s + j.val + 4) :
    ¬ (∀ (x : AdjoinRoot q) (m : ℕ),
        (∃ i' : Fin (2 ^ 2), i'.1 < m ∧
            (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) = x) ↔
          (∀ j : Fin q.natDegree, j ∉ Set.range pos →
              fieldBasisBitsEquiv fBasis x j =
                fieldBasisBitsEquiv fBasis (uniOffset q S s 2 hq hqdeg) j) ∧
            boolsToNat 2 (fun k => fieldBasisBitsEquiv fBasis x (pos k)) < m) := by
  intro H
  have hfin1 : Module.Finite (ZMod 2) (AdjoinRoot q) := Module.Finite.of_basis fBasis
  have hfin2 : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  have : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  apply reversedNatBits_boolsToNat_no_mask_id
  set o : Fin 2 → Bool := fun k => fieldBasisBitsEquiv fBasis (uniOffset q S s 2 hq hqdeg) (pos k)
    with ho
  refine ⟨o, ?_⟩
  have hposInj : Function.Injective pos := by
    intro a b hab
    have h2 := congrArg (Fin.val) hab
    rw [hpos a, hpos b] at h2
    exact Fin.ext (by omega)
  have hrpd : ∀ j : Fin 2, rootPowerDirection q s (frameTailPosition 2 j) = fBasis (pos j) := by
    intro j
    rw [hbasis (pos j), hpos j]
    show AdjoinRoot.root q ^ (s + (frameTailPosition 2 j : ℕ) + 1) = _
    congr 1
    show s + (3 + j.val) + 1 = s + j.val + 4
    omega
  have hdirval : ∀ i' : Fin (2 ^ 2),
      (uniDirectionVector q s 2 hq hqdeg i' : AdjoinRoot q) =
        ∑ j : Fin 2, PCP.BenSassonSudan.boolCoefficient (reversedNatBits 2 i' j) • fBasis (pos j) := by
    intro i'
    rw [uniDirectionVector_coe]
    exact Finset.sum_congr rfl (fun j _ => by rw [hrpd j])
  have hdircoord : ∀ (i' : Fin (2 ^ 2)) (k : Fin 2),
      fieldBasisBitsEquiv fBasis ((uniDirectionVector q s 2 hq hqdeg i' : AdjoinRoot q)) (pos k) =
        reversedNatBits 2 i' k := by
    intro i' k
    rw [hdirval i']
    exact fieldBasisBitsEquiv_designatedSum_eq fBasis pos hposInj _ k
  have hdiroff : ∀ (i' : Fin (2 ^ 2)) (l : Fin q.natDegree), l ∉ Set.range pos →
      fieldBasisBitsEquiv fBasis ((uniDirectionVector q s 2 hq hqdeg i' : AdjoinRoot q)) l =
        false := by
    intro i' l hl
    rw [hdirval i']
    exact fieldBasisBitsEquiv_designatedSum_eq_of_not_mem fBasis pos _ l hl
  have hpoint : ∀ i' : Fin (2 ^ 2),
      (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) =
        uniOffset q S s 2 hq hqdeg + (uniDirectionVector q s 2 hq hqdeg i' : AdjoinRoot q) := by
    intro i'
    show uniPoint q S s 2 hq hqdeg i' = _
    rfl
  have hoffmatch : ∀ i' : Fin (2 ^ 2), ∀ j : Fin q.natDegree, j ∉ Set.range pos →
      fieldBasisBitsEquiv fBasis
          (uniOffset q S s 2 hq hqdeg + (uniDirectionVector q s 2 hq hqdeg i' : AdjoinRoot q)) j =
        fieldBasisBitsEquiv fBasis (uniOffset q S s 2 hq hqdeg) j := by
    intro i' j hj
    rw [fieldBasisBitsEquiv_add, hdiroff i' j hj]
    simp
  have hdesig : ∀ i0 : Fin (2 ^ 2), (fun k => fieldBasisBitsEquiv fBasis
        (uniOffset q S s 2 hq hqdeg + (uniDirectionVector q s 2 hq hqdeg i0 : AdjoinRoot q))
        (pos k)) = (fun k => xor (o k) (reversedNatBits 2 i0 k)) := by
    intro i0
    funext k
    rw [fieldBasisBitsEquiv_add, hdircoord i0 k]
  have huniPointInj : Function.Injective (fun i' : Fin (2 ^ 2) => uniPoint q S s 2 hq hqdeg i') := by
    intro a b hab
    apply uniDirectionVector_injective hq hqdeg
    apply Subtype.ext
    have heqp : uniOffset q S s 2 hq hqdeg + (uniDirectionVector q s 2 hq hqdeg a : AdjoinRoot q) =
        uniOffset q S s 2 hq hqdeg + (uniDirectionVector q s 2 hq hqdeg b : AdjoinRoot q) := hab
    exact add_left_cancel heqp
  intro i0
  show boolsToNat 2 (fun k => xor (o k) (reversedNatBits 2 i0 k)) = i0.1
  have hle : boolsToNat 2 (fun k => xor (o k) (reversedNatBits 2 i0 k)) ≤ i0.1 := by
    have hlhs : ∃ i' : Fin (2 ^ 2), i'.1 < i0.1 + 1 ∧
        (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) =
          uniPoint q S s 2 hq hqdeg i0 := ⟨i0, by omega, hpoint i0⟩
    have hr := ((H (uniPoint q S s 2 hq hqdeg i0) (i0.1 + 1)).mp hlhs).2
    rw [show (fun k => fieldBasisBitsEquiv fBasis (uniPoint q S s 2 hq hqdeg i0) (pos k)) =
      (fun k => xor (o k) (reversedNatBits 2 i0 k)) from hdesig i0] at hr
    omega
  have hge : i0.1 ≤ boolsToNat 2 (fun k => xor (o k) (reversedNatBits 2 i0 k)) := by
    by_contra hlt
    push Not at hlt
    have hlhsfalse : ¬ ∃ i' : Fin (2 ^ 2), i'.1 < i0.1 ∧
        (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) =
          uniPoint q S s 2 hq hqdeg i0 := by
      rintro ⟨i', hi'lt, hi'⟩
      have heqp : uniPoint q S s 2 hq hqdeg i' = uniPoint q S s 2 hq hqdeg i0 := hi'
      have := huniPointInj heqp
      omega
    have hrhsfalse := (H (uniPoint q S s 2 hq hqdeg i0) i0.1).not.mp hlhsfalse
    apply hrhsfalse
    refine ⟨fun j hj => hoffmatch i0 j hj, ?_⟩
    rw [show (fun k => fieldBasisBitsEquiv fBasis (uniPoint q S s 2 hq hqdeg i0) (pos k)) =
      (fun k => xor (o k) (reversedNatBits 2 i0 k)) from hdesig i0]
    omega
  omega

/-! ### `hI` for `uniInputEquiv`

The designated bits of `uniInputEquiv` are `reversedNatBits`, a **bijection**
`Fin (2 ^ t) ≃ (Fin t → Bool)` (`reversedNatBits_injective`/`_surjective`). Read in the order the
`revIdx`-composed comparator uses, they reconstruct
`(finRotate (2 ^ t) i').val = (i'.val + 1) % 2 ^ t`, the "off by one, with wraparound" shape that
`designatedPrefixCircuitShifted` and `hI` are built around. The extra fact needed is that the
designated bits of `uniOffset` are `false`, so the mask `o` of the argument above is zero:
`uniOffset := uniVertex 0 + direction 0`, and the designated coefficient of `uniVertex 0`, read off
the underlying `quotientRepresentative` polynomial (no reduction modulo `q` occurs, by `hqdeg`), is
`reversedNatBits t 0 k`, the same value `direction 0` contributes, so the two cancel in
characteristic 2. -/

theorem zmodTwoToBool_boolCoefficient (b : Bool) :
    PCP.BenSassonSudan.zmodTwoToBool (PCP.BenSassonSudan.boolCoefficient b) = b := by
  cases b <;> simp [PCP.BenSassonSudan.zmodTwoToBool, PCP.BenSassonSudan.boolCoefficient]

/-- `frameInputBits`'s tail slot at `frameTailPosition t j` is exactly `reversedNatBits t i j` —
the three fixed frame markers (`false`/`true`/`false`) precede the `t` varying tail bits. -/
theorem frameInputBits_frameTailPosition (t : ℕ) (i : Fin (2 ^ t)) (j : Fin t) :
    frameInputBits t i (frameTailPosition t j) = reversedNatBits t i j := by
  have heq : frameTailPosition t j = Fin.succ (Fin.succ (Fin.succ j)) := by
    apply Fin.ext
    show 3 + j.val = _
    simp only [Fin.val_succ]
    omega
  rw [heq]
  simp [frameInputBits, Fin.cons_succ]

/-- **The designated coordinates of the direction vector**: the `pos`-designated bits of
`uniDirectionVector i'` are `reversedNatBits t i'`, for every `t`. -/
theorem fieldBasisBitsEquiv_uniDirectionVector_designated
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    (pos : Fin t → Fin q.natDegree) (hpos : ∀ j : Fin t, (pos j : ℕ) = s + j.val + 4)
    (i' : Fin (2 ^ t)) (k : Fin t) :
    fieldBasisBitsEquiv fBasis ((uniDirectionVector q s t hq hqdeg i' : AdjoinRoot q)) (pos k) =
      reversedNatBits t i' k := by
  have hposInj : Function.Injective pos := by
    intro a b hab
    have h2 := congrArg (Fin.val) hab
    rw [hpos a, hpos b] at h2
    exact Fin.ext (by omega)
  have hrpd : ∀ j : Fin t, rootPowerDirection q s (frameTailPosition t j) = fBasis (pos j) := by
    intro j
    rw [hbasis (pos j), hpos j]
    show AdjoinRoot.root q ^ (s + (frameTailPosition t j : ℕ) + 1) = _
    congr 1
    show s + (3 + j.val) + 1 = s + j.val + 4
    omega
  rw [uniDirectionVector_coe, Finset.sum_congr rfl (fun j _ => by rw [hrpd j])]
  exact fieldBasisBitsEquiv_designatedSum_eq fBasis pos hposInj _ k

/-- **The direction vector vanishes off the designated positions**, for every `t`. -/
theorem fieldBasisBitsEquiv_uniDirectionVector_not_designated
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    (pos : Fin t → Fin q.natDegree) (hpos : ∀ j : Fin t, (pos j : ℕ) = s + j.val + 4)
    (i' : Fin (2 ^ t)) (l : Fin q.natDegree) (hl : l ∉ Set.range pos) :
    fieldBasisBitsEquiv fBasis ((uniDirectionVector q s t hq hqdeg i' : AdjoinRoot q)) l = false := by
  have hrpd : ∀ j : Fin t, rootPowerDirection q s (frameTailPosition t j) = fBasis (pos j) := by
    intro j
    rw [hbasis (pos j), hpos j]
    show AdjoinRoot.root q ^ (s + (frameTailPosition t j : ℕ) + 1) = _
    congr 1
    show s + (3 + j.val) + 1 = s + j.val + 4
    omega
  rw [uniDirectionVector_coe, Finset.sum_congr rfl (fun j _ => by rw [hrpd j])]
  exact fieldBasisBitsEquiv_designatedSum_eq_of_not_mem fBasis pos _ l hl

/-- **`uniVertex 0`'s own designated-position coefficient**: the underlying `quotientRepresentative`
polynomial has degree below `q.natDegree` (by `hqdeg`), so `AdjoinRoot.mk` performs no reduction and
the basis coordinate is read directly off the polynomial's own coefficient
(`quotientRepresentative_coeff_high`), which is exactly `frameInputBits`'s tail bit, i.e.
`reversedNatBits t 0 j`. -/
theorem uniVertex_zero_designated_bit
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hqdeg : s + (t + 3) < q.natDegree)
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    (pos : Fin t → Fin q.natDegree) (hpos : ∀ j : Fin t, (pos j : ℕ) = s + j.val + 4)
    (j : Fin t) :
    fieldBasisBitsEquiv fBasis (uniVertex q S s t (⟨0, by positivity⟩ : Fin (2 ^ t))) (pos j) =
      reversedNatBits t (⟨0, by positivity⟩ : Fin (2 ^ t)) j := by
  have hdeg :
      (quotientRepresentative (s := s) S
          (frameInputBits t (⟨0, by positivity⟩ : Fin (2 ^ t))) 0).natDegree < q.natDegree :=
    lt_of_le_of_lt
      (quotientRepresentative_natDegree_le hS hSdeg hs
        (frameInputBits t (⟨0, by positivity⟩ : Fin (2 ^ t))) 0) hqdeg
  have hval : (pos j : ℕ) = (frameTailPosition t j : ℕ) + 1 + s := by
    rw [hpos j]
    show _ = (3 + j.val) + 1 + s
    omega
  have hbridge := fieldBasisBitsEquiv_mk_of_natDegree_lt fBasis hbasis _ hdeg (pos j)
  unfold uniVertex deBruijnFieldEmbedding
  rw [hbridge, hval,
    quotientRepresentative_coeff_high hS hSdeg hs
      (frameInputBits t (⟨0, by positivity⟩ : Fin (2 ^ t))) 0 (frameTailPosition t j),
    frameInputBits_frameTailPosition]
  exact zmodTwoToBool_boolCoefficient _

/-- **The designated bits of `uniOffset` are all `false`**: `uniOffset := uniVertex 0 +
direction 0`, and both summands contribute the same value (`reversedNatBits t 0 j`) at each
designated position, which cancels in characteristic 2. -/
theorem uniOffset_designated_bit_eq_false
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    (pos : Fin t → Fin q.natDegree) (hpos : ∀ j : Fin t, (pos j : ℕ) = s + j.val + 4)
    (j : Fin t) :
    fieldBasisBitsEquiv fBasis (uniOffset q S s t hq hqdeg) (pos j) = false := by
  have hfin1 : Module.Finite (ZMod 2) (AdjoinRoot q) := Module.Finite.of_basis fBasis
  have hfin2 : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  have : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  have hv := uniVertex_zero_designated_bit hS hSdeg hs hqdeg fBasis hbasis pos hpos j
  have hd := fieldBasisBitsEquiv_uniDirectionVector_designated hq hqdeg fBasis hbasis pos hpos
    (⟨0, by positivity⟩ : Fin (2 ^ t)) j
  unfold uniOffset
  rw [fieldBasisBitsEquiv_add, hv, hd]
  simp

/-- **The value of `finRotate`**, in both the case without wraparound (`finRotate_used`) and the
boundary case: `finRotate n` on `Fin n` is cyclic `+1 mod n`. -/
theorem finRotate_val_two_pow (t : ℕ) (i : Fin (2 ^ t)) :
    (finRotate (2 ^ t) i : ℕ) = (i.val + 1) % 2 ^ t := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin (2 ^ t)).val = 1 % 2 ^ t := rfl
  rw [h1, Nat.add_mod_mod]

/-- **The `revIdx`-composed read of `reversedNatBits` gives the standard-order bits of
`finRotate`**: this undoes the bit reversal, turning the MSB-first designated read into the
LSB-first digits of `(finRotate (2 ^ t) i').val`. -/
theorem reversedNatBits_revIdx (t : ℕ) (i' : Fin (2 ^ t)) (k : Fin t) :
    reversedNatBits t i' (revIdx t k) = (finRotate (2 ^ t) i').val.testBit k.val := by
  simp only [reversedNatBits, natBits, revIdx_val]
  congr 1
  have hk := k.isLt
  omega

/-- **`hI` holds for `uniInputEquiv`.** The designated bits are read in the order
`designatedPrefixCircuitShifted` uses (`revIdx`-composed) and compared against the
`finRotate`-shifted value `(i'.val + 1) % 2 ^ t`, which accounts for the bit reversal and the
cyclic-successor shift (compare `uniInputEquiv_hI_false`). -/
theorem uniInputEquiv_satisfies_hI
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    (pos : Fin t → Fin q.natDegree) (hpos : ∀ j : Fin t, (pos j : ℕ) = s + j.val + 4) :
    ∀ (x : AdjoinRoot q) (m : ℕ),
      (∃ i' : Fin (2 ^ t), i'.1 < m ∧
          (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) = x) ↔
        (∀ j : Fin q.natDegree, j ∉ Set.range pos →
            fieldBasisBitsEquiv fBasis x j =
              fieldBasisBitsEquiv fBasis (uniOffset q S s t hq hqdeg) j) ∧
          ((boolsToNat t (fun k => fieldBasisBitsEquiv fBasis x (pos (revIdx t k))) ≠ 0 ∧
              boolsToNat t (fun k => fieldBasisBitsEquiv fBasis x (pos (revIdx t k))) ≤ m) ∨
            (boolsToNat t (fun k => fieldBasisBitsEquiv fBasis x (pos (revIdx t k))) = 0 ∧
              2 ^ t ≤ m)) := by
  intro x m
  have hfin1 : Module.Finite (ZMod 2) (AdjoinRoot q) := Module.Finite.of_basis fBasis
  have hfin2 : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  have : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  have hpoint : ∀ i' : Fin (2 ^ t),
      (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) =
        uniOffset q S s t hq hqdeg + (uniDirectionVector q s t hq hqdeg i' : AdjoinRoot q) := by
    intro i'; show uniPoint q S s t hq hqdeg i' = _; rfl
  have huniPointInj : Function.Injective (fun i' : Fin (2 ^ t) => uniPoint q S s t hq hqdeg i') := by
    intro a b hab
    apply uniDirectionVector_injective hq hqdeg
    apply Subtype.ext
    have heqp : uniOffset q S s t hq hqdeg + (uniDirectionVector q s t hq hqdeg a : AdjoinRoot q) =
        uniOffset q S s t hq hqdeg + (uniDirectionVector q s t hq hqdeg b : AdjoinRoot q) := hab
    exact add_left_cancel heqp
  have hoffZero := uniOffset_designated_bit_eq_false hS hSdeg hs hq hqdeg fBasis hbasis pos hpos
  have hoffmatch : ∀ i' : Fin (2 ^ t), ∀ j : Fin q.natDegree, j ∉ Set.range pos →
      fieldBasisBitsEquiv fBasis (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) j =
        fieldBasisBitsEquiv fBasis (uniOffset q S s t hq hqdeg) j := by
    intro i' j hj
    rw [hpoint i', fieldBasisBitsEquiv_add,
      fieldBasisBitsEquiv_uniDirectionVector_not_designated hq hqdeg fBasis hbasis pos hpos i' j hj]
    simp
  have hdig' : ∀ i' : Fin (2 ^ t), ∀ k : Fin t,
      fieldBasisBitsEquiv fBasis (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q)
          (pos k) = reversedNatBits t i' k := by
    intro i' k
    rw [hpoint i', fieldBasisBitsEquiv_add,
      fieldBasisBitsEquiv_uniDirectionVector_designated hq hqdeg fBasis hbasis pos hpos i' k,
      hoffZero k]
    simp
  have hval : ∀ i' : Fin (2 ^ t),
      boolsToNat t (fun k =>
          fieldBasisBitsEquiv fBasis
            (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) (pos (revIdx t k))) =
        (i'.val + 1) % 2 ^ t := by
    intro i'
    rw [show (fun k => fieldBasisBitsEquiv fBasis
          (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) (pos (revIdx t k))) =
        (fun k => (finRotate (2 ^ t) i').val.testBit k.val) from
      funext (fun k => by rw [hdig' i' (revIdx t k), reversedNatBits_revIdx]),
      boolsToNat_testBit_eq_of_lt t _ (finRotate (2 ^ t) i').isLt,
      finRotate_val_two_pow]
  constructor
  · rintro ⟨i', hi'lt, hi'⟩
    subst hi'
    refine ⟨fun j hj => hoffmatch i' j hj, ?_⟩
    rw [hval i']
    have hb := i'.isLt
    by_cases hwrap : i'.val + 1 = 2 ^ t
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hwrap]; exact Nat.mod_self _
      · omega
    · have hlt : i'.val + 1 < 2 ^ t := by omega
      rw [Nat.mod_eq_of_lt hlt]
      refine Or.inl ⟨?_, ?_⟩ <;> omega
  · rintro ⟨hnondesig, hdisj⟩
    obtain ⟨i', hi'⟩ := reversedNatBits_surjective t (fun k => fieldBasisBitsEquiv fBasis x (pos k))
    have hxeq : (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) = x := by
      have hall : ∀ l : Fin q.natDegree,
          fieldBasisBitsEquiv fBasis
              (uniInputEquiv (S := S) (q := q) hq hqdeg i' : AdjoinRoot q) l =
            fieldBasisBitsEquiv fBasis x l := by
        intro l
        by_cases hl : l ∈ Set.range pos
        · obtain ⟨k, hk⟩ := hl
          rw [← hk, hdig' i' k, ← congrFun hi' k]
        · rw [hoffmatch i' l hl, ← hnondesig l hl]
      have := (fieldBasisBitsEquiv fBasis).injective (funext hall)
      exact this
    refine ⟨i', ?_, hxeq⟩
    have hvv : boolsToNat t (fun k =>
        fieldBasisBitsEquiv fBasis x (pos (revIdx t k))) = (i'.val + 1) % 2 ^ t := by
      rw [← hxeq]; exact hval i'
    rw [hvv] at hdisj
    have hb := i'.isLt
    rcases hdisj with ⟨hne, hle⟩ | ⟨he, hge⟩
    · have hnotwrap : i'.val + 1 ≠ 2 ^ t := by
        intro hc; rw [hc, Nat.mod_self] at hne; exact hne rfl
      have hlt2 : i'.val + 1 < 2 ^ t := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hle
      omega
    · omega

/-- **The `extract` hypotheses hold for the concrete CSP.** Built from the two parts of
`ProperWitness.exists_at_witness (l47Coloring Mach) t`: the `Accepts'` characterization, composed
with `accepts_iff_l47Accepts`/`l47Accepts_iff_accepts'` to reach `Mach.Accepts` (this ties the CSP
to the machine, so the statement is not satisfied by an unrelated witness), and the
characterization of `extract` (module `PCP.BGHSV05.CSP.Universality`, via the lemmas
`fieldBasisBitsEquiv_hOfBits_designated`/`_of_not_mem`/`mem_lowPowerSubmodule_of_...` and a subtype
`Color := {p : L47Color Q × Bool // …}` excluding the pairs that are normal but have
`P.extract = none`, which `code` alone cannot exclude). The `extract` conjunct of
`exists_at_witness` is stated over `R.𝔽` itself, not over `AdjoinRoot q` cast along
`R.𝔽 = AdjoinRoot q`, so it is used here unchanged. -/
theorem l47Extract_satisfies_hextract {Q : Type} (Mach : BHMachine Q) [Fintype Q] (t : ℕ) :
    ∃ (d f : ℕ) (R : UniAlgCSP t d) (_ : Algebra (ZMod 2) R.𝔽)
      (basis : Module.Basis (Fin f) (ZMod 2) R.𝔽) (Color : Type) (_ : Fintype Color)
      (code : Color → Fin f → Bool) (tag : Fin f) (extractC : Color → Option Bool),
      (∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t), Mach.Accepts K y t ↔ R.Accepts' K hK.le y) ∧
      (∀ (value : R.𝔽) (bit : Bool), R.extract value = some bit ↔
          ∃ c : Color, (∀ i, fieldBasisBitsEquiv basis value i = code c i) ∧
            fieldBasisBitsEquiv basis value tag = false ∧ extractC c = some bit) ∧
        (∀ value : R.𝔽, R.extract value = none ↔
            (¬ ∃ c : Color, ∀ i, fieldBasisBitsEquiv basis value i = code c i) ∨
              ((∃ c : Color, ∀ i, fieldBasisBitsEquiv basis value i = code c i) ∧
                fieldBasisBitsEquiv basis value tag = true)) := by
  obtain ⟨R, q, _hFeq, _hC, _hbitsCarrier, _tag0, _hOfBitsF, _embed, _H, _hBasis,
    _h1, _h2, _h3, h4, _h5, _h6, h7⟩ := ProperWitness.exists_at_witness (l47Coloring Mach) t
  obtain ⟨algInst, basis, Color, hColorFin, code, tag', extractC,
    hSomeIff, hNoneIff⟩ := h7.2.2.2
  refine ⟨18, q.natDegree, R, algInst, basis, Color, hColorFin, code, tag', extractC, ?_,
    hSomeIff, hNoneIff⟩
  intro K y hK
  exact ((accepts_iff_l47Accepts Mach t K y hK).trans
    (l47Accepts_iff_accepts' Mach t K y)).trans (h4 K y hK)

end
end
end PCP.BGHSV05
