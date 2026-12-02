import PCP.BGHSV05.FieldCircuit.Polynomial
import PCP.BGHSV05.FieldCSP.AcceptNonempty
import PCP.BGHSV05.PhysicalCircuit.LowDegree
import PCP.BGHSV05.Circuit.SharedPresentation
import PCP.BGHSV05.FieldCircuit.TailEquation

/-!
# Field-arithmetic decision circuits for the §6.2 local predicate

`PCP.BGHSV05.exists_theorem26_basicVerifierData` (the Theorem 2.6 construction of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*) needs, for
the composed level-`0` verifier `V`,
`CircuitPresentedWithin (decisionBudget cIn) (X × Rand) queryCount (Short.compositionInnerLang V)`,
where `decisionBudget c K = c * K * logFactor K ^ 4`: the local predicate of `V` must be decided by
circuits of size quasi-linear in the input length.

Presenting the local predicate of `V` by one truth table over all bits read by the check (as a
`BoundedArityLocalPredicate`) forces an arity `k` that grows with the NTIME instance size `m`,
because the binary-lifted answer width `a = Module.finrank P.𝔹 P.𝔽` is not an absolute constant,
and costs `2^k` gates, which no constant `cIn` absorbs. This file instead builds circuits from
GF(2^f)-arithmetic gates (`f` the binary dimension of the field), in the style of the low-degree
test circuits of `PCP.BGHSV05.PhysicalCircuit.LowDegree`.

## The predicate in field terms

The local predicate is `PCP.BGHSV05.FieldCSP.fieldCSPAcceptLocal`, read at
`fieldCSPQueryCount 65 66 18 = 153` mixed query answers (Boolean or field-symbol). It has three
conjuncts:

1. `fieldChildAccept (…) (acceptA (randA r))`: decode `qA = 65` field-valued answers and pass them
   to `acceptA`, the `accept` predicate of a Reed–Solomon PCPP (RS-PCPP) sub-verifier.
2. The same shape for `acceptB`, with `qB = 66`.
3. **The tail equation**: decode `a₀, b₀ : P.𝔽`, `a : Fin d → P.𝔽` (`d = 18`) and
   `inputValue : P.𝔽` from six more fixed query positions, then check
   `b₀ = MvPolynomial.eval (Fin.cons (sampleValue r) a) P.C.poly` and, separately,
   `fullFieldInputCondition P hK x inputValue bit` for a `bit` decoded from the one Boolean query.

Every query index is fixed in advance (`qA, qB, d` are numerals). The exponential cost of a
truth table comes from treating each `answerBits`-wide field-symbol block as `answerBits`
independent Boolean inputs. Decoding the block instead costs `answerBits` wires and no gates, and
field arithmetic on the decoded value costs `poly(answerBits)` gates rather than `2^answerBits`.

## The circuits each conjunct needs

* **Decoding one field symbol costs no gates.** `PCP.BGHSV05.FieldCSP.decodeMixedFieldAnswer` is
  `Sum.inr bits ↦ fieldSymbolDecode (Fin.ofBits bits)`; extracting one `answerBits`-wide block
  from a larger word is a `wireCircuit` (size `0`), as in `fieldVariableWireCircuit`.
* **The tail equation** is bounded field arithmetic when `P.C.poly` has bounded total degree:
  `P.C : AlgCircuit 𝔽 (d+1)` is a fixed `(d+1)`-ary polynomial, and `mvPolynomialSharedCircuit` /
  `mvPolynomialSharedCircuit_size_le` evaluate it with `O((D+1)^(d+1))` field operations for a
  total-degree bound `D`. The `UniAlgCSP` structure does not record the paper's "poly(t)-size,
  degree ≤ 2^{f-10}" bound on `C_t`, and the degree of the constructed CSP is not an absolute
  constant; `PCP.BGHSV05.FieldCircuit.AlgCircuitEval` evaluates `P.C` gate by gate instead.
  Comparing the result with the claimed `b₀` uses the equality circuit built below.
* **The `acceptA`/`acceptB` conjuncts** reduce to the `accept` predicates of the RS-PCPP verifiers.
  For the verifiers used in the construction
  (`PCP.BGHSV05.UniAlgCSP.field_vanishingVerifier_of_pos`, `RSPCPP.vanishingSeedPCPPVerifier`):
  - the composition-level check `vanishingAccept`/`vanishingSeedAccept` is
    `V.accept … ∧ a (inputCheckSlot) = (vanishingPolynomial H).eval r.2 * a (quotientCheckSlot)`:
    one multiplication by a fixed public constant and one field-equality test;
  - the recursive row/column dispatch `structuredRecursiveAccept` is an `if` between two
    sub-verifiers' `accept`s and adds no arithmetic;
  - the base case `rsBaseAccept` (padded to `64` queries by `rsBaseAccept64`) is
    `rsBaseWord S answers ∈ reedSolomonCode S d`, i.e. `∃ P, DegreeLessThan d P ∧ w =
    evaluationTable S P`: Reed–Solomon membership of a window of at most 64 points. This is a
    low-degree test of the same shape as `lowDegreeLineAccepts`, which the circuits of
    `PCP.BGHSV05.PhysicalCircuit` decide (compare `structuredLineSharedDecisionCircuit`), adapted
    to the domain `S` and degree `d` of RS-PCPP. No circuit for it is built here.
* **`inputCondition`** reduces to `P.extract`: `fullFieldInputCondition` branches on
  `P.extract value : Option Bool`, and `UniAlgCSP.extract` carries no circuit-size bound in this
  generality. For the CSP constructed in the proof (`PCP.BGHSV05.CSP.GuardedCarrier`) the extraction
  map of the guarded colouring `InputGuarded.coloring` is the second projection
  `P.Color × Option Bool → Option Bool`, a coordinate projection.
* After the binary lift (`binaryPCPPVerifier_of_mixed`), the bits of each field symbol are further
  encoded by a Spielman code (`spielmanECCFamily.encode`); its encoding and decoding need circuits
  as well (compare `SharedBinaryEncoderCircuit`).

## Primitives

Used from other modules:
* `PCP.BGHSV05.fieldMulSharedCircuit`/`_eval`/`_size_le`: binary-basis field multiplication, of
  size `f*f + f*(f*f)`, cubic in `f`.
* `PCP.BGHSV05.mvPolynomialSharedCircuit`/`_eval`/`_size_le` and
  `fieldTermSumListCircuitCost_mvPolynomial_le`: a circuit evaluating a fixed `MvPolynomial`
  through its list of monomials, of size `f + (D+1)^arity * fieldPolynomialTermCostBound f D` for a
  total-degree bound `D`.
* `PCP.BGHSV05.fieldConstantSharedCircuit`, `fieldAddConstMulSharedCircuit`: fixed-coefficient
  linear updates, as needed for multiplication by a fixed public constant.
* `PCP.BGHSV05.andDecisionFamilySharedCircuit`/`_eval_eq_true_iff`/`_size_le`: the AND of a family
  of one-bit decision circuits.
* `PCP.BGHSV05.exists_circuitPresentation_of_sharedCircuit`: from a uniformly bounded family of
  `SharedBinaryEncoderCircuit K 1` indexed by the explicit input to a `CircuitPresentation X K _ L`,
  hence to `CircuitPresentedWithin`.
* `PCP.BGHSV04.fieldSymbolDecode_total_of_card_eq`: when `Fintype.card F = 2 ^ answerBits`
  exactly, every raw symbol decodes, so no range check is needed.

Built here:
* a word-equality circuit: `bitEqSharedCircuit`, `wordEqSharedCircuit` (size `≤ 3f+1`), and its
  field-encoded form `wordEqSharedCircuit_encode_iff`;
* the tail-equation circuit `fieldConstraintTailEquationSharedCircuit`, combining
  `mvPolynomialSharedCircuit` with the equality test, with correctness and a size bound;
* the same circuit `fieldConstraintTailEquationSharedCircuitQL` built on the quasi-linear
  multiplier, with correctness and a size bound quasi-linear in `f`.

## Encodings

Every circuit here operates on the **basis-coordinate encoding** `fieldBasisBitsEquiv basis : F ≃
(Fin f → Bool)` for a fixed `Module.Basis (Fin f) (ZMod 2) F`. The encoding that
`fieldCSPWitness`/`encodeFieldAnswer` use is `fieldSymbolEncode`/`fieldSymbolDecode`, built from
`Fintype.equivFin F`, a classical enumeration with no relation to the linear structure of `F` (it
need not send `x + y` to the bit-XOR of the images of `x` and `y`). Applying these circuits to the
§6.1 query answers therefore needs a relation between the two encodings: either `Fintype.equivFin`
agrees with some `fieldBasisBitsEquiv basis` up to a fixed permutation of output coordinates (then
the conversion is a `wireCircuit`), or a conversion circuit between them. This file proves
neither. The conversion circuit is `symbolToBasisConversionCircuit`
(`PCP.BGHSV05.FieldCircuit.CSPDecision`), together with a zero-gate conversion for the
explicit-equivalence encoding `fieldSymbolEncodeWith`.

## The size bound

`decisionBudget cIn K = cIn * K * logFactor K ^ 4` allows only a polylogarithmic factor over the
linear bound `cIn * K`. After the binary lift the implicit-input length `K` is `Θ(#checks · f)`,
and `f = Module.finrank P.𝔹 P.𝔽` grows with the NTIME instance size `m`. A per-check gate cost of
`poly(f)` of degree `≥ 2`, such as the `f² + f³` bound of `fieldMulSharedCircuit`, totals `Θ(f³)`
against an allowance of `Θ(f) · logFactor(Θ(f))^4`, so it needs `cIn ≳ f² / log(f)^4 → ∞`. The
schoolbook multiplier (`f²` AND gates plus a dense linear-map reduction of cost
`outputs * inputs = f * f² = f³` by the generic bound of `xorHomSharedCircuit`) is therefore too
large, and quasi-linear (`Õ(f)`) field multiplication is needed.
`PCP.BGHSV05.FieldCircuit.TailEquation` supplies it, and the last section of this file uses it.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

noncomputable section

/-! ## A linear-size word-equality circuit

Built from `xorGateSharedCircuit`/`notGateSharedCircuit` and the AND-reduction
`andDecisionFamilySharedCircuit`. -/

/-- One bit-equality check between position `i` of the left half and position `i` of the right
half of an `f + f`-wide word: `wireCircuit` selects the pair, `xorGateSharedCircuit` computes their
difference, `notGateSharedCircuit` negates it. The wiring is that of `fieldMulPairSharedCircuit`,
with `xor` followed by `not` in place of `and`. -/
noncomputable def bitEqSharedCircuit (f : ℕ) (i : Fin f) :
    SharedBinaryEncoderCircuit (f + f) 1 :=
  compose
    (wireCircuit (fun b : Fin 2 =>
      Fin.cases (Fin.castAdd f i) (fun _ => Fin.natAdd f i) b))
    (compose xorGateSharedCircuit notGateSharedCircuit)

theorem bitEqSharedCircuit_eval (f : ℕ) (i : Fin f) (x : Fin (f + f) → Bool) :
    (bitEqSharedCircuit f i).evalOutputs x =
      fun _ => !(x (Fin.castAdd f i) ^^ x (Fin.natAdd f i)) := by
  rw [bitEqSharedCircuit, compose_evalOutputs, wireCircuit_evalOutputs, compose_evalOutputs,
    xorGateSharedCircuit_eval, notGateSharedCircuit_eval]
  rfl

theorem bitEqSharedCircuit_size (f : ℕ) (i : Fin f) :
    (bitEqSharedCircuit f i).size = 2 := by
  simp [bitEqSharedCircuit, compose_size, wireCircuit_size, xorGateSharedCircuit_size,
    notGateSharedCircuit_size]

/-- The `f + f`-wide word-equality circuit: AND-reduce `bitEqSharedCircuit` over all `f`
coordinate pairs. -/
noncomputable def wordEqSharedCircuit (f : ℕ) : SharedBinaryEncoderCircuit (f + f) 1 :=
  andDecisionFamilySharedCircuit (fun i : Fin f => bitEqSharedCircuit f i)

theorem wordEqSharedCircuit_eval (f : ℕ) (x : Fin (f + f) → Bool) :
    (wordEqSharedCircuit f).evalOutputs x 0 = true ↔
      ∀ i : Fin f, x (Fin.castAdd f i) = x (Fin.natAdd f i) := by
  rw [wordEqSharedCircuit, andDecisionFamilySharedCircuit_eval_eq_true_iff]
  constructor
  · intro h i
    have hi := h i
    rw [bitEqSharedCircuit_eval] at hi
    simpa using hi
  · intro h i
    rw [bitEqSharedCircuit_eval]
    simpa using h i

/-- The word-equality circuit has at most `3f + 1` gates, linear in `f`, against the cubic cost of
`fieldMulSharedCircuit`. -/
theorem wordEqSharedCircuit_size_le (f : ℕ) :
    (wordEqSharedCircuit f).size ≤ 3 * f + 1 := by
  rw [wordEqSharedCircuit]
  have h := andDecisionFamilySharedCircuit_size_le (fun i : Fin f => bitEqSharedCircuit f i)
    (B := 2) (fun i => le_of_eq (bitEqSharedCircuit_size f i))
  omega

/-- The field-encoded form of word-equality: two `fieldBasisBitsEquiv`-encoded field elements
compare equal (as words) exactly when they are equal (as field elements). -/
theorem wordEqSharedCircuit_encode_iff
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (x y : F) :
    (wordEqSharedCircuit f).evalOutputs
        (Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis y)) 0 = true ↔
      x = y := by
  rw [wordEqSharedCircuit_eval]
  constructor
  · intro h
    apply (fieldBasisBitsEquiv basis).injective
    funext i
    have hi := h i
    rwa [Fin.append_left, Fin.append_right] at hi
  · rintro rfl
    intro i
    rw [Fin.append_left, Fin.append_right]

/-! ## The tail-equation circuit

The third conjunct of `FieldCSP.fieldCSPAcceptLocal`, restricted to its field-arithmetic content:
given the `d+1` field-element blocks `Fin.cons (sampleValue r) a` laid out consecutively, plus one
more field-element block for the claimed value, decide whether the claimed value equals the fixed
polynomial `p` (`P.C.poly` in the application) evaluated at those `d+1` coordinates.

This operates on the `fieldBasisBitsEquiv basis` encoding, as `PCP.BGHSV05.FieldCircuit.Polynomial`
does; relating it to the `fieldSymbolEncode`-based encoding that `fieldCSPWitness` uses is the
question discussed under "Encodings" in the module docstring. -/

/-- The tail-equation circuit: `(d+1)*f` input wires for the evaluation point, `f` more for the
claimed value, one output bit. -/
noncomputable def fieldConstraintTailEquationSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f d : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : MvPolynomial (Fin (d + 1)) F) :
    SharedBinaryEncoderCircuit ((d + 1) * f + f) 1 :=
  compose
    (parallel
      (compose (wireCircuit (Fin.castAdd f)) (mvPolynomialSharedCircuit basis p))
      (wireCircuit (Fin.natAdd ((d + 1) * f))))
    (wordEqSharedCircuit f)

/-- **Correctness**: the circuit accepts the flattened `(argument, claimed value)` word exactly
when the claimed value is `p`'s evaluation at the argument. -/
theorem fieldConstraintTailEquationSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f d : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : MvPolynomial (Fin (d + 1)) F)
    (x : Fin (d + 1) → F) (val : F) :
    (fieldConstraintTailEquationSharedCircuit basis p).evalOutputs
        (Fin.append
          (fun q : Fin ((d + 1) * f) =>
            fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)
          (fieldBasisBitsEquiv basis val)) 0 = true ↔
      val = MvPolynomial.eval x p := by
  rw [fieldConstraintTailEquationSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
    compose_evalOutputs, wireCircuit_evalOutputs]
  have hleft :
      (fun k : Fin ((d + 1) * f) =>
          Fin.append
            (fun q : Fin ((d + 1) * f) =>
              fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
                (finProdFinEquiv.symm q).2)
            (fieldBasisBitsEquiv basis val) (Fin.castAdd f k)) =
        (fun q : Fin ((d + 1) * f) =>
          fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2) := by
    funext k
    rw [Fin.append_left]
  rw [hleft, mvPolynomialSharedCircuit_eval, wireCircuit_evalOutputs]
  have hright :
      (fun k : Fin f =>
          Fin.append
            (fun q : Fin ((d + 1) * f) =>
              fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
                (finProdFinEquiv.symm q).2)
            (fieldBasisBitsEquiv basis val) (Fin.natAdd ((d + 1) * f) k)) =
        fieldBasisBitsEquiv basis val := by
    funext k
    rw [Fin.append_right]
  rw [hright, wordEqSharedCircuit_encode_iff, MvPolynomial.aeval_eq_eval]
  exact eq_comm

/-- **Size**: at most the cost `fieldTermSumListCircuitCost f (mvPolynomialTermList p)` of
`mvPolynomialSharedCircuit` plus `3f + 1` for the equality test. -/
theorem fieldConstraintTailEquationSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f d : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : MvPolynomial (Fin (d + 1)) F) :
    (fieldConstraintTailEquationSharedCircuit basis p).size ≤
      fieldTermSumListCircuitCost f (mvPolynomialTermList p) + (3 * f + 1) := by
  rw [fieldConstraintTailEquationSharedCircuit, compose_size, parallel_size, compose_size,
    wireCircuit_size, wireCircuit_size]
  have h1 := mvPolynomialSharedCircuit_size_le basis p
  have h2 := wordEqSharedCircuit_size_le f
  omega

/-- Closed-form size bound in terms of the field bit width `f`, a total-degree bound `D` of the
polynomial, and the arity `d + 1`: `f + (D+1)^(d+1) · fieldPolynomialTermCostBound f D + 3f + 1`.
Here `fieldPolynomialTermCostBound f D = Θ(D * f^3)`, from the cubic cost of
`fieldMulSharedCircuit`, so this bound is not quasi-linear in `f` (see "The size bound" in the
module docstring). -/
theorem fieldConstraintTailEquationSharedCircuit_size_le_of_degree
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f d D : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (p : MvPolynomial (Fin (d + 1)) F)
    (hD : p.totalDegree ≤ D) :
    (fieldConstraintTailEquationSharedCircuit basis p).size ≤
      (f + (D + 1) ^ (d + 1) * fieldPolynomialTermCostBound f D) + (3 * f + 1) :=
  le_trans (fieldConstraintTailEquationSharedCircuit_size_le basis p)
    (Nat.add_le_add_right (fieldTermSumListCircuitCost_mvPolynomial_le p hD) _)

/-! ## The tail-equation circuit with quasi-linear multiplication

`PCP.BGHSV05.FieldCircuit.TailEquation` builds `mvPolynomialSharedCircuitQL`, a variant of
`mvPolynomialSharedCircuit` that uses a quasi-linear multiplier (`O(f · s)`, given a sparse
modulus of `θ` with at most `s` terms) instead of the cubic `fieldMulSharedCircuit`. Its
per-monomial cost `fieldPolynomialTermCostBoundQL` has no `f²` terms: both the coefficient
scaling and the running sum go through the quasi-linear multiplier and an `O(f)` XOR adder rather
than a generic dense linear map. Composing it with the linear `wordEqSharedCircuit`, as
`fieldConstraintTailEquationSharedCircuit` does above, gives a tail-equation circuit of size
`Õ(f)`. -/

variable {f k : ℕ} (hf : f ≠ 0) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (modulus : Polynomial (ZMod 2)) (hmoduledeg : modulus.natDegree = f)
    (hmoduleroot : Polynomial.aeval θ modulus = 0)
    (s : ℕ) (hsparse : modulus.support.card ≤ s)

/-- The tail-equation circuit built with quasi-linear multiplication: the same
`(d+1)*f + f → 1` interface and correctness statement as `fieldConstraintTailEquationSharedCircuit`,
built from `mvPolynomialSharedCircuitQL` instead of `mvPolynomialSharedCircuit`. -/
noncomputable def fieldConstraintTailEquationSharedCircuitQL
    {d : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (poly : MvPolynomial (Fin (d + 1)) (GaloisField 2 f)) :
    SharedBinaryEncoderCircuit ((d + 1) * f + f) 1 :=
  compose
    (parallel
      (compose (wireCircuit (Fin.castAdd f))
        (mvPolynomialSharedCircuitQL hf hk hfk θ modulus hmoduledeg hmoduleroot s hsparse
          basis poly))
      (wireCircuit (Fin.natAdd ((d + 1) * f))))
    (wordEqSharedCircuit f)

/-- **Correctness.** The circuit accepts the flattened `(argument, claimed value)` word exactly
when the claimed value is `poly`'s evaluation at the argument, provided `basis` is the power basis
of `θ` (`hbasis`), the hypothesis of `mvPolynomialSharedCircuitQL_eval`. -/
theorem fieldConstraintTailEquationSharedCircuitQL_eval
    {d : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (poly : MvPolynomial (Fin (d + 1)) (GaloisField 2 f))
    (x : Fin (d + 1) → GaloisField 2 f) (val : GaloisField 2 f) :
    (fieldConstraintTailEquationSharedCircuitQL hf hk hfk θ modulus hmoduledeg hmoduleroot s
        hsparse basis poly).evalOutputs
        (Fin.append
          (fun q : Fin ((d + 1) * f) =>
            fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)
          (fieldBasisBitsEquiv basis val)) 0 = true ↔
      val = MvPolynomial.eval x poly := by
  rw [fieldConstraintTailEquationSharedCircuitQL, compose_evalOutputs, parallel_evalOutputs,
    compose_evalOutputs, wireCircuit_evalOutputs]
  have hleft :
      (fun k' : Fin ((d + 1) * f) =>
          Fin.append
            (fun q : Fin ((d + 1) * f) =>
              fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
                (finProdFinEquiv.symm q).2)
            (fieldBasisBitsEquiv basis val) (Fin.castAdd f k')) =
        (fun q : Fin ((d + 1) * f) =>
          fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2) := by
    funext k'
    rw [Fin.append_left]
  rw [hleft, mvPolynomialSharedCircuitQL_eval hf hk hfk θ modulus hmoduledeg hmoduleroot s
    hsparse basis hbasis, wireCircuit_evalOutputs]
  have hright :
      (fun k' : Fin f =>
          Fin.append
            (fun q : Fin ((d + 1) * f) =>
              fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
                (finProdFinEquiv.symm q).2)
            (fieldBasisBitsEquiv basis val) (Fin.natAdd ((d + 1) * f) k')) =
        fieldBasisBitsEquiv basis val := by
    funext k'
    rw [Fin.append_right]
  rw [hright, wordEqSharedCircuit_encode_iff, MvPolynomial.aeval_eq_eval]
  exact eq_comm

/-- **Size bound**: at most the cost
`fieldTermSumListCircuitCostQL f k s (mvPolynomialTermList poly)` of `mvPolynomialSharedCircuitQL` (`qlMulBound k s` per multiplication instead of `f*f+f*(f*f)`) plus
`3f + 1` for the equality test. -/
theorem fieldConstraintTailEquationSharedCircuitQL_size_le
    {d : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (poly : MvPolynomial (Fin (d + 1)) (GaloisField 2 f)) :
    (fieldConstraintTailEquationSharedCircuitQL hf hk hfk θ modulus hmoduledeg hmoduleroot s
        hsparse basis poly).size ≤
      fieldTermSumListCircuitCostQL f k s (mvPolynomialTermList poly) + (3 * f + 1) := by
  rw [fieldConstraintTailEquationSharedCircuitQL, compose_size, parallel_size, compose_size,
    wireCircuit_size, wireCircuit_size]
  have h1 := mvPolynomialSharedCircuitQL_size_le hf hk hfk θ modulus hmoduledeg hmoduleroot s
    hsparse basis poly
  have h2 := wordEqSharedCircuit_size_le f
  omega

/-- Closed-form size bound, quasi-linear in `f`: for a total-degree bound `D`, arity `d + 1`, and
`s` a bound on the number of terms of the sparse modulus, the size is at most
`f + (D+1)^(d+1) · fieldPolynomialTermCostBoundQL f k s D + 3f + 1`, which is `Õ(f)` when `D` and
`d` are constants and `k, s` are `polylog f`, against the `Θ(D · f³)` per-monomial cost in
`fieldConstraintTailEquationSharedCircuit_size_le_of_degree`. -/
theorem fieldConstraintTailEquationSharedCircuitQL_size_le_of_degree
    {d D : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (poly : MvPolynomial (Fin (d + 1)) (GaloisField 2 f)) (hD : poly.totalDegree ≤ D) :
    (fieldConstraintTailEquationSharedCircuitQL hf hk hfk θ modulus hmoduledeg hmoduleroot s
        hsparse basis poly).size ≤
      (f + (D + 1) ^ (d + 1) * fieldPolynomialTermCostBoundQL f k s D) + (3 * f + 1) :=
  le_trans (fieldConstraintTailEquationSharedCircuitQL_size_le hf hk hfk θ modulus hmoduledeg
    hmoduleroot s hsparse basis poly)
    (Nat.add_le_add_right (fieldTermSumListCircuitCostQL_mvPolynomial_le (f := f) (k := k) (s := s)
      poly hD) _)

end

end
end PCP.BGHSV05
