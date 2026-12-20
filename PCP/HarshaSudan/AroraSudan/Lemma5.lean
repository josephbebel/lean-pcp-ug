import PCP.HarshaSudan.AroraSudan.B1
import PCP.HarshaSudan.VerifierSizes
import PCP.HarshaSudan.AroraSafra.CircuitVerifier
import PCP.HarshaSudan.AroraSudan.CubeDecisionCertificate
import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.TapeSampler
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 5 of Harsha–Sudan: the construction of Arora–Sudan §B.2

`PCP.HarshaSudan.AroraSudan` holds the citation record for this lemma (the statement, the
reference to Arora–Sudan [3], and the formalization choices).  This module builds on
`PCP.HarshaSudan.AroraSudan.B2`, whose composed verifier of Arora–Sudan §B.2 — `composedAccept`,
with completeness `composedAccept_honest` and soundness `composedAcceptanceProb_le_closing` — the
construction here uses.

The file contains the §B.1/§B.2 construction, the finite schedule, the circuit arithmetization of
the four checks, and the composed verifier as a `MIPVerifier`.  The assembly over all input
lengths (Definition 5) and the corrected statement `lemma5_cs` are in
`PCP.HarshaSudan.AroraSudan.Lemma5CS`.

The constant-free display in the paper is discussed in the Harsha–Sudan source notes.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section


/-! ## 1. Sampling the composed random string from a bit tape

The sampler is `exists_tapeSampler` (from `PCP.HarshaSudan.TapeSampler`); `V₂` uses the same
sampler (`PCP.HarshaSudan.AroraSafra.exists_circuitVerifier_spec_tape`). -/

/-! ## 2. The `p+3` provers' answer alphabet, bit-encoded

`Answer a' = Fin a' → Bool`, so the block/point provers' field elements and the plane/curve
provers' polynomial answers must be bit strings.  The semantic alphabet below is shared by all
`p+3` provers (`MIPVerifier` gives them one answer type); the plane and curve answers are
restricted to the degree-bounded carriers `degreeLEPolynomialFinset`, which is what makes the
alphabet finite and hence encodable at all. -/

/-- The `p+3` provers' shared semantic answer alphabet: a field element (block and point
provers), a bivariate polynomial of total degree `≤ d` (the plane prover), or a univariate
polynomial of degree `≤ D` (the curve prover, `D = kd`). -/
abbrev ComposedAnswerAlphabet (F : Type) [Field F] [Fintype F] [DecidableEq F] (d D : ℕ) :
    Type :=
  F ⊕ ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d) ⊕
    ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 1 D)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d D : ℕ}

/-- The field component of an answer, `0` if the answer is of another kind. -/
def ComposedAnswerAlphabet.field (x : ComposedAnswerAlphabet F d D) : F :=
  match x with
  | Sum.inl v => v
  | _ => 0

/-- The plane component of an answer, `0` if the answer is of another kind. -/
def ComposedAnswerAlphabet.planePoly (x : ComposedAnswerAlphabet F d D) :
    MvPolynomial (Fin 2) F :=
  match x with
  | Sum.inr (Sum.inl P) => P.1
  | _ => 0

/-- The curve component of an answer, `0` if the answer is of another kind. -/
def ComposedAnswerAlphabet.curvePoly (x : ComposedAnswerAlphabet F d D) :
    MvPolynomial (Fin 1) F :=
  match x with
  | Sum.inr (Sum.inr P) => P.1
  | _ => 0

@[simp] theorem ComposedAnswerAlphabet.field_inl (v : F) :
    ComposedAnswerAlphabet.field (Sum.inl v : ComposedAnswerAlphabet F d D) = v := rfl

@[simp] theorem ComposedAnswerAlphabet.planePoly_plane
    (P : ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d)) :
    ComposedAnswerAlphabet.planePoly
      (Sum.inr (Sum.inl P) : ComposedAnswerAlphabet F d D) = P.1 := rfl

@[simp] theorem ComposedAnswerAlphabet.curvePoly_curve
    (P : ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 1 D)) :
    ComposedAnswerAlphabet.curvePoly
      (Sum.inr (Sum.inr P) : ComposedAnswerAlphabet F d D) = P.1 := rfl

/-- Every semantic curve component, including the zero fallback of other answer tags, has degree
at most the advertised curve bound. -/
theorem ComposedAnswerAlphabet.curvePoly_totalDegree_le
    (x : ComposedAnswerAlphabet F d D) :
    (ComposedAnswerAlphabet.curvePoly x).totalDegree ≤ D := by
  rcases x with v | P | P
  · simp [ComposedAnswerAlphabet.curvePoly]
  · simp [ComposedAnswerAlphabet.curvePoly]
  · exact (PCP.HarshaSudan.mem_degreeLEPolynomialFinset P.1).mp P.2

/-- A degree-bounded polynomial as an element of the finite carrier, `0` if the degree bound
fails. -/
def boundedPoly (F : Type) [Field F] [Fintype F] [DecidableEq F] (n dd : ℕ)
    (P : MvPolynomial (Fin n) F) : ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F n dd) :=
  if h : P ∈ PCP.HarshaSudan.degreeLEPolynomialFinset F n dd then ⟨P, h⟩
  else ⟨0, by simp [PCP.HarshaSudan.mem_degreeLEPolynomialFinset]⟩

theorem boundedPoly_val {n dd : ℕ} (P : MvPolynomial (Fin n) F) (h : P.totalDegree ≤ dd) :
    (boundedPoly F n dd P).1 = P := by
  have h' : P ∈ PCP.HarshaSudan.degreeLEPolynomialFinset F n dd :=
    (PCP.HarshaSudan.mem_degreeLEPolynomialFinset P).2 h
  simp [boundedPoly, h']

/-! ### A coefficient-local encoding

Encoding the whole finite answer alphabet through `Fintype.equivFin` would be compact but not
computational: as a permutation of the full answer alphabet it can have exponential Boolean
circuit complexity. Answers are instead encoded coefficient by coefficient in the box below, which
contains every monomial that can occur in a total-degree-`≤ dd` polynomial, so the decision
circuit decodes one field coefficient at a time. -/

/-- The rectangular exponent box containing the support of every `n`-variate polynomial of
total degree at most `dd`. -/
abbrev PolynomialCoeffBox (n dd : ℕ) := Fin n → Fin (dd + 1)

/-- Regard a bounded exponent vector as a finitely supported monomial exponent. -/
def coeffBoxMonomial {n dd : ℕ} (e : PolynomialCoeffBox n dd) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))

/-- Distinct coefficient-box positions denote distinct monomials. -/
theorem coeffBoxMonomial_injective {n dd : ℕ} :
    Function.Injective (coeffBoxMonomial : PolynomialCoeffBox n dd → Fin n →₀ ℕ) := by
  intro e e' h
  funext i
  apply Fin.ext
  have hi := DFunLike.congr_fun h i
  simpa [coeffBoxMonomial] using hi

/-- Reconstruct a polynomial from the coefficients in the complete rectangular box. -/
def decodeCoefficientBox {K : Type} [CommSemiring K] {n dd : ℕ}
    (coeffs : PolynomialCoeffBox n dd → K) : MvPolynomial (Fin n) K :=
  ∑ e, MvPolynomial.monomial (coeffBoxMonomial e) (coeffs e)

/-- Decoding a coefficient box preserves each coefficient at its designated monomial. -/
theorem coeff_decodeCoefficientBox {K : Type} [CommSemiring K] {n dd : ℕ}
    (coeffs : PolynomialCoeffBox n dd → K) (e : PolynomialCoeffBox n dd) :
    ((decodeCoefficientBox coeffs)).coeff ((coeffBoxMonomial e)) = coeffs e := by
  classical
  simp [decodeCoefficientBox, MvPolynomial.coeff_monomial,
    coeffBoxMonomial_injective.eq_iff]

/-- A polynomial decoded from a univariate exponent box `0, ..., D` has total degree at most
`D`.  This removes the fallback branch of `boundedPoly` for curve answers. -/
theorem totalDegree_decodeCoefficientBox_one_le
    {K : Type} [CommSemiring K] {D : ℕ}
    (coeffs : PolynomialCoeffBox 1 D → K) :
    (decodeCoefficientBox coeffs).totalDegree ≤ D := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  calc
    (MvPolynomial.monomial (coeffBoxMonomial e) (coeffs e)).totalDegree
        ≤ (coeffBoxMonomial e).sum fun _ n => n :=
      MvPolynomial.totalDegree_monomial_le _ _
    _ = e 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp [coeffBoxMonomial]
    _ ≤ D := Nat.le_of_lt_succ (e 0).isLt

/-- A decoded bivariate rectangular coefficient box has total degree at most `d` exactly when
every coefficient outside the total-degree simplex vanishes.  This is the branch condition used
by the computational plane-answer decoder. -/
theorem totalDegree_decodeCoefficientBox_two_le_iff
    {K : Type} [CommSemiring K] {d : ℕ}
    (coeffs : PolynomialCoeffBox 2 d → K) :
    (decodeCoefficientBox coeffs).totalDegree ≤ d ↔
      ∀ e : PolynomialCoeffBox 2 d, d < (e 0 : ℕ) + (e 1 : ℕ) → coeffs e = 0 := by
  classical
  have hsum : ∀ e : PolynomialCoeffBox 2 d,
      (coeffBoxMonomial e).sum (fun _ n => n) = (e 0 : ℕ) + (e 1 : ℕ) := by
    intro e
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rfl
  constructor
  · intro hdegree e he
    rw [← coeff_decodeCoefficientBox coeffs e]
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change (decodeCoefficientBox coeffs).totalDegree <
      (coeffBoxMonomial e).sum (fun _ n => n)
    rw [hsum e]
    exact hdegree.trans_lt he
  · intro houtside
    apply MvPolynomial.totalDegree_finsetSum_le
    intro e he
    by_cases hinside : (e 0 : ℕ) + (e 1 : ℕ) ≤ d
    · calc
        (MvPolynomial.monomial (coeffBoxMonomial e) (coeffs e)).totalDegree
            ≤ (coeffBoxMonomial e).sum (fun _ n => n) :=
          MvPolynomial.totalDegree_monomial_le _ _
        _ = (e 0 : ℕ) + (e 1 : ℕ) := hsum e
        _ ≤ d := hinside
    · have hzero := houtside e (Nat.lt_of_not_ge hinside)
      simp [hzero]

/-- Read all coefficients in the complete rectangular box. -/
def encodeCoefficientBox {K : Type} [CommSemiring K] {n dd : ℕ}
    (P : MvPolynomial (Fin n) K) : PolynomialCoeffBox n dd → K :=
  fun e => (P).coeff ((coeffBoxMonomial e))

/-- A bounded polynomial is exactly reconstructed from its coefficient box.  This is the
correctness of the componentwise answer decoder. -/
theorem decodeCoefficientBox_encode {K : Type} [Field K] [Fintype K] {n dd : ℕ}
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ dd) :
    decodeCoefficientBox (dd := dd) (encodeCoefficientBox (dd := dd) P) = P := by
  classical
  ext s
  simp only [decodeCoefficientBox, encodeCoefficientBox, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hs : (P).coeff (s) = 0
  · rw [hs]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hxs : coeffBoxMonomial x = s
    · simp [hxs, hs]
    · simp [hxs, Ne.symm hxs]
  · have hsupp : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs
    have hsi : ∀ i, s i ≤ dd := fun i =>
      (by
        calc
          s i ≤ s.sum (fun _ e => e) := by
            have h := Finsupp.single_le_sum
              (g := fun (_ : Fin n) (e : ℕ) => e) s (fun _ e => Nat.zero_le e) i
            rw [Finsupp.sum_single_index (by rfl)] at h
            exact h
          _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hsupp
          _ ≤ dd := hP)
    let e : PolynomialCoeffBox n dd := fun i => ⟨s i, Nat.lt_succ_iff.mpr (hsi i)⟩
    have he : coeffBoxMonomial e = s := by
      ext i
      simp [coeffBoxMonomial, e]
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro x _ hx
      have hne : coeffBoxMonomial x ≠ s := fun h =>
        hx (coeffBoxMonomial_injective (h.trans he.symm))
      simp [hne, Ne.symm hne]
    · simp

/-- A fixed enumeration of the coefficient box.  Its only role is wire placement: changing this
equivalence merely permutes equal-width coefficient slots. -/
def coeffBoxFinEquiv (n dd : ℕ) : PolynomialCoeffBox n dd ≃ Fin ((dd + 1) ^ n) :=
  Fintype.equivFinOfCardEq (by simp [PolynomialCoeffBox])

/-- Decode one field coefficient from its own `f`-bit slot. -/
def decodeFieldBits (F : Type) [Field F] [Fintype F] (f : ℕ) (bits : Answer f) : F :=
  PCP.HarshaSudan.finiteAnswerDecode 0 bits

/-- Encode one field coefficient into its own `f`-bit slot. -/
def encodeFieldBits {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (x : K) : Answer f :=
  PCP.HarshaSudan.finiteAnswerEncode hK x

@[simp] theorem decodeFieldBits_encode {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (x : K) :
    decodeFieldBits K f (encodeFieldBits hK x) = x :=
  PCP.HarshaSudan.finiteAnswerDecode_encode _ hK x

/-- Canonicalize one decoded field slot when its two-bit answer tag satisfies `guard`, and
otherwise return canonical zero.  Its input is only one tag and one coefficient slot. -/
def guardedFieldBitFunction {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (guard : Answer 2 → Bool) :
    Answer (2 + f) → Answer f :=
  fun bits =>
    let parts := PCP.HarshaSudan.splitTape 2 f bits
    if guard parts.1 then
      encodeFieldBits hK (decodeFieldBits K f parts.2)
    else
      encodeFieldBits hK 0

/-- The `00` tag selecting a field answer. -/
def fieldTagGuard (tag : Answer 2) : Bool :=
  !tag 0 && !tag 1

/-- The decoder's plane branch is selected by the first tag bit; the second bit is ignored. -/
def planeTagGuard (tag : Answer 2) : Bool :=
  tag 0

/-- The `01` tag selecting a curve-polynomial answer. -/
def curveTagGuard (tag : Answer 2) : Bool :=
  !tag 0 && tag 1

/-- Select the common two-bit tag and one `f`-bit coefficient slot from an answer payload. -/
def answerTagAndSlot {f k : ℕ} (slot : Fin k) (bits : Answer (2 + k * f)) :
    Answer (2 + f) :=
  let parts := PCP.HarshaSudan.splitTape 2 (k * f) bits
  (PCP.HarshaSudan.splitTape 2 f).symm
    (parts.1, (PCP.HarshaSudan.answerFlatten k f).symm parts.2 slot)

/-- Primary-input wires carrying the common tag and one selected coefficient slot. -/
def answerTagAndSlotWires {f k : ℕ} (slot : Fin k) :
    Fin (2 + f) → Fin (2 + k * f) :=
  fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl tag => finSumFinEquiv (Sum.inl tag)
    | Sum.inr j => finSumFinEquiv (Sum.inr (finProdFinEquiv (slot, j)))

theorem answerTagAndSlotWires_apply {f k : ℕ}
    (slot : Fin k) (bits : Answer (2 + k * f)) :
    (fun i => bits (answerTagAndSlotWires slot i)) =
      answerTagAndSlot slot bits := by
  funext i
  generalize hi : finSumFinEquiv.symm i = q
  cases q <;>
    simp [answerTagAndSlotWires, answerTagAndSlot, PCP.HarshaSudan.splitTape,
      PCP.HarshaSudan.answerFlatten, hi]

theorem guardedFieldBitFunction_apply {K : Type} [Field K] [Fintype K]
    {f : ℕ} (hK : Fintype.card K ≤ 2 ^ f) (guard : Answer 2 → Bool)
    (tag : Answer 2) (payload : Answer f) :
    guardedFieldBitFunction hK guard
      ((PCP.HarshaSudan.splitTape 2 f).symm (tag, payload)) =
        if guard tag then
          encodeFieldBits hK (decodeFieldBits K f payload)
        else encodeFieldBits hK 0 := by
  simp [guardedFieldBitFunction]


/-- The bit-level table for one unary field operation. -/
def fieldUnaryBitFunction {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (op : K → K) :
    Answer f → Answer f :=
  fun bits => encodeFieldBits hK (op (decodeFieldBits K f bits))

@[simp] theorem fieldUnaryBitFunction_encode
    {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (op : K → K) (x : K) :
    fieldUnaryBitFunction hK op (encodeFieldBits hK x) =
      encodeFieldBits hK (op x) := by
  simp [fieldUnaryBitFunction]


/-- Wires of the constant coefficient in a flattened coefficient array. -/
def firstCoefficientWires (D f : ℕ) : Fin f → Fin ((D + 1) * f) :=
  fun j => finProdFinEquiv (0, j)

/-- Wires of the positive-degree coefficients, reindexed as an array of length `D+1`. -/
def tailCoefficientWires (D f : ℕ) : Fin ((D + 1) * f) → Fin ((D + 2) * f) :=
  fun wire =>
    let pair := finProdFinEquiv.symm wire
    finProdFinEquiv (pair.1.succ, pair.2)

theorem firstCoefficientWires_flatten {D f : ℕ}
    (coeffs : Fin (D + 1) → Answer f) :
    (fun j => PCP.HarshaSudan.answerFlatten (D + 1) f coeffs
      (firstCoefficientWires D f j)) = coeffs 0 := by
  funext j
  simp [firstCoefficientWires, PCP.HarshaSudan.answerFlatten_apply]

theorem tailCoefficientWires_flatten {D f : ℕ}
    (coeffs : Fin (D + 2) → Answer f) :
    (fun wire => PCP.HarshaSudan.answerFlatten (D + 2) f coeffs
      (tailCoefficientWires D f wire)) =
      PCP.HarshaSudan.answerFlatten (D + 1) f (fun i => coeffs i.succ) := by
  funext wire
  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply wire]
  simp [tailCoefficientWires, PCP.HarshaSudan.answerFlatten_apply]

/-- Present two selected field slots in the exact input layout of a binary field table. -/
def pairFieldWires {N f : ℕ}
    (left right : Fin f → Fin N) : Fin (f + f) → Fin N :=
  fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl j => left j
    | Sum.inr j => right j

theorem pairFieldWires_apply {N f : ℕ}
    (left right : Fin f → Fin N) (state : Answer N) :
    (fun i => state (pairFieldWires left right i)) =
      (PCP.HarshaSudan.splitTape f f).symm
        (fun j => state (left j), fun j => state (right j)) := by
  funext i
  generalize hq : finSumFinEquiv.symm i = q
  cases q <;> simp [pairFieldWires, PCP.HarshaSudan.splitTape, hq]

/-- The bit-level table for one binary field operation.  Only the two coefficient slots are
decoded; the result is returned in the same canonical field encoding. -/
def fieldBinaryBitFunction {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (op : K → K → K) :
    Answer (f + f) → Answer f :=
  fun bits =>
    let parts := PCP.HarshaSudan.splitTape f f bits
    encodeFieldBits hK
      (op (decodeFieldBits K f parts.1) (decodeFieldBits K f parts.2))

/-- On canonical coefficient encodings, the binary table computes the field operation `op`. -/
@[simp] theorem fieldBinaryBitFunction_encode {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (op : K → K → K) (x y : K) :
    fieldBinaryBitFunction hK op
      ((PCP.HarshaSudan.splitTape f f).symm (encodeFieldBits hK x, encodeFieldBits hK y)) =
        encodeFieldBits hK (op x y) := by
  simp [fieldBinaryBitFunction]


/-- Horner evaluation of coefficients in increasing exponent order. -/
def fieldHornerValue {K : Type} [Semiring K] (t : K) :
    (D : ℕ) → (Fin (D + 1) → K) → K
  | 0, coeffs => coeffs 0
  | D + 1, coeffs =>
      coeffs 0 + t * fieldHornerValue t D (fun i => coeffs i.succ)


/-- A univariate exponent vector is completely determined by its sole exponent. -/
def univariateCoeffBoxEquiv (D : ℕ) :
    PolynomialCoeffBox 1 D ≃ Fin (D + 1) where
  toFun e := e 0
  invFun i := fun _ => i
  left_inv e := by
    funext j
    rw [Fin.eq_zero j]
  right_inv i := rfl

/-- Horner's recurrence equals the usual coefficient-power sum. -/
theorem fieldHornerValue_eq_sum {K : Type} [CommSemiring K]
    (t : K) (D : ℕ) (coeffs : Fin (D + 1) → K) :
    fieldHornerValue t D coeffs = ∑ i, coeffs i * t ^ (i : ℕ) := by
  induction D with
  | zero =>
      simp [fieldHornerValue]
  | succ D ih =>
      rw [fieldHornerValue, ih]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ac_rfl

/-- Evaluating a decoded univariate coefficient box is its Horner value. -/
theorem eval_decodeCoefficientBox_one
    {K : Type} [CommSemiring K] (t : K) (D : ℕ)
    (coeffs : Fin (D + 1) → K) :
    MvPolynomial.eval (fun _ : Fin 1 => t)
      (decodeCoefficientBox (fun e : PolynomialCoeffBox 1 D => coeffs (e 0))) =
      fieldHornerValue t D coeffs := by
  rw [fieldHornerValue_eq_sum]
  simp only [decodeCoefficientBox, map_sum, MvPolynomial.eval_monomial]
  apply Fintype.sum_equiv (univariateCoeffBoxEquiv D)
  intro e
  simp only [univariateCoeffBoxEquiv]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero t)]
  simp [coeffBoxMonomial]

/-- The bivariate coefficient box indexed by its two exponents. -/
def bivariateCoeffBox (d : ℕ) (i j : Fin (d + 1)) : PolynomialCoeffBox 2 d :=
  (finTwoArrowEquiv (Fin (d + 1))).symm (i, j)

@[simp] theorem bivariateCoeffBox_zero (d : ℕ) (i j : Fin (d + 1)) :
    bivariateCoeffBox d i j 0 = i := by
  simp [bivariateCoeffBox]

@[simp] theorem bivariateCoeffBox_one (d : ℕ) (i j : Fin (d + 1)) :
    bivariateCoeffBox d i j 1 = j := by
  simp [bivariateCoeffBox]

/-- Nested Horner evaluation of the complete rectangular bivariate coefficient box is exactly
evaluation of its decoded multivariate polynomial. -/
theorem nestedFieldHornerValue_eq_eval_decodeCoefficientBox_two
    {K : Type} [CommSemiring K] (coords : Fin 2 → K) (d : ℕ)
    (coeffs : PolynomialCoeffBox 2 d → K) :
    fieldHornerValue (coords 0) d (fun i =>
        fieldHornerValue (coords 1) d (fun j => coeffs (bivariateCoeffBox d i j))) =
      MvPolynomial.eval coords (decodeCoefficientBox coeffs) := by
  rw [fieldHornerValue_eq_sum]
  simp_rw [fieldHornerValue_eq_sum, Finset.sum_mul]
  simp only [decodeCoefficientBox, map_sum, MvPolynomial.eval_monomial]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv (Fin (d + 1))).symm
  intro pair
  simp only [bivariateCoeffBox]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [coeffBoxMonomial]
  ring

/-- For a degree-`≤D` polynomial, Horner evaluation of its coefficients is exactly
`MvPolynomial.eval`. -/
theorem fieldHornerValue_coeff_eq_eval
    {K : Type} [Field K] [Fintype K] (t : K) (D : ℕ)
    (P : MvPolynomial (Fin 1) K) (hP : P.totalDegree ≤ D) :
    fieldHornerValue t D (fun i =>
      (P).coeff ((coeffBoxMonomial ((univariateCoeffBoxEquiv D).symm i)))) =
      MvPolynomial.eval (fun _ : Fin 1 => t) P := by
  let coeffs : Fin (D + 1) → K := fun i =>
    (P).coeff ((coeffBoxMonomial ((univariateCoeffBoxEquiv D).symm i)))
  have hcoeff :
      (fun e : PolynomialCoeffBox 1 D => coeffs (e 0)) =
        encodeCoefficientBox (dd := D) P := by
    funext e
    simp only [coeffs, encodeCoefficientBox]
    congr 2
    simpa [univariateCoeffBoxEquiv] using
      (univariateCoeffBoxEquiv D).left_inv e
  calc
    fieldHornerValue t D (fun i =>
        (P).coeff ((coeffBoxMonomial ((univariateCoeffBoxEquiv D).symm i)))) =
        fieldHornerValue t D coeffs := rfl
    _ = MvPolynomial.eval (fun _ : Fin 1 => t)
        (decodeCoefficientBox (fun e : PolynomialCoeffBox 1 D => coeffs (e 0))) :=
      (eval_decodeCoefficientBox_one t D coeffs).symm
    _ = MvPolynomial.eval (fun _ : Fin 1 => t)
        (decodeCoefficientBox (encodeCoefficientBox (dd := D) P)) := by
      rw [hcoeff]
    _ = MvPolynomial.eval (fun _ : Fin 1 => t) P := by
      rw [decodeCoefficientBox_encode P hP]

instance (f d D : ℕ) : NeZero (composedAnswerBitBudget f d D) :=
  ⟨by simp [composedAnswerBitBudget]⟩

/-- The tag-and-slot selector with the composed answer budget kept syntactically intact, so
circuit typeclass instances do not depend on unfolding the budget definition. -/
def composedAnswerTagAndSlotWires {f d D : ℕ}
    (slot : Fin (composedAnswerCoeffCount d D)) :
    Fin (2 + f) → Fin (composedAnswerBitBudget f d D) :=
  fun i => Fin.cast (by rfl) (answerTagAndSlotWires slot i)

theorem composedAnswerTagAndSlotWires_apply {f d D : ℕ}
    (slot : Fin (composedAnswerCoeffCount d D))
    (bits : Answer (composedAnswerBitBudget f d D)) :
    (fun i => bits (composedAnswerTagAndSlotWires slot i)) =
      answerTagAndSlot slot bits := by
  simpa [composedAnswerTagAndSlotWires, composedAnswerBitBudget] using
    answerTagAndSlotWires_apply slot bits

theorem planeCoeffCount_le (d D : ℕ) :
    (d + 1) ^ 2 ≤ composedAnswerCoeffCount d D := by
  simp [composedAnswerCoeffCount]

theorem curveCoeffCount_le (d D : ℕ) :
    (D + 1) ^ 1 ≤ composedAnswerCoeffCount d D := by
  simp [composedAnswerCoeffCount]

/-- Slot zero exists because every answer payload reserves at least one coefficient. -/
def firstComposedCoeffSlot (d D : ℕ) : Fin (composedAnswerCoeffCount d D) :=
  ⟨0, by simp [composedAnswerCoeffCount]⟩

/-- Decode each independently encoded field slot in a payload. -/
def decodeFieldChunks (K : Type) [Field K] [Fintype K] (f k : ℕ)
    (bits : Answer (k * f)) : Fin k → K :=
  fun j => decodeFieldBits K f ((PCP.HarshaSudan.answerFlatten k f).symm bits j)

/-- Place a polynomial's boxed coefficients in the first slots of a common payload. -/
def encodeCoefficientSlots {K : Type} [CommSemiring K] {n dd k : ℕ}
    (_hbox : (dd + 1) ^ n ≤ k) (P : MvPolynomial (Fin n) K) : Fin k → K :=
  fun j =>
    if hj : (j : ℕ) < (dd + 1) ^ n then
      encodeCoefficientBox (dd := dd) P ((coeffBoxFinEquiv n dd).symm ⟨j, hj⟩)
    else 0

@[simp] theorem encodeCoefficientSlots_cast {K : Type} [CommSemiring K] {n dd k : ℕ}
    (hbox : (dd + 1) ^ n ≤ k) (P : MvPolynomial (Fin n) K)
    (e : PolynomialCoeffBox n dd) :
    encodeCoefficientSlots hbox P (Fin.castLE hbox (coeffBoxFinEquiv n dd e)) =
      encodeCoefficientBox (dd := dd) P e := by
  simp [encodeCoefficientSlots, coeffBoxFinEquiv]

/-- The tag `00` of a field answer (block and point provers). -/
def fieldAnswerTag : Answer 2 := fun _ => false

/-- The tag `10` (first bit set) of a plane answer. -/
def planeAnswerTag : Answer 2 := Fin.cases true (fun _ => false)

/-- The tag `01` (second bit set) of a curve answer. -/
def curveAnswerTag : Answer 2 := Fin.cases false (fun _ => true)

@[simp] theorem planeAnswerTag_zero : planeAnswerTag 0 = true := rfl

@[simp] theorem planeAnswerTag_one : planeAnswerTag 1 = false := rfl

@[simp] theorem curveAnswerTag_zero : curveAnswerTag 0 = false := rfl

@[simp] theorem curveAnswerTag_one : curveAnswerTag 1 = true := rfl

/-- Decode the computational answer layout.  Invalid coefficient arrays are sent to the zero
bounded polynomial by `boundedPoly`; encodings of answers are decoded exactly
(`decodeComposedAnswerExact_encode`). -/
def decodeComposedAnswerExact (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (f d D : ℕ) (bits : Answer (composedAnswerBitBudget f d D)) :
    ComposedAnswerAlphabet F d D :=
  let k := composedAnswerCoeffCount d D
  let parts := PCP.HarshaSudan.splitTape 2 (k * f) bits
  let coeffs := decodeFieldChunks F f k parts.2
  if parts.1 0 then
    Sum.inr (Sum.inl (boundedPoly F 2 d
      (decodeCoefficientBox fun e =>
        coeffs (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e)))))
  else if parts.1 1 then
    Sum.inr (Sum.inr (boundedPoly F 1 D
      (decodeCoefficientBox fun e =>
        coeffs (Fin.castLE (curveCoeffCount_le d D) (coeffBoxFinEquiv 1 D e)))))
  else Sum.inl (coeffs (firstComposedCoeffSlot d D))

/-- The raw bivariate coefficient box read from the plane payload, before `boundedPoly` applies
its total-degree fallback. -/
def rawDecodedPlaneCoefficients
    (F : Type) [Field F] [Fintype F]
    (f d D : ℕ) (bits : Answer (composedAnswerBitBudget f d D)) :
    PolynomialCoeffBox 2 d → F :=
  let k := composedAnswerCoeffCount d D
  let parts := PCP.HarshaSudan.splitTape 2 (k * f) bits
  let coeffs := decodeFieldChunks F f k parts.2
  fun e => coeffs (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e))

/-- Exact validity condition for the bivariate plane branch of the answer decoder. -/
def decodedPlaneBoxValid
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (f d D : ℕ) (bits : Answer (composedAnswerBitBudget f d D)) : Bool :=
  let k := composedAnswerCoeffCount d D
  let parts := PCP.HarshaSudan.splitTape 2 (k * f) bits
  decide (parts.1 0 = true ∧
    ∀ e : PolynomialCoeffBox 2 d,
      d < (e 0 : ℕ) + (e 1 : ℕ) → rawDecodedPlaneCoefficients F f d D bits e = 0)

/-- The semantic plane component is the raw rectangular-box polynomial exactly on the valid
plane branch, and is the zero polynomial otherwise. -/
theorem planePoly_decodeComposedAnswerExact_eq_if
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (bits : Answer (composedAnswerBitBudget f d D)) :
    ComposedAnswerAlphabet.planePoly (decodeComposedAnswerExact K f d D bits) =
      if decodedPlaneBoxValid K f d D bits then
        decodeCoefficientBox (rawDecodedPlaneCoefficients K f d D bits)
      else 0 := by
  change Answer (2 + composedAnswerCoeffCount d D * f) at bits
  generalize hparts :
    PCP.HarshaSudan.splitTape 2 (composedAnswerCoeffCount d D * f) bits = parts
  cases h0 : parts.1 0
  · cases h1 : parts.1 1 <;>
      simp [decodeComposedAnswerExact, decodedPlaneBoxValid, rawDecodedPlaneCoefficients,
        ComposedAnswerAlphabet.planePoly, hparts, h0, h1]
  · let coeffs : PolynomialCoeffBox 2 d → K := fun e =>
      decodeFieldChunks K f (composedAnswerCoeffCount d D) parts.2
        (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e))
    have hcoeffDef :
        (fun e : PolynomialCoeffBox 2 d =>
          decodeFieldChunks K f (composedAnswerCoeffCount d D) parts.2
            (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e))) = coeffs := rfl
    have hraw : rawDecodedPlaneCoefficients K f d D bits = coeffs := by
      funext e
      simp [rawDecodedPlaneCoefficients, coeffs, hparts]
    by_cases hvalid : ∀ e : PolynomialCoeffBox 2 d,
        d < (e 0 : ℕ) + (e 1 : ℕ) → coeffs e = 0
    · have hdegree : (decodeCoefficientBox coeffs).totalDegree ≤ d :=
        (totalDegree_decodeCoefficientBox_two_le_iff coeffs).2 hvalid
      have hvalidBool : decodedPlaneBoxValid K f d D bits = true := by
        simpa [decodedPlaneBoxValid, hparts, h0, hraw] using hvalid
      simp only [decodeComposedAnswerExact, hparts, h0, ite_true,
        ComposedAnswerAlphabet.planePoly]
      rw [hcoeffDef, boundedPoly_val _ hdegree, hvalidBool, hraw]
      simp
    · have hdegree : ¬(decodeCoefficientBox coeffs).totalDegree ≤ d := by
        exact mt (totalDegree_decodeCoefficientBox_two_le_iff coeffs).1 hvalid
      have hmem : decodeCoefficientBox coeffs ∉ PCP.HarshaSudan.degreeLEPolynomialFinset K 2 d := by
        simpa [PCP.HarshaSudan.mem_degreeLEPolynomialFinset] using hdegree
      have hvalidBool : decodedPlaneBoxValid K f d D bits = false := by
        simp [decodedPlaneBoxValid, hparts, h0, hraw, hvalid]
      simp only [decodeComposedAnswerExact, hparts, h0, ite_true,
        ComposedAnswerAlphabet.planePoly]
      rw [hcoeffDef, hvalidBool]
      simp [boundedPoly, hmem]

/-- Reading one plane payload slot without imposing a tag guard gives the canonical encoding of
the corresponding raw rectangular-box coefficient. -/
theorem rawPlaneCoefficientSlotBits_eq
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (hK : Fintype.card K ≤ 2 ^ f)
    (bits : Answer (composedAnswerBitBudget f d D))
    (slot : Fin ((d + 1) ^ 2)) :
    guardedFieldBitFunction hK (fun _ => true)
      (answerTagAndSlot (Fin.castLE (planeCoeffCount_le d D) slot) bits) =
        encodeFieldBits hK
          (rawDecodedPlaneCoefficients K f d D bits
            ((coeffBoxFinEquiv 2 d).symm slot)) := by
  change Answer (2 + composedAnswerCoeffCount d D * f) at bits
  generalize hparts :
    PCP.HarshaSudan.splitTape 2 (composedAnswerCoeffCount d D * f) bits = parts
  simp [answerTagAndSlot, guardedFieldBitFunction, rawDecodedPlaneCoefficients,
    decodeFieldChunks, decodeFieldBits, hparts]


/-- Test whether one raw field slot decodes to zero.  The two leading tag bits are retained in
the local input layout but deliberately ignored. -/
def rawFieldZeroBitFunction
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : ℕ) :
    Answer (2 + f) → Answer 1 :=
  fun bits _ =>
    let parts := PCP.HarshaSudan.splitTape 2 f bits
    decide (decodeFieldBits K f parts.2 = 0)


theorem rawFieldZeroBitFunction_planeSlot
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (bits : Answer (composedAnswerBitBudget f d D))
    (e : PolynomialCoeffBox 2 d) :
    rawFieldZeroBitFunction K f
        (answerTagAndSlot
          (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e)) bits) 0 =
      decide (rawDecodedPlaneCoefficients K f d D bits e = 0) := by
  change Answer (2 + composedAnswerCoeffCount d D * f) at bits
  generalize hparts :
    PCP.HarshaSudan.splitTape 2 (composedAnswerCoeffCount d D * f) bits = parts
  simp [rawFieldZeroBitFunction, answerTagAndSlot, rawDecodedPlaneCoefficients,
    decodeFieldChunks, decodeFieldBits, hparts]

/-- The boxed exponent pairs outside the total-degree simplex. -/
def planeHighDegreeExponents (d : ℕ) : List (PolynomialCoeffBox 2 d) :=
  ((Finset.univ : Finset (PolynomialCoeffBox 2 d)).filter fun e =>
    d < (e 0 : ℕ) + (e 1 : ℕ)).toList

theorem planeHighDegreeExponents_all_eq_true_iff
    {d : ℕ} (test : PolynomialCoeffBox 2 d → Bool) :
    (planeHighDegreeExponents d).all test = true ↔
      ∀ e : PolynomialCoeffBox 2 d,
        d < (e 0 : ℕ) + (e 1 : ℕ) → test e = true := by
  rw [List.all_eq_true]
  simp [planeHighDegreeExponents]

/-- Boolean form of the plane branch's exact tag-and-total-degree validity condition. -/
def planeBoxValidityCheck
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (f d D : ℕ) (bits : Answer (composedAnswerBitBudget f d D)) : Bool :=
  (planeHighDegreeExponents d).all (fun e =>
      decide (rawDecodedPlaneCoefficients K f d D bits e = 0)) &&
    planeTagGuard (PCP.HarshaSudan.splitTape 2
      (composedAnswerCoeffCount d D * f) bits).1

theorem planeBoxValidityCheck_eq_decodedPlaneBoxValid
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (bits : Answer (composedAnswerBitBudget f d D)) :
    planeBoxValidityCheck K f d D bits = decodedPlaneBoxValid K f d D bits := by
  apply Bool.eq_iff_iff.mpr
  simp only [planeBoxValidityCheck]
  rw [Bool.and_eq_true, planeHighDegreeExponents_all_eq_true_iff]
  simp only [decide_eq_true_eq, planeTagGuard]
  simp [decodedPlaneBoxValid, and_comm]

/-- Select one fixed first-coordinate row from the coefficient-box-ordered bit array. -/
def bivariateInnerHornerWires (d f : ℕ) (row : Fin (d + 1)) :
    Fin ((d + 1) * f) → Fin (((d + 1) ^ 2) * f) :=
  fun wire =>
    let exponentAndBit := finProdFinEquiv.symm wire
    finProdFinEquiv
      (coeffBoxFinEquiv 2 d (bivariateCoeffBox d row exponentAndBit.1),
        exponentAndBit.2)

theorem bivariateInnerHornerWires_flatten
    {K : Type} [Field K] [Fintype K] {f d : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (coeffs : PolynomialCoeffBox 2 d → K)
    (row : Fin (d + 1)) :
    (fun wire => PCP.HarshaSudan.answerFlatten ((d + 1) ^ 2) f (fun slot =>
      encodeFieldBits hK (coeffs ((coeffBoxFinEquiv 2 d).symm slot)))
        (bivariateInnerHornerWires d f row wire)) =
      PCP.HarshaSudan.answerFlatten (d + 1) f (fun j =>
        encodeFieldBits hK (coeffs (bivariateCoeffBox d row j))) := by
  funext wire
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply wire]
  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply wire]
  simp [bivariateInnerHornerWires, PCP.HarshaSudan.answerFlatten_apply]


/-- The local `00` extractor is exactly the canonical encoding of the semantic field component
returned by the complete answer decoder. -/
theorem fieldComponentBits_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (hK : Fintype.card K ≤ 2 ^ f)
    (bits : Answer (composedAnswerBitBudget f d D)) :
    guardedFieldBitFunction hK fieldTagGuard
      (answerTagAndSlot (firstComposedCoeffSlot d D) bits) =
        encodeFieldBits hK
          (ComposedAnswerAlphabet.field (decodeComposedAnswerExact K f d D bits)) := by
  change Answer (2 + composedAnswerCoeffCount d D * f) at bits
  generalize hparts :
    PCP.HarshaSudan.splitTape 2 (composedAnswerCoeffCount d D * f) bits = parts
  cases h0 : parts.1 0 <;> cases h1 : parts.1 1 <;>
    simp [answerTagAndSlot, guardedFieldBitFunction, fieldTagGuard,
      decodeComposedAnswerExact, decodeFieldChunks, firstComposedCoeffSlot,
      ComposedAnswerAlphabet.field, hparts, h0, h1]

/-- The local `01` extractor at exponent `e` is exactly the canonical encoding of coefficient
`e` in the semantic curve polynomial returned by the complete answer decoder. -/
theorem curveComponentCoeffBits_eq
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (hK : Fintype.card K ≤ 2 ^ f)
    (bits : Answer (composedAnswerBitBudget f d D))
    (e : PolynomialCoeffBox 1 D) :
    guardedFieldBitFunction hK curveTagGuard
      (answerTagAndSlot
        (Fin.castLE (curveCoeffCount_le d D) (coeffBoxFinEquiv 1 D e)) bits) =
      encodeFieldBits hK
        (((ComposedAnswerAlphabet.curvePoly
            (decodeComposedAnswerExact K f d D bits))).coeff ((coeffBoxMonomial e))) := by
  change Answer (2 + composedAnswerCoeffCount d D * f) at bits
  generalize hparts :
    PCP.HarshaSudan.splitTape 2 (composedAnswerCoeffCount d D * f) bits = parts
  cases h0 : parts.1 0 <;> cases h1 : parts.1 1
  all_goals
    simp [answerTagAndSlot, guardedFieldBitFunction, curveTagGuard,
      decodeComposedAnswerExact, decodeFieldChunks,
      ComposedAnswerAlphabet.curvePoly, hparts, h0, h1]
  rw [boundedPoly_val _ (totalDegree_decodeCoefficientBox_one_le _)]
  rw [coeff_decodeCoefficientBox]

/-- Payload slot holding the coefficient of exponent `i` in a curve answer. -/
def curveCoefficientSlot (d D : ℕ) (i : Fin (D + 1)) :
    Fin (composedAnswerCoeffCount d D) :=
  Fin.castLE (curveCoeffCount_le d D)
    (coeffBoxFinEquiv 1 D ((univariateCoeffBoxEquiv D).symm i))


/-- Canonical field encoding is injective because decoding is a left inverse. -/
theorem encodeFieldBits_injective
    {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) :
    Function.Injective (encodeFieldBits hK) := by
  intro x y h
  simpa using congrArg (decodeFieldBits K f) h

/-- Compare two canonical field encodings. -/
def canonicalFieldEqualityBitFunction
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : ℕ} :
    Answer (f + f) → Answer 1 :=
  fun bits _ =>
    let parts := PCP.HarshaSudan.splitTape f f bits
    decide (parts.1 = parts.2)

@[simp] theorem canonicalFieldEqualityBitFunction_encode
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (x y : K) :
    canonicalFieldEqualityBitFunction (K := K) (f := f)
      ((PCP.HarshaSudan.splitTape f f).symm
        (encodeFieldBits hK x, encodeFieldBits hK y)) 0 =
      decide (x = y) := by
  simp [canonicalFieldEqualityBitFunction,
    (encodeFieldBits_injective hK).eq_iff]


/-- Test one canonical field encoding for equality with zero. -/
def canonicalFieldZeroBitFunction
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : ℕ) :
    Answer f → Answer 1 :=
  fun bits _ => decide (decodeFieldBits K f bits = 0)

@[simp] theorem canonicalFieldZeroBitFunction_encode
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (x : K) :
    canonicalFieldZeroBitFunction K f (encodeFieldBits hK x) 0 = decide (x = 0) := by
  simp [canonicalFieldZeroBitFunction]


/-- Wires of one field slot in a row-major flattened field array. -/
def fieldArraySlotWires (count f : ℕ) (slot : Fin count) :
    Fin f → Fin (count * f) :=
  fun j => finProdFinEquiv (slot, j)

theorem fieldArraySlotWires_flatten {K : Type} [Field K] [Fintype K]
    {count f : ℕ} (hK : Fintype.card K ≤ 2 ^ f)
    (values : Fin count → K) (slot : Fin count) :
    (fun j => PCP.HarshaSudan.answerFlatten count f (fun i => encodeFieldBits hK (values i))
      (fieldArraySlotWires count f slot j)) = encodeFieldBits hK (values slot) := by
  funext j
  simp [fieldArraySlotWires, PCP.HarshaSudan.answerFlatten_apply]

/-- Wires of one prover's answer in the verifier's row-major flattened answer tape. -/
def proverAnswerWires (p a : ℕ) (prover : Fin (p + 3)) :
    Fin a → Fin ((p + 3) * a) :=
  fun j => finProdFinEquiv (prover, j)

theorem proverAnswerWires_flatten {p a : ℕ}
    (answers : Fin (p + 3) → Answer a) (prover : Fin (p + 3)) :
    (fun j => PCP.HarshaSudan.answerFlatten (p + 3) a answers
      (proverAnswerWires p a prover j)) = answers prover := by
  funext j
  simp [proverAnswerWires, PCP.HarshaSudan.answerFlatten_apply]

/-! The fixed positions of the four kinds of prover answers are used both by the local decision
circuits below and by the composed verifier. -/

/-- Block prover `i`'s index among the `p+3`. -/
def blockIdx (p : ℕ) (i : Fin p) : Fin (p + 3) := Fin.castAdd 3 i

/-- The point oracle's index among the `p+3`. -/
def pointIdx (p : ℕ) : Fin (p + 3) := Fin.natAdd p 0

/-- The plane oracle's index among the `p+3`. -/
def planeIdx (p : ℕ) : Fin (p + 3) := Fin.natAdd p 1

/-- The curve oracle's index among the `p+3`. -/
def curveIdx (p : ℕ) : Fin (p + 3) := Fin.natAdd p 2

@[simp] theorem blockIdx_val (p : ℕ) (i : Fin p) : ((blockIdx p i : Fin (p + 3)) : ℕ) = i := rfl

@[simp] theorem pointIdx_val (p : ℕ) : ((pointIdx p : Fin (p + 3)) : ℕ) = p := by
  simp [pointIdx]

@[simp] theorem planeIdx_val (p : ℕ) : ((planeIdx p : Fin (p + 3)) : ℕ) = p + 1 := by
  simp [planeIdx]

@[simp] theorem curveIdx_val (p : ℕ) : ((curveIdx p : Fin (p + 3)) : ℕ) = p + 2 := by
  simp [curveIdx]

instance (p f d D : ℕ) :
    NeZero ((p + 3) * composedAnswerBitBudget f d D) :=
  ⟨Nat.mul_ne_zero (by omega) (NeZero.ne _)⟩


/-! ### Step 6(a): all block values agree with the shared curve -/

/-- Replace the logical point-answer slot by block prover `i`'s answer.  This lets the step 6(b)
point check circuit evaluate one of step 6(a)'s block equalities. -/
def step6aVirtualAnswers {p A : ℕ} (i : Fin p)
    (answers : Fin (p + 3) → Answer A) : Fin (p + 3) → Answer A :=
  fun prover => if prover = pointIdx p then answers (blockIdx p i) else answers prover

@[simp] theorem step6aVirtualAnswers_point {p A : ℕ} (i : Fin p)
    (answers : Fin (p + 3) → Answer A) :
    step6aVirtualAnswers i answers (pointIdx p) = answers (blockIdx p i) := by
  simp [step6aVirtualAnswers]

@[simp] theorem step6aVirtualAnswers_curve {p A : ℕ} (i : Fin p)
    (answers : Fin (p + 3) → Answer A) :
    step6aVirtualAnswers i answers (curveIdx p) = answers (curveIdx p) := by
  have hne : curveIdx p ≠ pointIdx p := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  simp [step6aVirtualAnswers, hne]

/-- Wire permutation implementing `step6aVirtualAnswers` on the row-major flattened tape. -/
def step6aVirtualWire {p A : ℕ} (i : Fin p) :
    Fin ((p + 3) * A) → Fin ((p + 3) * A) :=
  fun wire =>
    let roleAndBit := finProdFinEquiv.symm wire
    finProdFinEquiv
      (if roleAndBit.1 = pointIdx p then blockIdx p i else roleAndBit.1, roleAndBit.2)

theorem step6aVirtualWire_flatten {p A : ℕ} (i : Fin p)
    (answers : Fin (p + 3) → Answer A) :
    (fun wire => PCP.HarshaSudan.answerFlatten (p + 3) A answers (step6aVirtualWire i wire)) =
      PCP.HarshaSudan.answerFlatten (p + 3) A (step6aVirtualAnswers i answers) := by
  funext wire
  rw [← finProdFinEquiv.apply_symm_apply wire]
  rcases finProdFinEquiv.symm wire with ⟨prover, bit⟩
  by_cases h : prover = pointIdx p <;>
    simp [step6aVirtualWire, step6aVirtualAnswers, PCP.HarshaSudan.answerFlatten_apply, h]


/-! ### Step 6(c): the plane decoder's total-degree validity bit -/

/-- The first tag bit on one composed answer tape. -/
def firstComposedAnswerTagWire {f d D : ℕ} :
    Fin (composedAnswerBitBudget f d D) :=
  Fin.cast (by rfl)
    (finSumFinEquiv (Sum.inl (0 : Fin 2)) :
      Fin (2 + composedAnswerCoeffCount d D * f))

theorem firstComposedAnswerTagWire_apply {f d D : ℕ}
    (bits : Answer (composedAnswerBitBudget f d D)) :
    bits firstComposedAnswerTagWire =
      (PCP.HarshaSudan.splitTape 2 (composedAnswerCoeffCount d D * f) bits).1 0 := by
  change bits (finSumFinEquiv (Sum.inl (0 : Fin 2))) = _
  rfl


/-- Select a canonical field value when the leading validity bit is true, and canonical zero
otherwise. -/
def fieldValiditySelectBitFunction
    {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) :
    Answer (1 + f) → Answer f :=
  fun bits =>
    let parts := PCP.HarshaSudan.splitTape 1 f bits
    if parts.1 0 then parts.2 else encodeFieldBits hK 0

theorem fieldValiditySelectBitFunction_encode
    {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (valid : Bool) (x : K) :
    fieldValiditySelectBitFunction hK
        ((PCP.HarshaSudan.splitTape 1 f).symm (fun _ => valid, encodeFieldBits hK x)) =
      encodeFieldBits hK (if valid then x else 0) := by
  cases valid <;> simp [fieldValiditySelectBitFunction]


/-- Present one validity bit followed by one field encoding to the local selector table. -/
def validityAndFieldWires {N f : ℕ}
    (valid : Fin 1 → Fin N) (field : Fin f → Fin N) : Fin (1 + f) → Fin N :=
  fun wire =>
    match finSumFinEquiv.symm wire with
    | Sum.inl j => valid j
    | Sum.inr j => field j

theorem validityAndFieldWires_apply {N f : ℕ}
    (valid : Fin 1 → Fin N) (field : Fin f → Fin N) (state : Answer N) :
    (fun wire => state (validityAndFieldWires valid field wire)) =
      (PCP.HarshaSudan.splitTape 1 f).symm
        (fun j => state (valid j), fun j => state (field j)) := by
  funext wire
  generalize hw : finSumFinEquiv.symm wire = q
  cases q <;> simp [validityAndFieldWires, PCP.HarshaSudan.splitTape, hw]


/-- One of step 6(a)'s block-versus-curve comparison bits. -/
def step6aBlockCurveCheck
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p f d D : ℕ} (answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D))
    (check : Fin p × K) : Bool :=
  decide
    (ComposedAnswerAlphabet.field
        (decodeComposedAnswerExact K f d D (answers (blockIdx p check.1))) =
      MvPolynomial.eval (fun _ : Fin 1 => check.2)
        (ComposedAnswerAlphabet.curvePoly
          (decodeComposedAnswerExact K f d D (answers (curveIdx p)))))



/-- Encode every semantic answer coefficient-by-coefficient. -/
def encodeComposedAnswerExact {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f d D : ℕ} (hK : Fintype.card K ≤ 2 ^ f)
    (x : ComposedAnswerAlphabet K d D) : Answer (composedAnswerBitBudget f d D) :=
  let k := composedAnswerCoeffCount d D
  let coeffs : Fin k → K :=
    match x with
    | Sum.inl v => fun j => if (j : ℕ) = 0 then v else 0
    | Sum.inr (Sum.inl P) => encodeCoefficientSlots (planeCoeffCount_le d D) P.1
    | Sum.inr (Sum.inr P) => encodeCoefficientSlots (curveCoeffCount_le d D) P.1
  (PCP.HarshaSudan.splitTape 2 (k * f)).symm
    (match x with
      | Sum.inl _ => fieldAnswerTag
      | Sum.inr (Sum.inl _) => planeAnswerTag
      | Sum.inr (Sum.inr _) => curveAnswerTag,
    PCP.HarshaSudan.answerFlatten k f (fun j => encodeFieldBits hK (coeffs j)))

/-- Decoding inverts `encodeComposedAnswerExact`: every answer of the semantic alphabet is recovered
from its encoding. -/
@[simp] theorem decodeComposedAnswerExact_encode
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f d D : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (x : ComposedAnswerAlphabet K d D) :
    decodeComposedAnswerExact K f d D (encodeComposedAnswerExact hK x) = x := by
  rcases x with v | P | P
  · simp [decodeComposedAnswerExact, encodeComposedAnswerExact, fieldAnswerTag,
      decodeFieldChunks, firstComposedCoeffSlot]
  · have hP : P.1.totalDegree ≤ d :=
      (PCP.HarshaSudan.mem_degreeLEPolynomialFinset P.1).mp P.2
    simp only [decodeComposedAnswerExact, encodeComposedAnswerExact,
      Equiv.apply_symm_apply, planeAnswerTag_zero, ↓reduceIte]
    have hcoeff :
        (fun e => decodeFieldChunks K f (composedAnswerCoeffCount d D)
          (PCP.HarshaSudan.answerFlatten (composedAnswerCoeffCount d D) f
            (fun j => encodeFieldBits hK
              (encodeCoefficientSlots (planeCoeffCount_le d D) P.1 j)))
          (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e))) =
        encodeCoefficientBox (dd := d) P.1 := by
      funext e
      rw [decodeFieldChunks, Equiv.symm_apply_apply, decodeFieldBits_encode,
        encodeCoefficientSlots_cast]
    rw [hcoeff, decodeCoefficientBox_encode P.1 hP]
    congr 3
    apply Subtype.ext
    exact boundedPoly_val P.1 hP
  · have hP : P.1.totalDegree ≤ D :=
      (PCP.HarshaSudan.mem_degreeLEPolynomialFinset P.1).mp P.2
    simp only [decodeComposedAnswerExact, encodeComposedAnswerExact,
      Equiv.apply_symm_apply, curveAnswerTag_zero, curveAnswerTag_one]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcoeff :
        (fun e => decodeFieldChunks K f (composedAnswerCoeffCount d D)
          (PCP.HarshaSudan.answerFlatten (composedAnswerCoeffCount d D) f
            (fun j => encodeFieldBits hK
              (encodeCoefficientSlots (curveCoeffCount_le d D) P.1 j)))
          (Fin.castLE (curveCoeffCount_le d D) (coeffBoxFinEquiv 1 D e))) =
        encodeCoefficientBox (dd := D) P.1 := by
      funext e
      rw [decodeFieldChunks, Equiv.symm_apply_apply, decodeFieldBits_encode,
        encodeCoefficientSlots_cast]
    rw [hcoeff, decodeCoefficientBox_encode P.1 hP]
    congr 3
    apply Subtype.ext
    exact boundedPoly_val P.1 hP

/-! ## 3. The composed question space

`MIPVerifier` gives all `p+3` provers one question type, so the four kinds of query of the
composed verifier (proof of Arora–Sudan Lemma 31) are summed.  Each prover is asked the
following:

* prover `i ≤ p` is the block oracle `π'ᵢ`, asked `(qᵢ, xᵢ)` — step 6(a) reads
  `π'ᵢ(qᵢ, xᵢ)`, a single field element, not the whole function;
* the point, plane and curve oracles are all indexed by `V₁`'s random string `R` as well
  (`π_f(R, ·)`, `π_planes(R, ·)`, `π_curves(R, ·)`), which is why `RandTape r` appears in three
  of the four summands.

The curve query is the curve's `m` **coefficient vectors**, not its `m` coefficient polynomials:
`MvPolynomial (Fin 1) F` is infinite, so a question type built from it would have no `Fintype`
instance and could not be a `MIPVerifier` question space at all.  Step 4's curve has degree at
most `k = a₂ + p` (it interpolates `k+1` nodes), so `Fin (k+1)` coefficients lose nothing. -/

/-- **The `p+3` provers' shared question space.** -/
abbrev ComposedQuestion (F : Type) (Q : Type) (m r k : ℕ) : Type :=
  (Q × (Fin m → F)) ⊕ (RandTape r × (Fin m → F)) ⊕
    (RandTape r × PCP.HarshaSudan.HSPlane F m) ⊕ (RandTape r × (Fin m → Fin (k + 1) → F))

/-- The coefficient vector of a curve's coordinate polynomials, truncated at degree `k`. -/
def curveCoeffs {m : ℕ} (k : ℕ) (c : Fin m → MvPolynomial (Fin 1) F) :
    Fin m → Fin (k + 1) → F :=
  fun j i => ((c j)).coeff ((Finsupp.single 0 (i : ℕ)))

/-- The curve rebuilt from its coefficient vectors. -/
def curveOfCoeffs {m : ℕ} (k : ℕ) (v : Fin m → Fin (k + 1) → F) :
    Fin m → MvPolynomial (Fin 1) F :=
  fun j => ∑ i : Fin (k + 1), MvPolynomial.C (v j i) * MvPolynomial.X 0 ^ (i : ℕ)

omit [Fintype F] [DecidableEq F] in
/-- **The curve question loses nothing.**  A univariate polynomial of degree at most `k` is
recovered from its first `k+1` coefficients. -/
theorem curveOfCoeffs_curveCoeffs {m : ℕ} (k : ℕ) (c : Fin m → MvPolynomial (Fin 1) F)
    (hdeg : ∀ j, (c j).totalDegree ≤ k) : curveOfCoeffs k (curveCoeffs k c) = c := by
  classical
  funext j
  refine MvPolynomial.ext _ _ fun n => ?_
  -- A `Finsupp` on the one-element index type is a single.
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, n = Finsupp.single (0 : Fin 1) e := by
    refine ⟨n 0, Finsupp.ext fun a => ?_⟩
    obtain rfl : a = 0 := Subsingleton.elim a 0
    simp
  have hsingle : ∀ i : Fin (k + 1),
      (Finsupp.single (0 : Fin 1) (i : ℕ) = Finsupp.single (0 : Fin 1) e) ↔ (i : ℕ) = e := by
    intro i
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
  have hcoeff : ((curveOfCoeffs k (curveCoeffs k c) j)).coeff ((Finsupp.single (0 : Fin 1) e))
      = ∑ i : Fin (k + 1),
          (if (i : ℕ) = e then ((c j)).coeff ((Finsupp.single (0 : Fin 1) (i : ℕ)))
            else 0) := by
    simp only [curveOfCoeffs, MvPolynomial.coeff_sum, MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, curveCoeffs]
    exact Finset.sum_congr rfl fun i _ => by rw [if_congr (eq_comm.trans (hsingle i)) rfl rfl]
  rw [hcoeff]
  by_cases hle : e ≤ k
  · rw [Finset.sum_eq_single (⟨e, Nat.lt_succ_of_le hle⟩ : Fin (k + 1))]
    · simp
    · intro i _ hne
      have : (i : ℕ) ≠ e := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Beyond degree `k` both sides vanish.
    rw [Nat.not_le] at hle
    have hzero : ((c j)).coeff ((Finsupp.single (0 : Fin 1) e)) = 0 := by
      refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have hsum : ∑ i ∈ (Finsupp.single (0 : Fin 1) e).support,
          (Finsupp.single (0 : Fin 1) e) i = e := by
        show (Finsupp.single (0 : Fin 1) e).sum (fun _ x => x) = e
        exact Finsupp.sum_single_index rfl
      rw [hsum]
      exact lt_of_le_of_lt (hdeg j) hle
    rw [hzero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (i : ℕ) ≠ e := by have := i.isLt; omega
    simp [this]

/-! ## 4. The composed verifier

The four checks of steps 6(a)--(d) of the composed verifier are `composedAccept`, with
completeness `composedAccept_honest` and soundness `composedAcceptanceProb_le_closing`.  This
section builds the question map, the decoding of an arbitrary `MIPVerifier` strategy profile into
a `ComposedProvers`, and the verifier itself. -/

variable {Stmt : Type*} {Q : Type} {m p a₂ r r₂ : ℕ}

/-- **The composed verifier's question map**, steps 2--5 of the composed verifier in the proof of
Arora–Sudan Lemma 31. -/
def composedQuestionAt (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) (i : Fin (p + 3)) :
    ComposedQuestion F Q m r (a₂ + p) :=
  if h : (i : ℕ) < p then Sum.inl (question s.outer ⟨i, h⟩, s.anchors ⟨i, h⟩)
  else if (i : ℕ) = p then Sum.inr (Sum.inl (s.outer, s.ldtPoint))
  else if (i : ℕ) = p + 1 then Sum.inr (Sum.inr (Sum.inl (s.outer, s.plane)))
  else Sum.inr (Sum.inr (Sum.inr (s.outer,
    curveCoeffs (a₂ + p) (composedCurve V₂ ρ circuit s))))

omit [Fintype F] [DecidableEq F] in
@[simp] theorem composedQuestionAt_block (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) (i : Fin p) :
    composedQuestionAt V₂ ρ question circuit s (blockIdx p i) =
      Sum.inl (question s.outer i, s.anchors i) := by
  simp [composedQuestionAt, i.isLt]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem composedQuestionAt_point (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) :
    composedQuestionAt V₂ ρ question circuit s (pointIdx p) =
      Sum.inr (Sum.inl (s.outer, s.ldtPoint)) := by
  simp [composedQuestionAt]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem composedQuestionAt_plane (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) :
    composedQuestionAt V₂ ρ question circuit s (planeIdx p) =
      Sum.inr (Sum.inr (Sum.inl (s.outer, s.plane))) := by
  simp [composedQuestionAt]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem composedQuestionAt_curve (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) :
    composedQuestionAt V₂ ρ question circuit s (curveIdx p) =
      Sum.inr (Sum.inr (Sum.inr (s.outer,
        curveCoeffs (a₂ + p) (composedCurve V₂ ρ circuit s)))) := by
  simp [composedQuestionAt]

/-- The constant provers reading off one answer vector — all `composedAccept` ever needs at a
fixed sample, since each of the `p+3` oracles is consulted at exactly one question there. -/
def constComposedProvers (F : Type) [Field F] [Fintype F] [DecidableEq F] (d D : ℕ)
    {Q : Type} {m r a₂ p : ℕ}
    (answers : Fin (p + 3) → ComposedAnswerAlphabet F d D) :
    ComposedProvers F Q m r a₂ p where
  block i _ _ :=
    ComposedAnswerAlphabet.field (answers (blockIdx p i))
  point _ _ :=
    ComposedAnswerAlphabet.field (answers (pointIdx p))
  planes _ _ :=
    ComposedAnswerAlphabet.planePoly (answers (planeIdx p))
  curves _ _ :=
    ComposedAnswerAlphabet.curvePoly (answers (curveIdx p))


/-- **Decoding an arbitrary `MIPVerifier` strategy profile into §B.2's `p+3` provers.**  This is
the direction soundness needs: every bit-string strategy the `MIPVerifier` admits is one of the
`ComposedProvers` that `composedAcceptanceProb_le_closing` quantifies over. -/
def decodeComposedProvers (F : Type) [Field F] [Fintype F] [DecidableEq F] (f d D : ℕ)
    {Q : Type} {m r a₂ p : ℕ}
    (strat : MIPVerifier.Provers (p + 3) (ComposedQuestion F Q m r (a₂ + p))
      (composedAnswerBitBudget f d D))
    (decode : Answer (composedAnswerBitBudget f d D) → ComposedAnswerAlphabet F d D :=
      decodeComposedAnswerExact F f d D) :
    ComposedProvers F Q m r a₂ p where
  block i q x := ComposedAnswerAlphabet.field
    (decode (strat (blockIdx p i) (Sum.inl (q, x))))
  point R x := ComposedAnswerAlphabet.field
    (decode
      (strat (pointIdx p) (Sum.inr (Sum.inl (R, x)))))
  planes R ℘ := ComposedAnswerAlphabet.planePoly
    (decode
      (strat (planeIdx p) (Sum.inr (Sum.inr (Sum.inl (R, ℘))))))
  curves R c := ComposedAnswerAlphabet.curvePoly
    (decode
      (strat (curveIdx p) (Sum.inr (Sum.inr (Sum.inr (R, curveCoeffs (a₂ + p) c))))))

omit [Fintype F] [DecidableEq F] in
/-- **`composedAccept` only sees the `p+3` answers it reads.**  At a fixed sample each
oracle is consulted at exactly one question, so two prover profiles agreeing there are
indistinguishable. -/
theorem composedAccept_congr (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π π' : ComposedProvers F Q m r a₂ p) (s : ComposedSample F m r r₂ p a₂)
    (hblock : ∀ i, π.block i (question s.outer i) (s.anchors i) =
      π'.block i (question s.outer i) (s.anchors i))
    (hpoint : π.point s.outer s.ldtPoint = π'.point s.outer s.ldtPoint)
    (hplanes : π.planes s.outer s.plane = π'.planes s.outer s.plane)
    (hcurves : π.curves s.outer (composedCurve V₂ ρ circuit s) =
      π'.curves s.outer (composedCurve V₂ ρ circuit s)) :
    composedAccept V₂ ρ question circuit π s ↔
      composedAccept V₂ ρ question circuit π' s := by
  have hcv : ∀ t : F, curveValue V₂ ρ circuit π s t = curveValue V₂ ρ circuit π' s t := by
    intro t; rw [curveValue, curveValue, hcurves]
  have hpv : ∀ t : Fin 2 → F, planeValue π s t = planeValue π' s t := by
    intro t; rw [planeValue, planeValue, hplanes]
  simp only [composedAccept, hcv, hpv, hblock, hpoint]

open scoped Classical in
/-- **The composed `p+3`-prover verifier as a `MIPVerifier`** (proof of
Arora–Sudan Lemma 31, steps 1--6).  `accept` is `composedAccept` verbatim, run on the answers the
`p+3` provers return.  The decoder is a parameter so that other answer encodings can use this same
constructor; the default is `decodeComposedAnswerExact`. -/
def composedMIPVerifier {OrigStmt CircuitStmt : Type*}
    (V₂ : CircuitVerifier F CircuitStmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (f d D : ℕ) {r' : ℕ} (samp : RandTape r' → ComposedSample F m r r₂ p a₂)
    [Fintype Q]
    (decode : Answer (composedAnswerBitBudget f d D) → ComposedAnswerAlphabet F d D :=
      decodeComposedAnswerExact F f d D) :
    MIPVerifier (p + 3) OrigStmt (ComposedQuestion F Q m r (a₂ + p)) r'
      (composedAnswerBitBudget f d D) where
  query := fun φ R' i => composedQuestionAt V₂ ρ (question φ) (circuit φ) (samp R') i
  accept := fun φ R' answers =>
    decide (composedAccept V₂ ρ (question φ) (circuit φ)
      (constComposedProvers F d D (fun i => decode (answers i))) (samp R'))


/-- **The composed verifier accepts exactly when `composedAccept` holds of the decoded
provers.** -/
theorem composedMIPVerifier_accepts_iff [Fintype Q]
    {OrigStmt CircuitStmt : Type*}
    (V₂ : CircuitVerifier F CircuitStmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (f d D : ℕ) {r' : ℕ} (samp : RandTape r' → ComposedSample F m r r₂ p a₂)
    (φ : OrigStmt)
    (strat : MIPVerifier.Provers (p + 3) (ComposedQuestion F Q m r (a₂ + p))
      (composedAnswerBitBudget f d D))
    (R' : RandTape r')
    (decode : Answer (composedAnswerBitBudget f d D) → ComposedAnswerAlphabet F d D :=
      decodeComposedAnswerExact F f d D) :
    (composedMIPVerifier V₂ ρ question circuit f d D samp decode).accepts φ strat R' ↔
      composedAccept V₂ ρ (question φ) (circuit φ)
        (decodeComposedProvers F f d D strat decode) (samp R') := by
  classical
  show decide (composedAccept V₂ ρ (question φ) (circuit φ)
      (constComposedProvers F d D
        (fun i => decode (strat i
          (composedQuestionAt V₂ ρ (question φ) (circuit φ) (samp R') i))))
      (samp R')) = true ↔ _
  rw [decide_eq_true_iff]
  refine composedAccept_congr V₂ ρ (question φ) (circuit φ) _ _ _
    (fun i => ?_) ?_ ?_ ?_ <;>
    simp [constComposedProvers, decodeComposedProvers]

/-! ## 5. Completeness of the composed verifier

`composedAccept_honest` proves that the honest `p+3` provers pass all four checks on
*every* sample.  This section shows that those honest oracles are representable as a
bit-string `MIPVerifier` strategy profile: the block and point answers are single field elements,
and the plane and curve answers are polynomials of degree `≤ d` and `≤ D = kd`, so all four land
in `ComposedAnswerAlphabet` and survive `encode`/`decode`. -/

/-- The honest `p+3`-prover strategy, bit-encoded. -/
def honestComposedStrategy (F : Type) [Field F] [Fintype F] [DecidableEq F] (fbits d D : ℕ)
    {Q : Type} {m r a₂ p : ℕ} (hF : Fintype.card F ≤ 2 ^ fbits)
    (blockPoly : Fin p → Q → MvPolynomial (Fin m) F)
    (f : RandTape r → MvPolynomial (Fin m) F) :
    MIPVerifier.Provers (p + 3) (ComposedQuestion F Q m r (a₂ + p))
      (composedAnswerBitBudget fbits d D) :=
  fun i q =>
    match q with
    | Sum.inl (qq, x) =>
        if h : (i : ℕ) < p then
          encodeComposedAnswerExact hF (Sum.inl (MvPolynomial.eval x (blockPoly ⟨i, h⟩ qq)))
        else encodeComposedAnswerExact hF (Sum.inl 0)
    | Sum.inr (Sum.inl (R, x)) =>
        encodeComposedAnswerExact hF (Sum.inl (MvPolynomial.eval x (f R)))
    | Sum.inr (Sum.inr (Sum.inl (R, ℘))) =>
        encodeComposedAnswerExact hF
          (Sum.inr (Sum.inl (boundedPoly F 2 d (PCP.HarshaSudan.HSPlane.restrict ℘ (f R)))))
    | Sum.inr (Sum.inr (Sum.inr (R, v))) =>
        encodeComposedAnswerExact hF
          (Sum.inr (Sum.inr (boundedPoly F 1 D
            (MvPolynomial.bind₁ (curveOfCoeffs (a₂ + p) v) (f R)))))

/-- **The honest strategy decodes to the honest provers**, at every question the composed
verifier asks.  The three side conditions are the degree facts that make the honest
answers fit the finite answer alphabet at all. -/
theorem decodeComposedProvers_honest
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (circuit : RandTape r → Stmt) (fbits d D : ℕ)
    (hF : Fintype.card F ≤ 2 ^ fbits)
    (blockPoly : Fin p → Q → MvPolynomial (Fin m) F)
    (f : RandTape r → MvPolynomial (Fin m) F)
    (hplanedeg : ∀ (R : RandTape r) (℘ : PCP.HarshaSudan.HSPlane F m),
      (PCP.HarshaSudan.HSPlane.restrict ℘ (f R)).totalDegree ≤ d)
    (hcurvek : ∀ (s : ComposedSample F m r r₂ p a₂) (j : Fin m),
      (composedCurve V₂ ρ circuit s j).totalDegree ≤ a₂ + p)
    (hcurveD : ∀ s : ComposedSample F m r r₂ p a₂,
      (MvPolynomial.bind₁ (composedCurve V₂ ρ circuit s) (f s.outer)).totalDegree ≤ D)
    (s : ComposedSample F m r r₂ p a₂) :
    (∀ (i : Fin p) (q : Q) (x : Fin m → F),
        (decodeComposedProvers F fbits d D
          (honestComposedStrategy F fbits d D (a₂ := a₂) hF blockPoly f)).block i q x =
          (honestProvers blockPoly f a₂).block i q x) ∧
      (∀ (R : RandTape r) (x : Fin m → F),
        (decodeComposedProvers F fbits d D
          (honestComposedStrategy F fbits d D (a₂ := a₂) hF blockPoly f)).point R x =
          (honestProvers blockPoly f a₂).point R x) ∧
      (∀ (R : RandTape r) (℘ : PCP.HarshaSudan.HSPlane F m),
        (decodeComposedProvers F fbits d D
          (honestComposedStrategy F fbits d D (a₂ := a₂) hF blockPoly f)).planes R ℘ =
          (honestProvers blockPoly f a₂).planes R ℘) ∧
      (decodeComposedProvers F fbits d D
          (honestComposedStrategy F fbits d D (a₂ := a₂) hF blockPoly f)).curves s.outer
          (composedCurve V₂ ρ circuit s) =
        (honestProvers blockPoly f a₂).curves s.outer (composedCurve V₂ ρ circuit s) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i q x
    simp [decodeComposedProvers, honestComposedStrategy, honestProvers, blockIdx,
      decodeComposedAnswerExact_encode]
  · intro R x
    simp [decodeComposedProvers, honestComposedStrategy, honestProvers,
      decodeComposedAnswerExact_encode]
  · intro R ℘
    simp only [decodeComposedProvers, honestComposedStrategy, honestProvers,
      decodeComposedAnswerExact_encode, ComposedAnswerAlphabet.planePoly_plane]
    exact boundedPoly_val _ (hplanedeg R ℘)
  · simp only [decodeComposedProvers, honestComposedStrategy, honestProvers,
      decodeComposedAnswerExact_encode, ComposedAnswerAlphabet.curvePoly_curve]
    rw [curveOfCoeffs_curveCoeffs (a₂ + p) _ (hcurvek s)]
    exact boundedPoly_val _ (hcurveD s)

/-- **Completeness of the composed `p+3`-prover verifier**: the honest
provers pass all four checks on every random string, so the acceptance probability is `1`. -/
theorem composedMIPVerifier_completenessAtLeast [Fintype Q]
    {OrigStmt CircuitStmt : Type*}
    (V₂ : CircuitVerifier F CircuitStmt m a₂ r₂)
    (hV₂ : ∀ (C : CircuitStmt) (P : MvPolynomial (Fin m) F), V₂.Satisfies C P →
      ∀ R : RandTape r₂, V₂.accept C R (V₂.transcript C R P) = true)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (fbits d D : ℕ) {r' : ℕ} (samp : RandTape r' → ComposedSample F m r r₂ p a₂)
    (hF : Fintype.card F ≤ 2 ^ fbits)
    (blockPoly : OrigStmt → Fin p → Q → MvPolynomial (Fin m) F)
    (f : OrigStmt → RandTape r → MvPolynomial (Fin m) F)
    (Lang : OrigStmt → Prop)
    (hblock : ∀ (φ : OrigStmt), Lang φ → ∀ (R : RandTape r) (i : Fin p),
      blockPoly φ i (question φ R i) = ρ.pullback i (f φ R))
    (hsat : ∀ (φ : OrigStmt), Lang φ → ∀ R : RandTape r,
      V₂.Satisfies (circuit φ R) (f φ R))
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hplanedeg : ∀ (φ : OrigStmt), Lang φ → ∀ (R : RandTape r)
      (℘ : PCP.HarshaSudan.HSPlane F m),
      (PCP.HarshaSudan.HSPlane.restrict ℘ (f φ R)).totalDegree ≤ d)
    (hcurvek : ∀ (φ : OrigStmt), Lang φ →
      ∀ (s : ComposedSample F m r r₂ p a₂) (j : Fin m),
      (composedCurve V₂ ρ (circuit φ) s j).totalDegree ≤ a₂ + p)
    (hcurveD : ∀ (φ : OrigStmt), Lang φ → ∀ s : ComposedSample F m r r₂ p a₂,
      (MvPolynomial.bind₁ (composedCurve V₂ ρ (circuit φ) s) (f φ s.outer)).totalDegree ≤ D) :
    (composedMIPVerifier V₂ ρ question circuit fbits d D samp).CompletenessAtLeast 1 Lang := by
  classical
  intro φ hφ
  refine ⟨honestComposedStrategy F fbits d D (a₂ := a₂) hF (blockPoly φ) (f φ), ?_⟩
  have hall : ∀ R' : RandTape r',
      (composedMIPVerifier V₂ ρ question circuit fbits d D samp).accepts φ
        (honestComposedStrategy F fbits d D (a₂ := a₂) hF (blockPoly φ) (f φ)) R' := by
    intro R'
    rw [composedMIPVerifier_accepts_iff]
    obtain ⟨hb, hp, hpl, hc⟩ :=
      decodeComposedProvers_honest V₂ ρ (circuit φ) fbits d D hF (blockPoly φ) (f φ)
        (hplanedeg φ hφ) (hcurvek φ hφ) (hcurveD φ hφ) (samp R')
    refine (composedAccept_congr V₂ ρ (question φ) (circuit φ) _
      (honestProvers (blockPoly φ) (f φ) a₂)
      (samp R') (fun i => hb i _ _) (hp _ _) (hpl _ _) hc).2 ?_
    exact composedAccept_honest V₂ hV₂ ρ (question φ) (circuit φ) (blockPoly φ) (f φ)
      (hblock φ hφ) (hsat φ hφ) (samp R')
      (curveCoord_injOn hforced ⟨(samp R').t₁, (samp R').t₁_nonForced⟩)
  have hrw : (composedMIPVerifier V₂ ρ question circuit fbits d D samp).acceptanceProb φ
      (honestComposedStrategy F fbits d D (a₂ := a₂) hF (blockPoly φ) (f φ))
      = Probability.eventProb (fun _ : RandTape r' => True) := by
    apply congrArg Probability.eventProb
    funext R'
    exact propext ⟨fun _ => trivial, fun _ => hall R'⟩
  rw [hrw, Probability.eventProb_const]
  simp [Probability.propIndicator]

/-! ## 6. Soundness of the composed verifier

Soundness is `composedAcceptanceProb`'s bound, transported along two things: the decoding of a
bit-string strategy into `ComposedProvers` (`composedMIPVerifier_accepts_iff`), and the tape
sampler's slack (`exists_tapeSampler`).  `SoundnessBelow` is strict, which is where the last unit
of the constant `α` goes. -/

/-- **Soundness of the composed `p+3`-prover verifier**, given §B.2's bound on
`composedAcceptanceProb` and a sampler for the composed random string. -/
theorem composedMIPVerifier_soundnessBelow [Fintype Q]
    {OrigStmt CircuitStmt : Type*}
    (V₂ : CircuitVerifier F CircuitStmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (fbits d D : ℕ) {r' : ℕ} (samp : RandTape r' → ComposedSample F m r r₂ p a₂)
    (Lang : OrigStmt → Prop) (bound slack sound : ℝ)
    (hB2 : ∀ (φ : OrigStmt), ¬ Lang φ → ∀ π : ComposedProvers F Q m r a₂ p,
      composedAcceptanceProb V₂ ρ (question φ) (circuit φ) π ≤ bound)
    (hsamp : ∀ E : ComposedSample F m r r₂ p a₂ → Prop,
      Probability.eventProb (fun R' : RandTape r' => E (samp R')) ≤ Probability.eventProb E + slack)
    (hsound : bound + slack < sound) :
    (composedMIPVerifier V₂ ρ question circuit fbits d D samp).SoundnessBelow sound Lang := by
  classical
  intro φ hφ strat
  have h1 : (composedMIPVerifier V₂ ρ question circuit fbits d D samp).acceptanceProb φ strat
      = Probability.eventProb (fun R' : RandTape r' =>
          composedAccept V₂ ρ (question φ) (circuit φ)
            (decodeComposedProvers F fbits d D strat) (samp R')) := by
    apply congrArg Probability.eventProb
    funext R'
    exact propext
      (composedMIPVerifier_accepts_iff V₂ ρ question circuit fbits d D samp φ strat R')
  rw [h1]
  have h2 := hsamp (fun s => composedAccept V₂ ρ (question φ) (circuit φ)
    (decodeComposedProvers F fbits d D strat) s)
  have h3 := hB2 φ hφ (decodeComposedProvers F fbits d D strat)
  rw [composedAcceptanceProb] at h3
  linarith

/-! ## 7. §B.2's bound on `composedAcceptanceProb`

The five-case soundness analysis in the proof of Arora–Sudan Lemma 31, summed and averaged, is
`composedAcceptanceProb_le_closing` in `PCP.HarshaSudan.AroraSudan.B2`.  That theorem takes a
long list of inputs — `V₂`'s specification, `V₁`'s arithmetization, Theorem 17's off-list bound,
and the field-size side conditions — which have to be supplied at one common parameter schedule;
`composedAcceptanceProb_le_of_outerSoundness` below states the bound this file needs in terms of
them.

Two stronger forms of these inputs would be false.  The curve-degree bound is needed only for
the curves `curveOf` (it is `bind₁_curveOf_totalDegree_le` at the paper's `kd`): the same bound
for *all* coordinate families, `∀ c j, j.totalDegree ≤ d → (bind₁ c j).totalDegree ≤ D`, is
contradictory for `m, d ≥ 1`
(`not_forall_bind₁_totalDegree_le`).  And a block oracle need not agree with *any* degree-`d`
polynomial on a `ρ²` fraction of points, so the decoding list cannot be assumed nonempty; it is
padded instead.

`houter` below is `V₁`'s soundness, an input to the composition. -/

/-- **The composed verifier's soundness bound** (the conclusion of the proof of Arora–Sudan
Lemma 31), in the form the composed verifier above uses.

The bound does not hold for an *arbitrary* `V₂` and an arbitrary prover family `π` with only
`V₁`'s soundness as a hypothesis: a `V₂` that always accepts, or a curve prover answering with
polynomials of unbounded degree, breaks it.  The hypotheses are therefore the following, each
either an input to the composition or a parameter condition the schedule must meet:

* `hV₂` — `V₂.Spec d e₂`, the verifier of Arora–Safra Theorem 3.5 (Arora–Sudan §B.2: "*the
  verifier is exactly the one given by [6]*"), an input;
* `harith` — the arithmetization link from `V₂.Satisfies` to the outer verdict, a property of
  `V₁`'s arithmetization (step 1), an input;
* `hgdeg` — the curve prover answers with polynomials of degree at most `kd`.  This is an
  *answer-format* constraint, not an assumption about prover behaviour: the composed verifier's
  answer alphabet is `ComposedAnswerAlphabet`, whose curve component is
  `degreeLEPolynomialFinset F 1 D`, so the encoding enforces it, and
  `exists_composedVerifier_at_cubeScale` (in `PCP.HarshaSudan.AroraSudan.Lemma5CS`) proves it;
* `hplanes` — likewise for the plane oracle;
* `hfield`, `hmean`, `hunion`, `hβ`, `hβb`, `hcurve`, `hinner` — the field-size and parameter
  side conditions, to be met by the schedule.

Theorem 17's constants are explicit parameters `c₀`, `c₁`, `h11`, in the same shape
`aroraSudan_reconstruction_composedAcceptanceProb_le` uses, and `hfield` is stated at those
constants; callers obtain them from `Certificate.exists_planePointCertificate`.  Quantifying
`hfield` over all constants instead, `∀ c₀ c₁, c₀·d·(m/ρ)^{c₁} ≤ |F|`, would make it
contradictory whenever `d ≥ 1` (take `c₁ = 0` and `c₀ > |F|/d`).  The heavy lists are
constructed, not assumed: `aroraSudan_reconstruction_composedAcceptanceProb_le` in
`PCP.HarshaSudan.AroraSudan.B1` builds them and decodes from a padded list.

`houter` is `V₁`'s soundness, an input to the composition. -/
theorem composedAcceptanceProb_le_of_outerSoundness [Fintype Q] [DecidableEq Q]
    (c₀ c₁ : ℕ)
    (h11 : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 → 0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
        ((PCP.HarshaSudan.degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PCP.HarshaSudan.PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PCP.HarshaSudan.PlanesOracleDegreeLE fp d → PCP.HarshaSudan.IsHeavyList f d (δ / 2) L →
          Probability.eventProb (PCP.HarshaSudan.outsideListAccepts f fp L) ≤ δ)
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) {e₂ : ℝ} (hV₂ : V₂.Spec d e₂) (he₂ : 0 ≤ e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    {A : Type} (outerAccept : RandTape r → (Fin p → A) → Bool) (e : ℝ) (he : 0 < e)
    (houter : ∀ σ : Fin p → Q → A,
      Probability.eventProb
        (fun R : RandTape r => outerAccept R (fun i => σ i (question R i)) = true) ≤ e)
    (π : ComposedProvers F Q m r a₂ p)
    (hrho1 : e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) ≤ 1) (hd : 0 < d)
    (t₀ : NonForcedParam F (a₂ + p)) (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (R : RandTape r) (forced : Fin (a₂ + p) → (Fin m → F))
      (t : NonForcedParam F (a₂ + p)) (w : Fin m → F),
      (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (hplanes : ∀ R : RandTape r, PCP.HarshaSudan.PlanesOracleDegreeLE (π.planes R) d)
    (hfield : (c₀ : ℝ) * d *
      ((m : ℝ) / e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ c₁ ≤ (Fintype.card F : ℝ))
    (hmean : (4 : ℝ) * (d + 1) ≤
      (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) * (Fintype.card F : ℝ))
    (hunion : ((PCP.HarshaSudan.degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-((e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log ((e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1)
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) ^ 2)
    (hβb : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ ((e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) ^ 2)
    (decode : Fin p → MvPolynomial (Fin m) F → A)
    (harith : ∀ (R : RandTape r) (j : MvPolynomial (Fin m) F),
      (∀ i, ρ.pullback i j ∈
        blockHeavyList π d (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) i (question R i)) →
      V₂.Satisfies (circuit R) j →
      outerAccept R (fun i => decode i (ρ.pullback i j)) = true)
    (hcurve : ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) ≤
      (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2)
    (hinner : e₂ ≤ (e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      (13 + 4 * 2 ^ p) * e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) := by
  classical
  have hrho : (0 : ℝ) < e ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) := Real.rpow_pos_of_pos he _
  have hkdnn : (0 : ℝ) ≤ ((d * (a₂ + p) : ℕ) : ℝ) /
      (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by positivity
  refine (aroraSudan_reconstruction_composedAcceptanceProb_le c₀ c₁ h11 V₂ hV₂ he₂ ρ question
    circuit outerAccept e houter π _ hrho hrho1 hd t₀ hforced hgdeg hfield hmean hunion
    hplanes hβ hβb decode harith _ _ le_rfl hkdnn).trans ?_
  exact aroraSudan_case_sum p e _ _ e₂ he hcurve hinner

/-! ## 8. Randomness accounting

`ComposedSample` is a product of six factors, five of them powers of `|F|` or of two and the
sixth `|F| − (a₂+p)`.

The field size is only bounded by a power of two, not equal to one.  By `exists_tapeSampler`
the composed sample space need not be a power of two, so nothing is gained by insisting
`|F| = 2^{fbits}` — and a great deal is lost: that equality forces `char F = 2`, in which
`1, …, a₂+p` are *not* distinct, so `Function.Injective (forcedCoord F (a₂+p))` — which §B.2's
curve nondegeneracy needs — becomes false as soon as `a₂+p ≥ 2`.  With `≤`, `F` may be a large
prime field.  No injectivity hypothesis on the forced nodes is needed here:
`NonForcedParam F k` is a *subtype* of `F`, so its cardinality is at most `|F|` whatever the
forced nodes do. -/

/-- **The composed sample's cardinality.**  `2^r` for `V₁`, `2^{r₂}` for `V₂`, and `pm + 3m + 2 + 1`
field coordinates for the `p` anchors, the plane, its parameters and the curve's anchor
parameter. -/
theorem card_composedSample_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m r r₂ p a₂ fbits : ℕ) (hcard : Fintype.card F ≤ 2 ^ fbits) :
    Fintype.card (ComposedSample F m r r₂ p a₂) ≤
      2 ^ (r + r₂ + fbits * (p * m + 3 * m + 2 + 1)) := by
  classical
  have hcong : Fintype.card (ComposedSample F m r r₂ p a₂) =
      Fintype.card (RandTape r × RandTape r₂ × (Fin p → (Fin m → F)) ×
        PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) × NonForcedParam F (a₂ + p)) :=
    Fintype.card_congr (composedSampleEquiv F m r r₂ p a₂)
  rw [hcong]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hNF : Fintype.card (NonForcedParam F (a₂ + p)) ≤ 2 ^ fbits :=
    le_trans (Fintype.card_subtype_le _) hcard
  have hbool : Fintype.card Bool = 2 := rfl
  rw [hbool]
  calc 2 ^ r * (2 ^ r₂ * ((Fintype.card F ^ m) ^ p *
        (Fintype.card F ^ m * (Fintype.card F ^ m * Fintype.card F ^ m) *
          (Fintype.card F ^ 2 * Fintype.card (NonForcedParam F (a₂ + p))))))
      ≤ 2 ^ r * (2 ^ r₂ * (((2 ^ fbits) ^ m) ^ p *
        ((2 ^ fbits) ^ m * ((2 ^ fbits) ^ m * (2 ^ fbits) ^ m) *
          ((2 ^ fbits) ^ 2 * 2 ^ fbits)))) := by
        gcongr
    _ = 2 ^ (r + r₂ + fbits * (p * m + 3 * m + 2 + 1)) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring

/-- **The composed sample's bit count.**  `r` bits for `V₁`, `r₂` for `V₂`, and `fbits` per field
coordinate for the `p` anchors, the plane, its parameters and the curve's anchor parameter. -/
theorem clog_card_composedSample_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m r r₂ p a₂ fbits : ℕ) (hcard : Fintype.card F ≤ 2 ^ fbits) :
    Nat.clog 2 (Fintype.card (ComposedSample F m r r₂ p a₂)) ≤
      r + r₂ + fbits * (p * m + 3 * m + 2 + 1) :=
  Nat.clog_le_of_le_pow (card_composedSample_le F m r r₂ p a₂ fbits hcard)

/-! ## 9. The composed verifier at one input length

Everything above combines into: from `V₂`, the honest global oracle, and a bound on
`composedAcceptanceProb`, a `(p+3)`-prover `MIPVerifier` with perfect completeness and strict
soundness below any threshold exceeding that bound by more than the sampler's slack. -/

/-- **The composed verifier, assembled.** -/
theorem exists_composedMIPVerifier [Fintype Q] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    {OrigStmt CircuitStmt : Type*}
    (V₂ : CircuitVerifier F CircuitStmt m a₂ r₂)
    (hV₂c : ∀ (C : CircuitStmt) (P : MvPolynomial (Fin m) F), V₂.Satisfies C P →
      ∀ R : RandTape r₂, V₂.accept C R (V₂.transcript C R P) = true)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (fbits d D t : ℕ)
    (hF : Fintype.card F ≤ 2 ^ fbits)
    (blockPoly : OrigStmt → Fin p → Q → MvPolynomial (Fin m) F)
    (f : OrigStmt → RandTape r → MvPolynomial (Fin m) F)
    (Lang : OrigStmt → Prop)
    (hblock : ∀ (φ : OrigStmt), Lang φ → ∀ (R : RandTape r) (i : Fin p),
      blockPoly φ i (question φ R i) = ρ.pullback i (f φ R))
    (hsat : ∀ (φ : OrigStmt), Lang φ → ∀ R : RandTape r,
      V₂.Satisfies (circuit φ R) (f φ R))
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hplanedeg : ∀ (φ : OrigStmt), Lang φ → ∀ (R : RandTape r)
      (℘ : PCP.HarshaSudan.HSPlane F m),
      (PCP.HarshaSudan.HSPlane.restrict ℘ (f φ R)).totalDegree ≤ d)
    (hcurvek : ∀ (φ : OrigStmt), Lang φ →
      ∀ (s : ComposedSample F m r r₂ p a₂) (j : Fin m),
      (composedCurve V₂ ρ (circuit φ) s j).totalDegree ≤ a₂ + p)
    (hcurveD : ∀ (φ : OrigStmt), Lang φ → ∀ s : ComposedSample F m r r₂ p a₂,
      (MvPolynomial.bind₁ (composedCurve V₂ ρ (circuit φ) s) (f φ s.outer)).totalDegree ≤ D)
    (bound sound : ℝ)
    (hB2 : ∀ (φ : OrigStmt), ¬ Lang φ → ∀ π : ComposedProvers F Q m r a₂ p,
      composedAcceptanceProb V₂ ρ (question φ) (circuit φ) π ≤ bound)
    (hsound : bound + (1 : ℝ) / 2 ^ t < sound) :
    ∃ (r' : ℕ) (V : MIPVerifier (p + 3) OrigStmt
        (ComposedQuestion F Q m r (a₂ + p)) r' (composedAnswerBitBudget fbits d D)),
      r' ≤ Nat.clog 2 (Fintype.card (ComposedSample F m r r₂ p a₂)) + t ∧
      V.CompletenessAtLeast 1 Lang ∧ V.SoundnessBelow sound Lang := by
  obtain ⟨r', samp, hr', hslack⟩ := exists_tapeSampler (ComposedSample F m r r₂ p a₂) t
  refine ⟨r', composedMIPVerifier V₂ ρ question circuit fbits d D samp, hr', ?_, ?_⟩
  · exact composedMIPVerifier_completenessAtLeast V₂ hV₂c ρ question circuit fbits d D samp hF
      blockPoly f Lang hblock hsat hforced hplanedeg hcurvek hcurveD
  · exact composedMIPVerifier_soundnessBelow V₂ ρ question circuit fbits d D samp Lang bound
      ((1 : ℝ) / 2 ^ t) sound hB2 hslack hsound

end

end AroraSudan
end
end PCP.HarshaSudan
