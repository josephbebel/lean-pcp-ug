import PCP.BGHSV05.AdditiveFFT.SubspaceSparsity
import PCP.BGHSV05.AdditiveFFT.ButterflyLayer
import PCP.BGHSV05.AdditiveFFT.InverseCircuit
import Mathlib.Algebra.Polynomial.Div

/-!
# Fast monomial-to-novel-basis conversion circuit

This module converts the monomial coefficients of a polynomial of degree below `2 ^ i` into its
coefficients in the additive novel basis, by recursively dividing by the additive subspace
polynomials and recursing on remainder and quotient. Each division is a program of sparse
triangular field updates; Proposition 5.4 (the sparse support of the subspace polynomials)
makes each division cheap. The resulting shared Boolean circuit
`monomialToNovelSharedCircuit` computes the conversion exactly
(`monomialToNovelSharedCircuit_eval`) with `2 ^ i · (i + 1)² · b · 2b` gates
(`monomialToNovelSharedCircuit_size_le`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- Synthesize a polynomial from the first `2^i` monomial coefficients. -/
noncomputable def monomialPolynomialPrefix {F : Type} [Field F]
    (i : ℕ) (coeff : ℕ → F) : Polynomial F :=
  ∑ k ∈ Finset.range (2 ^ i), Polynomial.C (coeff k) * Polynomial.X ^ k

theorem monomialPolynomialPrefix_coeff
    {F : Type} [Field F] (i : ℕ) (coeff : ℕ → F) (k : ℕ) :
    (monomialPolynomialPrefix i coeff).coeff k =
      if k < 2 ^ i then coeff k else 0 := by
  classical
  simp [monomialPolynomialPrefix, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

theorem monomialPolynomialPrefix_natDegree_lt
    {F : Type} [Field F] (i : ℕ) (coeff : ℕ → F) :
    (monomialPolynomialPrefix i coeff).natDegree < 2 ^ i := by
  by_cases hp : monomialPolynomialPrefix i coeff = 0
  · rw [hp, Polynomial.natDegree_zero]
    positivity
  · rw [Polynomial.natDegree_lt_iff_degree_lt hp,
      Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [monomialPolynomialPrefix_coeff]
    simp [not_lt.mpr hk]

/-- A polynomial of degree below `2^i` is recovered from that many monomial coefficients. -/
theorem monomialPolynomialPrefix_coeffs_eq
    {F : Type} [Field F] (i : ℕ) (p : Polynomial F)
    (hp : p.natDegree < 2 ^ i) :
    monomialPolynomialPrefix i (fun k => p.coeff k) = p := by
  ext k
  rw [monomialPolynomialPrefix_coeff]
  by_cases hk : k < 2 ^ i
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le hp (not_lt.mp hk))

/-- The remainder of the degree-below-`2 ^ (i + 1)` monomial polynomial modulo the level-`i`
subspace polynomial (the low block of the conversion recursion). -/
noncomputable def monomialSubspaceRemainder
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    Polynomial F :=
  monomialPolynomialPrefix (i + 1) coeff %ₘ additiveSubspacePolynomial v i

/-- The quotient of the degree-below-`2 ^ (i + 1)` monomial polynomial by the level-`i` subspace
polynomial (the high block of the conversion recursion). -/
noncomputable def monomialSubspaceQuotient
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    Polynomial F :=
  monomialPolynomialPrefix (i + 1) coeff /ₘ additiveSubspacePolynomial v i

theorem monomialSubspaceRemainder_natDegree_lt
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (monomialSubspaceRemainder v i coeff).natDegree < 2 ^ i := by
  have hmonic := (additiveSubspacePolynomial_isMonicOfDegree v i).monic
  have hne : additiveSubspacePolynomial v i ≠ 1 := by
    intro h
    have hdegree := (additiveSubspacePolynomial_isMonicOfDegree v i).natDegree_eq
    rw [h, Polynomial.natDegree_one] at hdegree
    have hpos : 0 < 2 ^ i := by positivity
    omega
  simpa [monomialSubspaceRemainder,
    (additiveSubspacePolynomial_isMonicOfDegree v i).natDegree_eq] using
    Polynomial.natDegree_modByMonic_lt
      (monomialPolynomialPrefix (i + 1) coeff) hmonic hne

theorem monomialSubspaceQuotient_natDegree_lt
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (monomialSubspaceQuotient v i coeff).natDegree < 2 ^ i := by
  rw [monomialSubspaceQuotient,
    Polynomial.natDegree_divByMonic _
      (additiveSubspacePolynomial_isMonicOfDegree v i).monic,
    (additiveSubspacePolynomial_isMonicOfDegree v i).natDegree_eq]
  have hp := monomialPolynomialPrefix_natDegree_lt (i + 1) coeff
  rw [pow_succ] at hp
  omega

/-- The paper's divide-and-recurse identity at one monomial-to-novel conversion level. -/
theorem monomialPolynomialPrefix_split
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    monomialPolynomialPrefix (i + 1) coeff =
      monomialPolynomialPrefix i
          (fun k => (monomialSubspaceRemainder v i coeff).coeff k) +
        additiveSubspacePolynomial v i *
          monomialPolynomialPrefix i
            (fun k => (monomialSubspaceQuotient v i coeff).coeff k) := by
  rw [monomialPolynomialPrefix_coeffs_eq i
      (monomialSubspaceRemainder v i coeff)
      (monomialSubspaceRemainder_natDegree_lt v i coeff),
    monomialPolynomialPrefix_coeffs_eq i
      (monomialSubspaceQuotient v i coeff)
      (monomialSubspaceQuotient_natDegree_lt v i coeff)]
  exact (Polynomial.modByMonic_add_div
    (monomialPolynomialPrefix (i + 1) coeff)
    (additiveSubspacePolynomial v i)).symm

/-- Decode two field blocks and replace the first value by `target + a * source`. -/
noncomputable def fieldAddConstMulBitMap
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (bits : Fin (b + b) → Bool) : Fin b → Bool :=
  let target := additiveDecodeBits enc hinj hcard (additivePairLowerBits bits)
  let source := additiveDecodeBits enc hinj hcard (additivePairUpperBits bits)
  enc (target + a * source)

theorem fieldAddConstMulBitMap_zero
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a : F) :
    fieldAddConstMulBitMap enc hinj hcard a (fun _ => false) =
      fun _ => false := by
  have hlower : additivePairLowerBits (fun _ : Fin (b + b) => false) =
      fun _ => false := by
    rfl
  have hupper : additivePairUpperBits (fun _ : Fin (b + b) => false) =
      fun _ => false := by
    rfl
  funext j
  simp only [fieldAddConstMulBitMap, hlower, hupper]
  rw [additiveDecodeBits_zero enc hinj hadd hcard]
  simpa only [mul_zero, add_zero] using congrFun (additiveEncoding_zero enc hadd) j

theorem fieldAddConstMulBitMap_xor
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (x y : Fin (b + b) → Bool) :
    fieldAddConstMulBitMap enc hinj hcard a (fun i => x i ^^ y i) =
      fun j =>
        fieldAddConstMulBitMap enc hinj hcard a x j ^^
          fieldAddConstMulBitMap enc hinj hcard a y j := by
  have hlower :
      additivePairLowerBits (fun i => x i ^^ y i) =
        fun j => additivePairLowerBits x j ^^ additivePairLowerBits y j := by
    rfl
  have hupper :
      additivePairUpperBits (fun i => x i ^^ y i) =
        fun j => additivePairUpperBits x j ^^ additivePairUpperBits y j := by
    rfl
  funext j
  simp only [fieldAddConstMulBitMap]
  rw [hlower, hupper,
    additiveDecodeBits_xor enc hinj hadd hcard,
    additiveDecodeBits_xor enc hinj hadd hcard]
  have hfield :
      (additiveDecodeBits enc hinj hcard (additivePairLowerBits x) +
          additiveDecodeBits enc hinj hcard (additivePairLowerBits y)) +
        a * (additiveDecodeBits enc hinj hcard (additivePairUpperBits x) +
          additiveDecodeBits enc hinj hcard (additivePairUpperBits y)) =
      (additiveDecodeBits enc hinj hcard (additivePairLowerBits x) +
          a * additiveDecodeBits enc hinj hcard (additivePairUpperBits x)) +
        (additiveDecodeBits enc hinj hcard (additivePairLowerBits y) +
          a * additiveDecodeBits enc hinj hcard (additivePairUpperBits y)) := by
    ring
  rw [hfield]
  exact hadd _ _ j

/-- The shared XOR circuit for one fixed field update. -/
noncomputable def fieldAddConstMulSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a : F) :
    SharedBinaryEncoderCircuit (b + b) b :=
  xorHomSharedCircuit (fieldAddConstMulBitMap enc hinj hcard a)

theorem fieldAddConstMulSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (bits : Fin (b + b) → Bool) :
    (fieldAddConstMulSharedCircuit enc hinj hcard a).evalOutputs bits =
      fieldAddConstMulBitMap enc hinj hcard a bits := by
  exact xorHomSharedCircuit_eval _
    (fieldAddConstMulBitMap_zero enc hinj hadd hcard a)
    (fieldAddConstMulBitMap_xor enc hinj hadd hcard a) bits

theorem fieldAddConstMulSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a : F) :
    (fieldAddConstMulSharedCircuit enc hinj hcard a).size ≤ b * (b + b) := by
  exact xorHomSharedCircuit_size_le _

theorem fieldAddConstMulBitMap_encode_pair
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a target source : F) :
    fieldAddConstMulBitMap enc hinj hcard a
        (Fin.append (enc target) (enc source)) =
      enc (target + a * source) := by
  have hlower :
      additivePairLowerBits (Fin.append (enc target) (enc source)) = enc target := by
    funext j
    exact Fin.append_left _ _ j
  have hupper :
      additivePairUpperBits (Fin.append (enc target) (enc source)) = enc source := by
    funext j
    exact Fin.append_right _ _ j
  unfold fieldAddConstMulBitMap
  rw [hlower, hupper, additiveDecodeBits_encode, additiveDecodeBits_encode]

theorem fieldAddConstMulSharedCircuit_eval_encode_pair
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a target source : F) :
    (fieldAddConstMulSharedCircuit enc hinj hcard a).evalOutputs
        (Fin.append (enc target) (enc source)) =
      enc (target + a * source) := by
  rw [fieldAddConstMulSharedCircuit_eval enc hinj hadd hcard]
  exact fieldAddConstMulBitMap_encode_pair enc hinj hcard a target source

/-- Replace one field value in a vector by that value plus a fixed multiple of another value. -/
def fieldAddConstMulUpdate
    {F : Type} [Add F] [Mul F] {n : ℕ} (a : F) (target source : Fin n)
    (q : Fin n → F) : Fin n → F :=
  fun v => if v = target then q target + a * q source else q v

/-- Select the target and source field blocks for one sparse vector update. -/
def fieldAddConstMulUpdateInputIndex {b n : ℕ} (target source : Fin n) :
    Fin (b + b) → Fin (n * b) :=
  Fin.addCases
    (fun j => finProdFinEquiv (target, j))
    (fun j => finProdFinEquiv (source, j))

/-- Select two field blocks, then perform one fixed field update. -/
noncomputable def fieldAddConstMulAtCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (target source : Fin n) :
    SharedBinaryEncoderCircuit (n * b) b :=
  compose
    (wireCircuit (fieldAddConstMulUpdateInputIndex target source))
    (fieldAddConstMulSharedCircuit enc hinj hcard a)

/-- Select the updated block at the target and the original wire everywhere else. -/
def fieldAddConstMulUpdateOutputIndex {b n : ℕ} (target : Fin n) :
    Fin (n * b) → Fin (b + n * b) :=
  fun k =>
    let p := finProdFinEquiv.symm k
    if p.1 = target then Fin.castAdd (n * b) p.2 else Fin.natAdd b k

/-- One sparse field-vector update, with all unaffected blocks passed through by wires. -/
noncomputable def fieldAddConstMulUpdateSharedCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (target source : Fin n) :
    SharedBinaryEncoderCircuit (n * b) (n * b) :=
  compose
    (parallel
      (fieldAddConstMulAtCircuit enc hinj hcard a target source)
      (wireCircuit id))
    (wireCircuit (fieldAddConstMulUpdateOutputIndex target))

theorem fieldAddConstMulUpdateInputIndex_encode
    {F : Type} {b n : ℕ} (enc : F → Fin b → Bool)
    (q : Fin n → F) (target source : Fin n) :
    (fun k =>
      additiveEncodedFieldBlock enc q
        (fieldAddConstMulUpdateInputIndex target source k)) =
      Fin.append (enc (q target)) (enc (q source)) := by
  funext k
  induction k using Fin.addCases with
  | left j =>
      simp [fieldAddConstMulUpdateInputIndex, additiveEncodedFieldBlock]
  | right j =>
      simp only [fieldAddConstMulUpdateInputIndex, Fin.addCases_right]
      rw [Fin.append_right]
      simp [additiveEncodedFieldBlock]

theorem fieldAddConstMulAtCircuit_eval_encode_block
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (q : Fin n → F) (target source : Fin n) :
    (fieldAddConstMulAtCircuit enc hinj hcard a target source).evalOutputs
        (additiveEncodedFieldBlock enc q) =
      enc (q target + a * q source) := by
  rw [fieldAddConstMulAtCircuit, compose_evalOutputs, wireCircuit_evalOutputs,
    fieldAddConstMulUpdateInputIndex_encode enc q target source]
  exact fieldAddConstMulSharedCircuit_eval_encode_pair
    enc hinj hadd hcard a (q target) (q source)

theorem fieldAddConstMulUpdateSharedCircuit_eval_encode_block_apply
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (q : Fin n → F) (target source v : Fin n) (j : Fin b) :
    (fieldAddConstMulUpdateSharedCircuit enc hinj hcard a target source).evalOutputs
        (additiveEncodedFieldBlock enc q) (finProdFinEquiv (v, j)) =
      enc (fieldAddConstMulUpdate a target source q v) j := by
  rw [fieldAddConstMulUpdateSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs]
  simp only [fieldAddConstMulUpdateOutputIndex, Equiv.symm_apply_apply]
  by_cases h : v = target
  · subst v
    simp only [↓reduceIte]
    rw [parallel_evalOutputs, Fin.append_left,
      fieldAddConstMulAtCircuit_eval_encode_block enc hinj hadd hcard]
    simp [fieldAddConstMulUpdate]
  · simp only [h, ↓reduceIte]
    rw [parallel_evalOutputs, Fin.append_right, wireCircuit_evalOutputs]
    simp [additiveEncodedFieldBlock, fieldAddConstMulUpdate, h]

theorem fieldAddConstMulUpdateSharedCircuit_eval_encode_block
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (q : Fin n → F) (target source : Fin n) :
    (fieldAddConstMulUpdateSharedCircuit enc hinj hcard a target source).evalOutputs
        (additiveEncodedFieldBlock enc q) =
      additiveEncodedFieldBlock enc (fieldAddConstMulUpdate a target source q) := by
  funext k
  rw [← Equiv.apply_symm_apply finProdFinEquiv k]
  simp only [additiveEncodedFieldBlock, Equiv.symm_apply_apply]
  exact fieldAddConstMulUpdateSharedCircuit_eval_encode_block_apply
    enc hinj hadd hcard a q target source
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem fieldAddConstMulUpdateSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a : F)
    (target source : Fin n) :
    (fieldAddConstMulUpdateSharedCircuit enc hinj hcard a target source).size ≤
      b * (b + b) := by
  rw [fieldAddConstMulUpdateSharedCircuit, compose_size, wireCircuit_size, Nat.add_zero,
    parallel_size, wireCircuit_size, Nat.add_zero, fieldAddConstMulAtCircuit,
    compose_size, wireCircuit_size, Nat.zero_add]
  exact fieldAddConstMulSharedCircuit_size_le enc hinj hcard a

/-- One fixed sparse field update in a serial conversion program. -/
structure FieldAddConstMulStep (F : Type) (n : ℕ) where
  factor : F
  target : Fin n
  source : Fin n

/-- Execute a list of sparse field updates in order. -/
def runFieldAddConstMulProgram
    {F : Type} [Add F] [Mul F] {n : ℕ} :
    List (FieldAddConstMulStep F n) → (Fin n → F) → Fin n → F
  | [], q => q
  | step :: steps, q =>
      runFieldAddConstMulProgram steps
        (fieldAddConstMulUpdate step.factor step.target step.source q)

/-- Serially compose the exact shared circuits for a sparse field-update program. -/
noncomputable def fieldAddConstMulProgramSharedCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) :
    List (FieldAddConstMulStep F n) →
      SharedBinaryEncoderCircuit (n * b) (n * b)
  | [] => wireCircuit id
  | step :: steps =>
      compose
        (fieldAddConstMulUpdateSharedCircuit enc hinj hcard
          step.factor step.target step.source)
        (fieldAddConstMulProgramSharedCircuit enc hinj hcard steps)

theorem fieldAddConstMulProgramSharedCircuit_eval_encode_block
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F)
    (steps : List (FieldAddConstMulStep F n)) (q : Fin n → F) :
    (fieldAddConstMulProgramSharedCircuit enc hinj hcard steps).evalOutputs
        (additiveEncodedFieldBlock enc q) =
      additiveEncodedFieldBlock enc (runFieldAddConstMulProgram steps q) := by
  induction steps generalizing q with
  | nil =>
      rw [fieldAddConstMulProgramSharedCircuit, wireCircuit_evalOutputs]
      rfl
  | cons step steps ih =>
      rw [fieldAddConstMulProgramSharedCircuit, compose_evalOutputs,
        fieldAddConstMulUpdateSharedCircuit_eval_encode_block
          enc hinj hadd hcard, ih]
      rfl

theorem fieldAddConstMulProgramSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F)
    (steps : List (FieldAddConstMulStep F n)) :
    (fieldAddConstMulProgramSharedCircuit enc hinj hcard steps).size ≤
      steps.length * (b * (b + b)) := by
  induction steps with
  | nil =>
      rw [fieldAddConstMulProgramSharedCircuit, wireCircuit_size]
      simp
  | cons step steps ih =>
      rw [fieldAddConstMulProgramSharedCircuit, compose_size, List.length_cons,
        Nat.add_mul]
      simp only [one_mul]
      have hstep := fieldAddConstMulUpdateSharedCircuit_size_le
        enc hinj hcard step.factor step.target step.source
      calc
        _ = (fieldAddConstMulProgramSharedCircuit enc hinj hcard steps).size +
            (fieldAddConstMulUpdateSharedCircuit enc hinj hcard
              step.factor step.target step.source).size := Nat.add_comm _ _
        _ ≤ _ := Nat.add_le_add ih hstep

/-- Turn fixed target/factor data into updates that all read one stable source slot. -/
def sharedSourceFieldUpdateSteps
    {F : Type} {n : ℕ} (source : Fin n) :
    List (F × Fin n) → List (FieldAddConstMulStep F n)
  | [] => []
  | (factor, target) :: steps =>
      { factor := factor, target := target, source := source } ::
        sharedSourceFieldUpdateSteps source steps

theorem sharedSourceFieldUpdateSteps_length
    {F : Type} {n : ℕ} (source : Fin n) (steps : List (F × Fin n)) :
    (sharedSourceFieldUpdateSteps source steps).length = steps.length := by
  induction steps with
  | nil => rfl
  | cons step steps ih =>
      rcases step with ⟨factor, target⟩
      simp [sharedSourceFieldUpdateSteps, ih]

/-- Shared-source updates add the corresponding sparse linear combination pointwise. -/
theorem run_sharedSourceFieldUpdateSteps_apply
    {F : Type} [Field F] {n : ℕ} (source : Fin n)
    (steps : List (F × Fin n))
    (hdistinct : ∀ step ∈ steps, step.2 ≠ source)
    (q : Fin n → F) (x : Fin n) :
    runFieldAddConstMulProgram (sharedSourceFieldUpdateSteps source steps) q x =
      q x + (steps.map fun step =>
        if x = step.2 then step.1 * q source else 0).sum := by
  induction steps generalizing q with
  | nil =>
      simp [sharedSourceFieldUpdateSteps, runFieldAddConstMulProgram]
  | cons step steps ih =>
      have htarget : step.2 ≠ source := hdistinct step (by simp)
      have htail : ∀ tail ∈ steps, tail.2 ≠ source := by
        intro tail htail
        exact hdistinct tail (by simp [htail])
      rw [sharedSourceFieldUpdateSteps, runFieldAddConstMulProgram,
        ih htail]
      have hsource :
          fieldAddConstMulUpdate step.1 step.2 source q source = q source := by
        simp [fieldAddConstMulUpdate, Ne.symm htarget]
      rw [hsource]
      by_cases hx : x = step.2
      · subst x
        simp [fieldAddConstMulUpdate]
        ring
      · simp [fieldAddConstMulUpdate, hx]

/-- The leading work coefficient handled by sparse division round `r`. -/
def sparseDivisionHighIndex (i : ℕ) (r : Fin (2 ^ i)) :
    Fin (3 * 2 ^ i) :=
  ⟨2 ^ i + r, by
    have hr : (r : ℕ) < 2 ^ i := r.isLt
    omega⟩

/-- The quotient slot written by sparse division round `r`. -/
def sparseDivisionQuotientIndex (i : ℕ) (r : Fin (2 ^ i)) :
    Fin (3 * 2 ^ i) :=
  ⟨2 * 2 ^ i + r, by
    have hr : (r : ℕ) < 2 ^ i := r.isLt
    omega⟩

/-- The work coefficient affected by support exponent `2^e` in round `r`. -/
def sparseDivisionEliminationIndex (i : ℕ) (r : Fin (2 ^ i))
    (e : Fin (i + 1)) : Fin (3 * 2 ^ i) :=
  ⟨r + 2 ^ (e : ℕ), by
    have hr : (r : ℕ) < 2 ^ i := r.isLt
    have he : (e : ℕ) ≤ i := by omega
    have hpow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by omega) he
    have hpos : 0 < 2 ^ i := by positivity
    omega⟩

/-- The sparse factors and work targets for one quotient coefficient. -/
noncomputable def sparseDivisionEliminationData
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) :
    List (F × Fin (3 * 2 ^ i)) :=
  List.ofFn fun e : Fin (i + 1) =>
    ((additiveSubspacePolynomial v i).coeff (2 ^ (e : ℕ)),
      sparseDivisionEliminationIndex i r e)

theorem sparseDivisionEliminationData_target_ne_quotient
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) :
    ∀ step ∈ sparseDivisionEliminationData v i r,
      step.2 ≠ sparseDivisionQuotientIndex i r := by
  intro step hstep
  rw [sparseDivisionEliminationData, List.mem_ofFn] at hstep
  rcases hstep with ⟨e, rfl⟩
  intro h
  have hval := congrArg Fin.val h
  simp only [sparseDivisionEliminationIndex, sparseDivisionQuotientIndex] at hval
  have hr : (r : ℕ) < 2 ^ i := r.isLt
  have he : (e : ℕ) ≤ i := by omega
  have hpow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
    Nat.pow_le_pow_right (by omega) he
  omega

/-- Copy one quotient coefficient, then subtract its sparse subspace-polynomial multiple. -/
noncomputable def sparseDivisionRound
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) :
    List (FieldAddConstMulStep F (3 * 2 ^ i)) :=
  { factor := 1
    target := sparseDivisionQuotientIndex i r
    source := sparseDivisionHighIndex i r } ::
    sharedSourceFieldUpdateSteps (sparseDivisionQuotientIndex i r)
      (sparseDivisionEliminationData v i r)

/-- Sparse long division, processing leading coefficients from high to low. -/
noncomputable def sparseDivisionProgram
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) :
    List (FieldAddConstMulStep F (3 * 2 ^ i)) :=
  (List.ofFn (fun r : Fin (2 ^ i) => r)).reverse.flatMap
    (sparseDivisionRound v i)

theorem sparseDivisionRound_length
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) :
    (sparseDivisionRound v i r).length = i + 2 := by
  simp [sparseDivisionRound, sharedSourceFieldUpdateSteps_length,
    sparseDivisionEliminationData]

theorem sparseDivisionProgram_length
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) :
    (sparseDivisionProgram v i).length = 2 ^ i * (i + 2) := by
  rw [sparseDivisionProgram, List.length_flatMap]
  simp only [sparseDivisionRound_length]
  have hsum (l : List (Fin (2 ^ i))) :
      (l.map fun _ => i + 2).sum = l.length * (i + 2) := by
    induction l with
    | nil => simp
    | cons x l ih =>
        simp [Nat.add_mul, Nat.add_comm]
  rw [hsum]
  simp

/-- One sparse round copies its fresh quotient coefficient and adds every support update. -/
theorem run_sparseDivisionRound_apply
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i))
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0)
    (x : Fin (3 * 2 ^ i)) :
    runFieldAddConstMulProgram (sparseDivisionRound v i r) q x =
      fieldAddConstMulUpdate 1
          (sparseDivisionQuotientIndex i r)
          (sparseDivisionHighIndex i r) q x +
        ((sparseDivisionEliminationData v i r).map fun step =>
          if x = step.2 then
            step.1 * q (sparseDivisionHighIndex i r)
          else 0).sum := by
  rw [sparseDivisionRound, runFieldAddConstMulProgram,
    run_sharedSourceFieldUpdateSteps_apply
      (sparseDivisionQuotientIndex i r)
      (sparseDivisionEliminationData v i r)
      (sparseDivisionEliminationData_target_ne_quotient v i r)]
  have hsource :
      fieldAddConstMulUpdate 1
          (sparseDivisionQuotientIndex i r)
          (sparseDivisionHighIndex i r) q
          (sparseDivisionQuotientIndex i r) =
        q (sparseDivisionHighIndex i r) := by
    simp [fieldAddConstMulUpdate, hzero]
  rw [hsource]

theorem sparseDivisionEliminationData_sum
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i))
    (lead : F) (x : Fin (3 * 2 ^ i)) :
    ((sparseDivisionEliminationData v i r).map fun step =>
      if x = step.2 then step.1 * lead else 0).sum =
      ∑ e : Fin (i + 1),
        if x = sparseDivisionEliminationIndex i r e then
          (additiveSubspacePolynomial v i).coeff (2 ^ (e : ℕ)) * lead
        else 0 := by
  rw [sparseDivisionEliminationData, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The polynomial added to the work register by one sparse elimination round. -/
noncomputable def sparseDivisionEliminationPolynomial
    {F : Type} [Field F] (v : ℕ → F) (i r : ℕ) (lead : F) :
    Polynomial F :=
  ∑ e ∈ Finset.range (i + 1),
    Polynomial.C ((additiveSubspacePolynomial v i).coeff (2 ^ e) * lead) *
      Polynomial.X ^ (r + 2 ^ e)

theorem sparseDivisionEliminationPolynomial_eq
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i r : ℕ) (lead : F) :
    sparseDivisionEliminationPolynomial v i r lead =
      Polynomial.C lead * Polynomial.X ^ r * additiveSubspacePolynomial v i := by
  rw [sparseDivisionEliminationPolynomial]
  conv_rhs =>
    rw [additiveSubspacePolynomial_eq_sum_binaryPowers, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [pow_add, map_mul]
  ring

/-- Embed one of the `2^(i+1)` mutable work coefficients into the division state. -/
def sparseDivisionWorkIndex (i : ℕ) (k : Fin (2 ^ (i + 1))) :
    Fin (3 * 2 ^ i) :=
  ⟨k, by
    have hk : (k : ℕ) < 2 ^ (i + 1) := k.isLt
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]
      omega
    have hpos : 0 < 2 ^ i := by positivity
    omega⟩

/-- The `k`-th work coefficient of the division state (zero for `k ≥ 2 ^ (i + 1)`). -/
def sparseDivisionWorkCoeff
    {F : Type} [Zero F] (i : ℕ) (q : Fin (3 * 2 ^ i) → F) (k : ℕ) : F :=
  if hk : k < 2 ^ (i + 1) then q (sparseDivisionWorkIndex i ⟨k, hk⟩) else 0

/-- The polynomial currently stored in the first `2^(i+1)` state blocks. -/
noncomputable def sparseDivisionWorkPolynomial
    {F : Type} [Field F] (i : ℕ) (q : Fin (3 * 2 ^ i) → F) :
    Polynomial F :=
  monomialPolynomialPrefix (i + 1) (sparseDivisionWorkCoeff i q)

theorem sparseDivisionWorkPolynomial_coeff
    {F : Type} [Field F] (i : ℕ) (q : Fin (3 * 2 ^ i) → F) (k : ℕ) :
    (sparseDivisionWorkPolynomial i q).coeff k =
      if hk : k < 2 ^ (i + 1) then
        q (sparseDivisionWorkIndex i ⟨k, hk⟩)
      else 0 := by
  rw [sparseDivisionWorkPolynomial, monomialPolynomialPrefix_coeff]
  by_cases hk : k < 2 ^ (i + 1)
  · simp [hk, sparseDivisionWorkCoeff]
  · simp [hk]

theorem sparseDivisionEliminationPolynomial_coeff
    {F : Type} [Field F] (v : ℕ → F) (i r k : ℕ) (lead : F) :
    (sparseDivisionEliminationPolynomial v i r lead).coeff k =
      ∑ e : Fin (i + 1),
        if k = r + 2 ^ (e : ℕ) then
          (additiveSubspacePolynomial v i).coeff (2 ^ (e : ℕ)) * lead
        else 0 := by
  rw [sparseDivisionEliminationPolynomial]
  simp [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  exact (Fin.sum_univ_eq_sum_range (fun e : ℕ =>
    if k = r + 2 ^ e then
      (additiveSubspacePolynomial v i).coeff (2 ^ e) * lead
    else 0) (i + 1)).symm

/-- One sparse round adds exactly the corresponding shifted subspace-polynomial multiple. -/
theorem sparseDivisionWorkPolynomial_run_round
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i))
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (sparseDivisionRound v i r) q) =
      sparseDivisionWorkPolynomial i q +
        sparseDivisionEliminationPolynomial v i (r : ℕ)
          (q (sparseDivisionHighIndex i r)) := by
  ext k
  rw [Polynomial.coeff_add, sparseDivisionWorkPolynomial_coeff,
    sparseDivisionWorkPolynomial_coeff]
  by_cases hk : k < 2 ^ (i + 1)
  · simp [hk]
    rw [run_sparseDivisionRound_apply v i r q hzero,
      sparseDivisionEliminationData_sum]
    have hworkQuot :
        sparseDivisionWorkIndex i ⟨k, hk⟩ ≠
          sparseDivisionQuotientIndex i r := by
      intro h
      have hval := congrArg Fin.val h
      simp only [sparseDivisionWorkIndex, sparseDivisionQuotientIndex] at hval
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
        rw [pow_succ]
        omega
      omega
    simp only [fieldAddConstMulUpdate, hworkQuot, ↓reduceIte]
    rw [sparseDivisionEliminationPolynomial_coeff]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    have heq :
        sparseDivisionWorkIndex i ⟨k, hk⟩ =
            sparseDivisionEliminationIndex i r e ↔
          k = (r : ℕ) + 2 ^ (e : ℕ) := by
      constructor
      · intro h
        exact congrArg Fin.val h
      · intro h
        apply Fin.ext
        exact h
    simp only [heq]
  · simp [hk]
    rw [sparseDivisionEliminationPolynomial_coeff]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have heBound : (e : ℕ) ≤ i := by omega
    have hePow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by omega) heBound
    have hr : (r : ℕ) < 2 ^ i := r.isLt
    have htotal : (r : ℕ) + 2 ^ (e : ℕ) < 2 ^ (i + 1) := by
      rw [pow_succ]
      omega
    have hne : k ≠ (r : ℕ) + 2 ^ (e : ℕ) := by
      intro h
      apply hk
      rw [h]
      exact htotal
    simp [hne]

/-- The `k`-th quotient coefficient of the division state (zero for `k ≥ 2 ^ i`). -/
def sparseDivisionQuotientCoeff
    {F : Type} [Zero F] (i : ℕ) (q : Fin (3 * 2 ^ i) → F) (k : ℕ) : F :=
  if hk : k < 2 ^ i then q (sparseDivisionQuotientIndex i ⟨k, hk⟩) else 0

/-- The polynomial currently stored in the final `2^i` quotient blocks. -/
noncomputable def sparseDivisionQuotientPolynomial
    {F : Type} [Field F] (i : ℕ) (q : Fin (3 * 2 ^ i) → F) :
    Polynomial F :=
  monomialPolynomialPrefix i (sparseDivisionQuotientCoeff i q)

theorem sparseDivisionQuotientPolynomial_coeff
    {F : Type} [Field F] (i : ℕ) (q : Fin (3 * 2 ^ i) → F) (k : ℕ) :
    (sparseDivisionQuotientPolynomial i q).coeff k =
      if hk : k < 2 ^ i then
        q (sparseDivisionQuotientIndex i ⟨k, hk⟩)
      else 0 := by
  rw [sparseDivisionQuotientPolynomial, monomialPolynomialPrefix_coeff]
  by_cases hk : k < 2 ^ i
  · simp [hk, sparseDivisionQuotientCoeff]
  · simp [hk]

/-- The same round records exactly its leading coefficient in the quotient polynomial. -/
theorem sparseDivisionQuotientPolynomial_run_round
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i))
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0) :
    sparseDivisionQuotientPolynomial i
        (runFieldAddConstMulProgram (sparseDivisionRound v i r) q) =
      sparseDivisionQuotientPolynomial i q +
        Polynomial.C (q (sparseDivisionHighIndex i r)) *
          Polynomial.X ^ (r : ℕ) := by
  ext k
  rw [Polynomial.coeff_add, sparseDivisionQuotientPolynomial_coeff,
    sparseDivisionQuotientPolynomial_coeff]
  by_cases hk : k < 2 ^ i
  · simp [hk]
    rw [run_sparseDivisionRound_apply v i r q hzero,
      sparseDivisionEliminationData_sum]
    have helim :
        ∀ e : Fin (i + 1),
          sparseDivisionQuotientIndex i ⟨k, hk⟩ ≠
            sparseDivisionEliminationIndex i r e := by
      intro e h
      have hval := congrArg Fin.val h
      simp only [sparseDivisionQuotientIndex, sparseDivisionEliminationIndex] at hval
      have heBound : (e : ℕ) ≤ i := by omega
      have hePow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by omega) heBound
      omega
    simp only [helim, ↓reduceIte, Finset.sum_const_zero, add_zero]
    by_cases hkr : k = (r : ℕ)
    · have hfin : (⟨k, hk⟩ : Fin (2 ^ i)) = r := by
        apply Fin.ext
        exact hkr
      subst k
      simp [fieldAddConstMulUpdate, hzero]
    · have hindex :
          sparseDivisionQuotientIndex i ⟨k, hk⟩ ≠
            sparseDivisionQuotientIndex i r := by
        intro h
        apply hkr
        have hval := congrArg Fin.val h
        simp only [sparseDivisionQuotientIndex] at hval
        omega
      simp [fieldAddConstMulUpdate, hindex, hkr]
  · simp [hk]
    have hr : (r : ℕ) < 2 ^ i := r.isLt
    omega

/-- A sparse round preserves `work + S_i * quotient` in characteristic two. -/
theorem sparseDivisionRound_preserves_polynomial
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i))
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (sparseDivisionRound v i r) q) +
      additiveSubspacePolynomial v i *
        sparseDivisionQuotientPolynomial i
          (runFieldAddConstMulProgram (sparseDivisionRound v i r) q) =
    sparseDivisionWorkPolynomial i q +
      additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i q := by
  rw [sparseDivisionWorkPolynomial_run_round v i r q hzero,
    sparseDivisionQuotientPolynomial_run_round v i r q hzero,
    sparseDivisionEliminationPolynomial_eq]
  have htwo : (2 : Polynomial F) = 0 :=
    CharP.cast_eq_zero (Polynomial F) 2
  calc
    (sparseDivisionWorkPolynomial i q +
          Polynomial.C (q (sparseDivisionHighIndex i r)) *
            Polynomial.X ^ (r : ℕ) * additiveSubspacePolynomial v i) +
        additiveSubspacePolynomial v i *
          (sparseDivisionQuotientPolynomial i q +
            Polynomial.C (q (sparseDivisionHighIndex i r)) *
              Polynomial.X ^ (r : ℕ)) =
      (sparseDivisionWorkPolynomial i q +
          additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i q) +
        (2 : Polynomial F) *
          (Polynomial.C (q (sparseDivisionHighIndex i r)) *
            Polynomial.X ^ (r : ℕ) * additiveSubspacePolynomial v i) := by
      ring
    _ = sparseDivisionWorkPolynomial i q +
        additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i q := by
      rw [htwo]
      simp

/-- Running two sparse field-update programs in sequence agrees with list append. -/
theorem runFieldAddConstMulProgram_append
    {F : Type} [Field F] {n : ℕ}
    (first second : List (FieldAddConstMulStep F n)) (q : Fin n → F) :
    runFieldAddConstMulProgram (first ++ second) q =
      runFieldAddConstMulProgram second
        (runFieldAddConstMulProgram first q) := by
  induction first generalizing q with
  | nil => rfl
  | cons step first ih =>
      rw [List.cons_append, runFieldAddConstMulProgram,
        runFieldAddConstMulProgram, ih]

/-- A sparse division round changes only its own fresh quotient slot. -/
theorem sparseDivisionRound_preserves_other_quotient
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ)
    (r s : Fin (2 ^ i)) (hrs : s ≠ r)
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0) :
    runFieldAddConstMulProgram (sparseDivisionRound v i r) q
        (sparseDivisionQuotientIndex i s) =
      q (sparseDivisionQuotientIndex i s) := by
  rw [run_sparseDivisionRound_apply v i r q hzero,
    sparseDivisionEliminationData_sum]
  have hcopy :
      sparseDivisionQuotientIndex i s ≠ sparseDivisionQuotientIndex i r := by
    intro h
    apply hrs
    apply Fin.ext
    have hval := congrArg Fin.val h
    simp only [sparseDivisionQuotientIndex] at hval
    omega
  have helim :
      ∀ e : Fin (i + 1),
        sparseDivisionQuotientIndex i s ≠
          sparseDivisionEliminationIndex i r e := by
    intro e h
    have hval := congrArg Fin.val h
    simp only [sparseDivisionQuotientIndex, sparseDivisionEliminationIndex] at hval
    have heBound : (e : ℕ) ≤ i := by omega
    have hePow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by omega) heBound
    omega
  simp [fieldAddConstMulUpdate, hcopy, helim]

/-- Flatten the sparse rounds indexed by a chosen list of quotient positions. -/
noncomputable def sparseDivisionRoundsProgram
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ)
    (rounds : List (Fin (2 ^ i))) :
    List (FieldAddConstMulStep F (3 * 2 ^ i)) :=
  rounds.flatMap (sparseDivisionRound v i)

/-- Distinct sparse rounds preserve the complete long-division polynomial invariant. -/
theorem sparseDivisionRounds_preserves_polynomial
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (rounds : List (Fin (2 ^ i)))
    (hnodup : rounds.Nodup)
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : ∀ r ∈ rounds, q (sparseDivisionQuotientIndex i r) = 0) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (sparseDivisionRoundsProgram v i rounds) q) +
      additiveSubspacePolynomial v i *
        sparseDivisionQuotientPolynomial i
          (runFieldAddConstMulProgram (sparseDivisionRoundsProgram v i rounds) q) =
    sparseDivisionWorkPolynomial i q +
      additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i q := by
  induction rounds generalizing q with
  | nil =>
      rfl
  | cons r rounds ih =>
      have hnodupParts := List.nodup_cons.mp hnodup
      have hzeroR : q (sparseDivisionQuotientIndex i r) = 0 :=
        hzero r (by simp)
      let q' := runFieldAddConstMulProgram (sparseDivisionRound v i r) q
      have hzeroTail :
          ∀ s ∈ rounds, q' (sparseDivisionQuotientIndex i s) = 0 := by
        intro s hs
        have hsr : s ≠ r := by
          intro h
          subst s
          exact hnodupParts.1 hs
        change runFieldAddConstMulProgram (sparseDivisionRound v i r) q
            (sparseDivisionQuotientIndex i s) = 0
        rw [sparseDivisionRound_preserves_other_quotient v i r s hsr q hzeroR]
        exact hzero s (by simp [hs])
      have htail := ih hnodupParts.2 q' hzeroTail
      have hround :=
        sparseDivisionRound_preserves_polynomial v i r q hzeroR
      rw [sparseDivisionRoundsProgram, List.flatMap_cons,
        runFieldAddConstMulProgram_append]
      exact htail.trans hround

/-- The complete descending sparse division program preserves its polynomial invariant. -/
theorem sparseDivisionProgram_preserves_polynomial
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (q : Fin (3 * 2 ^ i) → F)
    (hzero : ∀ r : Fin (2 ^ i),
      q (sparseDivisionQuotientIndex i r) = 0) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (sparseDivisionProgram v i) q) +
      additiveSubspacePolynomial v i *
        sparseDivisionQuotientPolynomial i
          (runFieldAddConstMulProgram (sparseDivisionProgram v i) q) =
    sparseDivisionWorkPolynomial i q +
      additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i q := by
  change sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram
          (sparseDivisionRoundsProgram v i
            (List.ofFn (fun r : Fin (2 ^ i) => r)).reverse) q) +
      additiveSubspacePolynomial v i *
        sparseDivisionQuotientPolynomial i
          (runFieldAddConstMulProgram
            (sparseDivisionRoundsProgram v i
              (List.ofFn (fun r : Fin (2 ^ i) => r)).reverse) q) =
    sparseDivisionWorkPolynomial i q +
      additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i q
  apply sparseDivisionRounds_preserves_polynomial
  · rw [List.nodup_reverse]
    exact List.nodup_ofFn_ofInjective fun _ _ h => h
  · intro r _
    exact hzero r

/-- Initialize sparse division with all monomial coefficients and a zero quotient. -/
def sparseDivisionInitialState
    {F : Type} [Zero F] (i : ℕ) (coeff : ℕ → F) :
    Fin (3 * 2 ^ i) → F :=
  fun x => if x.val < 2 ^ (i + 1) then coeff x.val else 0

theorem sparseDivisionInitialState_work
    {F : Type} [Zero F] (i : ℕ) (coeff : ℕ → F)
    (k : Fin (2 ^ (i + 1))) :
    sparseDivisionInitialState i coeff (sparseDivisionWorkIndex i k) = coeff k := by
  simp [sparseDivisionInitialState, sparseDivisionWorkIndex, k.isLt]

theorem sparseDivisionInitialState_quotient
    {F : Type} [Zero F] (i : ℕ) (coeff : ℕ → F)
    (r : Fin (2 ^ i)) :
    sparseDivisionInitialState i coeff (sparseDivisionQuotientIndex i r) = 0 := by
  unfold sparseDivisionInitialState
  split
  · rename_i h
    exfalso
    have hval := h
    simp only [sparseDivisionQuotientIndex] at hval
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]
      omega
    omega
  · rfl

/-- The initialized work blocks synthesize the original monomial polynomial. -/
theorem sparseDivisionWorkPolynomial_initial
    {F : Type} [Field F] (i : ℕ) (coeff : ℕ → F) :
    sparseDivisionWorkPolynomial i (sparseDivisionInitialState i coeff) =
      monomialPolynomialPrefix (i + 1) coeff := by
  ext k
  rw [sparseDivisionWorkPolynomial_coeff, monomialPolynomialPrefix_coeff]
  by_cases hk : k < 2 ^ (i + 1)
  · simp [hk, sparseDivisionInitialState_work]
  · simp [hk]

/-- The initialized quotient polynomial is zero. -/
theorem sparseDivisionQuotientPolynomial_initial
    {F : Type} [Field F] (i : ℕ) (coeff : ℕ → F) :
    sparseDivisionQuotientPolynomial i (sparseDivisionInitialState i coeff) = 0 := by
  ext k
  rw [sparseDivisionQuotientPolynomial_coeff, Polynomial.coeff_zero]
  by_cases hk : k < 2 ^ i
  · simp [hk, sparseDivisionInitialState_quotient]
  · simp [hk]

/-- Sparse division of the initialized coefficient vector preserves the original polynomial. -/
theorem sparseDivisionProgram_initial_polynomial
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (sparseDivisionProgram v i)
          (sparseDivisionInitialState i coeff)) +
      additiveSubspacePolynomial v i *
        sparseDivisionQuotientPolynomial i
          (runFieldAddConstMulProgram (sparseDivisionProgram v i)
            (sparseDivisionInitialState i coeff)) =
    monomialPolynomialPrefix (i + 1) coeff := by
  rw [sparseDivisionProgram_preserves_polynomial v i
    (sparseDivisionInitialState i coeff)
    (sparseDivisionInitialState_quotient i coeff),
    sparseDivisionWorkPolynomial_initial,
    sparseDivisionQuotientPolynomial_initial]
  simp

/-- A sparse division round cancels the leading work coefficient it processes. -/
theorem sparseDivisionRound_clears_high
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i))
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0) :
    runFieldAddConstMulProgram (sparseDivisionRound v i r) q
        (sparseDivisionHighIndex i r) = 0 := by
  have hdegree : 2 ^ i + (r : ℕ) < 2 ^ (i + 1) := by
    rw [pow_succ]
    have hr := r.isLt
    omega
  have htop :
      (additiveSubspacePolynomial v i).coeff (2 ^ i) = 1 := by
    have hmonic := additiveSubspacePolynomial_isMonicOfDegree v i
    rw [← hmonic.natDegree_eq]
    exact hmonic.monic.coeff_natDegree
  have helim :
      (sparseDivisionEliminationPolynomial v i (r : ℕ)
        (q (sparseDivisionHighIndex i r))).coeff
          (2 ^ i + (r : ℕ)) =
        q (sparseDivisionHighIndex i r) := by
    rw [sparseDivisionEliminationPolynomial_eq, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, htop, mul_one]
  have hcoeff := congrArg
    (fun p : Polynomial F => p.coeff (2 ^ i + (r : ℕ)))
    (sparseDivisionWorkPolynomial_run_round v i r q hzero)
  rw [Polynomial.coeff_add, sparseDivisionWorkPolynomial_coeff,
    sparseDivisionWorkPolynomial_coeff, dite_eq_left hdegree,
    dite_eq_left hdegree, helim] at hcoeff
  have hleft :
      sparseDivisionWorkIndex i ⟨2 ^ i + (r : ℕ), hdegree⟩ =
        sparseDivisionHighIndex i r := by
    apply Fin.ext
    rfl
  rw [hleft] at hcoeff
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc
    runFieldAddConstMulProgram (sparseDivisionRound v i r) q
        (sparseDivisionHighIndex i r) =
      q (sparseDivisionHighIndex i r) +
        q (sparseDivisionHighIndex i r) := hcoeff
    _ = (2 : F) * q (sparseDivisionHighIndex i r) := by ring
    _ = 0 := by rw [htwo]; simp

/-- A lower sparse round leaves every already-processed higher work slot unchanged. -/
theorem sparseDivisionRound_preserves_higher_high
    {F : Type} [Field F]
    (v : ℕ → F) (i : ℕ) (r s : Fin (2 ^ i)) (hrs : r < s)
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : q (sparseDivisionQuotientIndex i r) = 0) :
    runFieldAddConstMulProgram (sparseDivisionRound v i r) q
        (sparseDivisionHighIndex i s) =
      q (sparseDivisionHighIndex i s) := by
  rw [run_sparseDivisionRound_apply v i r q hzero,
    sparseDivisionEliminationData_sum]
  have hcopy :
      sparseDivisionHighIndex i s ≠ sparseDivisionQuotientIndex i r := by
    intro h
    have hval := congrArg Fin.val h
    simp only [sparseDivisionHighIndex, sparseDivisionQuotientIndex] at hval
    have hs := s.isLt
    omega
  have helim :
      ∀ e : Fin (i + 1),
        sparseDivisionHighIndex i s ≠
          sparseDivisionEliminationIndex i r e := by
    intro e h
    have hval := congrArg Fin.val h
    simp only [sparseDivisionHighIndex, sparseDivisionEliminationIndex] at hval
    have heBound : (e : ℕ) ≤ i := by omega
    have hePow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by omega) heBound
    omega
  simp [fieldAddConstMulUpdate, hcopy, helim]

/-- A descending collection of lower rounds preserves a fixed higher work slot. -/
theorem sparseDivisionRounds_preserves_higher_high
    {F : Type} [Field F]
    (v : ℕ → F) (i : ℕ) (rounds : List (Fin (2 ^ i)))
    (s : Fin (2 ^ i))
    (hbelow : ∀ r ∈ rounds, r < s)
    (hnodup : rounds.Nodup)
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : ∀ r ∈ rounds, q (sparseDivisionQuotientIndex i r) = 0) :
    runFieldAddConstMulProgram (sparseDivisionRoundsProgram v i rounds) q
        (sparseDivisionHighIndex i s) =
      q (sparseDivisionHighIndex i s) := by
  induction rounds generalizing q with
  | nil => rfl
  | cons r rounds ih =>
      have hnodupParts := List.nodup_cons.mp hnodup
      have hzeroR : q (sparseDivisionQuotientIndex i r) = 0 :=
        hzero r (by simp)
      let q' := runFieldAddConstMulProgram (sparseDivisionRound v i r) q
      have hzeroTail :
          ∀ t ∈ rounds, q' (sparseDivisionQuotientIndex i t) = 0 := by
        intro t ht
        have htr : t ≠ r := by
          intro h
          subst t
          exact hnodupParts.1 ht
        change runFieldAddConstMulProgram (sparseDivisionRound v i r) q
            (sparseDivisionQuotientIndex i t) = 0
        rw [sparseDivisionRound_preserves_other_quotient v i r t htr q hzeroR]
        exact hzero t (by simp [ht])
      have htail := ih (fun t ht => hbelow t (by simp [ht]))
        hnodupParts.2 q' hzeroTail
      have hhead := sparseDivisionRound_preserves_higher_high v i r s
        (hbelow r (by simp)) q hzeroR
      rw [sparseDivisionRoundsProgram, List.flatMap_cons,
        runFieldAddConstMulProgram_append]
      exact htail.trans hhead

/-- Descending sparse rounds clear every high work coefficient they process. -/
theorem sparseDivisionRounds_clear_high
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (rounds : List (Fin (2 ^ i)))
    (hdescending : rounds.Pairwise fun r s => s < r)
    (hnodup : rounds.Nodup)
    (q : Fin (3 * 2 ^ i) → F)
    (hzero : ∀ r ∈ rounds, q (sparseDivisionQuotientIndex i r) = 0) :
    ∀ s ∈ rounds,
      runFieldAddConstMulProgram (sparseDivisionRoundsProgram v i rounds) q
          (sparseDivisionHighIndex i s) = 0 := by
  induction rounds generalizing q with
  | nil =>
      simp
  | cons r rounds ih =>
      have hdescendingParts := List.pairwise_cons.mp hdescending
      have hnodupParts := List.nodup_cons.mp hnodup
      have hzeroR : q (sparseDivisionQuotientIndex i r) = 0 :=
        hzero r (by simp)
      let q' := runFieldAddConstMulProgram (sparseDivisionRound v i r) q
      have hzeroTail :
          ∀ t ∈ rounds, q' (sparseDivisionQuotientIndex i t) = 0 := by
        intro t ht
        have htr : t ≠ r := by
          intro h
          subst t
          exact hnodupParts.1 ht
        change runFieldAddConstMulProgram (sparseDivisionRound v i r) q
            (sparseDivisionQuotientIndex i t) = 0
        rw [sparseDivisionRound_preserves_other_quotient v i r t htr q hzeroR]
        exact hzero t (by simp [ht])
      have htailClear := ih hdescendingParts.2 hnodupParts.2 q' hzeroTail
      intro s hs
      rw [sparseDivisionRoundsProgram, List.flatMap_cons,
        runFieldAddConstMulProgram_append]
      rcases List.mem_cons.mp hs with hsr | hs
      · subst s
        have hpreserve := sparseDivisionRounds_preserves_higher_high
          v i rounds r hdescendingParts.1 hnodupParts.2 q' hzeroTail
        have hclear := sparseDivisionRound_clears_high v i r q hzeroR
        exact hpreserve.trans (by simpa [q'] using hclear)
      · exact htailClear s hs

/-- The complete descending sparse division program clears all high work slots. -/
theorem sparseDivisionProgram_clears_high
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (q : Fin (3 * 2 ^ i) → F)
    (hzero : ∀ r : Fin (2 ^ i),
      q (sparseDivisionQuotientIndex i r) = 0) :
    ∀ r : Fin (2 ^ i),
      runFieldAddConstMulProgram (sparseDivisionProgram v i) q
          (sparseDivisionHighIndex i r) = 0 := by
  intro r
  change runFieldAddConstMulProgram
      (sparseDivisionRoundsProgram v i
        (List.ofFn (fun s : Fin (2 ^ i) => s)).reverse) q
        (sparseDivisionHighIndex i r) = 0
  apply sparseDivisionRounds_clear_high
  · apply List.Pairwise.reverse
    rw [List.pairwise_ofFn]
    intro a b hab
    exact hab
  · rw [List.nodup_reverse]
    exact List.nodup_ofFn_ofInjective fun _ _ h => h
  · intro s _
    exact hzero s
  · simp

/-- After complete sparse division, the remaining work polynomial has degree below `2^i`. -/
theorem sparseDivisionProgram_work_natDegree_lt
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (q : Fin (3 * 2 ^ i) → F)
    (hzero : ∀ r : Fin (2 ^ i),
      q (sparseDivisionQuotientIndex i r) = 0) :
    (sparseDivisionWorkPolynomial i
      (runFieldAddConstMulProgram (sparseDivisionProgram v i) q)).natDegree <
        2 ^ i := by
  let q' := runFieldAddConstMulProgram (sparseDivisionProgram v i) q
  by_cases hp : sparseDivisionWorkPolynomial i q' = 0
  · rw [hp]
    simp
  · rw [Polynomial.natDegree_lt_iff_degree_lt hp,
      Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [sparseDivisionWorkPolynomial_coeff]
    by_cases htotal : k < 2 ^ (i + 1)
    · rw [dite_eq_left htotal]
      have hrlt : k - 2 ^ i < 2 ^ i := by
        rw [pow_succ] at htotal
        omega
      let r : Fin (2 ^ i) := ⟨k - 2 ^ i, hrlt⟩
      have hk_eq : k = 2 ^ i + (r : ℕ) := by
        dsimp [r]
        omega
      have hindex :
          sparseDivisionWorkIndex i ⟨k, htotal⟩ =
            sparseDivisionHighIndex i r := by
        apply Fin.ext
        simp only [sparseDivisionWorkIndex, sparseDivisionHighIndex]
        exact hk_eq
      rw [hindex]
      exact sparseDivisionProgram_clears_high v i q hzero r
    · rw [dite_eq_right htotal]

/-- Sparse division computes the exact monic remainder and quotient of the input polynomial. -/
theorem sparseDivisionProgram_initial_eq_division
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    let q' := runFieldAddConstMulProgram (sparseDivisionProgram v i)
      (sparseDivisionInitialState i coeff)
    sparseDivisionWorkPolynomial i q' =
        monomialSubspaceRemainder v i coeff ∧
      sparseDivisionQuotientPolynomial i q' =
        monomialSubspaceQuotient v i coeff := by
  dsimp only
  let q' := runFieldAddConstMulProgram (sparseDivisionProgram v i)
    (sparseDivisionInitialState i coeff)
  have hmonic := additiveSubspacePolynomial_isMonicOfDegree v i
  have hworkNat : (sparseDivisionWorkPolynomial i q').natDegree < 2 ^ i :=
    sparseDivisionProgram_work_natDegree_lt v i
      (sparseDivisionInitialState i coeff)
      (sparseDivisionInitialState_quotient i coeff)
  have hsubspaceDegree :
      (additiveSubspacePolynomial v i).degree = (2 ^ i : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmonic.monic.ne_zero,
      hmonic.natDegree_eq]
  have hworkDegree :
      (sparseDivisionWorkPolynomial i q').degree <
        (additiveSubspacePolynomial v i).degree := by
    rw [hsubspaceDegree]
    by_cases hwork : sparseDivisionWorkPolynomial i q' = 0
    · rw [hwork]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hwork]
      exact_mod_cast hworkNat
  have hunique := Polynomial.div_modByMonic_unique
    (sparseDivisionQuotientPolynomial i q')
    (sparseDivisionWorkPolynomial i q') hmonic.monic
    ⟨sparseDivisionProgram_initial_polynomial v i coeff, hworkDegree⟩
  constructor
  · exact hunique.2.symm
  · exact hunique.1.symm

/-- Route coefficient bits through unchanged and route every fresh quotient bit from one shared
false node. -/
def sparseDivisionInitialBitIndex (b i : ℕ) :
    Fin ((3 * 2 ^ i) * b) → Fin (1 + (2 ^ (i + 1) * b)) :=
  fun z =>
    let xj := finProdFinEquiv.symm z
    if h : (xj.1 : ℕ) < 2 ^ (i + 1) then
      Fin.natAdd 1 (finProdFinEquiv (⟨xj.1, h⟩, xj.2))
    else
      Fin.castAdd (2 ^ (i + 1) * b) (0 : Fin 1)

/-- Zero-cost circuit embedding the coefficient vector into the sparse-division state. -/
noncomputable def sparseDivisionInitialSharedCircuit (b i : ℕ) :
    SharedBinaryEncoderCircuit (2 ^ (i + 1) * b) ((3 * 2 ^ i) * b) :=
  compose
    (parallel (constFalseSharedCircuit (2 ^ (i + 1) * b))
      (wireCircuit id))
    (wireCircuit (sparseDivisionInitialBitIndex b i))

theorem sparseDivisionInitialSharedCircuit_eval
    {F : Type} [Field F] {b : ℕ}
    (enc : F → Fin b → Bool)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (i : ℕ) (coeff : ℕ → F) :
    (sparseDivisionInitialSharedCircuit b i).evalOutputs
        (additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ (i + 1)) => coeff k)) =
      additiveEncodedFieldBlock enc (sparseDivisionInitialState i coeff) := by
  rw [sparseDivisionInitialSharedCircuit, compose_evalOutputs,
    parallel_evalOutputs, constFalseSharedCircuit_eval,
    wireCircuit_evalOutputs, wireCircuit_evalOutputs]
  funext z
  obtain ⟨xj, rfl⟩ := finProdFinEquiv.surjective z
  simp only [sparseDivisionInitialBitIndex, Equiv.symm_apply_apply]
  by_cases h : (xj.1 : ℕ) < 2 ^ (i + 1)
  · rw [dite_eq_left h, Fin.append_right]
    simp [additiveEncodedFieldBlock, sparseDivisionInitialState, h]
  · rw [dite_eq_right h, Fin.append_left]
    unfold additiveEncodedFieldBlock
    rw [Equiv.symm_apply_apply]
    unfold sparseDivisionInitialState
    dsimp only
    simp only [h, ↓reduceIte]
    exact congrFun (additiveEncoding_zero enc hadd).symm xj.2

theorem sparseDivisionInitialSharedCircuit_size (b i : ℕ) :
    (sparseDivisionInitialSharedCircuit b i).size = 0 := by
  rw [sparseDivisionInitialSharedCircuit, compose_size, parallel_size,
    constFalseSharedCircuit_size, wireCircuit_size, wireCircuit_size]

/-- Shared Boolean circuit for the complete sparse additive-subspace division program. -/
noncomputable def sparseDivisionSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    SharedBinaryEncoderCircuit (2 ^ (i + 1) * b) ((3 * 2 ^ i) * b) :=
  compose (sparseDivisionInitialSharedCircuit b i)
    (fieldAddConstMulProgramSharedCircuit enc hinj hcard
      (sparseDivisionProgram v i))

theorem sparseDivisionSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ)
    (coeff : ℕ → F) :
    (sparseDivisionSharedCircuit enc hinj hcard v i).evalOutputs
        (additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ (i + 1)) => coeff k)) =
      additiveEncodedFieldBlock enc
        (runFieldAddConstMulProgram (sparseDivisionProgram v i)
          (sparseDivisionInitialState i coeff)) := by
  rw [sparseDivisionSharedCircuit, compose_evalOutputs,
    sparseDivisionInitialSharedCircuit_eval enc hadd,
    fieldAddConstMulProgramSharedCircuit_eval_encode_block enc hinj hadd hcard]

theorem sparseDivisionSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    (sparseDivisionSharedCircuit enc hinj hcard v i).size ≤
      (2 ^ i * (i + 2)) * (b * (b + b)) := by
  rw [sparseDivisionSharedCircuit, compose_size,
    sparseDivisionInitialSharedCircuit_size]
  simpa only [zero_add, sparseDivisionProgram_length] using
    fieldAddConstMulProgramSharedCircuit_size_le enc hinj hcard
      (sparseDivisionProgram v i)

/-- Select the low remainder block or the high quotient block from the division state. -/
def sparseDivisionResultIndex (i : ℕ) (k : Fin (2 ^ (i + 1))) :
    Fin (3 * 2 ^ i) :=
  if h : (k : ℕ) < 2 ^ i then
    sparseDivisionWorkIndex i k
  else
    sparseDivisionQuotientIndex i
      ⟨(k : ℕ) - 2 ^ i, by
        have hk : (k : ℕ) < 2 ^ (i + 1) := k.isLt
        have hge := not_lt.mp h
        have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
          rw [pow_succ]
          omega
        omega⟩

/-- The division state read through `sparseDivisionResultIndex`: low remainder slots followed by
the quotient slots. -/
def sparseDivisionResultState
    {F : Type} (i : ℕ) (q : Fin (3 * 2 ^ i) → F) :
    Fin (2 ^ (i + 1)) → F :=
  fun k => q (sparseDivisionResultIndex i k)

/-- The coefficient vector of length `2 ^ (i + 1)`: the remainder coefficients in the low half and
the quotient coefficients in the high half, as used by the recursive novel conversion. -/
noncomputable def sparseDivisionResultCoefficients
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    Fin (2 ^ (i + 1)) → F :=
  fun k =>
    if _h : (k : ℕ) < 2 ^ i then
      (monomialSubspaceRemainder v i coeff).coeff k
    else
      (monomialSubspaceQuotient v i coeff).coeff ((k : ℕ) - 2 ^ i)

theorem sparseDivisionResultState_initial_eq
    {F : Type} [Field F] [CharP F 2]
    (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    sparseDivisionResultState i
        (runFieldAddConstMulProgram (sparseDivisionProgram v i)
          (sparseDivisionInitialState i coeff)) =
      sparseDivisionResultCoefficients v i coeff := by
  let q' := runFieldAddConstMulProgram (sparseDivisionProgram v i)
    (sparseDivisionInitialState i coeff)
  have hsem := sparseDivisionProgram_initial_eq_division v i coeff
  funext k
  by_cases hk : (k : ℕ) < 2 ^ i
  · rw [sparseDivisionResultState, sparseDivisionResultIndex,
      dite_eq_left hk, sparseDivisionResultCoefficients, dite_eq_left hk]
    have hcoeff := sparseDivisionWorkPolynomial_coeff i q' (k : ℕ)
    rw [dite_eq_left k.isLt] at hcoeff
    calc
      q' (sparseDivisionWorkIndex i k) =
          (sparseDivisionWorkPolynomial i q').coeff k := hcoeff.symm
      _ = (monomialSubspaceRemainder v i coeff).coeff k := by
        rw [hsem.1]
  · have hrlt : (k : ℕ) - 2 ^ i < 2 ^ i := by
      have htotal : (k : ℕ) < 2 ^ (i + 1) := k.isLt
      have hge := not_lt.mp hk
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
        rw [pow_succ]
        omega
      omega
    let r : Fin (2 ^ i) := ⟨(k : ℕ) - 2 ^ i, hrlt⟩
    rw [sparseDivisionResultState, sparseDivisionResultIndex,
      dite_eq_right hk, sparseDivisionResultCoefficients, dite_eq_right hk]
    change q' (sparseDivisionQuotientIndex i r) =
      (monomialSubspaceQuotient v i coeff).coeff r
    have hcoeff := sparseDivisionQuotientPolynomial_coeff i q' (r : ℕ)
    rw [dite_eq_left r.isLt] at hcoeff
    calc
      q' (sparseDivisionQuotientIndex i r) =
          (sparseDivisionQuotientPolynomial i q').coeff r := hcoeff.symm
      _ = (monomialSubspaceQuotient v i coeff).coeff r := by
        rw [hsem.2]

/-- Extend the finite low/high division output by zero to a natural-index coefficient function. -/
noncomputable def sparseDivisionResultCoefficientFunction
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    ℕ → F :=
  fun k =>
    if h : k < 2 ^ (i + 1) then
      sparseDivisionResultCoefficients v i coeff ⟨k, h⟩
    else
      0

theorem sparseDivisionResultCoefficientFunction_apply_fin
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F)
    (k : Fin (2 ^ (i + 1))) :
    sparseDivisionResultCoefficientFunction v i coeff k =
      sparseDivisionResultCoefficients v i coeff k := by
  simp [sparseDivisionResultCoefficientFunction, k.isLt]

theorem sparseDivisionResultCoefficientFunction_lower
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (fun k : Fin (2 ^ i) =>
      sparseDivisionResultCoefficientFunction v i coeff k) =
      fun k : Fin (2 ^ i) =>
        (monomialSubspaceRemainder v i coeff).coeff k := by
  funext k
  rw [sparseDivisionResultCoefficientFunction]
  have htotal : (k : ℕ) < 2 ^ (i + 1) := by
    have hk := k.isLt
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]
      omega
    omega
  rw [dite_eq_left htotal]
  simp [sparseDivisionResultCoefficients, k.isLt]

theorem sparseDivisionResultCoefficientFunction_upper
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (fun k : Fin (2 ^ i) =>
      sparseDivisionResultCoefficientFunction v i coeff (k + 2 ^ i)) =
      fun k : Fin (2 ^ i) =>
        (monomialSubspaceQuotient v i coeff).coeff k := by
  funext k
  rw [sparseDivisionResultCoefficientFunction]
  have htotal : (k : ℕ) + 2 ^ i < 2 ^ (i + 1) := by
    have hk := k.isLt
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]
      omega
    omega
  rw [dite_eq_left htotal]
  have hnot : ¬ (k : ℕ) + 2 ^ i < 2 ^ i := by omega
  simp [sparseDivisionResultCoefficients, hnot]

/-- Bit-level wiring of `sparseDivisionResultIndex`, applied blockwise to `b`-bit field
encodings. -/
def sparseDivisionResultBitIndex (b i : ℕ) :
    Fin ((2 ^ (i + 1)) * b) → Fin ((3 * 2 ^ i) * b) :=
  fun z =>
    let kj := finProdFinEquiv.symm z
    finProdFinEquiv (sparseDivisionResultIndex i kj.1, kj.2)

/-- Sparse division with its state rewired to the recursive low/high coefficient vector. -/
noncomputable def sparseDivisionResultSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    SharedBinaryEncoderCircuit (2 ^ (i + 1) * b) (2 ^ (i + 1) * b) :=
  compose (sparseDivisionSharedCircuit enc hinj hcard v i)
    (wireCircuit (sparseDivisionResultBitIndex b i))

theorem sparseDivisionResultSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ)
    (coeff : ℕ → F) :
    (sparseDivisionResultSharedCircuit enc hinj hcard v i).evalOutputs
        (additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ (i + 1)) => coeff k)) =
      additiveEncodedFieldBlock enc
        (sparseDivisionResultCoefficients v i coeff) := by
  rw [sparseDivisionResultSharedCircuit, compose_evalOutputs,
    sparseDivisionSharedCircuit_eval enc hinj hadd hcard,
    wireCircuit_evalOutputs]
  have hstate := sparseDivisionResultState_initial_eq v i coeff
  funext z
  obtain ⟨kj, rfl⟩ := finProdFinEquiv.surjective z
  unfold sparseDivisionResultBitIndex additiveEncodedFieldBlock
  simp only [Equiv.symm_apply_apply]
  exact congrArg (fun f => enc (f kj.1) kj.2) hstate

theorem sparseDivisionResultSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    (sparseDivisionResultSharedCircuit enc hinj hcard v i).size ≤
      (2 ^ i * (i + 2)) * (b * (b + b)) := by
  rw [sparseDivisionResultSharedCircuit, compose_size,
    wireCircuit_size, add_zero]
  exact sparseDivisionSharedCircuit_size_le enc hinj hcard v i

/-- Recursively convert monomial coefficients to coefficients in the additive novel basis. -/
noncomputable def monomialToNovelCoefficients
    {F : Type} [Field F] (v : ℕ → F) :
    (i : ℕ) → (ℕ → F) → ℕ → F
  | 0, coeff => coeff
  | i + 1, coeff => fun k =>
      if k < 2 ^ i then
        monomialToNovelCoefficients v i
          (fun n => (monomialSubspaceRemainder v i coeff).coeff n) k
      else
        monomialToNovelCoefficients v i
          (fun n => (monomialSubspaceQuotient v i coeff).coeff n)
          (k - 2 ^ i)

/-- Recursive conversion preserves the represented polynomial exactly. -/
theorem novelPolynomialPrefix_monomialToNovelCoefficients
    {F : Type} [Field F] (v : ℕ → F) :
    ∀ (i : ℕ) (coeff : ℕ → F),
      novelPolynomialPrefix v i (monomialToNovelCoefficients v i coeff) =
        monomialPolynomialPrefix i coeff := by
  intro i
  induction i with
  | zero =>
      intro coeff
      simp [novelPolynomialPrefix, monomialPolynomialPrefix,
        monomialToNovelCoefficients, additiveNovelPolynomial]
  | succ i ih =>
      intro coeff
      rw [novelPolynomialPrefix_succ]
      have hlow :
          novelPolynomialPrefix v i
              (monomialToNovelCoefficients v (i + 1) coeff) =
            novelPolynomialPrefix v i
              (monomialToNovelCoefficients v i
                (fun n => (monomialSubspaceRemainder v i coeff).coeff n)) := by
        simp only [novelPolynomialPrefix]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_range] at hk
        simp [monomialToNovelCoefficients, hk]
      have hhigh :
          novelPolynomialPrefix v i
              (fun k => monomialToNovelCoefficients v (i + 1) coeff
                (k + 2 ^ i)) =
            novelPolynomialPrefix v i
              (monomialToNovelCoefficients v i
                (fun n => (monomialSubspaceQuotient v i coeff).coeff n)) := by
        simp only [novelPolynomialPrefix]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_range] at hk
        have hnot : ¬ k + 2 ^ i < 2 ^ i := by omega
        simp [monomialToNovelCoefficients, hnot]
      rw [hlow, hhigh, ih, ih]
      exact (monomialPolynomialPrefix_split v i coeff).symm

/-- Recursive shared Boolean realization of monomial-to-novel conversion. -/
noncomputable def monomialToNovelSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    (i : ℕ) → SharedBinaryEncoderCircuit ((2 ^ i) * b) ((2 ^ i) * b)
  | 0 => wireCircuit id
  | i + 1 =>
      let divided := sparseDivisionResultSharedCircuit enc hinj hcard v i
      let lower := compose (wireCircuit (additiveFFTLowerInputIndex b i))
        (monomialToNovelSharedCircuit enc hinj hcard v i)
      let upper := compose (wireCircuit (additiveFFTUpperInputIndex b i))
        (monomialToNovelSharedCircuit enc hinj hcard v i)
      let recursed := castOutputs (additiveFFTBitLength_succ b i).symm
        (parallel lower upper)
      compose divided recursed

/-- Concatenating the two recursive outputs gives the level-`i+1` converted vector. -/
theorem additiveEncodedMonomialToNovel_succ
    {F : Type} [Field F] {b : ℕ}
    (enc : F → Fin b → Bool) (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (fun j => Fin.append
        (additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ i) =>
            monomialToNovelCoefficients v i
              (fun n => (monomialSubspaceRemainder v i coeff).coeff n) k))
        (additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ i) =>
            monomialToNovelCoefficients v i
              (fun n => (monomialSubspaceQuotient v i coeff).coeff n) k))
        (Fin.cast (additiveFFTBitLength_succ b i) j)) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) =>
          monomialToNovelCoefficients v (i + 1) coeff k) := by
  funext j
  let p := finProdFinEquiv.symm j
  have hj : finProdFinEquiv (p.1, p.2) = j :=
    Equiv.apply_symm_apply finProdFinEquiv j
  by_cases hp : p.1.val < 2 ^ i
  · let k0 : Fin (2 ^ i) := ⟨p.1.val, hp⟩
    have hflat : Fin.cast (additiveFFTBitLength_succ b i) j =
        Fin.castAdd ((2 ^ i) * b) (finProdFinEquiv (k0, p.2)) := by
      apply Fin.ext
      simpa [k0] using congrArg Fin.val hj.symm
    rw [hflat, Fin.append_left]
    unfold additiveEncodedFieldBlock
    rw [Equiv.symm_apply_apply]
    have hpj : finProdFinEquiv.symm j = p := rfl
    rw [hpj]
    simp [monomialToNovelCoefficients, hp, k0]
  · have hpge : 2 ^ i ≤ p.1.val := Nat.le_of_not_gt hp
    have hpbound : p.1.val < 2 ^ (i + 1) := p.1.isLt
    have hpbound' : p.1.val < (2 ^ i) * 2 := by
      simpa [pow_succ] using hpbound
    have hrem : p.1.val - 2 ^ i < 2 ^ i := by omega
    let k1 : Fin (2 ^ i) := ⟨p.1.val - 2 ^ i, hrem⟩
    have hpEq : p.1.val = 2 ^ i + (p.1.val - 2 ^ i) := by omega
    have hmul :
        b * p.1.val = b * (2 ^ i) + b * (p.1.val - 2 ^ i) := by
      have hscaled := congrArg (fun z : ℕ => b * z) hpEq
      calc
        b * p.1.val = b * (2 ^ i + (p.1.val - 2 ^ i)) := hscaled
        _ = _ := by ring
    have hflat : Fin.cast (additiveFFTBitLength_succ b i) j =
        Fin.natAdd ((2 ^ i) * b) (finProdFinEquiv (k1, p.2)) := by
      apply Fin.ext
      have hjval : j.val = p.2.val + b * p.1.val := by
        simpa [finProdFinEquiv] using congrArg Fin.val hj.symm
      simp only [Fin.val_cast, Fin.val_natAdd]
      change j.val =
        (2 ^ i) * b + (p.2.val + b * (p.1.val - 2 ^ i))
      rw [hjval, hmul]
      ring
    rw [hflat, Fin.append_right]
    unfold additiveEncodedFieldBlock
    rw [Equiv.symm_apply_apply]
    have hpj : finProdFinEquiv.symm j = p := rfl
    rw [hpj]
    simp [monomialToNovelCoefficients, hp, k1]

/-- The recursive circuit computes every encoded novel-basis coefficient. -/
theorem monomialToNovelSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ (i : ℕ) (coeff : ℕ → F),
      (monomialToNovelSharedCircuit enc hinj hcard v i).evalOutputs
          (additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ i) => coeff k)) =
        additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ i) =>
            monomialToNovelCoefficients v i coeff k) := by
  intro i
  induction i with
  | zero =>
      intro coeff
      rw [monomialToNovelSharedCircuit, wireCircuit_evalOutputs]
      funext j
      simp [additiveEncodedFieldBlock, monomialToNovelCoefficients,
        finProdFinEquiv]
  | succ i ih =>
      intro coeff
      rw [monomialToNovelSharedCircuit, compose_evalOutputs,
        sparseDivisionResultSharedCircuit_eval enc hinj hadd hcard,
        castOutputs_evalOutputs, parallel_evalOutputs]
      simp only [compose_evalOutputs, wireCircuit_evalOutputs]
      have hfinite :
          (fun k : Fin (2 ^ (i + 1)) =>
            sparseDivisionResultCoefficientFunction v i coeff k) =
          sparseDivisionResultCoefficients v i coeff := by
        funext k
        exact sparseDivisionResultCoefficientFunction_apply_fin v i coeff k
      rw [← hfinite,
        additiveFFTLowerInputIndex_encode enc
          (sparseDivisionResultCoefficientFunction v i coeff),
        additiveFFTUpperInputIndex_encode enc
          (sparseDivisionResultCoefficientFunction v i coeff),
        sparseDivisionResultCoefficientFunction_lower,
        sparseDivisionResultCoefficientFunction_upper,
        ih, ih]
      exact additiveEncodedMonomialToNovel_succ enc v i coeff

/-- One recursive conversion level costs one sparse division plus two recursive calls. -/
theorem monomialToNovelSharedCircuit_size_succ
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    (monomialToNovelSharedCircuit enc hinj hcard v (i + 1)).size ≤
      (2 ^ i * (i + 2)) * (b * (b + b)) +
        2 * (monomialToNovelSharedCircuit enc hinj hcard v i).size := by
  rw [monomialToNovelSharedCircuit, compose_size, castOutputs_size,
    parallel_size, compose_size, compose_size, wireCircuit_size,
    wireCircuit_size, zero_add]
  have hdivision := sparseDivisionResultSharedCircuit_size_le
    enc hinj hcard v i
  omega

theorem monomialToNovelSizeRecurrenceBound (m i B : ℕ) :
    (m * (i + 2)) * B + 2 * ((m * (i + 1) ^ 2) * B) ≤
      ((2 * m) * (i + 2) ^ 2) * B := by
  calc
    _ = (m * B) * ((i + 2) + 2 * (i + 1) ^ 2) := by ring
    _ ≤ (m * B) * (2 * (i + 2) ^ 2) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ = _ := by ring

/-- Level-`i` monomial-to-novel conversion uses at most `2 ^ i · (i + 1)² · (b · 2b)` gates. -/
theorem monomialToNovelSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ i : ℕ,
      (monomialToNovelSharedCircuit enc hinj hcard v i).size ≤
        ((2 ^ i * (i + 1) ^ 2) * (b * (b + b))) := by
  intro i
  induction i with
  | zero =>
      simp [monomialToNovelSharedCircuit, wireCircuit_size]
  | succ i ih =>
      let B := b * (b + b)
      calc
        (monomialToNovelSharedCircuit enc hinj hcard v (i + 1)).size ≤
            (2 ^ i * (i + 2)) * B +
              2 * (monomialToNovelSharedCircuit enc hinj hcard v i).size :=
          monomialToNovelSharedCircuit_size_succ enc hinj hcard v i
        _ ≤ (2 ^ i * (i + 2)) * B +
              2 * ((2 ^ i * (i + 1) ^ 2) * B) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 ih) _
        _ ≤ ((2 * 2 ^ i) * (i + 2) ^ 2) * B :=
          monomialToNovelSizeRecurrenceBound (2 ^ i) i B
        _ = ((2 ^ (i + 1) * (i + 1 + 1) ^ 2) *
            (b * (b + b))) := by
          dsimp [B]
          rw [pow_succ]
          ring

end

end
end PCP.BGHSV05
