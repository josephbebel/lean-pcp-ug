import PCP.BGHSV05.AdditiveFFT.InverseCircuit
import PCP.BGHSV05.FieldCircuit.Arithmetic
import PCP.BGHSV05.CSP.Universality
import PCP.BGHSV05.AdditiveFFT.MonomialToNovel
import PCP.BGHSV05.AdditiveFFT.NovelToMonomial
import Codes.Spielman.TannerCircuit
import Mathlib.LinearAlgebra.Lagrange

/-!
# Quasi-linear multiplication in `GF(2^f)` by the additive FFT

This file builds a Boolean circuit multiplying two elements of `GF(2^f)`, given in the power basis
of a root `θ` of a sparse modulus. The two operands are read as `GF(2)`-polynomials of degree `< f`;
the circuit evaluates both at every point of a small field `GF(2^k)` (monomial-to-novel conversion
followed by the forward additive FFT), multiplies the values pointwise, interpolates by the inverse
additive FFT, converts the novel-basis coefficients back to monomial coefficients, and reduces
modulo the modulus `p`.

## Main definitions and results

* `forwardAdditiveFFT`, `forwardAdditiveFFTSharedCircuit`: the forward transform, which reverses
  the butterfly network of the inverse transform and has the same `i · 2^i · (2b)²` gate bound.
* `inverseAdditiveFFT_recovers_exact_of_natDegree_lt`: interpolation from the `2^i` points of an
  affine coset recovers every polynomial of degree `< 2^i`. This is why the parameters satisfy
  `2 f ≤ 2^k + 1`: the product of two operands of degree `< f` has degree at most `2f - 2`.
* `exists_quasiLinear_reductionSharedCircuit`: reduction modulo a degree-`f` polynomial `p` with
  root `θ` and at most `s` nonzero coefficients, by a circuit with at most `2^k · (s + 1) · 2`
  gates, which is `O(f · s)` when `2^k = O(f)` (`sparseReductionProgram` sweeps the high coefficients downward with XOR updates).
* `quasiLinearFieldMulCoreCircuit`, `quasiLinearFieldMulCoreCircuit_size_le`,
  `quasiLinearFieldMulCoreCircuit_eval`: the composed circuit, its size bound, and its
  correctness.

The modulus `p`, its root `θ` and the support bound `s` are parameters: the size bound is
quasi-linear only when `s` is small, and this file does not show that a sparse modulus of every
degree `f` exists.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-! ## The forward additive butterfly: the exact inverse of `inverseAdditiveButterfly` -/

/-- The field-level forward butterfly.  Given the level-`(i+1)` novel-basis coefficient pair
`(p0, p1)`, recovers the two level-`i` branch values `(q0, q1)` with
`inverseAdditiveButterfly a c q0 q1 = (p0, p1)` whenever `c ≠ 0`.  Unlike the inverse butterfly,
this direction needs no field inversion. -/
def forwardAdditiveButterfly {F : Type} [Field F] (a c p0 p1 : F) : F × F :=
  (p0 + a * p1, p0 + (a + c) * p1)

/-- `forwardAdditiveButterfly` is a two-sided inverse of `inverseAdditiveButterfly`
whenever the fixed scalar `c` is nonzero. -/
theorem forwardAdditiveButterfly_inverseAdditiveButterfly
    {F : Type} [Field F] (htwo : (2 : F) = 0) (a c q0 q1 : F) (hc : c ≠ 0) :
    forwardAdditiveButterfly a c
        (inverseAdditiveButterfly a c q0 q1).1
        (inverseAdditiveButterfly a c q0 q1).2 = (q0, q1) := by
  simp only [inverseAdditiveButterfly, forwardAdditiveButterfly]
  ext
  · dsimp only
    field_simp
    linear_combination (q0 * a + a * q1) * htwo
  · dsimp only
    field_simp
    linear_combination (q0 * c + q0 * a + a * q1) * htwo

/-- A fixed forward butterfly is additive in its pair of inputs. -/
theorem forwardAdditiveButterfly_add
    {F : Type} [Field F] (a c p0 p1 r0 r1 : F) :
    forwardAdditiveButterfly a c (p0 + r0) (p1 + r1) =
      ((forwardAdditiveButterfly a c p0 p1).1 +
          (forwardAdditiveButterfly a c r0 r1).1,
        (forwardAdditiveButterfly a c p0 p1).2 +
          (forwardAdditiveButterfly a c r0 r1).2) := by
  ext <;> simp [forwardAdditiveButterfly] <;> ring

/-- Decode two input blocks, apply the forward butterfly, and encode its two outputs. -/
noncomputable def forwardAdditiveButterflyBitMap
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (bits : Fin (b + b) → Bool) : Fin (b + b) → Bool :=
  let p0 := additiveDecodeBits enc hinj hcard (additivePairLowerBits bits)
  let p1 := additiveDecodeBits enc hinj hcard (additivePairUpperBits bits)
  let q := forwardAdditiveButterfly a c p0 p1
  Fin.append (enc q.1) (enc q.2)

theorem forwardAdditiveButterflyBitMap_zero
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    forwardAdditiveButterflyBitMap enc hinj hcard a c (fun _ => false) =
      fun _ => false := by
  have hlower : additivePairLowerBits (fun _ : Fin (b + b) => false) =
      fun _ => false := rfl
  have hupper : additivePairUpperBits (fun _ : Fin (b + b) => false) =
      fun _ => false := rfl
  unfold forwardAdditiveButterflyBitMap
  rw [hlower, hupper, additiveDecodeBits_zero enc hinj hadd hcard]
  simp [forwardAdditiveButterfly, additiveEncoding_zero enc hadd]
  funext k
  induction k using Fin.addCases with
  | left j => simp [Fin.append_left]
  | right j =>
      change Fin.append (fun _ : Fin b => false) (fun _ : Fin b => false)
        (Fin.natAdd b j) = false
      rw [Fin.append_right]

theorem forwardAdditiveButterflyBitMap_xor
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (x y : Fin (b + b) → Bool) :
    forwardAdditiveButterflyBitMap enc hinj hcard a c (fun i => x i ^^ y i) =
      fun j =>
        forwardAdditiveButterflyBitMap enc hinj hcard a c x j ^^
          forwardAdditiveButterflyBitMap enc hinj hcard a c y j := by
  let x0 := additiveDecodeBits enc hinj hcard (additivePairLowerBits x)
  let x1 := additiveDecodeBits enc hinj hcard (additivePairUpperBits x)
  let y0 := additiveDecodeBits enc hinj hcard (additivePairLowerBits y)
  let y1 := additiveDecodeBits enc hinj hcard (additivePairUpperBits y)
  let px := forwardAdditiveButterfly a c x0 x1
  let py := forwardAdditiveButterfly a c y0 y1
  have hxmap :
      forwardAdditiveButterflyBitMap enc hinj hcard a c x =
        Fin.append (enc px.1) (enc px.2) := rfl
  have hymap :
      forwardAdditiveButterflyBitMap enc hinj hcard a c y =
        Fin.append (enc py.1) (enc py.2) := rfl
  have hlower :
      additivePairLowerBits (fun i => x i ^^ y i) =
        fun j => additivePairLowerBits x j ^^ additivePairLowerBits y j := rfl
  have hupper :
      additivePairUpperBits (fun i => x i ^^ y i) =
        fun j => additivePairUpperBits x j ^^ additivePairUpperBits y j := rfl
  have hxyMap :
      forwardAdditiveButterflyBitMap enc hinj hcard a c (fun i => x i ^^ y i) =
        Fin.append (enc (px.1 + py.1)) (enc (px.2 + py.2)) := by
    unfold forwardAdditiveButterflyBitMap
    rw [hlower, hupper,
      additiveDecodeBits_xor enc hinj hadd hcard,
      additiveDecodeBits_xor enc hinj hadd hcard]
    exact congrArg (fun p : F × F => Fin.append (enc p.1) (enc p.2))
      (forwardAdditiveButterfly_add a c x0 x1 y0 y1)
  rw [hxyMap, hxmap, hymap]
  funext k
  induction k using Fin.addCases with
  | left j =>
      simp only [Fin.append_left]
      exact hadd px.1 py.1 j
  | right j =>
      rw [Fin.append_right, Fin.append_right, Fin.append_right]
      exact hadd px.2 py.2 j

/-- The shared Boolean circuit for one forward additive FFT butterfly. -/
noncomputable def forwardAdditiveButterflySharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    SharedBinaryEncoderCircuit (b + b) (b + b) :=
  xorHomSharedCircuit (forwardAdditiveButterflyBitMap enc hinj hcard a c)

theorem forwardAdditiveButterflySharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (bits : Fin (b + b) → Bool) :
    (forwardAdditiveButterflySharedCircuit enc hinj hcard a c).evalOutputs bits =
      forwardAdditiveButterflyBitMap enc hinj hcard a c bits := by
  exact xorHomSharedCircuit_eval _
    (forwardAdditiveButterflyBitMap_zero enc hinj hadd hcard a c)
    (forwardAdditiveButterflyBitMap_xor enc hinj hadd hcard a c) bits

theorem forwardAdditiveButterflySharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    (forwardAdditiveButterflySharedCircuit enc hinj hcard a c).size ≤
      (b + b) * (b + b) := by
  exact xorHomSharedCircuit_size_le _

theorem forwardAdditiveButterflyBitMap_encode_pair
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c p0 p1 : F) :
    forwardAdditiveButterflyBitMap enc hinj hcard a c
        (Fin.append (enc p0) (enc p1)) =
      let q := forwardAdditiveButterfly a c p0 p1
      Fin.append (enc q.1) (enc q.2) := by
  have hlower :
      additivePairLowerBits (Fin.append (enc p0) (enc p1)) = enc p0 := by
    funext j; exact Fin.append_left _ _ j
  have hupper :
      additivePairUpperBits (Fin.append (enc p0) (enc p1)) = enc p1 := by
    funext j; exact Fin.append_right _ _ j
  unfold forwardAdditiveButterflyBitMap
  rw [hlower, hupper, additiveDecodeBits_encode, additiveDecodeBits_encode]

theorem forwardAdditiveButterflySharedCircuit_eval_encode_pair
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c p0 p1 : F) :
    (forwardAdditiveButterflySharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (enc p0) (enc p1)) =
      let q := forwardAdditiveButterfly a c p0 p1
      Fin.append (enc q.1) (enc q.2) := by
  rw [forwardAdditiveButterflySharedCircuit_eval enc hinj hadd hcard]
  exact forwardAdditiveButterflyBitMap_encode_pair enc hinj hcard a c p0 p1

/-! ## A parallel layer of forward additive FFT butterflies

The same construction as `additiveButterflyLayerSharedCircuit`, with the same input/output
reindexing `additiveButterflyLayerInputIndex` / `additiveButterflyLayerOutputIndex` and
`additiveEncodedFieldBlock`, applied to `forwardAdditiveButterflySharedCircuit`. -/

/-- One selected coefficient pair followed by its forward butterfly. -/
noncomputable def forwardAdditiveButterflyAtCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) (v : Fin n) :
    SharedBinaryEncoderCircuit ((n * b) + (n * b)) (b + b) :=
  compose
    (wireCircuit (additiveButterflyLayerInputIndex v))
    (forwardAdditiveButterflySharedCircuit enc hinj hcard a c)

/-- Apply one forward-additive-FFT butterfly in parallel at all `n` coefficient positions. -/
noncomputable def forwardAdditiveButterflyLayerSharedCircuit
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    SharedBinaryEncoderCircuit ((n * b) + (n * b)) ((n * b) + (n * b)) :=
  compose
    (parallelFixedOutput (fun v => forwardAdditiveButterflyAtCircuit enc hinj hcard a c v))
    (wireCircuit additiveButterflyLayerOutputIndex)

theorem forwardAdditiveButterflyAtCircuit_eval_encode_blocks
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (p0 p1 : Fin n → F) (v : Fin n) :
    (forwardAdditiveButterflyAtCircuit enc hinj hcard a c v).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc p0)
          (additiveEncodedFieldBlock enc p1)) =
      let q := forwardAdditiveButterfly a c (p0 v) (p1 v)
      Fin.append (enc q.1) (enc q.2) := by
  rw [forwardAdditiveButterflyAtCircuit, compose_evalOutputs, wireCircuit_evalOutputs,
    additiveButterflyLayerInputIndex_encode enc p0 p1]
  exact forwardAdditiveButterflySharedCircuit_eval_encode_pair
    enc hinj hadd hcard a c (p0 v) (p1 v)

theorem forwardAdditiveButterflyAtCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) (v : Fin n) :
    (forwardAdditiveButterflyAtCircuit enc hinj hcard a c v).size ≤
      (b + b) * (b + b) := by
  rw [forwardAdditiveButterflyAtCircuit, compose_size, wireCircuit_size, Nat.zero_add]
  exact forwardAdditiveButterflySharedCircuit_size_le enc hinj hcard a c

theorem forwardAdditiveButterflyLayerSharedCircuit_eval_lower
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (p0 p1 : Fin n → F) (v : Fin n) (j : Fin b) :
    (forwardAdditiveButterflyLayerSharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc p0)
          (additiveEncodedFieldBlock enc p1))
        (Fin.castAdd (n * b) (finProdFinEquiv (v, j))) =
      enc (forwardAdditiveButterfly a c (p0 v) (p1 v)).1 j := by
  rw [forwardAdditiveButterflyLayerSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs]
  simp only [additiveButterflyLayerOutputIndex, Fin.addCases_left,
    Equiv.symm_apply_apply]
  rw [parallelFixedOutput_evalOutputs_apply,
    forwardAdditiveButterflyAtCircuit_eval_encode_blocks enc hinj hadd hcard]
  exact Fin.append_left _ _ j

theorem forwardAdditiveButterflyLayerSharedCircuit_eval_upper
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (p0 p1 : Fin n → F) (v : Fin n) (j : Fin b) :
    (forwardAdditiveButterflyLayerSharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc p0)
          (additiveEncodedFieldBlock enc p1))
        (Fin.natAdd (n * b) (finProdFinEquiv (v, j))) =
      enc (forwardAdditiveButterfly a c (p0 v) (p1 v)).2 j := by
  rw [forwardAdditiveButterflyLayerSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs]
  simp only [additiveButterflyLayerOutputIndex, Fin.addCases_right,
    Equiv.symm_apply_apply]
  rw [parallelFixedOutput_evalOutputs_apply,
    forwardAdditiveButterflyAtCircuit_eval_encode_blocks enc hinj hadd hcard]
  exact Fin.append_right _ _ j

/-- One parallel layer maps the two encoded coefficient blocks to the two exact forward-butterfly
value blocks. -/
theorem forwardAdditiveButterflyLayerSharedCircuit_eval_encode_blocks
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (p0 p1 : Fin n → F) :
    (forwardAdditiveButterflyLayerSharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc p0)
          (additiveEncodedFieldBlock enc p1)) =
      Fin.append
        (additiveEncodedFieldBlock enc (fun v =>
          (forwardAdditiveButterfly a c (p0 v) (p1 v)).1))
        (additiveEncodedFieldBlock enc (fun v =>
          (forwardAdditiveButterfly a c (p0 v) (p1 v)).2)) := by
  funext k
  induction k using Fin.addCases with
  | left k =>
      rw [Fin.append_left]
      let p := finProdFinEquiv.symm k
      have hp : finProdFinEquiv (p.1, p.2) = k := Equiv.apply_symm_apply finProdFinEquiv k
      rw [← hp]
      simpa [additiveEncodedFieldBlock, p] using
        (forwardAdditiveButterflyLayerSharedCircuit_eval_lower
          enc hinj hadd hcard a c p0 p1 p.1 p.2)
  | right k =>
      rw [Fin.append_right]
      let p := finProdFinEquiv.symm k
      have hp : finProdFinEquiv (p.1, p.2) = k := Equiv.apply_symm_apply finProdFinEquiv k
      rw [← hp]
      simpa [additiveEncodedFieldBlock, p] using
        (forwardAdditiveButterflyLayerSharedCircuit_eval_upper
          enc hinj hadd hcard a c p0 p1 p.1 p.2)

/-- A layer of `n` forward butterflies costs at most `n * (2b)^2` shared gates. -/
theorem forwardAdditiveButterflyLayerSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b n : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    (forwardAdditiveButterflyLayerSharedCircuit (n := n) enc hinj hcard a c).size ≤
      n * ((b + b) * (b + b)) := by
  rw [forwardAdditiveButterflyLayerSharedCircuit, compose_size,
    wireCircuit_size, Nat.add_zero]
  exact parallelFixedOutput_size_le _ _ (fun v =>
    forwardAdditiveButterflyAtCircuit_size_le enc hinj hcard a c v)

/-! ## The forward additive FFT on coefficient functions

The dual of `inverseAdditiveFFT`: instead of recursing on the two halves and then combining with
one butterfly, it first splits with one forward butterfly and then recurses on the two halves. -/

/-- Recursive forward additive FFT: novel-basis coefficients (relative to `beta`) to point
values on `beta + V_i`. -/
noncomputable def forwardAdditiveFFT {F : Type} [Field F]
    (v : ℕ → F) : ℕ → F → (ℕ → F) → ℕ → F
  | 0, _, coeff => fun _ => coeff 0
  | i + 1, beta, coeff =>
      let a := (additiveSubspacePolynomial v i).eval beta
      let c := (additiveSubspacePolynomial v i).eval (v i)
      let q0 := fun k => (forwardAdditiveButterfly a c (coeff k) (coeff (k + 2 ^ i))).1
      let q1 := fun k => (forwardAdditiveButterfly a c (coeff k) (coeff (k + 2 ^ i))).2
      fun k =>
        if k < 2 ^ i then
          forwardAdditiveFFT v i beta q0 k
        else
          forwardAdditiveFFT v i (beta + v i) q1 (k - 2 ^ i)

/-- The forward transform evaluates the novel-basis polynomial exactly at every point of the
affine binary span. -/
theorem forwardAdditiveFFT_correct
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0) :
    ∀ {i : ℕ},
      (∀ j < i, (additiveSubspacePolynomial v j).eval (v j) ≠ 0) →
      ∀ (beta : F) (coeff : ℕ → F) {k : ℕ}, k < 2 ^ i →
        forwardAdditiveFFT v i beta coeff k =
          (novelPolynomialPrefix v i coeff).eval (beta + binarySpanPoint v i k) := by
  intro i
  induction i with
  | zero =>
      intro hnonzero beta coeff k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [novelPolynomialPrefix, forwardAdditiveFFT, binarySpanPoint,
        additiveNovelPolynomial]
  | succ i ih =>
      intro hnonzero beta coeff k hk
      by_cases hlow : k < 2 ^ i
      · have hunfold : forwardAdditiveFFT v (i + 1) beta coeff k =
            forwardAdditiveFFT v i beta
              (fun k => (forwardAdditiveButterfly
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i))
                (coeff k) (coeff (k + 2 ^ i))).1) k := by
          simp only [forwardAdditiveFFT, hlow, ↓reduceIte]
        rw [hunfold,
          ih (fun j hj => hnonzero j (by omega)) beta _ hlow]
        have hpt : binarySpanPoint v (i + 1) k = binarySpanPoint v i k := by
          simp [binarySpanPoint, hlow]
        rw [hpt, novelPolynomialPrefix_succ, Polynomial.eval_add, Polynomial.eval_mul,
          additiveSubspacePolynomial_eval_add_binarySpanPoint v htwo hlow]
        have hq0eq :
            (fun k => (forwardAdditiveButterfly
              ((additiveSubspacePolynomial v i).eval beta)
              ((additiveSubspacePolynomial v i).eval (v i))
              (coeff k) (coeff (k + 2 ^ i))).1) =
              fun k => coeff k +
                (additiveSubspacePolynomial v i).eval beta * coeff (k + 2 ^ i) := by
          funext k; simp [forwardAdditiveButterfly]
        rw [hq0eq, novelPolynomialPrefix_add, novelPolynomialPrefix_const_mul]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      · have hrem : k - 2 ^ i < 2 ^ i := by
          rw [pow_succ] at hk; omega
        have hunfold : forwardAdditiveFFT v (i + 1) beta coeff k =
            forwardAdditiveFFT v i (beta + v i)
              (fun k => (forwardAdditiveButterfly
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i))
                (coeff k) (coeff (k + 2 ^ i))).2) (k - 2 ^ i) := by
          simp only [forwardAdditiveFFT, hlow, ↓reduceIte]
        rw [hunfold,
          ih (fun j hj => hnonzero j (by omega)) (beta + v i) _ hrem]
        have hpt : binarySpanPoint v (i + 1) k = v i + binarySpanPoint v i (k - 2 ^ i) := by
          simp [binarySpanPoint, hlow]
        have hpoint :
            beta + (v i + binarySpanPoint v i (k - 2 ^ i)) =
              (beta + v i) + binarySpanPoint v i (k - 2 ^ i) := by
          ring
        rw [hpt, hpoint, novelPolynomialPrefix_succ, Polynomial.eval_add, Polynomial.eval_mul,
          additiveSubspacePolynomial_eval_add_binarySpanPoint v htwo hrem,
          additiveSubspacePolynomial_eval_add v htwo]
        have hq1eq :
            (fun k => (forwardAdditiveButterfly
              ((additiveSubspacePolynomial v i).eval beta)
              ((additiveSubspacePolynomial v i).eval (v i))
              (coeff k) (coeff (k + 2 ^ i))).2) =
              fun k => coeff k +
                ((additiveSubspacePolynomial v i).eval beta +
                  (additiveSubspacePolynomial v i).eval (v i)) * coeff (k + 2 ^ i) := by
          funext k; simp [forwardAdditiveButterfly]
        rw [hq1eq, novelPolynomialPrefix_add, novelPolynomialPrefix_const_mul]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-! ## The forward additive FFT circuit

The dual of `inverseAdditiveFFTSharedCircuit`: the butterfly layer is applied to the level-`(i+1)`
input before recursing (with offsets `beta` and `beta + v i`), and the two recursive outputs are
concatenated (by `parallel`, then `castOutputs`) into the level-`(i+1)` value array. The recursion
has the same shape and per-level cost as the inverse transform, hence the same
`i · 2^i · (2b)²` size bound. -/

/-- The recursive shared Boolean realization of `forwardAdditiveFFT`. -/
noncomputable def forwardAdditiveFFTSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    (i : ℕ) → F →
      SharedBinaryEncoderCircuit ((2 ^ i) * b) ((2 ^ i) * b)
  | 0, _ => wireCircuit id
  | i + 1, beta =>
      let splitIn : SharedBinaryEncoderCircuit ((2 ^ (i + 1)) * b) (((2 ^ i) * b) + ((2 ^ i) * b)) :=
        wireCircuit (Fin.cast (additiveFFTBitLength_succ b i).symm)
      let layer := forwardAdditiveButterflyLayerSharedCircuit
        (n := 2 ^ i) enc hinj hcard
        ((additiveSubspacePolynomial v i).eval beta)
        ((additiveSubspacePolynomial v i).eval (v i))
      let preRec := compose splitIn layer
      let lower := compose (wireCircuit (Fin.castAdd ((2 ^ i) * b)))
        (forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta)
      let upper := compose (wireCircuit (Fin.natAdd ((2 ^ i) * b)))
        (forwardAdditiveFFTSharedCircuit enc hinj hcard v i (beta + v i))
      let children := parallel lower upper
      castOutputs (additiveFFTBitLength_succ b i).symm (compose preRec children)

theorem forwardAdditiveFFTSharedCircuit_size_succ
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F)
    (i : ℕ) (beta : F) :
    (forwardAdditiveFFTSharedCircuit enc hinj hcard v (i + 1) beta).size ≤
      (forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta).size +
        (forwardAdditiveFFTSharedCircuit
          enc hinj hcard v i (beta + v i)).size +
        (forwardAdditiveButterflyLayerSharedCircuit
          (n := 2 ^ i) enc hinj hcard
          ((additiveSubspacePolynomial v i).eval beta)
          ((additiveSubspacePolynomial v i).eval (v i))).size := by
  simp only [forwardAdditiveFFTSharedCircuit, castOutputs_size, compose_size,
    parallel_size, wireCircuit_size, Nat.zero_add]
  omega

/-- At level `i`, the forward transform circuit has at most `i · 2^i · (2b)²` gates, the bound of
`inverseAdditiveFFTSharedCircuit_size_le`. -/
theorem forwardAdditiveFFTSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ (i : ℕ) (beta : F),
      (forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta).size ≤
        i * (2 ^ i) * ((b + b) * (b + b)) := by
  intro i
  induction i with
  | zero =>
      intro beta
      simp [forwardAdditiveFFTSharedCircuit, wireCircuit_size]
  | succ i ih =>
      intro beta
      calc
        (forwardAdditiveFFTSharedCircuit enc hinj hcard v (i + 1) beta).size ≤
            (forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta).size +
              (forwardAdditiveFFTSharedCircuit enc hinj hcard v i (beta + v i)).size +
              (forwardAdditiveButterflyLayerSharedCircuit
                (n := 2 ^ i) enc hinj hcard
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i))).size :=
          forwardAdditiveFFTSharedCircuit_size_succ enc hinj hcard v i beta
        _ ≤ i * (2 ^ i) * ((b + b) * (b + b)) +
              i * (2 ^ i) * ((b + b) * (b + b)) +
              (2 ^ i) * ((b + b) * (b + b)) := by
            exact Nat.add_le_add
              (Nat.add_le_add (ih beta) (ih (beta + v i)))
              (forwardAdditiveButterflyLayerSharedCircuit_size_le
                enc hinj hcard
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i)))
        _ ≤ _ := additiveFFTSizeRecurrenceBound i ((b + b) * (b + b))

/-- Splitting the raw level-`(i+1)` coefficient input via the numeric cast is the same as
selecting the two half-blocks via `additiveFFTLowerInputIndex` / `additiveFFTUpperInputIndex`. -/
theorem forwardAdditiveFFTSplitIn_eval
    {F : Type} {b i : ℕ} (enc : F → Fin b → Bool) (coeff : ℕ → F) :
    (fun j : Fin (((2 ^ i) * b) + ((2 ^ i) * b)) =>
      additiveEncodedFieldBlock enc (fun k : Fin (2 ^ (i + 1)) => coeff k)
        (Fin.cast (additiveFFTBitLength_succ b i).symm j)) =
      Fin.append
        (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => coeff k))
        (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => coeff (k + 2 ^ i))) := by
  funext j
  induction j using Fin.addCases with
  | left k =>
      rw [Fin.append_left]
      have hcast : Fin.cast (additiveFFTBitLength_succ b i).symm
          (Fin.castAdd ((2 ^ i) * b) k) = additiveFFTLowerInputIndex b i k := rfl
      rw [hcast]
      exact congrFun (additiveFFTLowerInputIndex_encode enc coeff) k
  | right k =>
      rw [Fin.append_right]
      have hcast : Fin.cast (additiveFFTBitLength_succ b i).symm
          (Fin.natAdd ((2 ^ i) * b) k) = additiveFFTUpperInputIndex b i k := rfl
      rw [hcast]
      exact congrFun (additiveFFTUpperInputIndex_encode enc coeff) k

/-- Concatenating the two recursive forward outputs gives the level-`i+1` value vector. -/
theorem additiveEncodedForwardAdditiveFFT_succ
    {F : Type} [Field F] {b : ℕ}
    (enc : F → Fin b → Bool) (v : ℕ → F) (i : ℕ) (beta : F) (coeff : ℕ → F) :
    (fun j =>
        Fin.append
          (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) =>
            forwardAdditiveFFT v i beta
              (fun k => (forwardAdditiveButterfly
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i))
                (coeff k) (coeff (k + 2 ^ i))).1) k))
          (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) =>
            forwardAdditiveFFT v i (beta + v i)
              (fun k => (forwardAdditiveButterfly
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i))
                (coeff k) (coeff (k + 2 ^ i))).2) k))
          (Fin.cast (additiveFFTBitLength_succ b i) j)) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) => forwardAdditiveFFT v (i + 1) beta coeff k) := by
  funext j
  let p := finProdFinEquiv.symm j
  have hj : finProdFinEquiv (p.1, p.2) = j := Equiv.apply_symm_apply finProdFinEquiv j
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
    simp only [forwardAdditiveFFT, hp, ↓reduceIte, k0]
  · have hpge : 2 ^ i ≤ p.1.val := Nat.le_of_not_gt hp
    have hpbound : p.1.val < 2 ^ (i + 1) := p.1.isLt
    have hpbound' : p.1.val < (2 ^ i) * 2 := by simpa [pow_succ] using hpbound
    have hrem : p.1.val - 2 ^ i < 2 ^ i := by omega
    let k1 : Fin (2 ^ i) := ⟨p.1.val - 2 ^ i, hrem⟩
    have hpEq : p.1.val = 2 ^ i + (p.1.val - 2 ^ i) := by omega
    have hmul : b * p.1.val = b * (2 ^ i) + b * (p.1.val - 2 ^ i) := by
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
      change j.val = (2 ^ i) * b + (p.2.val + b * (p.1.val - 2 ^ i))
      rw [hjval, hmul]
      ring
    rw [hflat, Fin.append_right]
    unfold additiveEncodedFieldBlock
    rw [Equiv.symm_apply_apply]
    have hpj : finProdFinEquiv.symm j = p := rfl
    rw [hpj]
    simp only [forwardAdditiveFFT, hp, ↓reduceIte, k1]

/-- On the encoded novel-basis coefficients, the circuit outputs the encoded values
`forwardAdditiveFFT v i beta coeff`. -/
theorem forwardAdditiveFFTSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ (i : ℕ) (beta : F) (coeff : ℕ → F),
      (forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta).evalOutputs
          (additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ i) => coeff k)) =
        additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ i) => forwardAdditiveFFT v i beta coeff k) := by
  intro i
  induction i with
  | zero =>
      intro beta coeff
      rw [forwardAdditiveFFTSharedCircuit, wireCircuit_evalOutputs]
      funext j
      simp [additiveEncodedFieldBlock, forwardAdditiveFFT, finProdFinEquiv]
  | succ i ih =>
      intro beta coeff
      rw [forwardAdditiveFFTSharedCircuit, castOutputs_evalOutputs]
      simp only [compose_evalOutputs, parallel_evalOutputs, wireCircuit_evalOutputs]
      rw [forwardAdditiveFFTSplitIn_eval enc coeff,
        forwardAdditiveButterflyLayerSharedCircuit_eval_encode_blocks enc hinj hadd hcard]
      simp only [Fin.append_left, Fin.append_right]
      show (fun j =>
          Fin.append
            ((forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta).evalOutputs
              (additiveEncodedFieldBlock enc (fun k =>
                (forwardAdditiveButterfly ((additiveSubspacePolynomial v i).eval beta)
                  ((additiveSubspacePolynomial v i).eval (v i))
                  (coeff k) (coeff (k + 2 ^ i))).1)))
            ((forwardAdditiveFFTSharedCircuit enc hinj hcard v i (beta + v i)).evalOutputs
              (additiveEncodedFieldBlock enc (fun k =>
                (forwardAdditiveButterfly ((additiveSubspacePolynomial v i).eval beta)
                  ((additiveSubspacePolynomial v i).eval (v i))
                  (coeff k) (coeff (k + 2 ^ i))).2)))
            (Fin.cast (additiveFFTBitLength_succ b i) j)) =
          additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ (i + 1)) => forwardAdditiveFFT v (i + 1) beta coeff k)
      have hlowIH := ih beta (fun k => (forwardAdditiveButterfly
        ((additiveSubspacePolynomial v i).eval beta)
        ((additiveSubspacePolynomial v i).eval (v i))
        (coeff k) (coeff (k + 2 ^ i))).1)
      have hhighIH := ih (beta + v i) (fun k => (forwardAdditiveButterfly
        ((additiveSubspacePolynomial v i).eval beta)
        ((additiveSubspacePolynomial v i).eval (v i))
        (coeff k) (coeff (k + 2 ^ i))).2)
      rw [hlowIH, hhighIH]
      exact additiveEncodedForwardAdditiveFFT_succ enc v i beta coeff

/-! ## The pointwise-multiplication layer

Uses the generic `n`-fold parallel combinator `parallelFixedOutput` together with the schoolbook
`fieldMulSharedCircuit`, instantiated at the *small* field's own bit width `k` (so its
`k² + k³` cost is cheap: `k = Θ(log f)` where this layer is used). -/

/-- One selected coefficient pair followed by its field multiplication. -/
noncomputable def pointwiseMulAtCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k n : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) (v : Fin n) :
    SharedBinaryEncoderCircuit ((n * k) + (n * k)) k :=
  compose (wireCircuit (additiveButterflyLayerInputIndex v)) (fieldMulSharedCircuit basis)

theorem pointwiseMulAtCircuit_eval_encode_blocks
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k n : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) (q0 q1 : Fin n → F) (v : Fin n) :
    (pointwiseMulAtCircuit basis v).evalOutputs
        (Fin.append (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) q0)
          (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) q1)) =
      fieldBasisBitsEquiv basis (q0 v * q1 v) := by
  rw [pointwiseMulAtCircuit, compose_evalOutputs, wireCircuit_evalOutputs,
    additiveButterflyLayerInputIndex_encode (fieldBasisBitsEquiv basis) q0 q1]
  exact fieldMulSharedCircuit_eval basis (q0 v) (q1 v)

theorem pointwiseMulAtCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k n : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) (v : Fin n) :
    (pointwiseMulAtCircuit basis v).size ≤ k * k + k * (k * k) := by
  rw [pointwiseMulAtCircuit, compose_size, wireCircuit_size, Nat.zero_add]
  exact fieldMulSharedCircuit_size_le basis

/-- Multiply `n` pairs of `k`-bit field elements in parallel: a size-`n * (k² + k³)` circuit. -/
noncomputable def pointwiseMulLayerSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k n : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) :
    SharedBinaryEncoderCircuit ((n * k) + (n * k)) (n * k) :=
  castOutputs (Nat.mul_comm k n)
    (parallelFixedOutput (fun v : Fin n => pointwiseMulAtCircuit basis v))

theorem pointwiseMulLayerSharedCircuit_eval_apply
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k n : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) (q0 q1 : Fin n → F) (v : Fin n) (j : Fin k) :
    (pointwiseMulLayerSharedCircuit basis).evalOutputs
        (Fin.append (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) q0)
          (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) q1))
        (finProdFinEquiv (v, j)) =
      fieldBasisBitsEquiv basis (q0 v * q1 v) j := by
  rw [pointwiseMulLayerSharedCircuit, castOutputs_evalOutputs]
  dsimp only
  have hidx : Fin.cast (Nat.mul_comm k n).symm (finProdFinEquiv (v, j)) =
      parallelFixedOutputIndex v j := by
    apply Fin.ext
    simp [finProdFinEquiv, parallelFixedOutputIndex]
    ring
  rw [hidx, parallelFixedOutput_evalOutputs_apply,
    pointwiseMulAtCircuit_eval_encode_blocks basis q0 q1 v]

/-- On two encoded vectors, the pointwise-multiplication layer outputs the encoding of their
coordinatewise product. -/
theorem pointwiseMulLayerSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k n : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) F) (q0 q1 : Fin n → F) :
    (pointwiseMulLayerSharedCircuit basis).evalOutputs
        (Fin.append (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) q0)
          (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) q1)) =
      additiveEncodedFieldBlock (fieldBasisBitsEquiv basis) (fun v => q0 v * q1 v) := by
  funext k'
  let p := finProdFinEquiv.symm k'
  have hp : finProdFinEquiv (p.1, p.2) = k' := Equiv.apply_symm_apply finProdFinEquiv k'
  rw [← hp]
  simpa [additiveEncodedFieldBlock, p] using
    pointwiseMulLayerSharedCircuit_eval_apply basis q0 q1 p.1 p.2

/-- A layer of `n` `k`-bit field multiplications costs at most `n * (k² + k³)` shared gates. -/
theorem pointwiseMulLayerSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {k : ℕ} (n : ℕ)
    (basis : Module.Basis (Fin k) (ZMod 2) F) :
    (pointwiseMulLayerSharedCircuit (n := n) basis).size ≤ n * (k * k + k * (k * k)) := by
  rw [pointwiseMulLayerSharedCircuit, castOutputs_size]
  exact parallelFixedOutput_size_le _ _ (fun v => pointwiseMulAtCircuit_size_le basis v)

/-! ## Evaluating a GF(2)-polynomial's monomial coefficients at every field point

`PCP.BGHSV05.AdditiveFFT.MonomialToNovel` supplies a quasi-linear conversion
(`monomialToNovelSharedCircuit`, size `≤ 2^i * (i+1)² * (b*(b+b))`) from monomial to
novel-basis coefficients. Composing it with `forwardAdditiveFFTSharedCircuit` gives a
quasi-linear circuit evaluating a degree-`<2^i` polynomial, given by its *monomial*
coefficients, at every point of the level-`i` affine coset. -/

/-- Convert monomial coefficients to novel-basis coefficients, then forward-transform: evaluates
a monomial-coefficient-presented polynomial at every point of `beta + V_i`. -/
noncomputable def monomialEvaluationSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) (beta : F) :
    SharedBinaryEncoderCircuit ((2 ^ i) * b) ((2 ^ i) * b) :=
  compose (monomialToNovelSharedCircuit enc hinj hcard v i)
    (forwardAdditiveFFTSharedCircuit enc hinj hcard v i beta)

theorem monomialEvaluationSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) (beta : F) (coeff : ℕ → F) :
    (monomialEvaluationSharedCircuit enc hinj hcard v i beta).evalOutputs
        (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => coeff k)) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ i) =>
          forwardAdditiveFFT v i beta (monomialToNovelCoefficients v i coeff) k) := by
  rw [monomialEvaluationSharedCircuit, compose_evalOutputs,
    monomialToNovelSharedCircuit_eval enc hinj hadd hcard,
    forwardAdditiveFFTSharedCircuit_eval enc hinj hadd hcard]

/-- In characteristic two, if `S_j(v_j) ≠ 0` for all `j < i`, the forward FFT of the novel-basis
conversion of `coeff` gives, at index `k < 2^i`, the value of the polynomial with monomial
coefficients `coeff` at `beta + binarySpanPoint v i k`. -/
theorem monomialEvaluationSharedCircuit_eval_correct
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0) {i : ℕ}
    (hnonzero : ∀ j < i, (additiveSubspacePolynomial v j).eval (v j) ≠ 0)
    (beta : F) (coeff : ℕ → F) {k : ℕ} (hk : k < 2 ^ i) :
    forwardAdditiveFFT v i beta (monomialToNovelCoefficients v i coeff) k =
      (monomialPolynomialPrefix i coeff).eval (beta + binarySpanPoint v i k) := by
  rw [forwardAdditiveFFT_correct v htwo hnonzero beta _ hk,
    novelPolynomialPrefix_monomialToNovelCoefficients]

theorem monomialEvaluationSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) (beta : F) :
    (monomialEvaluationSharedCircuit enc hinj hcard v i beta).size ≤
      (2 ^ i * (i + 1) ^ 2) * (b * (b + b)) + i * (2 ^ i) * ((b + b) * (b + b)) := by
  rw [monomialEvaluationSharedCircuit, compose_size]
  exact Nat.add_le_add
    (monomialToNovelSharedCircuit_size_le enc hinj hcard v i)
    (forwardAdditiveFFTSharedCircuit_size_le enc hinj hcard v i beta)

/-! ## Packing, exact interpolation and reduction

An `f`-bit word is packed as the monomial coefficients of a `GF(2)`-polynomial of degree `< f`
(zero-padded to `2^k`, `packOperand`). `monomialEvaluationSharedCircuit` evaluates it at every point
of the small field `GF(2^k)`, `pointwiseMulLayerSharedCircuit` multiplies two evaluation vectors
pointwise, and `inverseAdditiveFFTSharedCircuit` interpolates the product back to novel-basis
coefficients, all with circuits of quasi-linear size since `k = Θ(log f)`.

Two further facts turn this into multiplication in `GF(2^f)`. Exact interpolation
(`inverseAdditiveFFT_recovers_exact_of_natDegree_lt`) holds without further hypotheses. Modular
reduction into `GF(2^f)` (`exists_quasiLinear_reductionSharedCircuit`) is proved for a given sparse
modulus `p` of degree `f` with root `θ` and support bound `s`. -/

/-- Embed an `f`-bit word as the low-order monomial `GF(2)`-coefficients of a degree-`<2^k`
polynomial over the small field, zero-padded above (`bits` becomes `0`/`1` field elements). -/
def packOperand {F : Type} [Field F] (f : ℕ) (bits : Fin f → Bool) : ℕ → F :=
  fun n => if h : n < f then (if bits ⟨n, h⟩ then 1 else 0) else 0

/-- If `S_j(v_j) ≠ 0` for all `j < i` (characteristic two), the `2^i` points `binarySpanPoint v i k`
with `k < 2^i` are pairwise distinct. If `k < 2^i ≤ l` gave the same point, `v i` would be a sum of
two roots of the additive subspace polynomial `S_i`, contradicting `S_i(v_i) ≠ 0`. This generalizes
`binarySpanPoint_additiveEncoding_injective`, which treats `v = additiveEncodingBasisSequence`. -/
theorem binarySpanPoint_injOn
    {F : Type} [Field F] (v : ℕ → F) (htwo : (2 : F) = 0) :
    ∀ {i : ℕ}, (∀ j < i, (additiveSubspacePolynomial v j).eval (v j) ≠ 0) →
      ∀ {k l : ℕ}, k < 2 ^ i → l < 2 ^ i →
        binarySpanPoint v i k = binarySpanPoint v i l → k = l := by
  intro i
  induction i with
  | zero => intro _ k l hk hl _; omega
  | succ i ih =>
      intro hnonzero k l hk hl heq
      have hnonzero' : ∀ j < i, (additiveSubspacePolynomial v j).eval (v j) ≠ 0 :=
        fun j hj => hnonzero j (by omega)
      have hcollide : ∀ {k l : ℕ}, k < 2 ^ i → 2 ^ i ≤ l → l < 2 ^ (i + 1) →
          binarySpanPoint v i k = v i + binarySpanPoint v i (l - 2 ^ i) → False := by
        intro k l hk hl hl' heq'
        have hlrem : l - 2 ^ i < 2 ^ i := by rw [pow_succ] at hl'; omega
        have hvi : v i = binarySpanPoint v i k + binarySpanPoint v i (l - 2 ^ i) := by
          have h2 : ∀ w : F, w + w = 0 := by
            intro w; calc w + w = (2 : F) * w := by ring
              _ = 0 := by rw [htwo]; simp
          have := heq'
          calc v i = v i + (binarySpanPoint v i (l - 2 ^ i) + binarySpanPoint v i (l - 2 ^ i)) := by
                rw [h2]; ring
            _ = (v i + binarySpanPoint v i (l - 2 ^ i)) + binarySpanPoint v i (l - 2 ^ i) := by ring
            _ = binarySpanPoint v i k + binarySpanPoint v i (l - 2 ^ i) := by rw [← heq']
        have hroot1 : (additiveSubspacePolynomial v i).eval (binarySpanPoint v i k) = 0 :=
          (additiveSubspacePolynomial_eval_eq_zero_iff v htwo i _).mpr (binarySpanPoint_mem v hk)
        have hroot2 :
            (additiveSubspacePolynomial v i).eval (binarySpanPoint v i (l - 2 ^ i)) = 0 :=
          (additiveSubspacePolynomial_eval_eq_zero_iff v htwo i _).mpr (binarySpanPoint_mem v hlrem)
        apply hnonzero i (by omega)
        rw [hvi, additiveSubspacePolynomial_eval_add v htwo, hroot1, hroot2, add_zero]
      by_cases hklow : k < 2 ^ i
      · by_cases hllow : l < 2 ^ i
        · simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          exact ih hnonzero' hklow hllow heq
        · simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          exact absurd heq (fun h => hcollide hklow (Nat.le_of_not_lt hllow) hl h)
      · by_cases hllow : l < 2 ^ i
        · simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          exact absurd heq.symm (fun h => hcollide hllow (Nat.le_of_not_lt hklow) hk h)
        · simp only [binarySpanPoint, hklow, hllow, ↓reduceIte] at heq
          have hkrem : k - 2 ^ i < 2 ^ i := by rw [pow_succ] at hk; omega
          have hlrem : l - 2 ^ i < 2 ^ i := by rw [pow_succ] at hl; omega
          have heq' : binarySpanPoint v i (k - 2 ^ i) = binarySpanPoint v i (l - 2 ^ i) :=
            add_left_cancel heq
          have := ih hnonzero' hkrem hlrem heq'
          omega

/-- **Exact interpolation.** In characteristic two, if `S_j(v_j) ≠ 0` for all `j < i`, the inverse
additive FFT of the values of a polynomial `R` of degree `< 2^i` on `beta + V_i` gives the
novel-basis coefficients of `R` itself. The proof combines `inverseAdditiveFFT_correct`, the
distinctness of the sample points (`binarySpanPoint_injOn`) and
`Polynomial.eq_of_degrees_lt_of_eval_index_eq`. -/
theorem inverseAdditiveFFT_recovers_exact_of_natDegree_lt
    {F : Type} [Field F] [Fintype F] (v : ℕ → F) (htwo : (2 : F) = 0) {i : ℕ}
    (hnonzero : ∀ j < i, (additiveSubspacePolynomial v j).eval (v j) ≠ 0)
    (beta : F) (R : Polynomial F) (hdeg : R.natDegree < 2 ^ i) :
    novelPolynomialPrefix v i
        (inverseAdditiveFFT v i beta (fun k => R.eval (beta + binarySpanPoint v i k))) = R := by
  have hQdeg :
      (novelPolynomialPrefix v i
        (inverseAdditiveFFT v i beta (fun k => R.eval (beta + binarySpanPoint v i k)))).natDegree <
        2 ^ i := by
    have hle :
        (novelPolynomialPrefix v i
          (inverseAdditiveFFT v i beta (fun k => R.eval (beta + binarySpanPoint v i k)))).natDegree
            ≤ 2 ^ i - 1 := by
      rw [novelPolynomialPrefix_natDegree_le_iff]
      omega
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  have hcard : (Finset.range (2 ^ i)).card = 2 ^ i := Finset.card_range (2 ^ i)
  refine (Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (2 ^ i))
    (v := fun k => beta + binarySpanPoint v i k) ?_ ?_ ?_ ?_).symm
  · intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    have := add_left_cancel hkl
    exact binarySpanPoint_injOn v htwo hnonzero hk hl this
  · rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  · rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hQdeg)
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact (inverseAdditiveFFT_correct v htwo hnonzero beta
      (fun k => R.eval (beta + binarySpanPoint v i k)) hk).symm

open Classical in
/-- Reinterpret a small-field `0`/`1`-valued coefficient sequence as a `GF(2)`-polynomial
(over `ZMod 2`, independent of the small field's own bit width `k`). -/
noncomputable def zmod2PolyOfSmallFieldBits {k : ℕ}
    (coeff : ℕ → GaloisField 2 k) (bound : ℕ) :
    Polynomial (ZMod 2) :=
  ∑ n ∈ Finset.range bound,
    Polynomial.C (if coeff n = 1 then (1 : ZMod 2) else 0) * Polynomial.X ^ n

/-! ## Building the reducer: preliminaries over `ZMod 2`

Every nonzero element of `ZMod 2` equals `1`, so a polynomial's leading coefficient there is
automatically `1` — "monic" is free once we know the degree. -/

theorem zmod2_ne_zero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert hx; revert x; decide

theorem zmod2_ite_eq_self (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  revert x; decide

theorem polynomial_zmod2_monic_of_natDegree_eq
    {f : ℕ} (hf : f ≠ 0) (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) : p.Monic := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hpdeg
    exact hf hpdeg.symm
  exact zmod2_ne_zero_eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hp0)

/-- Bound `natDegree` from a `degree` bound, safely at the zero polynomial too. -/
theorem natDegree_lt_of_degree_lt_coe
    {R : Type*} [Semiring R] {g : Polynomial R} {n : ℕ} (hn : 0 < n)
    (h : g.degree < (n : WithBot ℕ)) : g.natDegree < n := by
  rcases eq_or_ne g 0 with rfl | hg
  · simpa using hn
  · exact (Polynomial.natDegree_lt_iff_degree_lt hg).mpr h

/-- The non-leading part `q = p - X^f` of the modulus, so that `p = X^f + q`; when `p` is monic of
degree `f`, `q` has degree `< f`. -/
noncomputable def reductionQ (f : ℕ) (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  p - Polynomial.X ^ f

theorem p_eq_Xf_add_reductionQ (f : ℕ) (p : Polynomial (ZMod 2)) :
    p = Polynomial.X ^ f + reductionQ f p := by
  unfold reductionQ; ring

theorem reductionQ_natDegree_lt
    {f : ℕ} (hf : f ≠ 0) (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) :
    (reductionQ f p).natDegree < f := by
  have hmonic := polynomial_zmod2_monic_of_natDegree_eq hf p hpdeg
  have hp0 : p ≠ 0 := hmonic.ne_zero
  have hdegp : p.degree = (f : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp0, hpdeg]
  have hdegXf : (Polynomial.X ^ f : Polynomial (ZMod 2)).degree = (f : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
  have hlc : p.leadingCoeff = (Polynomial.X ^ f : Polynomial (ZMod 2)).leadingCoeff := by
    rw [hmonic, Polynomial.monic_X_pow f]
  have hlt : (reductionQ f p).degree < p.degree := by
    rw [reductionQ]
    exact Polynomial.degree_sub_lt_left (hdegp.trans hdegXf.symm) hp0 hlc
  rw [hdegp] at hlt
  exact natDegree_lt_of_degree_lt_coe (Nat.pos_of_ne_zero hf) hlt

/-- Over `ZMod 2`, every polynomial equals the sum of `X^j` over its support. -/
theorem zmod2_poly_eq_sum_support (q : Polynomial (ZMod 2)) :
    q = ∑ j ∈ q.support, Polynomial.X ^ j := by
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [zmod2_ne_zero_eq_one _ (Polynomial.mem_support_iff.mp hj), Polynomial.C_1, one_mul]

/-! ## Building the reducer: the power basis of a generator

The reducer's output is written in the power basis `{1, θ, …, θ^(f-1)}` of the chosen root `θ`, not
in the basis `galoisFieldBasis`, which is unrelated to `θ`. If `p` has degree `f`, `θ` is a root and
`θ` generates the field, this is a basis: Euclidean division by the monic `p` shows that evaluation
at `θ`, restricted to polynomials of degree `< f`, is onto `GaloisField 2 f`, and since domain and
codomain are finite of the same cardinality it is a bijection. -/

theorem surjective_aeval_theta_degreeLT
    {f : ℕ} (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0) :
    Function.Surjective (fun c : Fin f → ZMod 2 =>
      Polynomial.aeval θ (∑ i : Fin f, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))) := by
  intro y
  obtain ⟨g, hg⟩ := hgen y
  have hmonic := polynomial_zmod2_monic_of_natDegree_eq hf p hpdeg
  set R' := g %ₘ p with hR'def
  have hR : g = R' + p * (g /ₘ p) := (Polynomial.modByMonic_add_div g p).symm
  have hgR : Polynomial.aeval θ g = Polynomial.aeval θ R' := by
    conv_lhs => rw [hR]
    simp [Polynomial.aeval_add, Polynomial.aeval_mul, hproot]
  have hRdeg : R'.degree < p.degree := Polynomial.degree_modByMonic_lt g hmonic
  have hRdeg' : R'.natDegree < f := by
    have hpdegc : p.degree = (f : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hpdeg]
    rw [hpdegc] at hRdeg
    exact natDegree_lt_of_degree_lt_coe (Nat.pos_of_ne_zero hf) hRdeg
  refine ⟨fun i => R'.coeff (i : ℕ), ?_⟩
  have hsum : ∑ i : Fin f, Polynomial.C (R'.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) = R' := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (R'.coeff j) * Polynomial.X ^ j) f]
    exact (Polynomial.as_sum_range_C_mul_X_pow' R' hRdeg').symm
  show Polynomial.aeval θ (∑ i : Fin f, Polynomial.C (R'.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ)) = y
  rw [hsum, ← hgR, hg]

/-- Evaluation at `θ` is a bijection from the polynomials of degree `< f` onto `GaloisField 2 f`,
so `{1, θ, …, θ^(f-1)}` is a basis. -/
theorem bijective_aeval_theta_degreeLT
    {f : ℕ} (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0) :
    Function.Bijective (fun c : Fin f → ZMod 2 =>
      Polynomial.aeval θ (∑ i : Fin f, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨surjective_aeval_theta_degreeLT hf θ hgen p hpdeg hproot, ?_⟩
  rw [show Fintype.card (Fin f → ZMod 2) = 2 ^ f by simp,
    ← Nat.card_eq_fintype_card (α := GaloisField 2 f), galoisField_natCard f hf]

/-! ## Building the reducer: the sparse shift-and-XOR sweep

Write `p = X^f + q` (`reductionQ`). The sweep runs over the coefficient array from the top index
down to `f`. Each step adds the current coefficient at position `n` to the at most `|supp q|`
positions `n - f + j`, `j ∈ supp q` (since `X^n = X^(n-f) · p + X^(n-f) · q`), and then clears
position `n` (`x + x = 0` in characteristic `2`). On an array of length `K` this costs `O(K · s)`
gates: each position is handled by `O(s)` XOR gates of constant size. -/

/-- The polynomial represented by a raw coefficient array. -/
noncomputable def statePoly (K : ℕ) (state : Fin K → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin K, Polynomial.C (state i) * Polynomial.X ^ (i : ℕ)

/-- One XOR update changes the represented polynomial by exactly one monomial. -/
theorem statePoly_single_update
    {K : ℕ} (t s : Fin K) (state : Fin K → ZMod 2) :
    statePoly K (fieldAddConstMulUpdate (1 : ZMod 2) t s state) =
      statePoly K state + Polynomial.C (state s) * Polynomial.X ^ (t : ℕ) := by
  have hdiff :
      statePoly K (fieldAddConstMulUpdate (1 : ZMod 2) t s state) - statePoly K state =
        Polynomial.C (state s) * Polynomial.X ^ (t : ℕ) := by
    unfold statePoly
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
    · dsimp only [fieldAddConstMulUpdate]
      rw [ite_eq_left rfl, one_mul, map_add]
      ring
    · intro i _ hit
      simp [fieldAddConstMulUpdate, hit]
    · intro h
      exact absurd (Finset.mem_univ t) h
  linear_combination hdiff

/-- The self-clear update (`target = source`) zeroes one coefficient. -/
theorem statePoly_self_clear
    {K : ℕ} (n : Fin K) (state : Fin K → ZMod 2) :
    statePoly K (fieldAddConstMulUpdate (1 : ZMod 2) n n state) =
      statePoly K state + Polynomial.C (state n) * Polynomial.X ^ (n : ℕ) :=
  statePoly_single_update n n state

/-- Folding a shared source into a list of distinct, source-avoiding targets adds exactly the
matching sum of monomials, and never disturbs the source itself. -/
theorem statePoly_fold_eq
    {K : ℕ} (n : Fin K) (targets : List (Fin K)) (hdistinct : ∀ t ∈ targets, t ≠ n)
    (state : Fin K → ZMod 2) :
    statePoly K (runFieldAddConstMulProgram
        (targets.map (fun t =>
          ({ factor := 1, target := t, source := n } : FieldAddConstMulStep (ZMod 2) K)))
        state) =
      statePoly K state +
        Polynomial.C (state n) * (targets.map (fun t : Fin K => Polynomial.X ^ (t : ℕ))).sum ∧
    runFieldAddConstMulProgram
        (targets.map (fun t =>
          ({ factor := 1, target := t, source := n } : FieldAddConstMulStep (ZMod 2) K)))
        state n = state n := by
  induction targets generalizing state with
  | nil => simp [runFieldAddConstMulProgram, statePoly]
  | cons t targets ih =>
      have htn : t ≠ n := hdistinct t (by simp)
      have htail := ih (fun t' ht' => hdistinct t' (by simp [ht']))
        (fieldAddConstMulUpdate (1 : ZMod 2) t n state)
      simp only [List.map_cons, runFieldAddConstMulProgram]
      have hstateN : (fieldAddConstMulUpdate (1 : ZMod 2) t n state) n = state n := by
        simp [fieldAddConstMulUpdate, Ne.symm htn]
      rw [hstateN] at htail
      refine ⟨?_, htail.2⟩
      rw [htail.1, statePoly_single_update]
      simp only [List.sum_cons]
      ring

theorem qSupport_subset_range (f : ℕ) (hf : f ≠ 0) (p : Polynomial (ZMod 2))
    (hpdeg : p.natDegree = f) :
    (reductionQ f p).support ⊆ Finset.range f :=
  Polynomial.supp_subset_range (reductionQ_natDegree_lt hf p hpdeg)

/-- Removing the leading term can only shrink the support: `reductionQ f p`'s support sits
inside `p`'s own support, so its cardinality is bounded by the same sparsity witness `s`. -/
theorem reductionQ_support_subset (f : ℕ) (hf : f ≠ 0) (p : Polynomial (ZMod 2))
    (hpdeg : p.natDegree = f) :
    (reductionQ f p).support ⊆ p.support := by
  have hmonic := polynomial_zmod2_monic_of_natDegree_eq hf p hpdeg
  have hpf : p.coeff f = 1 := by rw [← hpdeg]; exact hmonic.coeff_natDegree
  intro n hn
  rw [Polynomial.mem_support_iff] at hn ⊢
  rw [reductionQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hn
  by_cases hnf : n = f
  · subst hnf; rw [hpf]; norm_num
  · intro hcontra
    exact hn (by simp [hcontra, hnf])

/-- Total (mod-wrapping) inclusion of `ℕ` into `Fin K`; only ever used at values `< K`, where it
agrees with the plain value (`natToFinK_val_eq_of_lt`). Using a total function instead of a
dependent, proof-carrying one keeps the round/program definitions free of proof obligations. -/
def natToFinK (K : ℕ) (hK : 0 < K) (m : ℕ) : Fin K := ⟨m % K, Nat.mod_lt m hK⟩

theorem natToFinK_val_eq_of_lt {K : ℕ} (hK : 0 < K) {m : ℕ} (hm : m < K) :
    (natToFinK K hK m : ℕ) = m := Nat.mod_eq_of_lt hm

/-- The raw (`ℕ`-valued) fold targets for one round at index `n`: `n - f + j` for each `j` in the
support of `q`. -/
noncomputable def sparseReductionTargetsRaw (f n : ℕ) (support : Finset ℕ) : List ℕ :=
  support.toList.map (fun j => n - f + j)

/-- One sweep round at index `n`: fold `n`'s current value into each lower target, then clear
`n` itself (self-XOR, `x + x = 0` in characteristic `2`). Empty when `n` is out of the active
range `[f, K)`. -/
noncomputable def sparseReductionRound (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ) :
    List (FieldAddConstMulStep (ZMod 2) K) :=
  if f ≤ n ∧ n < K then
    ((sparseReductionTargetsRaw f n q.support).map (fun m =>
        ({ factor := 1, target := natToFinK K hK m, source := natToFinK K hK n } :
          FieldAddConstMulStep (ZMod 2) K)))
      ++ [{ factor := 1, target := natToFinK K hK n, source := natToFinK K hK n }]
  else []

/-- The full descending sweep, processing every index from `K - 1` down to `0` (rounds outside
`[f, K)` are vacuous). -/
noncomputable def sparseReductionProgram (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) :
    List (FieldAddConstMulStep (ZMod 2) K) :=
  (List.range K).reverse.flatMap (sparseReductionRound q f K hK)

theorem sparseReductionTargetsRaw_lt (f n : ℕ) (support : Finset ℕ) (hn : f ≤ n)
    (hsupp : support ⊆ Finset.range f) :
    ∀ m ∈ sparseReductionTargetsRaw f n support, m < n := by
  intro m hm
  rw [sparseReductionTargetsRaw, List.mem_map] at hm
  obtain ⟨j, hj, rfl⟩ := hm
  have hjf : j < f := Finset.mem_range.mp (hsupp (Finset.mem_toList.mp hj))
  omega

theorem sparseReductionTargetsRaw_lt_K (f K n : ℕ) (support : Finset ℕ) (hn : f ≤ n) (hnK : n < K)
    (hsupp : support ⊆ Finset.range f) :
    ∀ m ∈ sparseReductionTargetsRaw f n support, m < K := by
  intro m hm
  exact lt_trans (sparseReductionTargetsRaw_lt f n support hn hsupp m hm) hnK

/-- The raw fold targets contribute exactly `X^(n-f) · q` to the represented polynomial. -/
theorem sparseReductionTargets_sum
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ) (hn : f ≤ n) (hnK : n < K)
    (hsupp : q.support ⊆ Finset.range f) :
    (((sparseReductionTargetsRaw f n q.support).map (natToFinK K hK)).map
        (fun t : Fin K => Polynomial.X ^ (t : ℕ))).sum =
      Polynomial.X ^ (n - f) * q := by
  rw [sparseReductionTargetsRaw]
  have hcongr :
      ((List.map (fun j => n - f + j) q.support.toList).map (natToFinK K hK)).map
          (fun t : Fin K => Polynomial.X ^ (t : ℕ)) =
      q.support.toList.map (fun j : ℕ =>
        (Polynomial.X ^ (n - f) : Polynomial (ZMod 2)) * Polynomial.X ^ j) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hjf : j < f := Finset.mem_range.mp (hsupp (Finset.mem_toList.mp hj))
    have hmK : n - f + j < K := by omega
    show Polynomial.X ^ ((natToFinK K hK (n - f + j) : Fin K) : ℕ) =
      (Polynomial.X ^ (n - f) : Polynomial (ZMod 2)) * Polynomial.X ^ j
    rw [natToFinK_val_eq_of_lt hK hmK, pow_add]
  rw [hcongr,
    Finset.sum_map_toList q.support
      (fun j => (Polynomial.X ^ (n - f) : Polynomial (ZMod 2)) * Polynomial.X ^ j)]
  conv_rhs => rw [zmod2_poly_eq_sum_support q]
  rw [Finset.mul_sum]

/-- One round changes the represented polynomial by exactly `state(n) · X^(n-f) · p`, where
`p = X^f + q`, as an identity of polynomials. -/
theorem statePoly_sparseReductionRound
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ) (hn : f ≤ n) (hnK : n < K)
    (hsupp : q.support ⊆ Finset.range f) (state : Fin K → ZMod 2) :
    statePoly K (runFieldAddConstMulProgram (sparseReductionRound q f K hK n) state) =
      statePoly K state +
        Polynomial.C (state (natToFinK K hK n)) * Polynomial.X ^ (n - f) *
          (Polynomial.X ^ f + q) := by
  set targets : List (Fin K) :=
    (sparseReductionTargetsRaw f n q.support).map (natToFinK K hK) with htargets
  have hdistinct : ∀ t ∈ targets, t ≠ natToFinK K hK n := by
    intro t ht
    rw [htargets, List.mem_map] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    have hmn : m < n := sparseReductionTargetsRaw_lt f n q.support hn hsupp m hm
    have hmK : m < K := lt_trans hmn hnK
    intro hcontra
    have := congrArg Fin.val hcontra
    rw [natToFinK_val_eq_of_lt hK hmK, natToFinK_val_eq_of_lt hK hnK] at this
    omega
  have hround :
      sparseReductionRound q f K hK n =
        targets.map (fun t =>
            ({ factor := 1, target := t, source := natToFinK K hK n } :
              FieldAddConstMulStep (ZMod 2) K)) ++
          [{ factor := 1, target := natToFinK K hK n, source := natToFinK K hK n }] := by
    rw [sparseReductionRound, ite_eq_left ⟨hn, hnK⟩, htargets, List.map_map]
    rfl
  rw [hround, runFieldAddConstMulProgram_append]
  obtain ⟨hfold, hfoldN⟩ := statePoly_fold_eq (natToFinK K hK n) targets hdistinct state
  set foldResult := runFieldAddConstMulProgram
      (targets.map (fun t =>
        ({ factor := 1, target := t, source := natToFinK K hK n } :
          FieldAddConstMulStep (ZMod 2) K))) state with hfoldResult
  have hclear :
      runFieldAddConstMulProgram
          [{ factor := (1 : ZMod 2), target := natToFinK K hK n, source := natToFinK K hK n }]
          foldResult =
        fieldAddConstMulUpdate (1 : ZMod 2) (natToFinK K hK n) (natToFinK K hK n) foldResult := by
    simp [runFieldAddConstMulProgram]
  rw [hclear, statePoly_self_clear, hfold, hfoldN]
  have hpow : Polynomial.X ^ (n - f) * Polynomial.X ^ f =
      (Polynomial.X : Polynomial (ZMod 2)) ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hsum := sparseReductionTargets_sum q f K hK n hn hnK hsupp
  rw [← htargets] at hsum
  rw [hsum, natToFinK_val_eq_of_lt hK hnK, ← hpow]
  ring

/-- One round (in range or not) always changes the represented polynomial by some multiple of
`X^f + q`. -/
theorem statePoly_sparseReductionRound_exists
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ) (hnK : n < K)
    (hsupp : q.support ⊆ Finset.range f) (state : Fin K → ZMod 2) :
    ∃ c : Polynomial (ZMod 2),
      statePoly K (runFieldAddConstMulProgram (sparseReductionRound q f K hK n) state) =
        statePoly K state + c * (Polynomial.X ^ f + q) := by
  by_cases hn : f ≤ n
  · exact ⟨Polynomial.C (state (natToFinK K hK n)) * Polynomial.X ^ (n - f),
      by rw [statePoly_sparseReductionRound q f K hK n hn hnK hsupp state]⟩
  · refine ⟨0, ?_⟩
    rw [sparseReductionRound, ite_eq_right (by tauto)]
    simp [runFieldAddConstMulProgram]

/-- Any list of rounds changes the represented polynomial by some multiple of `X^f + q`. -/
theorem statePoly_sparseReductionRounds_exists
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (rounds : List ℕ)
    (hrounds : ∀ n ∈ rounds, n < K) (hsupp : q.support ⊆ Finset.range f)
    (state : Fin K → ZMod 2) :
    ∃ c : Polynomial (ZMod 2),
      statePoly K
          (runFieldAddConstMulProgram (rounds.flatMap (sparseReductionRound q f K hK)) state) =
        statePoly K state + c * (Polynomial.X ^ f + q) := by
  induction rounds generalizing state with
  | nil => exact ⟨0, by simp [runFieldAddConstMulProgram, statePoly]⟩
  | cons n rounds ih =>
      obtain ⟨c1, hc1⟩ := statePoly_sparseReductionRound_exists q f K hK n
        (hrounds n (by simp)) hsupp state
      obtain ⟨c2, hc2⟩ := ih (fun m hm => hrounds m (by simp [hm]))
        (runFieldAddConstMulProgram (sparseReductionRound q f K hK n) state)
      refine ⟨c1 + c2, ?_⟩
      rw [List.flatMap_cons, runFieldAddConstMulProgram_append, hc2, hc1]
      ring

/-- The full sweep changes the represented polynomial by some multiple of `X^f + q`. -/
theorem statePoly_sparseReductionProgram_exists
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (hsupp : q.support ⊆ Finset.range f)
    (state : Fin K → ZMod 2) :
    ∃ c : Polynomial (ZMod 2),
      statePoly K (runFieldAddConstMulProgram (sparseReductionProgram q f K hK) state) =
        statePoly K state + c * (Polynomial.X ^ f + q) :=
  statePoly_sparseReductionRounds_exists q f K hK (List.range K).reverse
    (fun _ hn => List.mem_range.mp (List.mem_reverse.mp hn)) hsupp state

/-- **Correctness of the reducer**: at a root `θ` of `p`, the sweep does not change the value of
the represented polynomial. -/
theorem aeval_theta_sparseReductionProgram
    (f K : ℕ) (hK : 0 < K) (θ : GaloisField 2 f) (p : Polynomial (ZMod 2))
    (hproot : Polynomial.aeval θ p = 0) (hsupp : (reductionQ f p).support ⊆ Finset.range f)
    (state : Fin K → ZMod 2) :
    Polynomial.aeval θ (statePoly K (runFieldAddConstMulProgram
        (sparseReductionProgram (reductionQ f p) f K hK) state)) =
      Polynomial.aeval θ (statePoly K state) := by
  obtain ⟨c, hc⟩ := statePoly_sparseReductionProgram_exists (reductionQ f p) f K hK hsupp state
  rw [hc, map_add, map_mul, ← p_eq_Xf_add_reductionQ f p, hproot, mul_zero, add_zero]

/-! ## Sparse modular reduction

The reducer takes a modulus `p` of degree `f` with a root `θ` in the target field and at most `s`
nonzero coefficients. `sparseReductionProgram` adds each high coefficient into the lower positions
determined by `p` and clears it, and `zmod2ProgramCircuit` realizes these updates at constant gate
cost each, for `O(2^k · s)` gates on the `2^k` input positions. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Any binary-basis encoding of a nontrivial field has a coordinate where `1` reads `true`
(the all-`false` word already reads `0`, and `enc` is injective). -/
theorem exists_canonicalBit_one
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {b : ℕ}
    (basis : Module.Basis (Fin b) (ZMod 2) F) :
    ∃ j : Fin b, fieldBasisBitsEquiv basis 1 j = true := by
  by_contra h
  push Not at h
  have h0 : fieldBasisBitsEquiv basis 1 = fun _ => false := by
    funext j; simpa using h j
  have hz : fieldBasisBitsEquiv basis (0 : F) = fun _ => false := by
    funext j; exact fieldBasisBitsEquiv_zero basis j
  exact one_ne_zero ((fieldBasisBitsEquiv basis).injective (h0.trans hz.symm))

/-- The trivial one-bit encoding of `ZMod 2` used to run the sparse-reduction circuit machinery
at the field-independent "raw bit" level. -/
noncomputable def zmod2Basis : Module.Basis (Fin 1) (ZMod 2) (ZMod 2) :=
  Module.Basis.singleton (Fin 1) (ZMod 2)

theorem zmod2Enc_one (j : Fin 1) : fieldBasisBitsEquiv zmod2Basis 1 j = true := by
  obtain ⟨j', hj'⟩ := exists_canonicalBit_one zmod2Basis
  rwa [Subsingleton.elim j j']

theorem zmod2Enc_eq (x : ZMod 2) (j : Fin 1) :
    fieldBasisBitsEquiv zmod2Basis x j = decide (x = 1) := by
  by_cases hx : x = 0
  · subst hx; simp [fieldBasisBitsEquiv_zero zmod2Basis j]
  · rw [zmod2_ne_zero_eq_one x hx]; simp [zmod2Enc_one j]

/-- The shared circuit realizing a `ZMod 2`-valued sparse-update program, via the generic
`fieldAddConstMulProgramSharedCircuit` instantiated at the trivial `1`-bit encoding: each update
costs `O(1)` gates instead of `O(k²)`, so the reduction bound has no polylogarithmic factor. -/
noncomputable def zmod2ProgramCircuit (K : ℕ) (steps : List (FieldAddConstMulStep (ZMod 2) K)) :
    SharedBinaryEncoderCircuit (K * 1) (K * 1) :=
  fieldAddConstMulProgramSharedCircuit (fieldBasisBitsEquiv zmod2Basis)
    (fieldBasisBitsEquiv zmod2Basis).injective (fieldBasisBitsEquiv_card zmod2Basis) steps

theorem zmod2ProgramCircuit_eval (K : ℕ) (steps : List (FieldAddConstMulStep (ZMod 2) K))
    (state : Fin K → ZMod 2) :
    (zmod2ProgramCircuit K steps).evalOutputs
        (additiveEncodedFieldBlock (fieldBasisBitsEquiv zmod2Basis) state) =
      additiveEncodedFieldBlock (fieldBasisBitsEquiv zmod2Basis)
        (runFieldAddConstMulProgram steps state) :=
  fieldAddConstMulProgramSharedCircuit_eval_encode_block (fieldBasisBitsEquiv zmod2Basis)
    (fieldBasisBitsEquiv zmod2Basis).injective (fieldBasisBitsEquiv_add zmod2Basis)
    (fieldBasisBitsEquiv_card zmod2Basis) steps state

theorem zmod2ProgramCircuit_size_le (K : ℕ) (steps : List (FieldAddConstMulStep (ZMod 2) K)) :
    (zmod2ProgramCircuit K steps).size ≤ steps.length * 2 := by
  show (fieldAddConstMulProgramSharedCircuit (fieldBasisBitsEquiv zmod2Basis)
    (fieldBasisBitsEquiv zmod2Basis).injective (fieldBasisBitsEquiv_card zmod2Basis) steps).size ≤
      steps.length * 2
  have h := fieldAddConstMulProgramSharedCircuit_size_le (fieldBasisBitsEquiv zmod2Basis)
    (fieldBasisBitsEquiv zmod2Basis).injective (fieldBasisBitsEquiv_card zmod2Basis) steps
  simpa using h

theorem natToFinK_self {K : ℕ} (hK : 0 < K) (m : Fin K) : natToFinK K hK (m : ℕ) = m :=
  Fin.ext (natToFinK_val_eq_of_lt hK m.isLt)

/-- A shared-source fold never disturbs a position that is not one of its targets. -/
theorem fold_preserves_apply
    {K : ℕ} (n : Fin K) (targets : List (Fin K)) (m : Fin K) (hm : m ∉ targets)
    (state : Fin K → ZMod 2) :
    runFieldAddConstMulProgram
        (targets.map (fun t =>
          ({ factor := 1, target := t, source := n } : FieldAddConstMulStep (ZMod 2) K)))
        state m = state m := by
  induction targets generalizing state with
  | nil => rfl
  | cons t targets ih =>
      simp only [List.map_cons, runFieldAddConstMulProgram]
      have hmt : m ≠ t := fun h => hm (h ▸ List.mem_cons_self)
      rw [ih (fun h => hm (List.mem_cons_of_mem t h))]
      simp [fieldAddConstMulUpdate, hmt]

/-- A cleaner (chained-map) restatement of `sparseReductionRound`, matching the shape
`fold_preserves_apply` expects. -/
theorem sparseReductionRound_eq
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ) (hn : f ≤ n ∧ n < K) :
    sparseReductionRound q f K hK n =
      ((sparseReductionTargetsRaw f n q.support).map (natToFinK K hK)).map (fun t =>
          ({ factor := 1, target := t, source := natToFinK K hK n } :
            FieldAddConstMulStep (ZMod 2) K)) ++
        [{ factor := 1, target := natToFinK K hK n, source := natToFinK K hK n }] := by
  rw [sparseReductionRound, ite_eq_left hn, List.map_map]
  rfl

/-- A single round never disturbs a position above its own index. -/
theorem sparseReductionRound_preserves_above
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ)
    (hsupp : q.support ⊆ Finset.range f) (m : Fin K) (hm : n < (m : ℕ)) (state : Fin K → ZMod 2) :
    (runFieldAddConstMulProgram (sparseReductionRound q f K hK n) state) m = state m := by
  by_cases hn : f ≤ n ∧ n < K
  · rw [sparseReductionRound_eq q f K hK n hn, runFieldAddConstMulProgram_append]
    have hmn : m ≠ natToFinK K hK n := by
      intro h
      have hval := congrArg Fin.val h
      rw [natToFinK_val_eq_of_lt hK hn.2] at hval
      omega
    have hnotarget :
        m ∉ (sparseReductionTargetsRaw f n q.support).map (natToFinK K hK) := by
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨m', hm', rfl⟩ := hmem
      have hm'n : m' < n := sparseReductionTargetsRaw_lt f n q.support hn.1 hsupp m' hm'
      have hm'K : m' < K := lt_trans hm'n hn.2
      rw [natToFinK_val_eq_of_lt hK hm'K] at hm
      omega
    simp only [runFieldAddConstMulProgram, fieldAddConstMulUpdate, ite_eq_right hmn]
    exact fold_preserves_apply (natToFinK K hK n)
      ((sparseReductionTargetsRaw f n q.support).map (natToFinK K hK)) m hnotarget state
  · rw [sparseReductionRound, ite_eq_right hn]; rfl

/-- A list of rounds, all below `m`, never disturbs position `m`. -/
theorem sparseReductionRounds_preserves_above
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (rounds : List ℕ)
    (hsupp : q.support ⊆ Finset.range f) (m : Fin K) (hrounds : ∀ n ∈ rounds, n < (m : ℕ))
    (state : Fin K → ZMod 2) :
    (runFieldAddConstMulProgram (rounds.flatMap (sparseReductionRound q f K hK)) state) m =
      state m := by
  induction rounds generalizing state with
  | nil => rfl
  | cons n rounds ih =>
      rw [List.flatMap_cons, runFieldAddConstMulProgram_append,
        ih (fun n' hn' => hrounds n' (by simp [hn']))]
      exact sparseReductionRound_preserves_above q f K hK n hsupp m (hrounds n (by simp)) state

/-- A round in the active range clears its own position (`x + x = 0` in characteristic `2`). -/
theorem sparseReductionRound_clears_self
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (n : ℕ) (hn : f ≤ n) (hnK : n < K)
    (hsupp : q.support ⊆ Finset.range f) (state : Fin K → ZMod 2) :
    (runFieldAddConstMulProgram (sparseReductionRound q f K hK n) state) (natToFinK K hK n) = 0 := by
  rw [sparseReductionRound_eq q f K hK n ⟨hn, hnK⟩, runFieldAddConstMulProgram_append]
  have hnotarget :
      natToFinK K hK n ∉ (sparseReductionTargetsRaw f n q.support).map (natToFinK K hK) := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨m', hm', heq⟩ := hmem
    have hm'n : m' < n := sparseReductionTargetsRaw_lt f n q.support hn hsupp m' hm'
    have hm'K : m' < K := lt_trans hm'n hnK
    have hval := congrArg Fin.val heq
    rw [natToFinK_val_eq_of_lt hK hm'K, natToFinK_val_eq_of_lt hK hnK] at hval
    omega
  simp only [runFieldAddConstMulProgram, fieldAddConstMulUpdate, ite_true]
  rw [fold_preserves_apply (natToFinK K hK n)
    ((sparseReductionTargetsRaw f n q.support).map (natToFinK K hK)) (natToFinK K hK n)
    hnotarget state]
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination (state (natToFinK K hK n)) * h2

theorem range_reverse_pairwise_gt (K : ℕ) : (List.range K).reverse.Pairwise (fun a b => b < a) := by
  rw [List.pairwise_reverse]
  exact List.sortedLT_iff_pairwise.mp (List.sortedLT_range K)

/-- A descending list of rounds clears every position it processes, so the high positions of the
final state are `0`. -/
theorem sparseReductionRounds_clear_high
    (q : Polynomial (ZMod 2)) (f K : ℕ) (hK : 0 < K) (rounds : List ℕ)
    (hdescending : rounds.Pairwise (fun a b => b < a)) (hsupp : q.support ⊆ Finset.range f)
    (state : Fin K → ZMod 2) :
    ∀ n ∈ rounds, f ≤ n → n < K →
      (runFieldAddConstMulProgram (rounds.flatMap (sparseReductionRound q f K hK)) state)
          (natToFinK K hK n) = 0 := by
  induction rounds generalizing state with
  | nil => simp
  | cons r rounds ih =>
      intro n hn hnf hnK
      rw [List.flatMap_cons, runFieldAddConstMulProgram_append]
      rcases List.mem_cons.mp hn with hnr | hntail
      · subst hnr
        have hpres := sparseReductionRounds_preserves_above q f K hK rounds hsupp
          (natToFinK K hK n)
          (fun m hm => by
            have := (List.pairwise_cons.mp hdescending).1 m hm
            rwa [natToFinK_val_eq_of_lt hK hnK])
          (runFieldAddConstMulProgram (sparseReductionRound q f K hK n) state)
        rw [hpres]
        exact sparseReductionRound_clears_self q f K hK n hnf hnK hsupp state
      · exact ih (List.pairwise_cons.mp hdescending).2
          (runFieldAddConstMulProgram (sparseReductionRound q f K hK r) state) n hntail hnf hnK

/-- With everything above `f` cleared, the represented polynomial is exactly the `f`-term sum of
the low-order bits. -/
theorem statePoly_eq_sum_castLE_of_clear
    (K f : ℕ) (hfk : f ≤ K) (state : Fin K → ZMod 2)
    (hclear : ∀ m : Fin K, f ≤ (m : ℕ) → state m = 0) :
    statePoly K state =
      ∑ i : Fin f, Polynomial.C (state (Fin.castLE hfk i)) * Polynomial.X ^ (i : ℕ) := by
  unfold statePoly
  symm
  rw [show (∑ i : Fin f, Polynomial.C (state (Fin.castLE hfk i)) * Polynomial.X ^ (i : ℕ)) =
      ∑ i : Fin f, Polynomial.C (state (Fin.castLEEmb hfk i)) *
        Polynomial.X ^ ((Fin.castLEEmb hfk i : ℕ)) from
    Finset.sum_congr rfl (fun i _ => by simp [Fin.castLEEmb_apply])]
  rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hfk)
    (fun m => Polynomial.C (state m) * Polynomial.X ^ (m : ℕ))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro m _ hm
  have hmf : f ≤ (m : ℕ) := by
    by_contra h
    push Not at h
    exact hm (Finset.mem_map.mpr ⟨⟨(m : ℕ), h⟩, Finset.mem_univ _, by
      apply Fin.ext
      simp [Fin.castLEEmb_apply, Fin.castLE]⟩)
  rw [hclear m hmf, map_zero, zero_mul]

/-- **Sparse modular reduction into `GF(2^f)`.** For `f ≤ 2^k` and a degree-`f` modulus `p` with
root `θ` and at most `s` nonzero coefficients, there is a circuit with at most `2^k · (s + 1) · 2`
gates such that, for every input whose `2^k` small-field blocks each encode `0` or `1`, the
`f` output bits, read as coefficients in the power basis of `θ`, give the same element of
`GF(2^f)` as the input polynomial evaluated at `θ`.

The circuit reads one coordinate of each block, runs `zmod2ProgramCircuit` on
`sparseReductionProgram`, and outputs the low `f` positions. Each of the `O(2^k · s)` fold and
clear updates costs a constant number of gates; the bound is `O(f · s)` when `2^k = O(f)`. -/
theorem exists_quasiLinear_reductionSharedCircuit
    (f k : ℕ) (hf : f ≠ 0) (hk : k ≠ 0) (hfk : f ≤ 2 ^ k)
    (θ : GaloisField 2 f)
    -- The modulus: `p` is a degree-`f`
    -- polynomial with root `θ` and at most `s` nonzero coefficients.
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s) :
    ∃ circuit : SharedBinaryEncoderCircuit ((2 ^ k) * k) f,
      circuit.size ≤ (2 ^ k) * (s + 1) * 2 ∧
      ∀ (coeff : ℕ → GaloisField 2 k), (∀ n, coeff n = 0 ∨ coeff n = 1) →
        Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff (2 ^ k)) =
          Polynomial.aeval θ (∑ i : Fin f, Polynomial.C
              (if circuit.evalOutputs
                  (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
                    (fun n : Fin (2 ^ k) => coeff n)) i then
                (1 : ZMod 2)
              else 0) * Polynomial.X ^ (i : ℕ)) := by
  have hK : (0 : ℕ) < 2 ^ k := Nat.two_pow_pos k
  classical
  set bK := galoisFieldBasis k hk
  obtain ⟨j₀, hj₀⟩ := exists_canonicalBit_one bK
  have henc0 : fieldBasisBitsEquiv bK 0 j₀ = false := fieldBasisBitsEquiv_zero bK j₀
  set inputBridge : SharedBinaryEncoderCircuit ((2 ^ k) * k) ((2 ^ k) * 1) :=
    wireCircuit (fun p' => finProdFinEquiv ((finProdFinEquiv.symm p').1, j₀)) with hinputBridge
  set outputBridge : SharedBinaryEncoderCircuit ((2 ^ k) * 1) f :=
    wireCircuit (fun i => finProdFinEquiv (Fin.castLE hfk i, (0 : Fin 1))) with houtputBridge
  refine ⟨compose inputBridge
    (compose (zmod2ProgramCircuit (2 ^ k) (sparseReductionProgram (reductionQ f p) f (2 ^ k) hK))
      outputBridge), ?_, ?_⟩
  · rw [compose_size, compose_size, hinputBridge, wireCircuit_size, Nat.zero_add,
      houtputBridge, wireCircuit_size, Nat.add_zero]
    calc (zmod2ProgramCircuit (2 ^ k)
            (sparseReductionProgram (reductionQ f p) f (2 ^ k) hK)).size ≤
          (sparseReductionProgram (reductionQ f p) f (2 ^ k) hK).length * 2 :=
          zmod2ProgramCircuit_size_le _ _
      _ ≤ (2 ^ k) * (s + 1) * 2 := by
          have hlen : (sparseReductionProgram (reductionQ f p) f (2 ^ k) hK).length ≤
              (2 ^ k) * (s + 1) := by
            rw [sparseReductionProgram, List.length_flatMap]
            calc (((List.range (2 ^ k)).reverse).map
                    (fun n => (sparseReductionRound (reductionQ f p) f (2 ^ k) hK n).length)).sum
                ≤ (((List.range (2 ^ k)).reverse).map (fun _ => s + 1)).sum := by
                  apply List.sum_le_sum
                  intro n _
                  by_cases hn : f ≤ n ∧ n < 2 ^ k
                  · rw [sparseReductionRound_eq (reductionQ f p) f (2 ^ k) hK n hn,
                      List.length_append, List.length_map, List.length_singleton,
                      sparseReductionTargetsRaw, List.length_map, List.length_map]
                    have hcard : (reductionQ f p).support.toList.length ≤ s := by
                      rw [Finset.length_toList]
                      exact le_trans (Finset.card_le_card
                        (reductionQ_support_subset f hf p hpdeg)) hsparse
                    omega
                  · rw [sparseReductionRound, ite_eq_right hn]; simp
              _ = (2 ^ k) * (s + 1) := by
                  rw [List.map_const', List.sum_replicate, List.length_reverse, List.length_range,
                    smul_eq_mul]
          omega
  · intro coeff hcoeff
    simp only [compose_evalOutputs, hinputBridge, houtputBridge, wireCircuit_evalOutputs]
    have hraw :
        (fun p' : Fin ((2 ^ k) * 1) =>
            additiveEncodedFieldBlock (fieldBasisBitsEquiv bK) (fun n : Fin (2 ^ k) => coeff n)
              (finProdFinEquiv ((finProdFinEquiv.symm p').1, j₀))) =
          additiveEncodedFieldBlock (fieldBasisBitsEquiv zmod2Basis)
            (fun n : Fin (2 ^ k) => if coeff n = 1 then (1 : ZMod 2) else 0) := by
      funext p'
      unfold additiveEncodedFieldBlock
      rw [Equiv.symm_apply_apply]
      dsimp only
      rcases hcoeff (finProdFinEquiv.symm p').1 with h0 | h1
      · rw [h0, henc0, ite_eq_right (zero_ne_one (α := GaloisField 2 k))]
        exact (fieldBasisBitsEquiv_zero zmod2Basis _).symm
      · rw [h1, hj₀, ite_eq_left rfl]
        exact (zmod2Enc_one _).symm
    simp only [hraw, zmod2ProgramCircuit_eval]
    set finalState := runFieldAddConstMulProgram
        (sparseReductionProgram (reductionQ f p) f (2 ^ k) hK)
        (fun n : Fin (2 ^ k) => if coeff n = 1 then (1 : ZMod 2) else 0) with hfinalState
    have hbit : ∀ i : Fin f,
        (if additiveEncodedFieldBlock (fieldBasisBitsEquiv zmod2Basis) finalState
              (finProdFinEquiv (Fin.castLE hfk i, (0 : Fin 1))) then (1 : ZMod 2) else 0) =
          finalState (Fin.castLE hfk i) := by
      intro i
      unfold additiveEncodedFieldBlock
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [zmod2Enc_eq]
      simp only [decide_eq_true_eq]
      exact zmod2_ite_eq_self _
    have hclear : ∀ m : Fin (2 ^ k), f ≤ (m : ℕ) → finalState m = 0 := by
      intro m hm
      have hc := sparseReductionRounds_clear_high (reductionQ f p) f (2 ^ k) hK
        ((List.range (2 ^ k)).reverse) (range_reverse_pairwise_gt (2 ^ k))
        (qSupport_subset_range f hf p hpdeg)
        (fun n : Fin (2 ^ k) => if coeff n = 1 then (1 : ZMod 2) else 0)
        (m : ℕ) (List.mem_reverse.mpr (List.mem_range.mpr m.isLt)) hm m.isLt
      rwa [natToFinK_self hK m] at hc
    have hinit :
        statePoly (2 ^ k) (fun n : Fin (2 ^ k) => if coeff n = 1 then (1 : ZMod 2) else 0) =
          zmod2PolyOfSmallFieldBits coeff (2 ^ k) := by
      rw [statePoly, zmod2PolyOfSmallFieldBits]
      exact Fin.sum_univ_eq_sum_range
        (fun n => Polynomial.C (if coeff n = 1 then (1 : ZMod 2) else 0) * Polynomial.X ^ n)
        (2 ^ k)
    simp_rw [hbit]
    rw [← statePoly_eq_sum_castLE_of_clear (2 ^ k) f hfk finalState hclear, hfinalState,
      aeval_theta_sparseReductionProgram f (2 ^ k) hK θ p hproot
        (qSupport_subset_range f hf p hpdeg)
        (fun n : Fin (2 ^ k) => if coeff n = 1 then (1 : ZMod 2) else 0),
      hinit]

/-! ## The composed circuit

`monomialEvaluationSharedCircuit` evaluates the two operands on the small field,
`pointwiseMulLayerSharedCircuit` multiplies the value vectors, `inverseAdditiveFFTSharedCircuit`
interpolates their product, `novelToMonomialSharedCircuit` converts the result to monomial
coefficients, and the circuit of `exists_quasiLinear_reductionSharedCircuit` reduces it modulo
`p`. -/

/-- The composed `GF(2^f)`-multiplication circuit. Its inputs are the two operands as
small-field-encoded coefficient vectors (the `f` low-order monomial coefficients, zero-padded to
`2^k`); its output is the `f`-bit encoding of their product in the power basis of `θ`.

The hypothesis `h2fk : 2 * f ≤ 2 ^ k + 1` is what
`inverseAdditiveFFT_recovers_exact_of_natDegree_lt` needs: the product of two operands of degree
`< f` has degree at most `2f - 2`, and interpolation from `2^k` points recovers exactly the
polynomials of degree `< 2^k`. The interpolation outputs novel-basis coefficients while the reducer
reads monomial coefficients, hence the conversion `novelToMonomialSharedCircuit` between them. -/
noncomputable def quasiLinearFieldMulCoreCircuit
    (f k : ℕ) (hf : f ≠ 0) (hk : k ≠ 0) (h2fk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s) :
    SharedBinaryEncoderCircuit (((2 ^ k) * k) + ((2 ^ k) * k)) f :=
  let basis := galoisFieldBasis k hk
  let enc := fieldBasisBitsEquiv basis
  let hinj := (fieldBasisBitsEquiv basis).injective
  let hcard := fieldBasisBitsEquiv_card basis
  let v := additiveEncodingBasisSequence enc hinj hcard
  let evalAt := monomialEvaluationSharedCircuit enc hinj hcard v k (0 : GaloisField 2 k)
  let evalBoth :=
    parallel
      (compose (wireCircuit (Fin.castAdd ((2 ^ k) * k))) evalAt)
      (compose (wireCircuit (Fin.natAdd ((2 ^ k) * k))) evalAt)
  let pointwiseMul := pointwiseMulLayerSharedCircuit (n := 2 ^ k) basis
  let interpolate := inverseAdditiveFFTSharedCircuit enc hinj hcard v k (0 : GaloisField 2 k)
  let convert := novelToMonomialSharedCircuit enc hinj hcard v k
  let hfk : f ≤ 2 ^ k := by omega
  let redCircuit :=
    (exists_quasiLinear_reductionSharedCircuit f k hf hk hfk θ p hpdeg hproot s hsparse).choose
  compose evalBoth (compose pointwiseMul (compose interpolate (compose convert redCircuit)))

/-- The size of the composed circuit, given a modulus `p` with support bound `s`: it is
`O(2^k · (k⁴ + s))`, quasi-linear in `f` when `2^k = Θ(f)` and `s` is polylogarithmic in `f`. The
terms of the bound are, in order: the two operand evaluations, the pointwise multiplication, the
inverse transform, the novel-to-monomial conversion, and the sparse reduction. -/
theorem quasiLinearFieldMulCoreCircuit_size_le
    (f k : ℕ) (hf : f ≠ 0) (hk : k ≠ 0) (h2fk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s) :
    (quasiLinearFieldMulCoreCircuit f k hf hk h2fk θ p hpdeg hproot s hsparse).size ≤
      2 * ((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + k * (2 ^ k) * ((k + k) * (k + k))) +
        (2 ^ k * (k * k + k * (k * k))) +
        k * (2 ^ k) * ((k + k) * (k + k)) +
        (2 ^ k * (k + 1) ^ 2) * (k * (k + k)) +
        (2 ^ k) * (s + 1) * 2 := by
  have hred :=
    (exists_quasiLinear_reductionSharedCircuit f k hf hk (by omega : f ≤ 2 ^ k) θ p hpdeg
      hproot s hsparse).choose_spec.1
  rw [quasiLinearFieldMulCoreCircuit, compose_size, compose_size, compose_size, compose_size,
    parallel_size, compose_size, compose_size, wireCircuit_size, wireCircuit_size, Nat.zero_add]
  have hbound :
      2 * ((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + k * (2 ^ k) * ((k + k) * (k + k))) +
          (2 ^ k * (k * k + k * (k * k))) + k * (2 ^ k) * ((k + k) * (k + k)) +
          (2 ^ k * (k + 1) ^ 2) * (k * (k + k)) +
          (2 ^ k) * (s + 1) * 2 =
        (((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + k * (2 ^ k) * ((k + k) * (k + k))) +
            ((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + k * (2 ^ k) * ((k + k) * (k + k)))) +
          ((2 ^ k * (k * k + k * (k * k))) +
            (k * (2 ^ k) * ((k + k) * (k + k)) +
              ((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + (2 ^ k) * (s + 1) * 2))) := by ring
  rw [hbound]
  gcongr
  · exact monomialEvaluationSharedCircuit_size_le _ _ _ _ _ _
  · exact monomialEvaluationSharedCircuit_size_le _ _ _ _ _ _
  · exact pointwiseMulLayerSharedCircuit_size_le (2 ^ k) (galoisFieldBasis k hk)
  · exact inverseAdditiveFFTSharedCircuit_size_le _ _ _ _ _ _
  · exact novelToMonomialSharedCircuit_size_le _ _ _ _ _

/-! ## Correctness: the composed circuit multiplies

Three helper facts: a ring homomorphism commutes with `monomialPolynomialPrefix` (relating the
operand polynomials over the small field to their `ZMod 2` presentation), a coefficient array
supported below `f` gives a polynomial of degree `< f` (for the degree bound in exact
interpolation), and the embedding of `ZMod 2` into the small field is injective (to transport the
product identity between `ZMod 2` and `GaloisField 2 k`). -/

/-- A ring homomorphism commutes with synthesizing a polynomial from its first `2^i` monomial
coefficients. -/
theorem monomialPolynomialPrefix_map
    {R S : Type} [Field R] [Field S] (φ : R →+* S) (i : ℕ) (coeff : ℕ → R) :
    Polynomial.map φ (monomialPolynomialPrefix i coeff) =
      monomialPolynomialPrefix i (fun n => φ (coeff n)) := by
  rw [monomialPolynomialPrefix, monomialPolynomialPrefix, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- A monomial-coefficient array supported below `f` synthesizes a polynomial of degree `< f`. -/
theorem monomialPolynomialPrefix_natDegree_lt_of_bounded
    {F : Type} [Field F] (i f : ℕ) (hf : f ≠ 0) (coeff : ℕ → F)
    (hbound : ∀ n, f ≤ n → coeff n = 0) :
    (monomialPolynomialPrefix i coeff).natDegree < f := by
  by_cases hp : monomialPolynomialPrefix i coeff = 0
  · rw [hp, Polynomial.natDegree_zero]
    omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt hp, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [monomialPolynomialPrefix_coeff]
    by_cases hmi : m < 2 ^ i
    · simp only [hmi, ↓reduceIte]
      exact hbound m (by exact_mod_cast hm)
    · simp [hmi]

/-- The small field's prime-subfield embedding is injective: `ZMod 2` is a field (hence a simple
ring), so any ring homomorphism out of it into a nontrivial ring is injective. -/
theorem galoisFieldAlgebraMap_injective (k : ℕ) :
    Function.Injective (algebraMap (ZMod 2) (GaloisField 2 k)) :=
  RingHom.injective _

open Classical in
/-- `zmod2PolyOfSmallFieldBits` at bound `2^i` equals `monomialPolynomialPrefix i` applied to the
`0`/`1` indicators of the coefficients. -/
theorem zmod2PolyOfSmallFieldBits_eq_monomialPolynomialPrefix
    {k : ℕ} (coeff : ℕ → GaloisField 2 k) (i : ℕ) :
    zmod2PolyOfSmallFieldBits coeff (2 ^ i) =
      monomialPolynomialPrefix i (fun n => if coeff n = 1 then (1 : ZMod 2) else 0) := by
  classical
  rw [zmod2PolyOfSmallFieldBits, monomialPolynomialPrefix]

/-- `ZMod 2` has exactly two elements, so trivially every element is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

open Classical in
/-- A `0`/`1`-valued small-field element is exactly the image, under the prime-subfield
embedding, of its own `ZMod 2` indicator. -/
theorem galoisField_eq_algebraMap_ite (k : ℕ) (x : GaloisField 2 k) (hx : x = 0 ∨ x = 1) :
    algebraMap (ZMod 2) (GaloisField 2 k) (if x = 1 then (1 : ZMod 2) else 0) = x := by
  rcases hx with h0 | h1
  · subst h0
    rw [ite_eq_right zero_ne_one, map_zero]
  · subst h1
    rw [ite_eq_left rfl, map_one]

/-- **The composed circuit computes the product in `GF(2^f)`.** If the coefficients `coeff0`,
`coeff1` of the two operands are `0`/`1`-valued and vanish from index `f` on, then the product of
the two operand polynomials evaluated at `θ` equals the polynomial with the circuit's `f` output
bits as coefficients, evaluated at `θ`.

The proof composes the evaluation of each operand (`monomialEvaluationSharedCircuit_eval_correct`),
the pointwise multiplication (`pointwiseMulLayerSharedCircuit_eval`), exact interpolation
(`inverseAdditiveFFT_recovers_exact_of_natDegree_lt`, with the degree bound from `h2fk`), the
novel-to-monomial conversion (`novelToMonomialSharedCircuit_eval`,
`monomialPolynomialPrefix_novelToMonomialCoefficients`), and the sparse reduction
(`exists_quasiLinear_reductionSharedCircuit`). The small field's `0`/`1` arithmetic is related to
the `ZMod 2` polynomial product through the injective embedding
`algebraMap (ZMod 2) (GaloisField 2 k)` (`galoisFieldAlgebraMap_injective`). -/
theorem quasiLinearFieldMulCoreCircuit_eval
    (f k : ℕ) (hf : f ≠ 0) (hk : k ≠ 0) (h2fk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (coeff0 coeff1 : ℕ → GaloisField 2 k)
    (hcoeff0 : ∀ n, coeff0 n = 0 ∨ coeff0 n = 1) (hcoeff1 : ∀ n, coeff1 n = 0 ∨ coeff1 n = 1)
    (hbound0 : ∀ n, f ≤ n → coeff0 n = 0) (hbound1 : ∀ n, f ≤ n → coeff1 n = 0) :
    Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff0 (2 ^ k)) *
        Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff1 (2 ^ k)) =
      Polynomial.aeval θ
        (∑ i : Fin f, Polynomial.C
            (if (quasiLinearFieldMulCoreCircuit f k hf hk h2fk θ p hpdeg hproot s
                    hsparse).evalOutputs
                (Fin.append
                  (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
                    (fun n : Fin (2 ^ k) => coeff0 n))
                  (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
                    (fun n : Fin (2 ^ k) => coeff1 n))) i then
              (1 : ZMod 2)
            else 0) * Polynomial.X ^ (i : ℕ)) := by
  classical
  set basis := galoisFieldBasis k hk with hbasisdef
  set enc := fieldBasisBitsEquiv basis with hencdef
  set hinj : Function.Injective enc := (fieldBasisBitsEquiv basis).injective with hinjdef
  set hcard : 2 ^ k = Fintype.card (GaloisField 2 k) := fieldBasisBitsEquiv_card basis with hcarddef
  set v := additiveEncodingBasisSequence enc hinj hcard with hvdef
  have hfk : f ≤ 2 ^ k := by omega
  have hadd : ∀ (x z : GaloisField 2 k) (j : Fin k), enc (x + z) j = xor (enc x j) (enc z j) :=
    fieldBasisBitsEquiv_add basis
  have htwo : (2 : GaloisField 2 k) = 0 := additiveEncoding_two_eq_zero enc hinj hadd
  have hnonzero : ∀ j < k, (additiveSubspacePolynomial v j).eval (v j) ≠ 0 :=
    fun j hj => additiveSubspacePolynomial_eval_additiveEncodingBasis_ne_zero enc hinj hadd hcard hj
  set R0 := monomialPolynomialPrefix k coeff0 with hR0def
  set R1 := monomialPolynomialPrefix k coeff1 with hR1def
  -- Step 1: each operand's forward-evaluation vector agrees with its polynomial's evaluation.
  have heval0 :
      (monomialEvaluationSharedCircuit enc hinj hcard v k (0 : GaloisField 2 k)).evalOutputs
          (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff0 n)) =
        additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => R0.eval (binarySpanPoint v k n)) := by
    rw [monomialEvaluationSharedCircuit_eval enc hinj hadd hcard]
    congr 1
    funext n
    rw [monomialEvaluationSharedCircuit_eval_correct v htwo hnonzero 0 coeff0 n.isLt, zero_add]
  have heval1 :
      (monomialEvaluationSharedCircuit enc hinj hcard v k (0 : GaloisField 2 k)).evalOutputs
          (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff1 n)) =
        additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => R1.eval (binarySpanPoint v k n)) := by
    rw [monomialEvaluationSharedCircuit_eval enc hinj hadd hcard]
    congr 1
    funext n
    rw [monomialEvaluationSharedCircuit_eval_correct v htwo hnonzero 0 coeff1 n.isLt, zero_add]
  -- Step 2: `evalBoth` produces both evaluation vectors, concatenated.
  have hevalBoth :
      (parallel
          (compose (wireCircuit (Fin.castAdd ((2 ^ k) * k)))
            (monomialEvaluationSharedCircuit enc hinj hcard v k (0 : GaloisField 2 k)))
          (compose (wireCircuit (Fin.natAdd ((2 ^ k) * k)))
            (monomialEvaluationSharedCircuit enc hinj hcard v k
              (0 : GaloisField 2 k)))).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff0 n))
          (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff1 n))) =
      Fin.append
        (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => R0.eval (binarySpanPoint v k n)))
        (additiveEncodedFieldBlock enc
          (fun n : Fin (2 ^ k) => R1.eval (binarySpanPoint v k n))) := by
    rw [parallel_evalOutputs, compose_evalOutputs, compose_evalOutputs, wireCircuit_evalOutputs,
      wireCircuit_evalOutputs]
    have hl :
        (fun j : Fin ((2 ^ k) * k) =>
            Fin.append (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff0 n))
              (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff1 n))
              (Fin.castAdd ((2 ^ k) * k) j)) =
          additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff0 n) := by
      funext j; exact Fin.append_left _ _ j
    have hr :
        (fun j : Fin ((2 ^ k) * k) =>
            Fin.append (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff0 n))
              (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff1 n))
              (Fin.natAdd ((2 ^ k) * k) j)) =
          additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff1 n) := by
      funext j; exact Fin.append_right _ _ j
    rw [hl, hr, heval0, heval1]
  -- Step 3: the pointwise-multiplication layer.
  have hpointwise :
      (pointwiseMulLayerSharedCircuit (n := 2 ^ k) basis).evalOutputs
          (Fin.append
            (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => R0.eval (binarySpanPoint v k n)))
            (additiveEncodedFieldBlock enc
              (fun n : Fin (2 ^ k) => R1.eval (binarySpanPoint v k n)))) =
        additiveEncodedFieldBlock enc
          (fun n : Fin (2 ^ k) =>
            R0.eval (binarySpanPoint v k n) * R1.eval (binarySpanPoint v k n)) :=
    pointwiseMulLayerSharedCircuit_eval basis (fun n : Fin (2 ^ k) => R0.eval (binarySpanPoint v k n))
      (fun n : Fin (2 ^ k) => R1.eval (binarySpanPoint v k n))
  -- Step 4: the inverse FFT interpolates back to novel-basis coefficients. (`hinterp`'s type is
  -- inferred, not ascribed, and `novelCoeffs` is `set` only afterward: an explicit
  -- ascription here forces an expensive `whnf`/unification check.)
  have hinterp :=
    inverseAdditiveFFTSharedCircuit_eval enc hinj hadd hcard v k (0 : GaloisField 2 k)
      (fun n => R0.eval (binarySpanPoint v k n) * R1.eval (binarySpanPoint v k n))
  set novelCoeffs := inverseAdditiveFFT v k (0 : GaloisField 2 k)
      (fun n => R0.eval (binarySpanPoint v k n) * R1.eval (binarySpanPoint v k n))
    with hnovelCoeffsdef
  -- Step 5: exact interpolation; the interpolant is the product `R0 * R1`.
  have hdegR0 : R0.natDegree < f :=
    monomialPolynomialPrefix_natDegree_lt_of_bounded k f hf coeff0 hbound0
  have hdegR1 : R1.natDegree < f :=
    monomialPolynomialPrefix_natDegree_lt_of_bounded k f hf coeff1 hbound1
  have hmulle : (R0 * R1).natDegree ≤ R0.natDegree + R1.natDegree := Polynomial.natDegree_mul_le
  have hdegProd : (R0 * R1).natDegree < 2 ^ k := by omega
  have hnovel : novelPolynomialPrefix v k novelCoeffs = R0 * R1 := by
    have key := inverseAdditiveFFT_recovers_exact_of_natDegree_lt v htwo hnonzero
      (0 : GaloisField 2 k) (R0 * R1) hdegProd
    rw [hnovelCoeffsdef,
      show (fun n : ℕ => R0.eval (binarySpanPoint v k n) * R1.eval (binarySpanPoint v k n)) =
          (fun n : ℕ => (R0 * R1).eval (0 + binarySpanPoint v k n)) from
        funext (fun n => by rw [zero_add, Polynomial.eval_mul])]
    exact key
  -- Step 6: convert the novel-basis coefficients back to monomial coefficients (type inferred, then
  -- `set`, as in Step 4).
  have hconvert := novelToMonomialSharedCircuit_eval enc hinj hadd hcard v k novelCoeffs
  set monomialCoeffs := novelToMonomialCoefficients v k novelCoeffs with hmonomialCoeffsdef
  have hmonicPoly : monomialPolynomialPrefix k monomialCoeffs = R0 * R1 := by
    rw [hmonomialCoeffsdef, monomialPolynomialPrefix_novelToMonomialCoefficients, hnovel]
  -- Step 7: truncate `monomialCoeffs` to `0` at indices `≥ 2^k`; the truncation agrees with
  -- `monomialCoeffs` wherever the circuit reads it.
  set monomialCoeffsTrunc : ℕ → GaloisField 2 k :=
      fun n => if n < 2 ^ k then monomialCoeffs n else 0 with htruncdef
  have htruncPoly : monomialPolynomialPrefix k monomialCoeffsTrunc = R0 * R1 := by
    rw [← hmonicPoly, monomialPolynomialPrefix, monomialPolynomialPrefix]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_range] at hn
    rw [htruncdef]
    simp [hn]
  have htruncBlockEq :
      (fun n : Fin (2 ^ k) => monomialCoeffsTrunc n) = (fun n : Fin (2 ^ k) => monomialCoeffs n) := by
    funext n
    rw [htruncdef]
    simp [n.isLt]
  -- Step 8: the small field's prime-subfield embedding turns the operand and reduction-target
  -- identities into a `ZMod 2`-polynomial identity.
  set φ := algebraMap (ZMod 2) (GaloisField 2 k) with hφdef
  have hφinj : Function.Injective φ := galoisFieldAlgebraMap_injective k
  set zmod2Ind0 : ℕ → ZMod 2 := fun n => if coeff0 n = 1 then 1 else 0 with hzi0def
  set zmod2Ind1 : ℕ → ZMod 2 := fun n => if coeff1 n = 1 then 1 else 0 with hzi1def
  set Q0 : Polynomial (ZMod 2) := zmod2PolyOfSmallFieldBits coeff0 (2 ^ k) with hQ0def
  set Q1 : Polynomial (ZMod 2) := zmod2PolyOfSmallFieldBits coeff1 (2 ^ k) with hQ1def
  have hQ0eq : Q0 = monomialPolynomialPrefix k zmod2Ind0 :=
    zmod2PolyOfSmallFieldBits_eq_monomialPolynomialPrefix coeff0 k
  have hQ1eq : Q1 = monomialPolynomialPrefix k zmod2Ind1 :=
    zmod2PolyOfSmallFieldBits_eq_monomialPolynomialPrefix coeff1 k
  have hcoeff0eq : coeff0 = fun n => φ (zmod2Ind0 n) :=
    funext (fun n => (galoisField_eq_algebraMap_ite k (coeff0 n) (hcoeff0 n)).symm)
  have hcoeff1eq : coeff1 = fun n => φ (zmod2Ind1 n) :=
    funext (fun n => (galoisField_eq_algebraMap_ite k (coeff1 n) (hcoeff1 n)).symm)
  have hR0eq : R0 = Polynomial.map φ Q0 := by
    rw [hR0def, hQ0eq, monomialPolynomialPrefix_map, hcoeff0eq]
  have hR1eq : R1 = Polynomial.map φ Q1 := by
    rw [hR1def, hQ1eq, monomialPolynomialPrefix_map, hcoeff1eq]
  have hRprod : R0 * R1 = Polynomial.map φ (Q0 * Q1) := by
    rw [hR0eq, hR1eq, Polynomial.map_mul]
  have htruncCoeffZeroOne : ∀ n, monomialCoeffsTrunc n = 0 ∨ monomialCoeffsTrunc n = 1 := by
    intro n
    by_cases hn : n < 2 ^ k
    · have hcoeffEq : monomialCoeffsTrunc n = (R0 * R1).coeff n := by
        have hc := congrArg (fun q : Polynomial (GaloisField 2 k) => q.coeff n) htruncPoly
        rwa [monomialPolynomialPrefix_coeff, ite_eq_left hn] at hc
      rw [hcoeffEq, hRprod, Polynomial.coeff_map]
      rcases zmod2_eq_zero_or_one ((Q0 * Q1).coeff n) with h0 | h1
      · left; rw [h0, map_zero]
      · right; rw [h1, map_one]
    · left
      rw [htruncdef]
      simp [hn]
  set zmod2IndTrunc : ℕ → ZMod 2 := fun n => if monomialCoeffsTrunc n = 1 then 1 else 0
    with hziTdef
  have hQTeq :
      zmod2PolyOfSmallFieldBits monomialCoeffsTrunc (2 ^ k) =
        monomialPolynomialPrefix k zmod2IndTrunc :=
    zmod2PolyOfSmallFieldBits_eq_monomialPolynomialPrefix monomialCoeffsTrunc k
  have hcoeffTrunceq : monomialCoeffsTrunc = fun n => φ (zmod2IndTrunc n) :=
    funext (fun n =>
      (galoisField_eq_algebraMap_ite k (monomialCoeffsTrunc n) (htruncCoeffZeroOne n)).symm)
  have hRTeq : R0 * R1 = Polynomial.map φ (zmod2PolyOfSmallFieldBits monomialCoeffsTrunc (2 ^ k)) := by
    rw [← htruncPoly, hQTeq, monomialPolynomialPrefix_map, hcoeffTrunceq]
  have hQprodEq : Q0 * Q1 = zmod2PolyOfSmallFieldBits monomialCoeffsTrunc (2 ^ k) :=
    Polynomial.map_injective φ hφinj (hRprod.symm.trans hRTeq)
  -- Step 9: assemble the whole composed circuit's evaluation.
  have hfullChain :
      (quasiLinearFieldMulCoreCircuit f k hf hk h2fk θ p hpdeg hproot s hsparse).evalOutputs
          (Fin.append (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff0 n))
            (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => coeff1 n))) =
        (exists_quasiLinear_reductionSharedCircuit f k hf hk hfk θ p hpdeg hproot s
            hsparse).choose.evalOutputs
          (additiveEncodedFieldBlock enc (fun n : Fin (2 ^ k) => monomialCoeffsTrunc n)) := by
    rw [quasiLinearFieldMulCoreCircuit, compose_evalOutputs, compose_evalOutputs,
      compose_evalOutputs, compose_evalOutputs, hevalBoth, hpointwise, hinterp, hconvert,
      htruncBlockEq]
  have hred :=
    (exists_quasiLinear_reductionSharedCircuit f k hf hk hfk θ p hpdeg hproot s
      hsparse).choose_spec.2 monomialCoeffsTrunc htruncCoeffZeroOne
  calc
    Polynomial.aeval θ Q0 * Polynomial.aeval θ Q1 = Polynomial.aeval θ (Q0 * Q1) := by
        rw [map_mul]
    _ = Polynomial.aeval θ (zmod2PolyOfSmallFieldBits monomialCoeffsTrunc (2 ^ k)) := by
        rw [hQprodEq]
    _ = _ := by rw [hred, hfullChain]

end
end
end PCP.BGHSV05
