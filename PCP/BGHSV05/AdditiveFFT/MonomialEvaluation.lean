import PCP.BGHSV05.AdditiveFFT.MonomialToNovel
import PCP.BGHSV05.PhysicalCircuit.Equality
import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact all-points monomial evaluation circuit

This file compares the inverse additive FFT coefficients of a complete evaluation vector with
the recursively converted monomial coefficient vector.  Finite-field polynomial uniqueness shows
that this coefficient comparison is equivalent to equality at every field point.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- Equality of the two complete novel-coefficient vectors is equivalent to the all-points
monomial interpolation identity. -/
theorem inverseAdditiveFFT_eq_monomialToNovel_iff
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F)
    (current coeff : ℕ → F) :
    (∀ k : Fin (2 ^ b),
      inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard)
          b 0 current k =
        monomialToNovelCoefficients
          (additiveEncodingBasisSequence enc hinj hcard) b coeff k) ↔
      ∀ t : F,
        current ((additiveEncodingSpanEquiv enc hinj hadd hcard).symm t) =
          Polynomial.eval t (monomialPolynomialPrefix b coeff) := by
  let v := additiveEncodingBasisSequence enc hinj hcard
  let span := additiveEncodingSpanEquiv enc hinj hadd hcard
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hnorm :
      ∀ j < b, Polynomial.eval (v j) (additiveSubspacePolynomial v j) ≠ 0 := by
    intro j hj
    exact additiveSubspacePolynomial_eval_additiveEncodingBasis_ne_zero
      enc hinj hadd hcard hj
  constructor
  · intro hcoeff t
    have hnovel :
        novelPolynomialPrefix v b (inverseAdditiveFFT v b 0 current) =
          novelPolynomialPrefix v b
            (monomialToNovelCoefficients v b coeff) := by
      simp only [novelPolynomialPrefix]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [hcoeff ⟨k, hk⟩]
    let k : Fin (2 ^ b) := span.symm t
    have hcorrect := inverseAdditiveFFT_correct v htwo hnorm 0 current k.isLt
    have hpoint : binarySpanPoint v b k = t := by
      have hspan := additiveEncodingSpanEquiv_apply enc hinj hadd hcard k
      have hkt : span k = t := Equiv.apply_symm_apply span t
      exact hspan ▸ hkt
    calc
      current k =
          Polynomial.eval (binarySpanPoint v b k)
            (novelPolynomialPrefix v b (inverseAdditiveFFT v b 0 current)) := by
        simpa only [zero_add] using hcorrect.symm
      _ = Polynomial.eval t
            (novelPolynomialPrefix v b (inverseAdditiveFFT v b 0 current)) := by
        rw [hpoint]
      _ = Polynomial.eval t (monomialPolynomialPrefix b coeff) := by
        rw [hnovel,
          novelPolynomialPrefix_monomialToNovelCoefficients v b coeff]
  · intro heval
    let pInv := novelPolynomialPrefix v b (inverseAdditiveFFT v b 0 current)
    let pMon := monomialPolynomialPrefix b coeff
    have hpInv : pInv.natDegree < 2 ^ b := by
      have hle : pInv.natDegree ≤ 2 ^ b - 1 := by
        apply (novelPolynomialPrefix_natDegree_le_iff v b (2 ^ b - 1)
          (inverseAdditiveFFT v b 0 current)).2
        intro k hk hgt
        omega
      have hpos : 0 < 2 ^ b := by positivity
      omega
    have hpMon : pMon.natDegree < 2 ^ b :=
      monomialPolynomialPrefix_natDegree_lt b coeff
    have hpoly : pInv = pMon := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq
        pInv pMon (f := id) Function.injective_id
      · intro t
        let k : Fin (2 ^ b) := span.symm t
        have hcorrect := inverseAdditiveFFT_correct v htwo hnorm 0 current k.isLt
        have hpoint : binarySpanPoint v b k = t := by
          have hspan := additiveEncodingSpanEquiv_apply enc hinj hadd hcard k
          have hkt : span k = t := Equiv.apply_symm_apply span t
          exact hspan ▸ hkt
        calc
          Polynomial.eval t pInv =
              Polynomial.eval (binarySpanPoint v b k) pInv := by rw [hpoint]
          _ = current k := by
            simpa only [pInv, zero_add] using hcorrect
          _ = Polynomial.eval t pMon := heval t
      · rw [← hcard]
        exact max_lt hpInv hpMon
    intro k
    have hconv :=
      novelPolynomialPrefix_monomialToNovelCoefficients v b coeff
    have hnovel :
        novelPolynomialPrefix v b (inverseAdditiveFFT v b 0 current) =
          novelPolynomialPrefix v b (monomialToNovelCoefficients v b coeff) :=
      hpoly.trans hconv.symm
    have hre := congrArg
      (fun p : Polynomial F => (additiveNovelBasis v).repr p (k : ℕ)) hnovel
    rw [additiveNovelBasis_repr_novelPolynomialPrefix_apply,
      additiveNovelBasis_repr_novelPolynomialPrefix_apply] at hre
    simpa [k.isLt] using hre

/-- Embedding of `Fin n` as the first half of `Fin (n + n)`. -/
def vectorPairLeftIndex (n : ℕ) : Fin n → Fin (n + n) :=
  Fin.castAdd n

/-- Embedding of `Fin n` as the second half of `Fin (n + n)`. -/
def vectorPairRightIndex (n : ℕ) : Fin n → Fin (n + n) :=
  Fin.natAdd n

/-- Shared-encoder circuit on two blocks of `2 ^ b` encoded field elements (an evaluation vector
and a monomial coefficient vector). It applies the inverse additive FFT to the first block,
converts the second block from monomial to novel-basis coefficients, and outputs `true` iff the
two results agree bitwise. -/
noncomputable def monomialEvaluationDecisionSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) :
    SharedBinaryEncoderCircuit
      (((2 ^ b) * b) + ((2 ^ b) * b)) 1 :=
  let v := additiveEncodingBasisSequence enc hinj hcard
  let current := compose (wireCircuit (vectorPairLeftIndex ((2 ^ b) * b)))
    (inverseAdditiveFFTSharedCircuit enc hinj hcard v b 0)
  let coeff := compose (wireCircuit (vectorPairRightIndex ((2 ^ b) * b)))
    (monomialToNovelSharedCircuit enc hinj hcard v b)
  let transformed := parallel current coeff
  compose transformed
    (indexedEqualityDecisionSharedCircuit
      (vectorPairLeftIndex ((2 ^ b) * b))
      (vectorPairRightIndex ((2 ^ b) * b)))

/-- The circuit `monomialEvaluationDecisionSharedCircuit` accepts exactly when the inverse
additive FFT of the evaluation vector equals the novel-basis conversion of the monomial
coefficients. -/
theorem monomialEvaluationDecisionSharedCircuit_eval_eq_true_iff_coefficients
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (current coeff : ℕ → F) :
    (monomialEvaluationDecisionSharedCircuit enc hinj hcard).evalOutputs
          (Fin.append
            (additiveEncodedFieldBlock enc
              (fun k : Fin (2 ^ b) => current k))
            (additiveEncodedFieldBlock enc
              (fun k : Fin (2 ^ b) => coeff k))) 0 = true ↔
      ∀ k : Fin (2 ^ b),
        inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard)
            b 0 current k =
          monomialToNovelCoefficients
            (additiveEncodingBasisSequence enc hinj hcard) b coeff k := by
  rw [monomialEvaluationDecisionSharedCircuit, compose_evalOutputs,
    indexedEqualityDecisionSharedCircuit_eval_eq_true_iff,
    parallel_evalOutputs]
  simp only [compose_evalOutputs, wireCircuit_evalOutputs,
    vectorPairLeftIndex, vectorPairRightIndex,
    Fin.append_left, Fin.append_right]
  rw [inverseAdditiveFFTSharedCircuit_eval enc hinj hadd hcard,
    monomialToNovelSharedCircuit_eval enc hinj hadd hcard]
  constructor
  · intro h k
    apply hinj
    funext j
    have hj := h (finProdFinEquiv (k, j))
    simpa [additiveEncodedFieldBlock, Equiv.symm_apply_apply] using hj
  · intro h z
    obtain ⟨kj, rfl⟩ := finProdFinEquiv.surjective z
    unfold additiveEncodedFieldBlock
    simpa only [Equiv.symm_apply_apply] using
      congrArg (fun x : F => enc x kj.2) (h kj.1)

/-- The circuit `monomialEvaluationDecisionSharedCircuit` accepts the pair `(current, coeff)`
exactly when `current` lists the values of the polynomial `∑_{k < 2 ^ b} coeff k · X ^ k` at
every field point, indexed through `additiveEncodingSpanEquiv`. -/
theorem monomialEvaluationDecisionSharedCircuit_eval_eq_true_iff
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (current coeff : ℕ → F) :
    (monomialEvaluationDecisionSharedCircuit enc hinj hcard).evalOutputs
          (Fin.append
            (additiveEncodedFieldBlock enc
              (fun k : Fin (2 ^ b) => current k))
            (additiveEncodedFieldBlock enc
              (fun k : Fin (2 ^ b) => coeff k))) 0 = true ↔
      ∀ t : F,
        current ((additiveEncodingSpanEquiv enc hinj hadd hcard).symm t) =
          Polynomial.eval t (monomialPolynomialPrefix b coeff) := by
  rw [monomialEvaluationDecisionSharedCircuit_eval_eq_true_iff_coefficients
    (hadd := hadd)]
  exact inverseAdditiveFFT_eq_monomialToNovel_iff enc hinj hadd hcard current coeff

/-- The all-points interpolation decision has the sum of the inverse-FFT,
monomial-to-novel, and bitwise-equality gate costs. -/
theorem monomialEvaluationDecisionSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) :
    (monomialEvaluationDecisionSharedCircuit enc hinj hcard).size ≤
      b * (2 ^ b) * ((b + b) * (b + b)) +
        ((2 ^ b * (b + 1) ^ 2) * (b * (b + b))) +
        (3 * ((2 ^ b) * b) + 1) := by
  rw [monomialEvaluationDecisionSharedCircuit, compose_size,
    parallel_size, compose_size, compose_size, wireCircuit_size,
    wireCircuit_size, zero_add, zero_add]
  have hinverse := inverseAdditiveFFTSharedCircuit_size_le
    enc hinj hcard (additiveEncodingBasisSequence enc hinj hcard) b 0
  have hconversion := monomialToNovelSharedCircuit_size_le
    enc hinj hcard (additiveEncodingBasisSequence enc hinj hcard) b
  have hequality := indexedEqualityDecisionSharedCircuit_size_le
    (vectorPairLeftIndex ((2 ^ b) * b))
    (vectorPairRightIndex ((2 ^ b) * b))
  omega

end

end
end PCP.BGHSV05
