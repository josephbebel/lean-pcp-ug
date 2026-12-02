import PCP.BGHSV05.Circuit.SharedBoolean
import PCP.BGHSV05.AdditiveFFT.InverseCircuit

/-!
# Low-degree test by the inverse additive FFT

The inverse transform `inverseAdditiveFFTSharedCircuit` maps the encoded values of a function on
the whole field `F` (enumerated as the span of the encoding basis, with offset `0`) to its
novel-basis coefficient vector. This file composes it with a masked all-zero test of linear size,
giving a circuit that accepts exactly when every coefficient of index greater than `d` is zero,
that is, when the interpolating polynomial has degree at most `d`
(`additiveNovelBasis_repr_support_subset_Iic_iff_natDegree_le`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- An injective additive coordinate encoding is all false exactly at the zero field element. -/
theorem additiveEncoding_all_false_iff_eq_zero
    {F : Type} [Field F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (x : F) :
    (∀ j, enc x j = false) ↔ x = 0 := by
  constructor
  · intro h
    apply hinj
    funext j
    rw [h j]
    exact (congrFun (additiveEncoding_zero enc hadd) j).symm
  · intro hx
    subst x
    intro j
    exact congrFun (additiveEncoding_zero enc hadd) j

/-- The bit mask selecting all coordinates of coefficients whose index is greater than `d`. -/
def additiveFFTHighCoefficientMask (b d : ℕ) :
    Fin ((2 ^ b) * b) → Bool :=
  fun i => decide (d < (finProdFinEquiv.symm i).1.val)

/-- The recursive inverse additive FFT followed by all high-coordinate zero tests. -/
noncomputable def inverseAdditiveFFTHighZeroSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ) :
    SharedBinaryEncoderCircuit ((2 ^ b) * b) 1 :=
  compose
    (inverseAdditiveFFTSharedCircuit enc hinj hcard
      (additiveEncodingBasisSequence enc hinj hcard) b 0)
    (allFalseMaskSharedCircuit (additiveFFTHighCoefficientMask b d))

/-- The high-zero circuit accepts exactly when every inverse-transform coefficient above `d`
vanishes. -/
theorem inverseAdditiveFFTHighZeroSharedCircuit_eval_encoded_eq_true_iff
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ)
    (values : ℕ → F) :
    (inverseAdditiveFFTHighZeroSharedCircuit enc hinj hcard d).evalOutputs
        (additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ b) => values k)) 0 = true ↔
      ∀ k < 2 ^ b, d < k →
        inverseAdditiveFFT
          (additiveEncodingBasisSequence enc hinj hcard) b 0 values k = 0 := by
  rw [inverseAdditiveFFTHighZeroSharedCircuit, compose_evalOutputs,
    allFalseMaskSharedCircuit_eval]
  change allFalseMaskValue (additiveFFTHighCoefficientMask b d)
      ((inverseAdditiveFFTSharedCircuit enc hinj hcard
        (additiveEncodingBasisSequence enc hinj hcard) b 0).evalOutputs
          (additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ b) => values k))) = true ↔ _
  rw [allFalseMaskValue_eq_true_iff]
  rw [inverseAdditiveFFTSharedCircuit_eval enc hinj hadd hcard]
  constructor
  · intro h k hk hd
    apply (additiveEncoding_all_false_iff_eq_zero enc hinj hadd _).mp
    intro j
    let fk : Fin (2 ^ b) := ⟨k, hk⟩
    have hi := h (finProdFinEquiv (fk, j))
      (by simp [additiveFFTHighCoefficientMask, fk, hd])
    simpa [additiveEncodedFieldBlock, fk] using hi
  · intro h i hi
    let p := finProdFinEquiv.symm i
    have hd : d < p.1.val := by
      simpa [additiveFFTHighCoefficientMask, p] using hi
    have hz := h p.1.val p.1.isLt hd
    have hall :=
      (additiveEncoding_all_false_iff_eq_zero enc hinj hadd _).mpr hz
    simpa [additiveEncodedFieldBlock, p] using hall p.2

/-- The decision circuit has size at most `b · 2^b · (2b)² + (2 · 2^b · b + 1)`: the cost of the
inverse transform plus a linear number of gates for the zero test. -/
theorem inverseAdditiveFFTHighZeroSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ) :
    (inverseAdditiveFFTHighZeroSharedCircuit enc hinj hcard d).size ≤
      b * 2 ^ b * ((b + b) * (b + b)) +
        (2 * ((2 ^ b) * b) + 1) := by
  rw [inverseAdditiveFFTHighZeroSharedCircuit, compose_size]
  exact Nat.add_le_add
    (inverseAdditiveFFTSharedCircuit_size_le enc hinj hcard
      (additiveEncodingBasisSequence enc hinj hcard) b 0)
    (allFalseMaskSharedCircuit_size_le (additiveFFTHighCoefficientMask b d))

end

end
end PCP.BGHSV05
