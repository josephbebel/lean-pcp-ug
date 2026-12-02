import PCP.BGHSV05.AdditiveFFT.ButterflyLayer
import PCP.BGHSV05.AdditiveFFT.InverseFFT

/-!
# Boolean circuit for the inverse additive FFT

This module builds `inverseAdditiveFFTSharedCircuit`, a Boolean circuit following the recursion of
`inverseAdditiveFFT` (`PCP.BGHSV05.AdditiveFFT.InverseFFT`): select the encoded values on the two
affine half-cosets, transform both recursively, and apply one parallel butterfly layer. It computes
the encoded coefficients (`inverseAdditiveFFTSharedCircuit_eval`) and has at most
`i · 2^i · (2b)²` gates at level `i` (`inverseAdditiveFFTSharedCircuit_size_le`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- The bit length at level `i+1` is the sum of the two level-`i` bit lengths. -/
theorem additiveFFTBitLength_succ (b i : ℕ) :
    (2 ^ (i + 1)) * b = ((2 ^ i) * b) + ((2 ^ i) * b) := by
  rw [pow_succ]
  ring

/-- Select the first affine half-coset from a level-`i+1` encoded value block. -/
def additiveFFTLowerInputIndex (b i : ℕ) :
    Fin ((2 ^ i) * b) → Fin ((2 ^ (i + 1)) * b) :=
  fun k => Fin.cast (additiveFFTBitLength_succ b i).symm
    (Fin.castAdd ((2 ^ i) * b) k)

/-- Select the second affine half-coset from a level-`i+1` encoded value block. -/
def additiveFFTUpperInputIndex (b i : ℕ) :
    Fin ((2 ^ i) * b) → Fin ((2 ^ (i + 1)) * b) :=
  fun k => Fin.cast (additiveFFTBitLength_succ b i).symm
    (Fin.natAdd ((2 ^ i) * b) k)

theorem additiveFFTLowerInputIndex_encode
    {F : Type} {b i : ℕ} (enc : F → Fin b → Bool) (values : ℕ → F) :
    (fun k =>
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) => values k)
        (additiveFFTLowerInputIndex b i k)) =
      additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => values k) := by
  funext k
  simp only [additiveEncodedFieldBlock]
  congr 1

theorem additiveFFTUpperInputIndex_encode
    {F : Type} {b i : ℕ} (enc : F → Fin b → Bool) (values : ℕ → F) :
    (fun k =>
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) => values k)
        (additiveFFTUpperInputIndex b i k)) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ i) => values (k + 2 ^ i)) := by
  funext k
  have hb : 0 < b := by
    by_contra h
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos h
    subst b
    exact Fin.elim0 k
  simp only [additiveEncodedFieldBlock]
  congr 1
  · congr 1
    simpa [finProdFinEquiv, additiveFFTUpperInputIndex] using
      (Nat.add_mul_div_right k.val (2 ^ i) hb)
  · apply Fin.ext
    simp [finProdFinEquiv, additiveFFTUpperInputIndex,
      Nat.add_mul_mod_self_right]

/-- The concatenated encodings of the low and high butterfly outputs at level `i` form the encoding
of the level-`(i + 1)` coefficient vector of `inverseAdditiveFFT`; this is its defining recursion
written on encoded blocks. -/
theorem additiveEncodedInverseAdditiveFFT_succ
    {F : Type} [Field F] {b : ℕ} (enc : F → Fin b → Bool)
    (v : ℕ → F) (i : ℕ) (beta : F) (values : ℕ → F) :
    (fun j =>
      Fin.append
        (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) =>
          (inverseAdditiveButterfly
            ((additiveSubspacePolynomial v i).eval beta)
            ((additiveSubspacePolynomial v i).eval (v i))
            (inverseAdditiveFFT v i beta values k)
            (inverseAdditiveFFT v i (beta + v i)
              (fun r => values (r + 2 ^ i)) k)).1))
        (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) =>
          (inverseAdditiveButterfly
            ((additiveSubspacePolynomial v i).eval beta)
            ((additiveSubspacePolynomial v i).eval (v i))
            (inverseAdditiveFFT v i beta values k)
            (inverseAdditiveFFT v i (beta + v i)
              (fun r => values (r + 2 ^ i)) k)).2))
        (Fin.cast (additiveFFTBitLength_succ b i) j)) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) =>
          inverseAdditiveFFT v (i + 1) beta values k) := by
  funext j
  let p := finProdFinEquiv.symm j
  have hj : finProdFinEquiv (p.1, p.2) = j := by
    exact Equiv.apply_symm_apply finProdFinEquiv j
  by_cases hp : p.1.val < 2 ^ i
  · let k0 : Fin (2 ^ i) := ⟨p.1.val, hp⟩
    have hflat : Fin.cast (additiveFFTBitLength_succ b i) j =
        Fin.castAdd ((2 ^ i) * b) (finProdFinEquiv (k0, p.2)) := by
      apply Fin.ext
      simpa [k0] using congrArg Fin.val hj.symm
    rw [hflat, Fin.append_left]
    simp only [additiveEncodedFieldBlock]
    rw [Equiv.symm_apply_apply]
    have hpj : finProdFinEquiv.symm j = p := rfl
    rw [hpj]
    simp only [inverseAdditiveFFT, hp, ↓reduceIte,
      inverseAdditiveButterfly]
    simp [k0]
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
    simp only [additiveEncodedFieldBlock]
    rw [Equiv.symm_apply_apply]
    have hpj : finProdFinEquiv.symm j = p := rfl
    rw [hpj]
    simp only [inverseAdditiveFFT, hp, ↓reduceIte,
      inverseAdditiveButterfly]
    simp [k1]

/-- The recursive shared Boolean realization of `inverseAdditiveFFT`. -/
noncomputable def inverseAdditiveFFTSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    (i : ℕ) → F →
      SharedBinaryEncoderCircuit ((2 ^ i) * b) ((2 ^ i) * b)
  | 0, _ => wireCircuit id
  | i + 1, beta =>
      let lower := compose (wireCircuit (additiveFFTLowerInputIndex b i))
        (inverseAdditiveFFTSharedCircuit enc hinj hcard v i beta)
      let upper := compose (wireCircuit (additiveFFTUpperInputIndex b i))
        (inverseAdditiveFFTSharedCircuit enc hinj hcard v i (beta + v i))
      let children := parallel lower upper
      let layer := additiveButterflyLayerSharedCircuit
        (n := 2 ^ i) enc hinj hcard
        ((additiveSubspacePolynomial v i).eval beta)
        ((additiveSubspacePolynomial v i).eval (v i))
      castOutputs (additiveFFTBitLength_succ b i).symm
        (compose children layer)

/-- On the encoded values, the circuit outputs the encoding of every coefficient of
`inverseAdditiveFFT v i beta values`, provided `enc` turns addition into XOR. -/
theorem inverseAdditiveFFTSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ (i : ℕ) (beta : F) (values : ℕ → F),
      (inverseAdditiveFFTSharedCircuit enc hinj hcard v i beta).evalOutputs
          (additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ i) => values k)) =
        additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ i) =>
            inverseAdditiveFFT v i beta values k) := by
  intro i
  induction i with
  | zero =>
      intro beta values
      rw [inverseAdditiveFFTSharedCircuit, wireCircuit_evalOutputs]
      funext j
      simp [additiveEncodedFieldBlock, inverseAdditiveFFT,
        finProdFinEquiv]
  | succ i ih =>
      intro beta values
      rw [inverseAdditiveFFTSharedCircuit, castOutputs_evalOutputs,
        compose_evalOutputs, parallel_evalOutputs]
      simp only [compose_evalOutputs, wireCircuit_evalOutputs]
      rw [additiveFFTLowerInputIndex_encode enc values,
        additiveFFTUpperInputIndex_encode enc values,
        ih beta values,
        ih (beta + v i) (fun k => values (k + 2 ^ i))]
      rw [additiveButterflyLayerSharedCircuit_eval_encode_blocks
        enc hinj hadd hcard]
      exact additiveEncodedInverseAdditiveFFT_succ enc v i beta values

theorem inverseAdditiveFFTSharedCircuit_size_succ
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F)
    (i : ℕ) (beta : F) :
    (inverseAdditiveFFTSharedCircuit enc hinj hcard v (i + 1) beta).size =
      (inverseAdditiveFFTSharedCircuit enc hinj hcard v i beta).size +
        (inverseAdditiveFFTSharedCircuit
          enc hinj hcard v i (beta + v i)).size +
        (additiveButterflyLayerSharedCircuit
          (n := 2 ^ i) enc hinj hcard
          ((additiveSubspacePolynomial v i).eval beta)
          ((additiveSubspacePolynomial v i).eval (v i))).size := by
  simp only [inverseAdditiveFFTSharedCircuit, castOutputs_size,
    compose_size, parallel_size, wireCircuit_size, Nat.zero_add]

/-- The elementary arithmetic closing the recursive gate-count estimate. -/
theorem additiveFFTSizeRecurrenceBound (i B : ℕ) :
    i * (2 ^ i) * B + i * (2 ^ i) * B + (2 ^ i) * B ≤
      (i + 1) * (2 ^ (i + 1)) * B := by
  calc
    _ = (2 * i + 1) * ((2 ^ i) * B) := by ring
    _ ≤ (2 * i + 2) * ((2 ^ i) * B) := by
      exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [pow_succ]; ring

/-- At level `i`, the recursive inverse transform uses at most `i * 2^i * (2b)^2` shared
gates. -/
theorem inverseAdditiveFFTSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ (i : ℕ) (beta : F),
      (inverseAdditiveFFTSharedCircuit enc hinj hcard v i beta).size ≤
        i * (2 ^ i) * ((b + b) * (b + b)) := by
  intro i
  induction i with
  | zero =>
      intro beta
      simp [inverseAdditiveFFTSharedCircuit, wireCircuit_size]
  | succ i ih =>
      intro beta
      rw [inverseAdditiveFFTSharedCircuit_size_succ]
      calc
        _ ≤ i * (2 ^ i) * ((b + b) * (b + b)) +
              i * (2 ^ i) * ((b + b) * (b + b)) +
              (2 ^ i) * ((b + b) * (b + b)) := by
            exact Nat.add_le_add
              (Nat.add_le_add (ih beta) (ih (beta + v i)))
              (additiveButterflyLayerSharedCircuit_size_le
                enc hinj hcard
                ((additiveSubspacePolynomial v i).eval beta)
                ((additiveSubspacePolynomial v i).eval (v i)))
        _ ≤ _ := additiveFFTSizeRecurrenceBound i ((b + b) * (b + b))

end

end
end PCP.BGHSV05
