import PCP.BGHSV05.AdditiveFFT.FieldMul
import PCP.BGHSV05.FieldCircuit.Polynomial

/-!
# Quasi-linear field multiplication and polynomial evaluation circuits

This file is part of the circuit-size argument for Theorem 2.6 of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time* (the verifier data of
`exists_theorem26_basicVerifierData`). The polynomial evaluator `mvPolynomialSharedCircuit` of
`PCP.BGHSV05.FieldCircuit.Polynomial` multiplies with the schoolbook circuit
`fieldMulSharedCircuit` (size `f² + f³` for `f`-bit field elements), which is too large for the
polylogarithmic factor of `decisionBudget` as `f` grows (see §5 of the module docstring of
`PCP.BGHSV05.FieldCircuit.ArithmeticDecision`). `PCP.BGHSV05.AdditiveFFT.FieldMul` provides
`quasiLinearFieldMulCoreCircuit`, a quasi-linear multiplier for `GaloisField 2 f` presented by a
sparse modulus `p` (at most `s` nonzero coefficients) with root `θ`. This file builds on it:

* `rsBaseAddSharedCircuit`: field addition in `O(f)` gates;
* `packInputBridgeCircuit`: a gate-free circuit converting an `f`-bit basis encoding into the
  packed `(2 ^ k) * k`-bit operand format of `quasiLinearFieldMulCoreCircuit`;
* `quasiLinearFieldMulSharedCircuit` and `rsBaseSyndromeConstMulSharedCircuit`: multiplication of
  two variables, and of a variable by a constant, on `f`-bit encodings;
* `fieldProductListSharedCircuitQL` through `mvPolynomialSharedCircuitQL`: the polynomial
  evaluator of `PCP.BGHSV05.FieldCircuit.Polynomial` rebuilt with these primitives (the suffix `QL`
  stands for quasi-linear), with explicit size bounds.

## Evaluation hypotheses

1. **Enough evaluation points.** `quasiLinearFieldMulCoreCircuit_eval` assumes
   `h2fk : 2 * f ≤ 2 ^ k + 1`, so that the product of two polynomials of degree `< f` is recovered
   exactly from its values.
2. **Monomial coefficients.** The core circuit converts from the novel polynomial basis back to
   monomial coefficients (`novelToMonomialSharedCircuit`) before reducing, so
   `quasiLinearFieldMulCoreCircuit_eval` is stated in terms of monomial coefficients throughout.
3. **Power basis.** `quasiLinearFieldMulSharedCircuit_eval` takes
   `hbasis : ∀ i, basis i = θ ^ (i : ℕ)`. The reduction circuit computes in the power basis of
   `θ`, so the statement is false for an arbitrary `basis`. The hypothesis is satisfiable: when `θ`
   has a degree-`f` minimal polynomial over `ZMod 2`, the powers `1, θ, …, θ^(f-1)` form a basis.
   Every later `_eval` theorem (`fieldProductListSharedCircuitQL_eval` through
   `mvPolynomialSharedCircuitQL_eval`) assumes `hbasis` as well.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

variable {f k : ℕ} (hf : f ≠ 0) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)

/-- The size bound of `quasiLinearFieldMulCoreCircuit` (`quasiLinearFieldMulCoreCircuit_size_le`)
as a function of `k` and the sparsity `s` of the modulus. It is a named definition so that the size
bounds of this file treat it as a single term. -/
def qlMulBound (k s : ℕ) : ℕ :=
  2 * ((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + k * (2 ^ k) * ((k + k) * (k + k))) +
    (2 ^ k * (k * k + k * (k * k))) +
    k * (2 ^ k) * ((k + k) * (k + k)) +
    (2 ^ k * (k + 1) ^ 2) * (k * (k + k)) +
    (2 ^ k) * (s + 1) * 2

/-! ### An `O(f)` addition, so that summing `≤ 64` products stays quasi-linear overall

`PCP.BGHSV05.fieldAddConstMulSharedCircuit` folds a fixed-coefficient update through the generic
linear-map circuit `xorHomSharedCircuit`, at cost `O(f²)`; using it here would undo the gain from
the quasi-linear multiplication. Field addition is coordinatewise `XOR` on the basis-bit encoding
(`fieldBasisBitsEquiv_add`), so a direct per-bit `xorGateSharedCircuit` layer suffices and costs
only `O(f)`. -/

/-- Select the `j`-th bit of each of the two `f`-bit halves of a `f + f`-wide input. -/
def rsBaseAddSelector (f : ℕ) (j : Fin f) : Fin 2 → Fin (f + f) :=
  ![Fin.castAdd f j, Fin.natAdd f j]

/-- Coordinatewise `XOR` of two `f`-bit blocks, built directly from `f` copies of the primitive
XOR gate: `O(f)` gates, rather than the `O(f²)` of the generic linear-map circuit. -/
noncomputable def rsBaseAddSharedCircuit (f : ℕ) : SharedBinaryEncoderCircuit (f + f) f :=
  castOutputs (Nat.one_mul f)
    (parallelFixedOutput (fun j : Fin f =>
      compose (wireCircuit (rsBaseAddSelector f j)) xorGateSharedCircuit))

theorem rsBaseAddSharedCircuit_eval (f : ℕ) (x : Fin (f + f) → Bool) :
    (rsBaseAddSharedCircuit f).evalOutputs x =
      fun j => x (Fin.castAdd f j) ^^ x (Fin.natAdd f j) := by
  funext j
  rw [rsBaseAddSharedCircuit, castOutputs_evalOutputs]
  dsimp only
  have hidx : Fin.cast (Nat.one_mul f).symm j = parallelFixedOutputIndex j (0 : Fin 1) := by
    apply Fin.ext
    simp [parallelFixedOutputIndex]
  rw [hidx, parallelFixedOutput_evalOutputs_apply, compose_evalOutputs,
    xorGateSharedCircuit_eval, wireCircuit_evalOutputs]
  simp [rsBaseAddSelector]

theorem rsBaseAddSharedCircuit_size_le (f : ℕ) : (rsBaseAddSharedCircuit f).size ≤ f := by
  rw [rsBaseAddSharedCircuit, castOutputs_size]
  have h := parallelFixedOutput_size_le
    (fun j : Fin f => compose (wireCircuit (rsBaseAddSelector f j)) xorGateSharedCircuit) 1
    (fun j => by rw [compose_size, wireCircuit_size, xorGateSharedCircuit_size])
  simpa using h

/-- `rsBaseAddSharedCircuit` computes field addition on the basis-bit encoding: an immediate
corollary of `fieldBasisBitsEquiv_add`. -/
theorem rsBaseAddSharedCircuit_eval_field {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {ff : ℕ} (basis : Module.Basis (Fin ff) (ZMod 2) F) (x z : F) :
    (rsBaseAddSharedCircuit ff).evalOutputs
        (Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis z)) =
      fieldBasisBitsEquiv basis (x + z) := by
  rw [rsBaseAddSharedCircuit_eval]
  funext j
  rw [fieldBasisBitsEquiv_add]
  congr 1
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j
/-! ## Packing an `f`-bit word into the operand format of `quasiLinearFieldMulCoreCircuit`

The target format is a `(2 ^ k) * k`-bit vector of small-field coefficients. Every gate of the
packing circuit is a wire or a constant, so it costs `0` shared gates. -/

/-- Bit `(n, j)` of the packed operand is input bit `n` when the small field's own encoding of `1`
has a `true` at coordinate `j` (and `n < f` is a low-order coefficient); it is the constant `false`
otherwise. This is the `packOperand`/`additiveEncodedFieldBlock` shape of
`PCP.BGHSV05.AdditiveFFT.FieldMul`, built as a circuit instead of a function. -/
noncomputable def packInputBridgeCircuit (f k : ℕ) (hk : k ≠ 0) :
    SharedBinaryEncoderCircuit f ((2 ^ k) * k) :=
  compose
    (parallelFixedOutput (fun q : Fin ((2 ^ k) * k) =>
      let n := (finProdFinEquiv.symm q).1
      let j := (finProdFinEquiv.symm q).2
      if h : (n : ℕ) < f ∧ fieldBasisBitsEquiv (galoisFieldBasis k hk) 1 j = true then
        wireCircuit (fun _ : Fin 1 => (⟨(n : ℕ), h.1⟩ : Fin f))
      else
        constFalseSharedCircuit f))
    (wireCircuit (fun q : Fin ((2 ^ k) * k) => parallelFixedOutputIndex q (0 : Fin 1)))

theorem packInputBridgeCircuit_size_le (f k : ℕ) (hk : k ≠ 0) :
    (packInputBridgeCircuit f k hk).size = 0 := by
  rw [packInputBridgeCircuit, compose_size, wireCircuit_size, Nat.add_zero]
  have hle := parallelFixedOutput_size_le
    (fun q : Fin ((2 ^ k) * k) =>
      let n := (finProdFinEquiv.symm q).1
      let j := (finProdFinEquiv.symm q).2
      if h : (n : ℕ) < f ∧ fieldBasisBitsEquiv (galoisFieldBasis k hk) 1 j = true then
        wireCircuit (fun _ : Fin 1 => (⟨(n : ℕ), h.1⟩ : Fin f))
      else
        constFalseSharedCircuit f)
    0 (by
      intro q
      dsimp only
      split
      · exact le_of_eq (wireCircuit_size _)
      · exact le_of_eq (constFalseSharedCircuit_size f))
  omega

/-- The small-field coefficient sequence packed by `packInputBridgeCircuit`: bit `n` of `w`
(for `n < f`) reinterpreted as the small field's `0`/`1`, zero-padded above `f`. -/
noncomputable def packInputBridgeCoeff {f k : ℕ} (w : Fin f → Bool) (n : ℕ) : GaloisField 2 k :=
  if h : n < f then (if w ⟨n, h⟩ then 1 else 0) else 0

theorem packInputBridgeCoeff_eq_zero_or_one {f k : ℕ} (w : Fin f → Bool) (n : ℕ) :
    packInputBridgeCoeff (k := k) w n = 0 ∨ packInputBridgeCoeff (k := k) w n = 1 := by
  unfold packInputBridgeCoeff
  split_ifs <;> simp

theorem packInputBridgeCoeff_eq_zero_of_le {f k : ℕ} (w : Fin f → Bool) (n : ℕ) (hn : f ≤ n) :
    packInputBridgeCoeff (k := k) w n = 0 := by
  unfold packInputBridgeCoeff
  rw [dite_eq_right (by omega)]

/-- `packInputBridgeCircuit` emits the packed small-field-coefficient format: bit `(n, j)` of its
output is coordinate `j` of the small field's basis-bit encoding of `packInputBridgeCoeff w n`. -/
theorem packInputBridgeCircuit_eval (f k : ℕ) (hk : k ≠ 0) (w : Fin f → Bool) :
    (packInputBridgeCircuit f k hk).evalOutputs w =
      additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
        (fun n : Fin (2 ^ k) => packInputBridgeCoeff w (n : ℕ)) := by
  funext q
  rw [packInputBridgeCircuit, compose_evalOutputs, wireCircuit_evalOutputs]
  dsimp only
  rw [parallelFixedOutput_evalOutputs_apply]
  show (if h : ((finProdFinEquiv.symm q).1 : ℕ) < f ∧
        fieldBasisBitsEquiv (galoisFieldBasis k hk) 1 (finProdFinEquiv.symm q).2 = true then
      wireCircuit (fun _ : Fin 1 => (⟨((finProdFinEquiv.symm q).1 : ℕ), h.1⟩ : Fin f))
    else constFalseSharedCircuit f).evalOutputs w 0 =
      additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
        (fun n : Fin (2 ^ k) => packInputBridgeCoeff w (n : ℕ)) q
  rw [additiveEncodedFieldBlock]
  set n := (finProdFinEquiv.symm q).1 with hndef
  set j := (finProdFinEquiv.symm q).2 with hjdef
  unfold packInputBridgeCoeff
  show _ = fieldBasisBitsEquiv (galoisFieldBasis k hk)
    (if h : (n : ℕ) < f then if w ⟨(n : ℕ), h⟩ = true then 1 else 0 else 0) j
  by_cases hcase : (n : ℕ) < f ∧
      fieldBasisBitsEquiv (galoisFieldBasis k hk) 1 j = true
  · rw [dite_eq_left hcase, wireCircuit_evalOutputs, dite_eq_left hcase.1]
    by_cases hw : w ⟨(n : ℕ), hcase.1⟩
    · simp [hw, hcase.2]
    · simp only [hw]
      simp [fieldBasisBitsEquiv_zero]
  · rw [dite_eq_right hcase, constFalseSharedCircuit_eval]
    by_cases hn : (n : ℕ) < f
    · rw [dite_eq_left hn]
      have hb : fieldBasisBitsEquiv (galoisFieldBasis k hk) 1 j = false := by
        by_contra hb
        exact hcase ⟨hn, Bool.eq_true_of_not_eq_false (by simpa using hb)⟩
      by_cases hw : w ⟨(n : ℕ), hn⟩
      · simp [hw, hb]
      · simp [hw, fieldBasisBitsEquiv_zero]
    · rw [dite_eq_right hn, fieldBasisBitsEquiv_zero]

/-! ## The quasi-linear multiplication circuit -/

/-- Quasi-linear multiplication on `f`-bit basis encodings, with the same `(f + f) → f` interface
as `fieldMulSharedCircuit`: both operand halves are packed by `packInputBridgeCircuit` and fed to
`quasiLinearFieldMulCoreCircuit`. It computes `x * y` when the basis is the power basis of `θ`
(`quasiLinearFieldMulSharedCircuit_eval`). -/
noncomputable def quasiLinearFieldMulSharedCircuit :
    SharedBinaryEncoderCircuit (f + f) f :=
  compose
    (parallel
      (compose (wireCircuit (Fin.castAdd f)) (packInputBridgeCircuit f k hk))
      (compose (wireCircuit (Fin.natAdd f)) (packInputBridgeCircuit f k hk)))
    (quasiLinearFieldMulCoreCircuit f k hf hk hfk θ p hpdeg hproot s hsparse)

/-- Size bound: the input packing is free (`packInputBridgeCircuit_size_le`), so the multiplier
costs at most `qlMulBound k s`, the bound of `quasiLinearFieldMulCoreCircuit`. -/
theorem quasiLinearFieldMulSharedCircuit_size_le :
    (quasiLinearFieldMulSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse).size ≤
      qlMulBound k s := by
  have hcore := quasiLinearFieldMulCoreCircuit_size_le f k hf hk hfk θ p hpdeg hproot s
    hsparse
  have hb := packInputBridgeCircuit_size_le f k hk
  rw [quasiLinearFieldMulSharedCircuit, compose_size, parallel_size, compose_size, compose_size,
    wireCircuit_size, wireCircuit_size]
  show _ ≤ qlMulBound k s
  rw [qlMulBound]
  omega



open Classical in
/-- Evaluating `zmod2PolyOfSmallFieldBits coeff bound` at `θ'` gives the sum of `θ' ^ n` over those
`n < bound` with `coeff n = 1`. -/
theorem aeval_zmod2PolyOfSmallFieldBits {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {k' : ℕ} (coeff : ℕ → GaloisField 2 k') (bound : ℕ) (θ' : F) :
    Polynomial.aeval θ' (zmod2PolyOfSmallFieldBits coeff bound) =
      ∑ n ∈ Finset.range bound, (if coeff n = 1 then (1 : F) else 0) * θ' ^ n := by
  classical
  rw [zmod2PolyOfSmallFieldBits, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  split_ifs <;> simp

/-- Decoding is injective: if a `0`/`1` combination of the basis vectors with pattern `w` equals
`z`, then `w` is the basis encoding of `z`. -/
theorem fieldBasisBitsEquiv_eq_of_sum_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] {f' : ℕ}
    (basis : Module.Basis (Fin f') (ZMod 2) F) (w : Fin f' → Bool) (z : F)
    (h : (∑ i : Fin f', if w i then basis i else 0) = z) :
    fieldBasisBitsEquiv basis z = w := by
  have hw : w = fieldBasisBitsEquiv basis ((fieldBasisBitsEquiv basis).symm w) :=
    (Equiv.apply_symm_apply _ w).symm
  rw [hw] at h
  rw [← field_eq_sum_basis_bits basis ((fieldBasisBitsEquiv basis).symm w)] at h
  rw [← h]
  exact Equiv.apply_symm_apply _ _

open Classical in
/-- The packed coefficients, read back through the reduction circuit's `θ`-evaluation, reconstruct
the original field element exactly *when `basis` is the power basis of `θ`* (`hbasis`, item 3 of
the module docstring). This fails for an arbitrary `basis`. -/
theorem aeval_zmod2PolyOfSmallFieldBits_packInputBridgeCoeff
    (h2fk : 2 * f ≤ 2 ^ k + 1)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) (z : GaloisField 2 f) :
    Polynomial.aeval θ
        (zmod2PolyOfSmallFieldBits
          (fun n => packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis z) n) (2 ^ k)) =
      z := by
  rw [aeval_zmod2PolyOfSmallFieldBits]
  have hsub : Finset.range f ⊆ Finset.range (2 ^ k) :=
    Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
  rw [← Finset.sum_subset hsub (fun n _ hnf => by
    have hn : f ≤ n := by simpa [Finset.mem_range, not_lt] using hnf
    rw [packInputBridgeCoeff_eq_zero_of_le _ n hn]
    simp)]
  rw [← Fin.sum_univ_eq_sum_range
    (fun n => (if packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis z) n = 1 then
        (1 : GaloisField 2 f) else 0) * θ ^ n) f]
  have hterm : ∀ i : Fin f,
      (if packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis z) (i : ℕ) = 1 then
          (1 : GaloisField 2 f) else 0) * θ ^ (i : ℕ) =
        if fieldBasisBitsEquiv basis z i then basis i else 0 := by
    intro i
    unfold packInputBridgeCoeff
    rw [dite_eq_left i.isLt]
    have hi : (⟨(i : ℕ), i.isLt⟩ : Fin f) = i := rfl
    rw [hi, hbasis i]
    by_cases hbit : fieldBasisBitsEquiv basis z i
    · simp [hbit]
    · simp [hbit]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  exact (field_eq_sum_basis_bits basis z).symm

/-- Correctness of the quasi-linear multiplier: it computes `x * y` on the basis-bit encoding,
provided `basis` is the power basis of `θ` (`hbasis`). The reduction circuit computes in that
power basis, so the statement is false for an unrelated `basis` (item 3 of the module docstring);
the other hypotheses are those of `quasiLinearFieldMulCoreCircuit_eval`. -/
theorem quasiLinearFieldMulSharedCircuit_eval
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) (x y : GaloisField 2 f) :
    (quasiLinearFieldMulSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse).evalOutputs
        (Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis y)) =
      fieldBasisBitsEquiv basis (x * y) := by
  classical
  have hw0 :
      (fun i : Fin f =>
          Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis y)
            (Fin.castAdd f i)) =
        fieldBasisBitsEquiv basis x := by
    funext i; exact Fin.append_left _ _ i
  have hw1 :
      (fun i : Fin f =>
          Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis y)
            (Fin.natAdd f i)) =
        fieldBasisBitsEquiv basis y := by
    funext i; exact Fin.append_right _ _ i
  rw [quasiLinearFieldMulSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
    compose_evalOutputs, compose_evalOutputs, wireCircuit_evalOutputs, wireCircuit_evalOutputs,
    hw0, hw1, packInputBridgeCircuit_eval, packInputBridgeCircuit_eval]
  have hcore := quasiLinearFieldMulCoreCircuit_eval f k hf hk hfk θ p hpdeg hproot s hsparse
    (fun n => packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis x) n)
    (fun n => packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis y) n)
    (fun n => packInputBridgeCoeff_eq_zero_or_one (k := k) (fieldBasisBitsEquiv basis x) n)
    (fun n => packInputBridgeCoeff_eq_zero_or_one (k := k) (fieldBasisBitsEquiv basis y) n)
    (fun n hn => packInputBridgeCoeff_eq_zero_of_le (k := k) (fieldBasisBitsEquiv basis x) n hn)
    (fun n hn => packInputBridgeCoeff_eq_zero_of_le (k := k) (fieldBasisBitsEquiv basis y) n hn)
  have hx :
      Polynomial.aeval θ
          (zmod2PolyOfSmallFieldBits
            (fun n => packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis x) n) (2 ^ k)) =
        x :=
    aeval_zmod2PolyOfSmallFieldBits_packInputBridgeCoeff (h2fk := hfk) (basis := basis)
      (hbasis := hbasis) (z := x)
  have hy :
      Polynomial.aeval θ
          (zmod2PolyOfSmallFieldBits
            (fun n => packInputBridgeCoeff (k := k) (fieldBasisBitsEquiv basis y) n) (2 ^ k)) =
        y :=
    aeval_zmod2PolyOfSmallFieldBits_packInputBridgeCoeff (h2fk := hfk) (basis := basis)
      (hbasis := hbasis) (z := y)
  rw [hx, hy] at hcore
  symm
  apply fieldBasisBitsEquiv_eq_of_sum_eq basis _ (x * y)
  rw [hcore, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hbasis i]
  by_cases hbit :
      (quasiLinearFieldMulCoreCircuit f k hf hk hfk θ p hpdeg hproot s hsparse).evalOutputs
          (Fin.append
            (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
              (fun n : Fin (2 ^ k) => packInputBridgeCoeff (fieldBasisBitsEquiv basis x) (n : ℕ)))
            (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
              (fun n : Fin (2 ^ k) => packInputBridgeCoeff (fieldBasisBitsEquiv basis y) (n : ℕ))))
          i = true
  · rw [evalOutputs_apply] at hbit
    simp [hbit]
  · rw [evalOutputs_apply] at hbit
    simp [hbit]

/-- Multiplication of a *variable* field element (in its `f`-bit basis encoding) by a *known*
constant `c`: `quasiLinearFieldMulSharedCircuit` with the first operand wired to the encoding of
`c`. -/
noncomputable def rsBaseSyndromeConstMulSharedCircuit (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (c : GaloisField 2 f) :
    SharedBinaryEncoderCircuit f f :=
  compose
    (parallel (fieldConstantSharedCircuit basis f c) (wireCircuit id))
    (quasiLinearFieldMulSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse)

theorem rsBaseSyndromeConstMulSharedCircuit_eval (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) (c x : GaloisField 2 f) :
    (rsBaseSyndromeConstMulSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c).evalOutputs
        (fieldBasisBitsEquiv basis x) =
      fieldBasisBitsEquiv basis (c * x) := by
  rw [rsBaseSyndromeConstMulSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
    fieldConstantSharedCircuit_eval, wireCircuit_evalOutputs]
  exact quasiLinearFieldMulSharedCircuit_eval hf hk hfk θ p hpdeg hproot s hsparse basis
    hbasis c x

theorem rsBaseSyndromeConstMulSharedCircuit_size_le (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (c : GaloisField 2 f) :
    (rsBaseSyndromeConstMulSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c).size ≤
      f + qlMulBound k s := by
  rw [rsBaseSyndromeConstMulSharedCircuit, compose_size, parallel_size, wireCircuit_size,
    Nat.add_zero]
  exact Nat.add_le_add (fieldConstantSharedCircuit_size_le basis f c)
    (quasiLinearFieldMulSharedCircuit_size_le hf hk hfk θ p hpdeg hproot s hsparse)

/-! ## Polynomial evaluation with quasi-linear multiplication

Every definition below follows the corresponding one of `PCP.BGHSV05.FieldCircuit.Polynomial`,
with `quasiLinearFieldMulSharedCircuit` (and its constant-multiply specialization) in place of
`fieldMulSharedCircuit` and the dense constant-multiply update, and with the `O(f)` adder
`rsBaseAddSharedCircuit` for the summation steps. -/

/-- Multiply the encoded variables in a list via the quasi-linear multiplier, empty product
encoded as `1`. -/
noncomputable def fieldProductListSharedCircuitQL {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) :
    List (Fin arity) → SharedBinaryEncoderCircuit (arity * f) f
  | [] => fieldConstantSharedCircuit basis (arity * f) 1
  | i :: rest =>
      compose
        (parallel (fieldVariableWireCircuit arity f i)
          (fieldProductListSharedCircuitQL basis rest))
        (quasiLinearFieldMulSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse)

theorem fieldProductListSharedCircuitQL_eval {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (factors : List (Fin arity)) (x : Fin arity → GaloisField 2 f) :
    (fieldProductListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
        factors).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis ((factors.map x).prod) := by
  induction factors with
  | nil =>
      rw [fieldProductListSharedCircuitQL]
      simpa using fieldConstantSharedCircuit_eval basis (arity * f) 1
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2)
  | cons i rest ih =>
      rw [fieldProductListSharedCircuitQL, compose_evalOutputs, parallel_evalOutputs,
        fieldVariableWireCircuit_eval arity basis i x, ih,
        quasiLinearFieldMulSharedCircuit_eval hf hk hfk θ p hpdeg hproot s hsparse basis
          hbasis]
      rfl

theorem fieldProductListSharedCircuitQL_size_le {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (factors : List (Fin arity)) :
    (fieldProductListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
        factors).size ≤
      f + factors.length * qlMulBound k s := by
  induction factors with
  | nil =>
      rw [fieldProductListSharedCircuitQL]
      simpa using fieldConstantSharedCircuit_size_le basis (arity * f) 1
  | cons i rest ih =>
      rw [fieldProductListSharedCircuitQL, compose_size, parallel_size,
        fieldVariableWireCircuit, wireCircuit_size]
      have hmul := quasiLinearFieldMulSharedCircuit_size_le hf hk hfk θ p hpdeg hproot s
        hsparse
      have hlen : ((i :: rest).length : ℕ) = rest.length + 1 := rfl
      calc
        0 + (fieldProductListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
              rest).size +
            (quasiLinearFieldMulSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse).size ≤
            (f + rest.length * qlMulBound k s) + qlMulBound k s := by omega
        _ = f + (i :: rest).length * qlMulBound k s := by rw [hlen]; ring

/-- One monomial term `c * ∏ i ∈ d.support, x i ^ d i`, computed with the quasi-linear multiplier
both for the product of the variables and for the multiplication by the coefficient `c` (via
`rsBaseSyndromeConstMulSharedCircuit`), so the cost is `Õ(f)` rather than the `f * (f + f)` of the
dense linear map `fieldAddConstMulSharedCircuit`. -/
noncomputable def fieldMonomialTermSharedCircuitQL {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (d : Fin arity →₀ ℕ) (c : GaloisField 2 f) :
    SharedBinaryEncoderCircuit (arity * f) f :=
  compose
    (fieldProductListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
      (monomialVariableList d))
    (rsBaseSyndromeConstMulSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c)

theorem fieldMonomialTermSharedCircuitQL_eval {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (d : Fin arity →₀ ℕ) (c : GaloisField 2 f) (x : Fin arity → GaloisField 2 f) :
    (fieldMonomialTermSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis d
        c).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (c * ∏ i ∈ d.support, x i ^ d i) := by
  rw [fieldMonomialTermSharedCircuitQL, compose_evalOutputs,
    fieldProductListSharedCircuitQL_eval hf hk hfk θ p hpdeg hproot s hsparse basis hbasis,
    rsBaseSyndromeConstMulSharedCircuit_eval hf k hk hfk θ p hpdeg hproot s hsparse basis
      hbasis]
  rw [monomialVariableList_prod]

theorem fieldMonomialTermSharedCircuitQL_size_le {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (d : Fin arity →₀ ℕ) (c : GaloisField 2 f) :
    (fieldMonomialTermSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis d
        c).size ≤
      (f + (monomialVariableList d).length * qlMulBound k s) + (f + qlMulBound k s) := by
  rw [fieldMonomialTermSharedCircuitQL, compose_size]
  have hprod := fieldProductListSharedCircuitQL_size_le hf hk hfk θ p hpdeg hproot s hsparse
    basis (monomialVariableList d)
  have hmul := rsBaseSyndromeConstMulSharedCircuit_size_le hf k hk hfk θ p hpdeg hproot s
    hsparse basis c
  omega

/-- Sum a list of `(exponent vector, coefficient)` monomial terms, each computed by
`fieldMonomialTermSharedCircuitQL`, with the `O(f)` adder; the empty sum is encoded as `0`. -/
noncomputable def fieldTermSumListSharedCircuitQL {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) :
    List ((Fin arity →₀ ℕ) × GaloisField 2 f) →
      SharedBinaryEncoderCircuit (arity * f) f
  | [] => fieldConstantSharedCircuit basis (arity * f) 0
  | dc :: rest =>
      compose
        (parallel
          (fieldMonomialTermSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
            dc.1 dc.2)
          (fieldTermSumListSharedCircuitQL basis rest))
        (rsBaseAddSharedCircuit f)

theorem fieldTermSumListSharedCircuitQL_eval {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (terms : List ((Fin arity →₀ ℕ) × GaloisField 2 f)) (x : Fin arity → GaloisField 2 f) :
    (fieldTermSumListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
        terms).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis
        (terms.map (fun dc =>
          dc.2 * ∏ i ∈ dc.1.support, x i ^ dc.1 i)).sum := by
  induction terms with
  | nil =>
      rw [fieldTermSumListSharedCircuitQL]
      simpa using fieldConstantSharedCircuit_eval basis (arity * f) 0
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2)
  | cons dc rest ih =>
      rw [fieldTermSumListSharedCircuitQL, compose_evalOutputs, parallel_evalOutputs,
        fieldMonomialTermSharedCircuitQL_eval hf hk hfk θ p hpdeg hproot s hsparse basis
          hbasis, ih, rsBaseAddSharedCircuit_eval_field]
      simp

/-- Gate bound for one monomial term computed by `fieldMonomialTermSharedCircuitQL`: the
variable-list product (`f + len * qlMulBound k s`) plus the constant multiplication by the
coefficient (`f + qlMulBound k s`). -/
def fieldMonomialTermCircuitCostQL {arity : ℕ}
    (f k s : ℕ) (d : Fin arity →₀ ℕ) : ℕ :=
  (f + (monomialVariableList d).length * qlMulBound k s) + (f + qlMulBound k s)

/-- Gate bound for `fieldTermSumListSharedCircuitQL`: `f` for the empty sum, and for each term its
`fieldMonomialTermCircuitCostQL` plus `f` for the addition (`rsBaseAddSharedCircuit`). -/
def fieldTermSumListCircuitCostQL {arity : ℕ} (f k s : ℕ) :
    List ((Fin arity →₀ ℕ) × GaloisField 2 f) → ℕ
  | [] => f
  | dc :: rest =>
      fieldMonomialTermCircuitCostQL f k s dc.1 +
        fieldTermSumListCircuitCostQL f k s rest + f

theorem fieldTermSumListSharedCircuitQL_size_le {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (terms : List ((Fin arity →₀ ℕ) × GaloisField 2 f)) :
    (fieldTermSumListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
        terms).size ≤
      fieldTermSumListCircuitCostQL f k s terms := by
  induction terms with
  | nil =>
      rw [fieldTermSumListSharedCircuitQL, fieldTermSumListCircuitCostQL]
      exact fieldConstantSharedCircuit_size_le basis (arity * f) 0
  | cons dc rest ih =>
      rw [fieldTermSumListSharedCircuitQL, fieldTermSumListCircuitCostQL,
        compose_size, parallel_size]
      have hterm := fieldMonomialTermSharedCircuitQL_size_le hf hk hfk θ p hpdeg hproot s
        hsparse basis dc.1 dc.2
      have hadd := rsBaseAddSharedCircuit_size_le f
      exact Nat.add_le_add (Nat.add_le_add hterm ih) hadd

/-- A uniform gate bound for one monomial of total degree at most `D`, including the addition
that folds it into the sum. It is `Õ(f)` when `k = Θ(log f)` and `s` is polylogarithmic in `f`. -/
def fieldPolynomialTermCostBoundQL (f k s D : ℕ) : ℕ :=
  (f + D * qlMulBound k s) + (f + qlMulBound k s) + f

theorem fieldTermSumListCircuitCostQL_le_of_degree {arity : ℕ} (f k s D : ℕ)
    (terms : List ((Fin arity →₀ ℕ) × GaloisField 2 f))
    (hdeg : ∀ dc ∈ terms, (monomialVariableList dc.1).length ≤ D) :
    fieldTermSumListCircuitCostQL f k s terms ≤
      f + terms.length * fieldPolynomialTermCostBoundQL f k s D := by
  induction terms with
  | nil => simp [fieldTermSumListCircuitCostQL]
  | cons dc rest ih =>
      rw [fieldTermSumListCircuitCostQL, List.length_cons]
      have hdc := hdeg dc (by simp)
      have hrest : ∀ x ∈ rest, (monomialVariableList x.1).length ≤ D := by
        intro x hx
        exact hdeg x (by simp [hx])
      have hih := ih hrest
      have hterm :
          fieldMonomialTermCircuitCostQL f k s dc.1 + f ≤
            fieldPolynomialTermCostBoundQL f k s D := by
        unfold fieldMonomialTermCircuitCostQL fieldPolynomialTermCostBoundQL
        have hmul := Nat.mul_le_mul_right (qlMulBound k s) hdc
        omega
      calc
        fieldMonomialTermCircuitCostQL f k s dc.1 + fieldTermSumListCircuitCostQL f k s rest +
            f ≤
            fieldPolynomialTermCostBoundQL f k s D +
              (f + rest.length * fieldPolynomialTermCostBoundQL f k s D) := by omega
        _ = f + (rest.length + 1) * fieldPolynomialTermCostBoundQL f k s D := by ring

theorem fieldTermSumListCircuitCostQL_mvPolynomial_le {arity D : ℕ}
    (poly : MvPolynomial (Fin arity) (GaloisField 2 f)) (hD : poly.totalDegree ≤ D) :
    fieldTermSumListCircuitCostQL f k s (mvPolynomialTermList poly) ≤
      f + (D + 1) ^ arity * fieldPolynomialTermCostBoundQL f k s D := by
  have hcost := fieldTermSumListCircuitCostQL_le_of_degree f k s D
    (mvPolynomialTermList poly) (by
      intro dc hdc
      rw [mvPolynomialTermList] at hdc
      simp only [List.mem_map, Finset.mem_toList] at hdc
      obtain ⟨d, hd, rfl⟩ := hdc
      rw [monomialVariableList_length]
      exact (MvPolynomial.le_totalDegree hd).trans hD)
  have hlen : (mvPolynomialTermList poly).length ≤ (D + 1) ^ arity := by
    simpa [mvPolynomialTermList] using
      mvPolynomial_support_card_le_pow_succ_totalDegree poly hD
  exact hcost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right (fieldPolynomialTermCostBoundQL f k s D) hlen) f)

/-- Evaluation of a fixed polynomial `poly` in `arity` variables on their `f`-bit basis encodings,
as the sum of its monomial terms, using quasi-linear multiplication; it computes
`MvPolynomial.aeval x poly` when the basis is the power basis of `θ`
(`mvPolynomialSharedCircuitQL_eval`). -/
noncomputable def mvPolynomialSharedCircuitQL {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (poly : MvPolynomial (Fin arity) (GaloisField 2 f)) :
    SharedBinaryEncoderCircuit (arity * f) f :=
  fieldTermSumListSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
    (mvPolynomialTermList poly)

theorem mvPolynomialSharedCircuitQL_eval {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (poly : MvPolynomial (Fin arity) (GaloisField 2 f)) (x : Fin arity → GaloisField 2 f) :
    (mvPolynomialSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
        poly).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (MvPolynomial.aeval x poly) := by
  rw [mvPolynomialSharedCircuitQL,
    fieldTermSumListSharedCircuitQL_eval hf hk hfk θ p hpdeg hproot s hsparse basis hbasis]
  congr 1
  rw [mvPolynomialTermList, List.map_map]
  change (poly.support.toList.map (fun d =>
    poly.coeff d * ∏ i ∈ d.support, x i ^ d i)).sum = _
  rw [Finset.sum_map_toList]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp

theorem mvPolynomialSharedCircuitQL_size_le {arity : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (poly : MvPolynomial (Fin arity) (GaloisField 2 f)) :
    (mvPolynomialSharedCircuitQL hf hk hfk θ p hpdeg hproot s hsparse basis
        poly).size ≤
      fieldTermSumListCircuitCostQL f k s (mvPolynomialTermList poly) :=
  fieldTermSumListSharedCircuitQL_size_le hf hk hfk θ p hpdeg hproot s hsparse basis
    (mvPolynomialTermList poly)

end

end
end PCP.BGHSV05
