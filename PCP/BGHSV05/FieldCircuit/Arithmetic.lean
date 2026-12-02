import PCP.BGHSV05.AdditiveFFT.LinearCircuit
import PCP.BGHSV05.Circuit.SharedBoolean
import PCP.BGHSV05.MainConstruct.BundleEncoding
import Codes.Spielman.TannerCircuit

/-!
# Binary-basis field multiplication circuits

This file builds a Boolean circuit multiplying two elements of a field `F ⊇ ZMod 2` given by their
coordinates in a binary basis (`fieldMulSharedCircuit`). It forms every coordinate product of the
two encodings with an AND gate, and applies the fixed linear map sending the tensor basis to the
basis encoding of the field product. The circuit is correct (`fieldMulSharedCircuit_eval`) and has
at most `f² + f³` gates (`fieldMulSharedCircuit_size_le`). It is used by the field-polynomial
circuits of `PCP.BGHSV05.FieldCircuit.Polynomial`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- Reconstruct a field element from its Boolean coordinates in a binary basis. -/
theorem field_eq_sum_basis_bits
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (x : F) :
    x = ∑ i : Fin f, if fieldBasisBitsEquiv basis x i then basis i else 0 := by
  let e : ZMod 2 ≃ Bool :=
    ((ZMod.finEquiv 2).symm : ZMod 2 ≃ Fin 2).trans finTwoEquiv
  have hzero : e 0 = false := by decide +kernel
  have hone : e 1 = true := by decide +kernel
  calc
    x = ∑ i : Fin f, (basis.repr x i) • basis i := (basis.sum_repr x).symm
    _ = ∑ i : Fin f, if fieldBasisBitsEquiv basis x i then basis i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hbit : fieldBasisBitsEquiv basis x i = e (basis.repr x i) := rfl
      rw [hbit]
      by_cases h : e (basis.repr x i) = true
      · have hz : basis.repr x i = 1 := e.injective (h.trans hone.symm)
        rw [hz, hone]
        simp
      · have hfalse : e (basis.repr x i) = false := by
          cases hvalue : e (basis.repr x i) <;> simp_all
        have hz : basis.repr x i = 0 := e.injective (hfalse.trans hzero.symm)
        rw [hz, hzero]
        simp

/-- Interpret Boolean tensor coordinates in the products of binary basis vectors. -/
noncomputable def fieldMulTensorSum
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (bits : Fin (f * f) → Bool) : F :=
  ∑ i : Fin f, ∑ j : Fin f,
    if bits (finProdFinEquiv (i, j)) then basis i * basis j else 0

/-- The tensor bits formed from the encodings of two field elements evaluate to their field
product. -/
theorem fieldMulTensorSum_encode
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (x y : F) :
    fieldMulTensorSum basis
      (fun p =>
        let ij := finProdFinEquiv.symm p
        fieldBasisBitsEquiv basis x ij.1 &&
          fieldBasisBitsEquiv basis y ij.2) =
      x * y := by
  have hx := field_eq_sum_basis_bits basis x
  have hy := field_eq_sum_basis_bits basis y
  calc
    fieldMulTensorSum basis
        (fun p =>
          let ij := finProdFinEquiv.symm p
          fieldBasisBitsEquiv basis x ij.1 &&
            fieldBasisBitsEquiv basis y ij.2) =
        ∑ i : Fin f, ∑ j : Fin f,
          (if fieldBasisBitsEquiv basis x i then basis i else 0) *
            (if fieldBasisBitsEquiv basis y j then basis j else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Equiv.symm_apply_apply]
      cases fieldBasisBitsEquiv basis x i <;>
        cases fieldBasisBitsEquiv basis y j <;> simp
    _ = (∑ i : Fin f, if fieldBasisBitsEquiv basis x i then basis i else 0) *
        (∑ j : Fin f, if fieldBasisBitsEquiv basis y j then basis j else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = x * y := by rw [← hx, ← hy]

/-- Re-encode a tensor-basis sum in the supplied binary basis. -/
noncomputable def fieldMulTensorBitMap
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (bits : Fin (f * f) → Bool) : Fin f → Bool :=
  fieldBasisBitsEquiv basis (fieldMulTensorSum basis bits)

theorem fieldMulTensorBitMap_zero
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    fieldMulTensorBitMap basis (fun _ => false) = fun _ => false := by
  funext k
  simp [fieldMulTensorBitMap, fieldMulTensorSum, fieldBasisBitsEquiv_zero]

set_option linter.style.haveILetI false in
theorem fieldMulTensorBitMap_xor
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (x y : Fin (f * f) → Bool) :
    fieldMulTensorBitMap basis (fun p => x p ^^ y p) =
      fun k => fieldMulTensorBitMap basis x k ^^ fieldMulTensorBitMap basis y k := by
  letI : CharP F 2 :=
    charP_of_injective_algebraMap
      (RingHom.injective (algebraMap (ZMod 2) F)) 2
  have hite (a b : Bool) (c : F) :
      (if a ^^ b then c else 0) =
        (if a then c else 0) + (if b then c else 0) := by
    cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]
  have hsum :
      fieldMulTensorSum basis (fun p => x p ^^ y p) =
        fieldMulTensorSum basis x + fieldMulTensorSum basis y := by
    simp only [fieldMulTensorSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hite _ _ _
  funext k
  simp only [fieldMulTensorBitMap, hsum]
  exact fieldBasisBitsEquiv_add basis _ _ k

/-- One coordinate-product AND gate, wired to the corresponding two input basis bits. -/
def fieldMulPairSharedCircuit (f : ℕ) (p : Fin (f * f)) :
    SharedBinaryEncoderCircuit (f + f) 1 :=
  let ij := finProdFinEquiv.symm p
  compose
    (wireCircuit (fun b : Fin 2 =>
      Fin.cases (Fin.castAdd f ij.1) (fun _ => Fin.natAdd f ij.2) b))
    andGateSharedCircuit

theorem fieldMulPairSharedCircuit_eval
    (f : ℕ) (p : Fin (f * f)) (x : Fin (f + f) → Bool) :
    (fieldMulPairSharedCircuit f p).evalOutputs x =
      fun _ =>
        x (Fin.castAdd f (finProdFinEquiv.symm p).1) &&
          x (Fin.natAdd f (finProdFinEquiv.symm p).2) := by
  rw [fieldMulPairSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs, andGateSharedCircuit_eval]
  rfl

theorem fieldMulPairSharedCircuit_size
    (f : ℕ) (p : Fin (f * f)) :
    (fieldMulPairSharedCircuit f p).size = 1 := by
  simp [fieldMulPairSharedCircuit, compose_size, wireCircuit_size,
    andGateSharedCircuit_size]

/-- All `f²` pairwise products of the two input basis words. -/
def fieldMulPairwiseAndSharedCircuit (f : ℕ) :
    SharedBinaryEncoderCircuit (f + f) (f * f) :=
  compose
    (parallelFixedOutput (fun p : Fin (f * f) =>
      fieldMulPairSharedCircuit f p))
    (wireCircuit (fun p : Fin (f * f) =>
      parallelFixedOutputIndex p (0 : Fin 1)))

theorem fieldMulPairwiseAndSharedCircuit_eval
    (f : ℕ) (x : Fin (f + f) → Bool) :
    (fieldMulPairwiseAndSharedCircuit f).evalOutputs x =
      fun p =>
        x (Fin.castAdd f (finProdFinEquiv.symm p).1) &&
          x (Fin.natAdd f (finProdFinEquiv.symm p).2) := by
  rw [fieldMulPairwiseAndSharedCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs]
  funext p
  rw [parallelFixedOutput_evalOutputs_apply]
  exact congrFun (fieldMulPairSharedCircuit_eval f p x) 0

theorem fieldMulPairwiseAndSharedCircuit_size_le (f : ℕ) :
    (fieldMulPairwiseAndSharedCircuit f).size ≤ f * f := by
  rw [fieldMulPairwiseAndSharedCircuit, compose_size, wireCircuit_size,
    Nat.add_zero]
  simpa using
    (parallelFixedOutput_size_le
      (fun p : Fin (f * f) => fieldMulPairSharedCircuit f p) 1
      (fun p => le_of_eq (fieldMulPairSharedCircuit_size f p)))

/-- The shared circuit computing multiplication of two binary-basis field encodings. -/
noncomputable def fieldMulSharedCircuit
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    SharedBinaryEncoderCircuit (f + f) f :=
  compose
    (fieldMulPairwiseAndSharedCircuit f)
    (xorHomSharedCircuit (fieldMulTensorBitMap basis))

/-- The multiplication circuit evaluates to the encoding of the field product. -/
theorem fieldMulSharedCircuit_eval
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (x y : F) :
    (fieldMulSharedCircuit basis).evalOutputs
        (Fin.append (fieldBasisBitsEquiv basis x)
          (fieldBasisBitsEquiv basis y)) =
      fieldBasisBitsEquiv basis (x * y) := by
  rw [fieldMulSharedCircuit, compose_evalOutputs,
    xorHomSharedCircuit_eval _ (fieldMulTensorBitMap_zero basis)
      (fieldMulTensorBitMap_xor basis),
    fieldMulPairwiseAndSharedCircuit_eval]
  have hpair :
      (fun p =>
        Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis y)
            (Fin.castAdd f (finProdFinEquiv.symm p).1) &&
          Fin.append (fieldBasisBitsEquiv basis x) (fieldBasisBitsEquiv basis y)
            (Fin.natAdd f (finProdFinEquiv.symm p).2)) =
        (fun p =>
          let ij := finProdFinEquiv.symm p
          fieldBasisBitsEquiv basis x ij.1 &&
            fieldBasisBitsEquiv basis y ij.2) := by
    funext p
    rw [Fin.append_left, Fin.append_right]
  rw [hpair]
  exact congrArg (fieldBasisBitsEquiv basis)
    (fieldMulTensorSum_encode basis x y)

/-- The multiplication circuit has at most `f² + f³` gates: `f²` AND gates and the generic bound
for the linear re-encoding map. -/
theorem fieldMulSharedCircuit_size_le
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (fieldMulSharedCircuit basis).size ≤ f * f + f * (f * f) := by
  rw [fieldMulSharedCircuit, compose_size]
  exact Nat.add_le_add
    (fieldMulPairwiseAndSharedCircuit_size_le f)
    (xorHomSharedCircuit_size_le (fieldMulTensorBitMap basis))

end

end
end PCP.BGHSV05
