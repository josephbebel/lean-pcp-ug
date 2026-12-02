import PCP.BGHSV05.FieldCircuit.Arithmetic
import PCP.BGHSV05.AdditiveFFT.MonomialToNovel

/-!
# Circuits evaluating a fixed multivariate field polynomial

This file builds a Boolean circuit `mvPolynomialSharedCircuit basis p` that evaluates a fixed
polynomial `p : MvPolynomial (Fin arity) F` on field elements given by their coordinates in a
binary basis. It evaluates `p` as the sum over its support of coefficient times monomial, each
monomial a product of repeated variables computed with `fieldMulSharedCircuit`, and accumulates
the terms with fixed-coefficient linear updates. The main results are correctness
(`mvPolynomialSharedCircuit_eval`) and, for `p` of total degree at most `D`, the size bound
`f + (D + 1) ^ arity * fieldPolynomialTermCostBound f D` (`mvPolynomialSharedCircuit_size_le`
combined with `fieldTermSumListCircuitCost_mvPolynomial_le`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- A one-output circuit carrying a fixed Boolean value. -/
def fieldConstantBitSharedCircuit (inputs : ℕ) (b : Bool) :
    SharedBinaryEncoderCircuit inputs 1 :=
  if b then constTrueSharedCircuit inputs else constFalseSharedCircuit inputs

theorem fieldConstantBitSharedCircuit_eval
    (inputs : ℕ) (b : Bool) (x : Fin inputs → Bool) :
    (fieldConstantBitSharedCircuit inputs b).evalOutputs x = fun _ => b := by
  cases b <;>
    simp [fieldConstantBitSharedCircuit, constTrueSharedCircuit_eval,
      constFalseSharedCircuit_eval]

theorem fieldConstantBitSharedCircuit_size_le
    (inputs : ℕ) (b : Bool) :
    (fieldConstantBitSharedCircuit inputs b).size ≤ 1 := by
  cases b <;>
    simp [fieldConstantBitSharedCircuit, constTrueSharedCircuit_size,
      constFalseSharedCircuit_size]

/-- A fixed field element in binary-basis encoding. -/
noncomputable def fieldConstantSharedCircuit
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (inputs : ℕ) (c : F) :
    SharedBinaryEncoderCircuit inputs f :=
  compose
    (parallelFixedOutput (fun k : Fin f =>
      fieldConstantBitSharedCircuit inputs (fieldBasisBitsEquiv basis c k)))
    (wireCircuit (fun k : Fin f => parallelFixedOutputIndex k (0 : Fin 1)))

theorem fieldConstantSharedCircuit_eval
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (inputs : ℕ) (c : F)
    (x : Fin inputs → Bool) :
    (fieldConstantSharedCircuit basis inputs c).evalOutputs x =
      fieldBasisBitsEquiv basis c := by
  rw [fieldConstantSharedCircuit, compose_evalOutputs, wireCircuit_evalOutputs]
  funext k
  rw [parallelFixedOutput_evalOutputs_apply]
  exact congrFun
    (fieldConstantBitSharedCircuit_eval inputs
      (fieldBasisBitsEquiv basis c k) x) 0

theorem fieldConstantSharedCircuit_size_le
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (inputs : ℕ) (c : F) :
    (fieldConstantSharedCircuit basis inputs c).size ≤ f := by
  rw [fieldConstantSharedCircuit, compose_size, wireCircuit_size, Nat.add_zero]
  simpa using
    (parallelFixedOutput_size_le
      (fun k : Fin f =>
        fieldConstantBitSharedCircuit inputs (fieldBasisBitsEquiv basis c k)) 1
      (fun k => fieldConstantBitSharedCircuit_size_le inputs
        (fieldBasisBitsEquiv basis c k)))

/-- Repeat each supported variable exactly its monomial exponent number of times. -/
def monomialVariableList {arity : ℕ} (d : Fin arity →₀ ℕ) : List (Fin arity) :=
  d.support.toList.flatMap fun i => List.replicate (d i) i

theorem prod_map_flatMap_replicate
    {M α : Type*} [CommMonoid M]
    (s : List α) (e : α → ℕ) (x : α → M) :
    ((s.flatMap fun i => List.replicate (e i) i).map x).prod =
      (s.map fun i => x i ^ e i).prod := by
  induction s with
  | nil => simp
  | cons a s ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]
      rw [ih]

/-- The repeated-variable list has exactly the standard monomial value. -/
theorem monomialVariableList_prod
    {M : Type*} [CommMonoid M] {arity : ℕ}
    (d : Fin arity →₀ ℕ) (x : Fin arity → M) :
    ((monomialVariableList d).map x).prod =
      ∏ i ∈ d.support, x i ^ d i := by
  rw [monomialVariableList, prod_map_flatMap_replicate]
  exact Finset.prod_map_toList d.support (fun i => x i ^ d i)

/-- Select one encoded variable block from a flattened field tuple. -/
def fieldVariableWireCircuit (arity f : ℕ) (i : Fin arity) :
    SharedBinaryEncoderCircuit (arity * f) f :=
  wireCircuit fun k => finProdFinEquiv (i, k)

theorem fieldVariableWireCircuit_eval
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (arity : ℕ) {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin arity) (x : Fin arity → F) :
    (fieldVariableWireCircuit arity f i).evalOutputs
        (fun p => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) =
      fieldBasisBitsEquiv basis (x i) := by
  rw [fieldVariableWireCircuit, wireCircuit_evalOutputs]
  funext k
  simp

/-- Multiply the encoded variables in a list, with the empty product encoded as one. -/
noncomputable def fieldProductListSharedCircuit
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) :
    List (Fin arity) → SharedBinaryEncoderCircuit (arity * f) f
  | [] => fieldConstantSharedCircuit basis (arity * f) 1
  | i :: rest =>
      compose
        (parallel (fieldVariableWireCircuit arity f i)
          (fieldProductListSharedCircuit basis rest))
        (fieldMulSharedCircuit basis)

theorem fieldProductListSharedCircuit_eval
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (factors : List (Fin arity)) (x : Fin arity → F) :
    (fieldProductListSharedCircuit basis factors).evalOutputs
        (fun p => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) =
      fieldBasisBitsEquiv basis ((factors.map x).prod) := by
  induction factors with
  | nil =>
      rw [fieldProductListSharedCircuit]
      simpa using fieldConstantSharedCircuit_eval basis (arity * f) 1
        (fun p => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2)
  | cons i rest ih =>
      rw [fieldProductListSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
        fieldVariableWireCircuit_eval arity basis i x, ih,
        fieldMulSharedCircuit_eval]
      rfl

theorem fieldProductListSharedCircuit_size_le
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (factors : List (Fin arity)) :
    (fieldProductListSharedCircuit basis factors).size ≤
      f + factors.length * (f * f + f * (f * f)) := by
  induction factors with
  | nil =>
      rw [fieldProductListSharedCircuit]
      simpa using fieldConstantSharedCircuit_size_le basis (arity * f) 1
  | cons i rest ih =>
      rw [fieldProductListSharedCircuit, compose_size, parallel_size,
        fieldVariableWireCircuit, wireCircuit_size]
      have hmul := fieldMulSharedCircuit_size_le basis
      simp only [List.length_cons, Nat.add_mul]
      omega

/-- One coefficient times one monomial from the support-sum formula. -/
noncomputable def fieldMonomialTermSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (d : Fin arity →₀ ℕ) (c : F) :
    SharedBinaryEncoderCircuit (arity * f) f :=
  compose
    (parallel
      (fieldConstantSharedCircuit basis (arity * f) 0)
      (fieldProductListSharedCircuit basis (monomialVariableList d)))
    (fieldAddConstMulSharedCircuit
      (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
      (fieldBasisBitsEquiv_card basis) c)

theorem fieldMonomialTermSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (d : Fin arity →₀ ℕ) (c : F) (x : Fin arity → F) :
    (fieldMonomialTermSharedCircuit basis d c).evalOutputs
        (fun p => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) =
      fieldBasisBitsEquiv basis
        (c * ∏ i ∈ d.support, x i ^ d i) := by
  rw [fieldMonomialTermSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
    fieldConstantSharedCircuit_eval,
    fieldProductListSharedCircuit_eval,
    fieldAddConstMulSharedCircuit_eval_encode_pair
      (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
      (fieldBasisBitsEquiv_add basis) (fieldBasisBitsEquiv_card basis)]
  rw [monomialVariableList_prod]
  simp

theorem fieldMonomialTermSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (d : Fin arity →₀ ℕ) (c : F) :
    (fieldMonomialTermSharedCircuit basis d c).size ≤
      f + (f + (monomialVariableList d).length *
        (f * f + f * (f * f))) + f * (f + f) := by
  rw [fieldMonomialTermSharedCircuit, compose_size, parallel_size]
  have hconst := fieldConstantSharedCircuit_size_le basis (arity * f) 0
  have hprod := fieldProductListSharedCircuit_size_le basis (monomialVariableList d)
  have hlin := fieldAddConstMulSharedCircuit_size_le
    (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
    (fieldBasisBitsEquiv_card basis) c
  omega

/-- Sum a list of encoded monomial terms using fixed-coefficient linear updates. -/
noncomputable def fieldTermSumListSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) :
    List ((Fin arity →₀ ℕ) × F) →
      SharedBinaryEncoderCircuit (arity * f) f
  | [] => fieldConstantSharedCircuit basis (arity * f) 0
  | dc :: rest =>
      compose
        (parallel
          (fieldMonomialTermSharedCircuit basis dc.1 dc.2)
          (fieldTermSumListSharedCircuit basis rest))
        (fieldAddConstMulSharedCircuit
          (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
          (fieldBasisBitsEquiv_card basis) 1)

theorem fieldTermSumListSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (terms : List ((Fin arity →₀ ℕ) × F)) (x : Fin arity → F) :
    (fieldTermSumListSharedCircuit basis terms).evalOutputs
        (fun p => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2) =
      fieldBasisBitsEquiv basis
        (terms.map (fun dc =>
          dc.2 * ∏ i ∈ dc.1.support, x i ^ dc.1 i)).sum := by
  induction terms with
  | nil =>
      rw [fieldTermSumListSharedCircuit]
      simpa using fieldConstantSharedCircuit_eval basis (arity * f) 0
        (fun p => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2)
  | cons dc rest ih =>
      rw [fieldTermSumListSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
        fieldMonomialTermSharedCircuit_eval, ih,
        fieldAddConstMulSharedCircuit_eval_encode_pair
          (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
          (fieldBasisBitsEquiv_add basis) (fieldBasisBitsEquiv_card basis)]
      simp

/-- Gate bound for one monomial term computed by repeated multiplication with
`fieldMulSharedCircuit`, including its coefficient scaling. -/
def fieldMonomialTermCircuitCost {arity : ℕ}
    (f : ℕ) (d : Fin arity →₀ ℕ) : ℕ :=
  f + (f + (monomialVariableList d).length *
    (f * f + f * (f * f))) + f * (f + f)

/-- Gate bound for `fieldTermSumListSharedCircuit` on a list of terms: `f` for the empty sum, plus
each term's cost and `f * (f + f)` for adding it to the running sum. -/
def fieldTermSumListCircuitCost {F : Type} {arity : ℕ} (f : ℕ) :
    List ((Fin arity →₀ ℕ) × F) → ℕ
  | [] => f
  | dc :: rest =>
      fieldMonomialTermCircuitCost f dc.1 +
        fieldTermSumListCircuitCost f rest + f * (f + f)

theorem fieldTermSumListSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (terms : List ((Fin arity →₀ ℕ) × F)) :
    (fieldTermSumListSharedCircuit basis terms).size ≤
      fieldTermSumListCircuitCost f terms := by
  induction terms with
  | nil =>
      rw [fieldTermSumListSharedCircuit, fieldTermSumListCircuitCost]
      exact fieldConstantSharedCircuit_size_le basis (arity * f) 0
  | cons dc rest ih =>
      rw [fieldTermSumListSharedCircuit, fieldTermSumListCircuitCost,
        compose_size, parallel_size]
      have hterm := fieldMonomialTermSharedCircuit_size_le basis dc.1 dc.2
      have hlin := fieldAddConstMulSharedCircuit_size_le
        (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
        (fieldBasisBitsEquiv_card basis) 1
      exact Nat.add_le_add (Nat.add_le_add hterm ih) hlin

/-- The coefficient list in the exact support order used by `MvPolynomial.eval₂_eq`. -/
def mvPolynomialTermList {F : Type} [Field F] {arity : ℕ}
    (p : MvPolynomial (Fin arity) F) :
    List ((Fin arity →₀ ℕ) × F) :=
  p.support.toList.map fun d => (d, p.coeff d)

/-- A uniform Boolean cost for one monomial of total degree at most `D`, including the addition
that folds it into the running term sum. -/
def fieldPolynomialTermCostBound (f D : ℕ) : ℕ :=
  f + (f + D * (f * f + f * (f * f))) + f * (f + f) + f * (f + f)

/-- The repeated-variable implementation of a monomial uses exactly its total degree many
variable occurrences. -/
theorem monomialVariableList_length {arity : ℕ} (d : Fin arity →₀ ℕ) :
    (monomialVariableList d).length = d.sum (fun _ e => e) := by
  simp [monomialVariableList, Finsupp.sum]

/-- A polynomial of total degree at most `D` in `arity` variables has at most
`(D + 1)^arity` supported monomials. -/
theorem mvPolynomial_support_card_le_pow_succ_totalDegree
    {F : Type} [Field F] {arity D : ℕ}
    (p : MvPolynomial (Fin arity) F) (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ arity := by
  let e : {d // d ∈ p.support} → (Fin arity → Fin (D + 1)) := fun d i =>
    ⟨d.1 i, Nat.lt_succ_of_le ((show d.1 i ≤ d.1.sum (fun _ e => e) from by
      simpa using Finsupp.single_le_sum d.1
        (g := fun (_ : Fin arity) (e : ℕ) => e) (by simp) i).trans
        ((MvPolynomial.le_totalDegree d.2).trans hD))⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg (fun f => (f i : ℕ)) hab
  have hcard := Fintype.card_le_of_injective e he
  simpa using hcard

/-- The direct support-list evaluator is polynomial in the field bit width, total degree, and
number of supported monomials. -/
theorem fieldTermSumListCircuitCost_le_of_degree
    {F : Type} {arity : ℕ} (f D : ℕ)
    (terms : List ((Fin arity →₀ ℕ) × F))
    (hdeg : ∀ dc ∈ terms, (monomialVariableList dc.1).length ≤ D) :
    fieldTermSumListCircuitCost f terms ≤
      f + terms.length * fieldPolynomialTermCostBound f D := by
  induction terms with
  | nil => simp [fieldTermSumListCircuitCost]
  | cons dc rest ih =>
      rw [fieldTermSumListCircuitCost, List.length_cons]
      have hdc := hdeg dc (by simp)
      have hrest : ∀ x ∈ rest, (monomialVariableList x.1).length ≤ D := by
        intro x hx
        exact hdeg x (by simp [hx])
      have hih := ih hrest
      have hterm :
          fieldMonomialTermCircuitCost f dc.1 + f * (f + f) ≤
            fieldPolynomialTermCostBound f D := by
        unfold fieldMonomialTermCircuitCost fieldPolynomialTermCostBound
        have hmul := Nat.mul_le_mul_right (f * f + f * (f * f)) hdc
        omega
      calc
        fieldMonomialTermCircuitCost f dc.1 + fieldTermSumListCircuitCost f rest +
            f * (f + f) ≤
            fieldPolynomialTermCostBound f D +
              (f + rest.length * fieldPolynomialTermCostBound f D) := by omega
        _ = f + (rest.length + 1) * fieldPolynomialTermCostBound f D := by ring

/-- A total-degree bound `D` gives the closed cost bound
`f + (D + 1) ^ arity * fieldPolynomialTermCostBound f D` for the support-list circuit of `p`. -/
theorem fieldTermSumListCircuitCost_mvPolynomial_le
    {F : Type} [Field F] {arity f D : ℕ}
    (p : MvPolynomial (Fin arity) F) (hD : p.totalDegree ≤ D) :
    fieldTermSumListCircuitCost f (mvPolynomialTermList p) ≤
      f + (D + 1) ^ arity * fieldPolynomialTermCostBound f D := by
  have hcost := fieldTermSumListCircuitCost_le_of_degree f D
    (mvPolynomialTermList p) (by
      intro dc hdc
      rw [mvPolynomialTermList] at hdc
      simp only [List.mem_map, Finset.mem_toList] at hdc
      obtain ⟨d, hd, rfl⟩ := hdc
      rw [monomialVariableList_length]
      exact (MvPolynomial.le_totalDegree hd).trans hD)
  have hlen : (mvPolynomialTermList p).length ≤ (D + 1) ^ arity := by
    simpa [mvPolynomialTermList] using
      mvPolynomial_support_card_le_pow_succ_totalDegree p hD
  exact hcost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right (fieldPolynomialTermCostBound f D) hlen) f)

/-- The circuit evaluating the fixed polynomial `p` on `arity` field elements in `basis`-coordinate
encoding, packed by `finProdFinEquiv`, as the sum over the support of `p`. -/
noncomputable def mvPolynomialSharedCircuit
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (p : MvPolynomial (Fin arity) F) :
    SharedBinaryEncoderCircuit (arity * f) f :=
  fieldTermSumListSharedCircuit basis (mvPolynomialTermList p)

/-- **Correctness**: on the packed encoding of `x`, `mvPolynomialSharedCircuit basis p` outputs the
encoding of `MvPolynomial.aeval x p`. -/
theorem mvPolynomialSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (p : MvPolynomial (Fin arity) F) (x : Fin arity → F) :
    (mvPolynomialSharedCircuit basis p).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (MvPolynomial.aeval x p) := by
  rw [mvPolynomialSharedCircuit, fieldTermSumListSharedCircuit_eval]
  congr 1
  rw [mvPolynomialTermList, List.map_map]
  change (p.support.toList.map (fun d =>
    p.coeff d * ∏ i ∈ d.support, x i ^ d i)).sum = _
  rw [Finset.sum_map_toList]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp

/-- The size of `mvPolynomialSharedCircuit basis p` is at most
`fieldTermSumListCircuitCost f (mvPolynomialTermList p)`. -/
theorem mvPolynomialSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {arity f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (p : MvPolynomial (Fin arity) F) :
    (mvPolynomialSharedCircuit basis p).size ≤
      fieldTermSumListCircuitCost f (mvPolynomialTermList p) := by
  exact fieldTermSumListSharedCircuit_size_le basis (mvPolynomialTermList p)

end

end
end PCP.BGHSV05
