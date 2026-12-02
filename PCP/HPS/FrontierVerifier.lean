import PCP.HPS.FrontierValidity
import CslibFrontier.Computability.Complexity.Classes.NP

/-! Evaluation of a QS₃ assignment using Frontier's polynomial-time folds. -/

namespace PCP.HPS.QuadEq

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

abbrev encQS3Assignment := encList (encZMod 3)
abbrev encQS3Evaluation := encPair encQS3Fields encQS3Assignment
abbrev encQS3EvalRow := encPair encQS3Evaluation encUnary
abbrev encQS3EvalLinear := encPair encQS3EvalRow encUnary
abbrev encQS3EvalQuadratic := encPair encQS3EvalLinear encUnary

theorem qs3FieldAdd_computableInPolyTime :
    ComputableInPolyTime (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)
      (encPair (encZMod 3) (encZMod 3)) (encZMod 3) :=
  of_finite _

theorem qs3FieldMul_computableInPolyTime :
    ComputableInPolyTime (fun p : ZMod 3 × ZMod 3 => p.1 * p.2)
      (encPair (encZMod 3) (encZMod 3)) (encZMod 3) :=
  of_finite _

theorem qs3Sum_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {values : α → List (ZMod 3)}
    (hvalues : ComputableInPolyTime values enc encQS3Assignment) :
    ComputableInPolyTime (fun p => (values p).sum) enc (encZMod 3) := by
  let B := ∑ a : ZMod 3, (encZMod 3 a).length
  have hbound (a : ZMod 3) : (encZMod 3 a).length ≤ B :=
    Finset.single_le_sum (fun b _ => Nat.zero_le ((encZMod 3 b).length)) (Finset.mem_univ a)
  simpa only [List.sum_eq_foldl] using
    (foldl' hvalues (const 0) qs3FieldAdd_computableInPolyTime
      (.const B) (fun _ _ _ => hbound _))

def qs3EvalLinearTerm (p : ((QS3Fields × List (ZMod 3)) × ℕ) × ℕ) : ZMod 3 :=
  qs3LinearCoeff ((p.1.1.1, p.1.2), p.2) * qs3Get p.1.1.2 p.2

def qs3EvalQuadraticTerm (p : (((QS3Fields × List (ZMod 3)) × ℕ) × ℕ) × ℕ) : ZMod 3 :=
  if p.1.2 < p.2 then
    qs3QuadraticCoeff (((p.1.1.1.1, p.1.1.2), p.1.2), p.2) *
      (qs3Get p.1.1.1.2 p.1.2 * qs3Get p.1.1.1.2 p.2)
  else 0

theorem qs3EvalLinearTerm_computableInPolyTime :
    ComputableInPolyTime qs3EvalLinearTerm encQS3EvalLinear (encZMod 3) := by
  have hrow := fst encQS3EvalRow encUnary
  have hi := snd encQS3EvalRow encUnary
  have hcoeff := qs3LinearCoeff_computableInPolyTime.comp ((hrow.fst'.fst'.prod hrow.snd').prod hi)
  have hval := qs3Get_computableInPolyTime.comp (hrow.fst'.snd'.prod hi)
  have h := qs3FieldMul_computableInPolyTime.comp (hcoeff.prod hval)
  exact h.of_enc_eq fun _ => rfl

theorem qs3EvalQuadraticTerm_computableInPolyTime :
    ComputableInPolyTime qs3EvalQuadraticTerm encQS3EvalQuadratic (encZMod 3) := by
  have hlin := fst encQS3EvalLinear encUnary
  have hrow := hlin.fst'
  have hi := hlin.snd'
  have hj := snd encQS3EvalLinear encUnary
  have hcoeff := qs3QuadraticCoeff_computableInPolyTime.comp
    (((hrow.fst'.fst'.prod hrow.snd').prod hi).prod hj)
  have hvali := qs3Get_computableInPolyTime.comp (hrow.fst'.snd'.prod hi)
  have hvalj := qs3Get_computableInPolyTime.comp (hrow.fst'.snd'.prod hj)
  have hprod := qs3FieldMul_computableInPolyTime.comp (hvali.prod hvalj)
  have hvalue := qs3FieldMul_computableInPolyTime.comp (hcoeff.prod hprod)
  have h := ite_decide (unary_lt' hi hj) hvalue (const 0)
  exact h.of_enc_eq fun _ => rfl

def qs3EvalQuadraticLine (p : ((QS3Fields × List (ZMod 3)) × ℕ) × ℕ) : ZMod 3 :=
  ((List.range p.1.1.1.1).map fun j => qs3EvalQuadraticTerm (p, j)).sum

theorem qs3EvalQuadraticLine_computableInPolyTime :
    ComputableInPolyTime qs3EvalQuadraticLine encQS3EvalLinear (encZMod 3) := by
  have hn := (fst encQS3EvalRow encUnary).fst'.fst'.fst'
  exact qs3Sum_computableInPolyTime <| mapWithInput
    (f := fun p j => qs3EvalQuadraticTerm (p, j)) (unary_range' hn)
    qs3EvalQuadraticTerm_computableInPolyTime

def qs3EvalRow (p : (QS3Fields × List (ZMod 3)) × ℕ) : ZMod 3 :=
  let fields := p.1.1
  let indices := List.range fields.1
  qs3Get fields.2.2 (p.2 * qs3RowWidth fields.1) +
    (indices.map fun i => qs3EvalLinearTerm (p, i)).sum +
    (indices.map fun i => qs3EvalQuadraticLine (p, i)).sum

theorem qs3EvalRow_computableInPolyTime :
    ComputableInPolyTime qs3EvalRow encQS3EvalRow (encZMod 3) := by
  have hfields := (fst encQS3Evaluation encUnary).fst'
  have hn := hfields.fst'
  have he := snd encQS3Evaluation encUnary
  have hconst := qs3Get_computableInPolyTime.comp
    (hfields.snd'.snd'.prod (unary_mul' he (qs3RowWidth_computableInPolyTime.comp hn)))
  have hlin := qs3Sum_computableInPolyTime <| mapWithInput
    (f := fun p i => qs3EvalLinearTerm (p, i)) (unary_range' hn)
    qs3EvalLinearTerm_computableInPolyTime
  have hquad := qs3Sum_computableInPolyTime <| mapWithInput
    (f := fun p i => qs3EvalQuadraticLine (p, i))
    (unary_range' hn) qs3EvalQuadraticLine_computableInPolyTime
  have h := qs3FieldAdd_computableInPolyTime.comp
    ((qs3FieldAdd_computableInPolyTime.comp (hconst.prod hlin)).prod hquad)
  exact h.of_enc_eq fun _ => rfl

def qs3EvalAll (p : QS3Fields × List (ZMod 3)) : Bool :=
  (List.range p.1.2.1).all fun e => decide (qs3EvalRow (p, e) = 0)

theorem qs3EvalAll_computableInPolyTime :
    ComputableInPolyTime qs3EvalAll encQS3Evaluation encBool := by
  have he := (fst encQS3Fields encQS3Assignment).snd'.fst'
  have hzero : ComputableInPolyTime (fun a : ZMod 3 => decide (a = 0)) (encZMod 3) encBool :=
    of_finite _
  exact rangeAll_computableInPolyTime (test := fun p e => decide (qs3EvalRow (p, e) = 0))
    he (hzero.comp qs3EvalRow_computableInPolyTime)

theorem QS3Slot.sum_eq_constant_linear_quadratic {A : Type} [AddCommMonoid A] {n : ℕ}
    (f : QS3Slot n → A) :
    (∑ slot, f slot) = f .constant + (∑ i, f (.linear i)) +
      ∑ i, ∑ j, if h : i < j then f (.quadratic i j h) else 0 := by
  let e : QS3Slot n ≃ Unit ⊕ (Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) :=
    { toFun := fun
        | .constant => .inl ()
        | .linear i => .inr (.inl i)
        | .quadratic i j h => .inr (.inr ⟨(i, j), h⟩)
      invFun := fun
        | .inl _ => .constant
        | .inr (.inl i) => .linear i
        | .inr (.inr p) => .quadratic p.1.1 p.1.2 p.2
      left_inv := by intro slot; cases slot <;> rfl
      right_inv := by
        rintro (_ | i | ⟨⟨i, j⟩, h⟩) <;> rfl }
  let quad (p : Fin n × Fin n) :=
    if h : p.1 < p.2 then f (.quadratic p.1 p.2 h) else 0
  have hquad :
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, f (.quadratic p.1.1 p.1.2 p.2)) =
        ∑ i, ∑ j, if h : i < j then f (.quadratic i j h) else 0 := by
    calc
      _ = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, quad p.1 := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [quad, p.2, dite_true]
      _ = ∑ p with p.1 < p.2, quad p := by
        symm
        exact Finset.sum_subtype (p := fun p => p.1 < p.2)
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
          (by intro p; simp) quad
      _ = ∑ p : Fin n × Fin n, quad p := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : p.1 < p.2 <;> simp [quad, h]
      _ = _ := Fintype.sum_prod_type _
  have hsum := Fintype.sum_equiv e f (fun x => f (e.symm x))
    (fun x => (congrArg f (e.symm_apply_apply x)).symm)
  rw [hsum]
  simp only [Fintype.sum_sum_type, e, Equiv.coe_fn_symm_mk]
  rw [hquad]
  simp [add_assoc]

theorem sum_map_range_eq_sum_fin {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · simp

theorem qs3Get_ofFn {n : ℕ} (a : Fin n → ZMod 3) (i : Fin n) :
    qs3Get (List.ofFn a) i.val = a i := by
  rw [qs3Get, List.getD_eq_getElem]
  · simp
  · simp

theorem qs3EvalRow_eq_eval (table : CoefficientTable)
    (a : Fin table.numVars → ZMod 3) (e : Fin table.numEqs) :
    qs3EvalRow (((table.numVars, table.numEqs, table.coefficients), List.ofFn a), e.val) =
      MvPolynomial.eval a (table.row e).toPolynomial := by
  rw [QS3CoefficientRow.toPolynomial_eval, QS3Slot.sum_eq_constant_linear_quadratic]
  simp only [qs3EvalRow, qs3EvalQuadraticLine, sum_map_range_eq_sum_fin]
  congr 1
  · congr 1
    · simp [CoefficientTable.row, QS3Slot.flatOffset, QS3Slot.evalAt]
    · apply Finset.sum_congr rfl
      intro i _
      simp [qs3EvalLinearTerm, qs3LinearCoeff, qs3Get_ofFn, CoefficientTable.row,
        QS3Slot.flatOffset, QS3Slot.evalAt, Nat.add_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;>
      simp [qs3EvalQuadraticTerm, qs3QuadraticCoeff, h, qs3Get_ofFn,
        CoefficientTable.row, QS3Slot.flatOffset, QS3Slot.evalAt, qs3QuadraticOffset]

theorem qs3EvalAll_eq_true (table : CoefficientTable) (a : Fin table.numVars → ZMod 3) :
    qs3EvalAll ((table.numVars, table.numEqs, table.coefficients), List.ofFn a) = true ↔
      table.toQSystem.fullySat a := by
  simp only [qs3EvalAll, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h e
    exact (qs3EvalRow_eq_eval table a e).symm.trans (h e.val e.isLt)
  · intro h e he
    exact (qs3EvalRow_eq_eval table a ⟨e, he⟩).trans (h ⟨e, he⟩)

/-- Check a decoded assignment against the exact number of variables and all equations. -/
def qs3CheckAssignment (p : QS3Fields × List (ZMod 3)) : Bool :=
  decide (p.2.length = p.1.1) && qs3EvalAll p

theorem qs3CheckAssignment_computableInPolyTime :
    ComputableInPolyTime qs3CheckAssignment encQS3Evaluation encBool :=
  bool_and'
    (unary_eq' ((length (encZMod 3)).comp (snd encQS3Fields encQS3Assignment))
      (fst encQS3Fields encQS3Assignment |>.fst'))
    qs3EvalAll_computableInPolyTime

def qs3CheckPaddedAssignment (p : List Bool × QS3Fields) : Bool :=
  (readCoeffs (p.1.take (2 * p.2.1))).elim false fun a => qs3CheckAssignment (p.2, a)

theorem qs3CheckPaddedAssignment_computableInPolyTime :
    ComputableInPolyTime qs3CheckPaddedAssignment (encPair encBits encQS3Fields) encBool := by
  let parsed := encPair encBits encQS3Fields
  have hfields := snd encBits encQS3Fields
  have hcert := fst encBits encQS3Fields
  have hlimit := unary_mul' (const 2) hfields.fst'
  have htake := ComputableInDegree.bitsTake.computableInPolyTime.comp (hcert.prod hlimit)
  have hassignment : ComputableInPolyTime (fun p => readCoeffs (p.1.take (2 * p.2.1)))
      parsed (encOption encQS3Assignment) :=
    readCoeffs_computableInPolyTime.comp htake
  have hbody : ComputableInPolyTime (fun p => qs3CheckAssignment (p.1.2, p.2))
      (encPair parsed encQS3Assignment) encBool := by
    have h := qs3CheckAssignment_computableInPolyTime.comp
      (((fst parsed encQS3Assignment).snd').prod (snd parsed encQS3Assignment))
    exact h.of_enc_eq fun _ => rfl
  unfold qs3CheckPaddedAssignment
  exact optionElimWithInput (encA := parsed) (encB := encQS3Assignment) (encC := encBool)
    (body := fun p a => qs3CheckAssignment (p.2, a)) hassignment (const false) hbody

/-- Verify a certificate using the first two bits per declared variable. -/
def qs3PaddedVerifier (p : List Bool × List Bool) : Bool :=
  (readQS3Fields p.1).elim false fun fields =>
    qs3FieldsValid fields && qs3CheckPaddedAssignment (p.2, fields)

theorem qs3PaddedVerifier_computableInPolyTime :
    ComputableInPolyTime qs3PaddedVerifier (encPair encBits encBits) encBool := by
  let input := encPair encBits encBits
  have hfields := snd input encQS3Fields
  have hcert := (fst input encQS3Fields).snd'
  have hchecked : ComputableInPolyTime (fun p => qs3CheckPaddedAssignment (p.1.2, p.2))
      (encPair input encQS3Fields) encBool := by
    have h := qs3CheckPaddedAssignment_computableInPolyTime.comp (hcert.prod hfields)
    exact h.of_enc_eq fun _ => rfl
  have hvalid := qs3FieldsValid_computableInPolyTime.comp hfields
  have h := optionElimWithInput
    (body := fun p fields => qs3FieldsValid fields && qs3CheckPaddedAssignment (p.2, fields))
    (readQS3Fields_computableInPolyTime.comp (fst encBits encBits)) (const false)
    (bool_and' hvalid hchecked)
  exact h.of_enc_eq fun _ => rfl

/-- The encoded exact QS₃ language consists of validated tables with a common root. -/
def encodedQS3Language : Set (List Bool) :=
  { bits | ∃ table : CoefficientTable, decodeTable bits = some table ∧
      ∃ a : Fin table.numVars → ZMod 3, table.toQSystem.fullySat a }

theorem qs3PaddedVerifier_sound (bits witness : List Bool)
    (h : qs3PaddedVerifier (bits, witness) = true) : bits ∈ encodedQS3Language := by
  unfold qs3PaddedVerifier qs3CheckPaddedAssignment at h
  cases hparse : readQS3Fields bits with
  | none => simp [hparse] at h
  | some fields =>
    simp only [hparse, Option.elim_some, Bool.and_eq_true] at h
    obtain ⟨table, htable, rfl⟩ := decodeTable_eq_some_of_readQS3Fields hparse h.1
    cases ha : readCoeffs (witness.take (2 * table.numVars)) with
    | none => simp [ha] at h
    | some values =>
      have hcheck := h.2
      simp only [ha, Option.elim_some, qs3CheckAssignment, Bool.and_eq_true,
        decide_eq_true_eq] at hcheck
      let a : Fin table.numVars → ZMod 3 := fun i => qs3Get values i.val
      have hvalues : List.ofFn a = values := by
        apply List.ext_getElem
        · simp [hcheck.1]
        · intro i hi hi'
          simp only [List.getElem_ofFn, a, qs3Get]
          exact List.getD_eq_getElem _ _ hi'
      exact ⟨table, htable, a, (qs3EvalAll_eq_true table a).mp (hvalues.symm ▸ hcheck.2)⟩

theorem qs3PaddedVerifier_complete (bits : List Bool) (h : bits ∈ encodedQS3Language) :
    ∃ witness : List Bool, witness.length ≤ 2 * bits.length ∧
      ∀ k, qs3PaddedVerifier (bits, witness ++ List.replicate k false) = true := by
  obtain ⟨table, htable, a, ha⟩ := h
  let witness := coeffsBits (List.ofFn a)
  have hlen : witness.length = 2 * table.numVars := by simp [witness, coeffsBits_length]
  have hfields := readQS3Fields_of_decodeTable_eq_some htable
  have hbound : witness.length ≤ 2 * bits.length := by
    rw [hlen]
    exact Nat.mul_le_mul_left 2 (readQS3Fields_numVars_le hfields)
  refine ⟨witness, hbound, ?_⟩
  intro k
  have htake : (witness ++ List.replicate k false).take (2 * table.numVars) = witness := by
    rw [← hlen]
    simp
  have hv : qs3FieldsValid (table.numVars, table.numEqs, table.coefficients) = true :=
    (qs3FieldsValid_eq_true _).mpr ⟨table.coefficient_count, table.padding_zero,
      table.nonconstant_rows⟩
  simp [qs3PaddedVerifier, qs3CheckPaddedAssignment, hfields, hv, htake, witness, qs3CheckAssignment,
    (qs3EvalAll_eq_true table a).2 ha]

/-- The exact QS₃ bitstring language belongs to Frontier's NP. -/
theorem encodedQS3Language_mem_frontierNP :
    encodedQS3Language ∈ Cslib.Complexity.NP encBits :=
  ⟨Polynomial.C 2 * Polynomial.X, qs3PaddedVerifier, qs3PaddedVerifier_computableInPolyTime,
    Cslib.Complexity.IsVerifier.of_padding
      (fun bits witness _ h => qs3PaddedVerifier_sound bits witness h)
      (fun bits hb => by
        simpa only [encBits_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          using qs3PaddedVerifier_complete bits hb)⟩

end PCP.HPS.QuadEq
