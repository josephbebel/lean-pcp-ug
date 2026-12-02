import PCP.HPS.FrontierParser

/-! Polynomial-time shape validation for the exact QS₃ wire format. -/

namespace PCP.HPS.QuadEq

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev QS3Fields := ℕ × ℕ × List (ZMod 3)

abbrev encQS3Fields : QS3Fields ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList (encZMod 3)))

theorem rangeAll_computableInPolyTime {α : Type} {enc : α ↪ List Bool} {bound : α → ℕ}
    {test : α → ℕ → Bool} (hb : ComputableInPolyTime bound enc encUnary)
    (ht : ComputableInPolyTime (fun p : α × ℕ => test p.1 p.2)
      (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (bound x)).all (test x)) enc encBool :=
  allWithInput (unary_range' hb) ht

theorem rangeAny_computableInPolyTime {α : Type} {enc : α ↪ List Bool} {bound : α → ℕ}
    {test : α → ℕ → Bool} (hb : ComputableInPolyTime bound enc encUnary)
    (ht : ComputableInPolyTime (fun p : α × ℕ => test p.1 p.2)
      (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (bound x)).any (test x)) enc encBool :=
  anyWithInput (unary_range' hb) ht

abbrev encQS3Row := encPair encQS3Fields encUnary
abbrev encQS3Linear := encPair encQS3Row encUnary
abbrev encQS3Quadratic := encPair encQS3Linear encUnary

def qs3LinearCoeff (p : (QS3Fields × ℕ) × ℕ) : ZMod 3 :=
  qs3Get p.1.1.2.2 (p.1.2 * qs3RowWidth p.1.1.1 + 1 + p.2)

def qs3QuadraticCoeff (p : ((QS3Fields × ℕ) × ℕ) × ℕ) : ZMod 3 :=
  qs3Get p.1.1.1.2.2
    (p.1.1.2 * qs3RowWidth p.1.1.1.1 + (1 + p.1.1.1.1 + p.1.2 * p.1.1.1.1 + p.2))

theorem qs3LinearCoeff_computableInPolyTime :
    ComputableInPolyTime qs3LinearCoeff encQS3Linear (encZMod 3) := by
  have hrow := fst encQS3Row encUnary
  have hn := hrow.fst'.fst'
  have hw := qs3RowWidth_computableInPolyTime.comp hn
  have haddr := unary_add' (unary_add' (unary_mul' hrow.snd' hw) (const 1))
    (snd encQS3Row encUnary)
  exact qs3Get_computableInPolyTime.comp (hrow.fst'.snd'.snd'.prod haddr)

theorem qs3QuadraticCoeff_computableInPolyTime :
    ComputableInPolyTime qs3QuadraticCoeff encQS3Quadratic (encZMod 3) := by
  have hlinear := fst encQS3Linear encUnary
  have hrow := hlinear.fst'
  have hn := hrow.fst'.fst'
  have hw := qs3RowWidth_computableInPolyTime.comp hn
  have haddr := unary_add' (unary_mul' hrow.snd' hw)
    (unary_add' (unary_add' (unary_add' (const 1) hn)
      (unary_mul' hlinear.snd' hn)) (snd encQS3Linear encUnary))
  exact qs3Get_computableInPolyTime.comp (hrow.fst'.snd'.snd'.prod haddr)

def qs3PaddingValid (fields : QS3Fields) : Bool :=
  (List.range fields.2.1).all fun e =>
    (List.range fields.1).all fun i =>
      (List.range fields.1).all fun j =>
        decide (i < j) || decide (qs3QuadraticCoeff (((fields, e), i), j) = 0)

theorem qs3PaddingValid_eq_true (fields : QS3Fields) :
    qs3PaddingValid fields = true ↔ qs3PaddingZero fields.1 fields.2.1 fields.2.2 := by
  simp only [qs3PaddingValid, qs3PaddingZero, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h e i j hij
    exact (h e e.isLt i i.isLt j j.isLt).resolve_left hij
  · intro h e he i hi j hj
    by_cases hij : i < j
    · exact Or.inl hij
    · exact Or.inr (h ⟨e, he⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij)

theorem qs3PaddingValid_computableInPolyTime :
    ComputableInPolyTime qs3PaddingValid encQS3Fields encBool := by
  unfold qs3PaddingValid
  apply rangeAll_computableInPolyTime (test := fun fields e =>
    (List.range fields.1).all fun i => (List.range fields.1).all fun j =>
      decide (i < j) || decide (qs3QuadraticCoeff (((fields, e), i), j) = 0))
    (snd encUnary (encPair encUnary (encList (encZMod 3))) |>.fst')
  apply rangeAll_computableInPolyTime (test := fun p i =>
    (List.range p.1.1).all fun j =>
      decide (i < j) || decide (qs3QuadraticCoeff ((p, i), j) = 0))
    (fst encQS3Fields encUnary |>.fst')
  apply rangeAll_computableInPolyTime (test := fun p j =>
    decide (p.2 < j) || decide (qs3QuadraticCoeff (p, j) = 0))
    (fst encQS3Row encUnary |>.fst'.fst')
  have hlt := unary_lt' (fst encQS3Linear encUnary |>.snd') (snd encQS3Linear encUnary)
  have hzero : ComputableInPolyTime (fun a : ZMod 3 => decide (a = 0)) (encZMod 3) encBool :=
    of_finite _
  exact bool_or.comp (hlt.prod (hzero.comp qs3QuadraticCoeff_computableInPolyTime))

def qs3RowNonconstant (p : QS3Fields × ℕ) : Bool :=
  ((List.range p.1.1).any fun i => decide (qs3LinearCoeff (p, i) ≠ 0)) ||
    ((List.range p.1.1).any fun i => (List.range p.1.1).any fun j =>
      decide (i < j) && decide (qs3QuadraticCoeff ((p, i), j) ≠ 0))

def qs3RowsNonconstantValid (fields : QS3Fields) : Bool :=
  (List.range fields.2.1).all fun e => qs3RowNonconstant (fields, e)

theorem qs3RowsNonconstantValid_eq_true (fields : QS3Fields) :
    qs3RowsNonconstantValid fields = true ↔
      qs3RowsNonconstant fields.1 fields.2.1 fields.2.2 := by
  simp only [qs3RowsNonconstantValid, qs3RowNonconstant, qs3RowsNonconstant,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h e
    obtain ⟨i, hi, hn⟩ | ⟨i, hi, j, hj, hij, hn⟩ := h e e.isLt
    · exact Or.inl ⟨⟨i, hi⟩, hn⟩
    · exact Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hn⟩
  · intro h e he
    obtain ⟨i, hn⟩ | ⟨i, j, hij, hn⟩ := h ⟨e, he⟩
    · exact Or.inl ⟨i, i.isLt, hn⟩
    · exact Or.inr ⟨i, i.isLt, j, j.isLt, hij, hn⟩

theorem qs3RowNonconstant_computableInPolyTime :
    ComputableInPolyTime qs3RowNonconstant encQS3Row encBool := by
  have hn := (fst encQS3Fields encUnary).fst'
  have hnonzero : ComputableInPolyTime (fun a : ZMod 3 => decide (a ≠ 0)) (encZMod 3) encBool :=
    of_finite _
  have hlin := rangeAny_computableInPolyTime
    (test := fun p i => decide (qs3LinearCoeff (p, i) ≠ 0))
    hn (hnonzero.comp qs3LinearCoeff_computableInPolyTime)
  have hlt := unary_lt' (fst encQS3Linear encUnary |>.snd') (snd encQS3Linear encUnary)
  have hquad := rangeAny_computableInPolyTime (test := fun p j =>
    decide (p.2 < j) && decide (qs3QuadraticCoeff (p, j) ≠ 0))
    (fst encQS3Row encUnary |>.fst'.fst')
    (bool_and' hlt (hnonzero.comp qs3QuadraticCoeff_computableInPolyTime))
  have hquads := rangeAny_computableInPolyTime (test := fun p i =>
    (List.range p.1.1).any fun j =>
      decide (i < j) && decide (qs3QuadraticCoeff ((p, i), j) ≠ 0)) hn hquad
  exact bool_or.comp (hlin.prod hquads)

theorem qs3RowsNonconstantValid_computableInPolyTime :
    ComputableInPolyTime qs3RowsNonconstantValid encQS3Fields encBool :=
  rangeAll_computableInPolyTime (test := fun p e => qs3RowNonconstant (p, e))
    (snd encUnary (encPair encUnary (encList (encZMod 3))) |>.fst')
    qs3RowNonconstant_computableInPolyTime

def qs3FieldsValid (fields : QS3Fields) : Bool :=
  qs3FieldsCountValid fields && qs3PaddingValid fields && qs3RowsNonconstantValid fields

theorem qs3FieldsValid_eq_true (fields : QS3Fields) :
    qs3FieldsValid fields = true ↔
      fields.2.2.length = fields.2.1 * qs3RowWidth fields.1 ∧
        qs3PaddingZero fields.1 fields.2.1 fields.2.2 ∧
        qs3RowsNonconstant fields.1 fields.2.1 fields.2.2 := by
  simp only [qs3FieldsValid, qs3FieldsCountValid, Bool.and_eq_true, decide_eq_true_eq,
    qs3PaddingValid_eq_true, qs3RowsNonconstantValid_eq_true, and_assoc]

theorem qs3FieldsValid_computableInPolyTime :
    ComputableInPolyTime qs3FieldsValid encQS3Fields encBool :=
  bool_and' (bool_and' qs3FieldsCountValid_computableInPolyTime qs3PaddingValid_computableInPolyTime)
    qs3RowsNonconstantValid_computableInPolyTime

theorem decodeTable_eq_some_of_readQS3Fields {bits : List Bool} {fields : QS3Fields}
    (hparse : readQS3Fields bits = some fields) (hvalid : qs3FieldsValid fields = true) :
    ∃ table : CoefficientTable, decodeTable bits = some table ∧
      (table.numVars, table.numEqs, table.coefficients) = fields := by
  obtain ⟨n, s, coefficients⟩ := fields
  obtain ⟨hcount, hpadding, hrows⟩ := (qs3FieldsValid_eq_true _).mp hvalid
  refine ⟨⟨n, s, coefficients, hcount, hpadding, hrows⟩, ?_, rfl⟩
  rw [decodeTable_eq_readQS3Fields]
  simp only [hparse, Option.bind_eq_bind, Option.bind_some, dite_true, hcount, hpadding, hrows]

theorem readQS3Fields_of_decodeTable_eq_some {bits : List Bool} {table : CoefficientTable}
    (h : decodeTable bits = some table) :
    readQS3Fields bits = some (table.numVars, table.numEqs, table.coefficients) := by
  rw [decodeTable_eq_readQS3Fields] at h
  cases hparse : readQS3Fields bits with
  | none => simp [hparse] at h
  | some fields =>
    obtain ⟨n, s, coefficients⟩ := fields
    by_cases hcount : coefficients.length = s * qs3RowWidth n
    · by_cases hpadding : qs3PaddingZero n s coefficients
      · by_cases hrows : qs3RowsNonconstant n s coefficients
        · simp [hparse, hcount, hpadding, hrows] at h
          subst table
          rfl
        · simp [hparse, hcount, hpadding, hrows] at h
      · simp [hparse, hcount, hpadding] at h
    · simp [hparse, hcount] at h

theorem readQS3Fields_numVars_le {bits : List Bool} {fields : QS3Fields}
    (hparse : readQS3Fields bits = some fields) : fields.1 ≤ bits.length := by
  unfold readQS3Fields readQS3Headers at hparse
  cases hfirst : readUnary bits with
  | none => simp [hfirst] at hparse
  | some first =>
    obtain ⟨n, rest⟩ := first
    have hn : n ≤ bits.length := by
      rw [readUnary_eq_prefixScan] at hfirst
      dsimp at hfirst
      split at hfirst
      · have hlen := (Prod.mk.inj (Option.some.inj hfirst)).1
        omega
      · contradiction
    cases hsecond : readUnary rest with
    | none => simp [hfirst, hsecond] at hparse
    | some second =>
      obtain ⟨s, payload⟩ := second
      cases hcoeff : readCoeffs payload with
      | none => simp [hfirst, hsecond, hcoeff] at hparse
      | some coeff =>
        simp [hfirst, hsecond, hcoeff] at hparse
        subst fields
        exact hn

end PCP.HPS.QuadEq
