import UniqueGames.LongCode.Basic

/-!
# Canonical folded long-code tables modulo output shifts

This file isolates the canonical representative for quotienting a folded table by a global
additive output shift.  The distinguished base query is the zero long-code point; canonical
tables are precisely the representatives whose value at that base query is zero.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Shift every output value of a long-code table by a fixed additive constant. -/
def longCodeOutputShift {q R : ℕ} [NeZero q]
    (c : LongCodeValue q) (F : LongCodeFunc q R) : LongCodeFunc q R :=
  fun x => F x + c

@[simp]
theorem longCodeOutputShift_apply {q R : ℕ} [NeZero q]
    (c : LongCodeValue q) (F : LongCodeFunc q R) (x : LongCodePoint q R) :
    longCodeOutputShift (q := q) (R := R) c F x = F x + c :=
  rfl

/-- Output shifts preserve foldedness. -/
theorem longCodeOutputShift_folded {q R : ℕ} [NeZero q]
    (c : LongCodeValue q) (F : LongCodeFunc q R)
    (hF : LongCodeFolded (q := q) (R := R) F) :
    LongCodeFolded (q := q) (R := R) (longCodeOutputShift c F) := by
  intro x d
  simp [longCodeOutputShift, hF x d]
  abel

/-- Canonical raw long-code tables, normalized to vanish at the zero query. -/
abbrev CanonicalLongCodeTable (q R : ℕ) [NeZero q] :=
  {F : LongCodeFunc q R // F (0 : LongCodePoint q R) = 0}

/-- Canonical folded long-code tables, normalized to vanish at the zero query. -/
abbrev CanonicalFoldedLongCodeTable (q R : ℕ) [NeZero q] :=
  {F : LongCodeFunc q R //
    LongCodeFolded (q := q) (R := R) F ∧ F (0 : LongCodePoint q R) = 0}

/-- Canonicalize a raw table by subtracting its value at the base query. -/
def canonLongCodeTable {q R : ℕ} [NeZero q]
  (F : LongCodeFunc q R) : CanonicalLongCodeTable q R :=
  ⟨longCodeOutputShift (q := q) (R := R) (-(F (0 : LongCodePoint q R))) F, by
    simp [longCodeOutputShift]⟩

@[simp]
theorem canonLongCodeTable_apply {q R : ℕ} [NeZero q]
    (F : LongCodeFunc q R) (x : LongCodePoint q R) :
    (canonLongCodeTable (q := q) (R := R) F).1 x =
      F x - F (0 : LongCodePoint q R) := by
  simp [canonLongCodeTable, longCodeOutputShift, sub_eq_add_neg]

/-- Canonicalize a folded table by subtracting its base value. -/
def canonFoldedLongCodeTable {q R : ℕ} [NeZero q]
    (F : LongCodeFunc q R) (hF : LongCodeFolded (q := q) (R := R) F) :
    CanonicalFoldedLongCodeTable q R :=
  ⟨(canonLongCodeTable (q := q) (R := R) F).1,
    longCodeOutputShift_folded (q := q) (R := R)
      (-(F (0 : LongCodePoint q R))) F hF,
    (canonLongCodeTable (q := q) (R := R) F).2⟩

@[simp]
theorem canonFoldedLongCodeTable_apply {q R : ℕ} [NeZero q]
    (F : LongCodeFunc q R) (hF : LongCodeFolded (q := q) (R := R) F)
    (x : LongCodePoint q R) :
    (canonFoldedLongCodeTable (q := q) (R := R) F hF).1 x =
      F x - F (0 : LongCodePoint q R) := by
  simp [canonFoldedLongCodeTable]

/-- A canonical raw table canonicalizes to itself. -/
theorem canonLongCodeTable_eq_self {q R : ℕ} [NeZero q]
    (F : CanonicalLongCodeTable q R) :
    canonLongCodeTable (q := q) (R := R) F.1 = F := by
  apply Subtype.ext
  funext x
  simp [F.2]

/-- A canonical folded table canonicalizes to itself. -/
theorem canonFoldedLongCodeTable_eq_self {q R : ℕ} [NeZero q]
    (F : CanonicalFoldedLongCodeTable q R) :
    canonFoldedLongCodeTable (q := q) (R := R) F.1 F.2.1 = F := by
  apply Subtype.ext
  funext x
  simp [F.2.2]

/--
Two raw tables have the same canonical representative exactly when they differ by one global
output shift.
-/
theorem canonLongCodeTable_eq_iff_exists_outputShift {q R : ℕ} [NeZero q]
    (F G : LongCodeFunc q R) :
    canonLongCodeTable (q := q) (R := R) F =
        canonLongCodeTable (q := q) (R := R) G ↔
      ∃ c : LongCodeValue q, G = longCodeOutputShift (q := q) (R := R) c F := by
  constructor
  · intro h
    refine ⟨G (0 : LongCodePoint q R) - F (0 : LongCodePoint q R), ?_⟩
    funext x
    have hval := congrArg Subtype.val h
    have hx := congrFun hval x
    have hx' : F x - F (0 : LongCodePoint q R) =
        G x - G (0 : LongCodePoint q R) := by
      simpa using hx
    calc
      G x = (G x - G (0 : LongCodePoint q R)) + G (0 : LongCodePoint q R) := by
        abel
      _ = (F x - F (0 : LongCodePoint q R)) + G (0 : LongCodePoint q R) := by
        rw [← hx']
      _ = longCodeOutputShift (q := q) (R := R)
          (G (0 : LongCodePoint q R) - F (0 : LongCodePoint q R)) F x := by
        simp [longCodeOutputShift]
        abel
  · rintro ⟨c, rfl⟩
    apply Subtype.ext
    funext x
    simp [longCodeOutputShift]

/-- Canonicalization removes a global output shift. -/
theorem canonLongCodeTable_outputShift {q R : ℕ} [NeZero q]
    (c : LongCodeValue q) (F : LongCodeFunc q R) :
    canonLongCodeTable (q := q) (R := R) (longCodeOutputShift c F) =
      canonLongCodeTable (q := q) (R := R) F := by
  rw [canonLongCodeTable_eq_iff_exists_outputShift]
  refine ⟨-c, ?_⟩
  funext x
  simp [longCodeOutputShift]

/-- Folded canonical equality is equality modulo one global output shift. -/
theorem canonFoldedLongCodeTable_eq_iff_exists_outputShift {q R : ℕ} [NeZero q]
    (F G : LongCodeFunc q R)
    (hF : LongCodeFolded (q := q) (R := R) F)
    (hG : LongCodeFolded (q := q) (R := R) G) :
    canonFoldedLongCodeTable (q := q) (R := R) F hF =
        canonFoldedLongCodeTable (q := q) (R := R) G hG ↔
      ∃ c : LongCodeValue q, G = longCodeOutputShift (q := q) (R := R) c F := by
  constructor
  · intro h
    have hraw :
        canonLongCodeTable (q := q) (R := R) F =
          canonLongCodeTable (q := q) (R := R) G := by
      apply Subtype.ext
      simpa [canonFoldedLongCodeTable] using congrArg Subtype.val h
    exact (canonLongCodeTable_eq_iff_exists_outputShift (q := q) (R := R) F G).mp hraw
  · intro h
    apply Subtype.ext
    have hraw :=
      (canonLongCodeTable_eq_iff_exists_outputShift (q := q) (R := R) F G).mpr h
    simpa [canonFoldedLongCodeTable] using congrArg Subtype.val hraw

end

end UniqueGames.ConstantRegime
