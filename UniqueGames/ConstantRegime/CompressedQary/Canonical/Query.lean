import UniqueGames.ConstantRegime.CompressedQary.Incidence.TableEquiv

/-!
# Canonical local queries

This file records the query-level canonical slice for the sampled-equality expansion.  A raw
local query is a function on the small quotient-label space.  Quotienting by global additive
output shifts is represented by fixing the zero small label to have query value zero.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section

variable {q r R : ℕ} [NeZero q]

/-- Add a global output shift to a raw small query. -/
def _root_.UniqueGames.SmallQuery.addConstRawQuery (c : LongCodeValue q) (x : SmallQuery q r) : SmallQuery q r :=
  fun a => x a + c
open UniqueGames.SmallQuery

/-- The output shift of a raw query, measured at the zero small label. -/
def _root_.UniqueGames.SmallQuery.queryShift (x : SmallQuery q r) : LongCodeValue q :=
  x 0

/-- Raw canonical representative: subtract the base query value. -/
def _root_.UniqueGames.SmallQuery.canonQueryRaw (x : SmallQuery q r) : SmallQuery q r :=
  fun a => x a - queryShift x

/-- Canonical local queries are raw queries whose zero small-label coordinate is zero. -/
abbrev _root_.UniqueGames.SmallQuery.CanonQuery (q r : ℕ) [NeZero q] :=
  {x : SmallQuery q r // x 0 = 0}

instance _root_.UniqueGames.SmallQuery.instDecidableEqCanonQuery : DecidableEq (CanonQuery q r) := by
  classical
  infer_instance

instance _root_.UniqueGames.SmallQuery.instFintypeCanonQuery : Fintype (CanonQuery q r) := by
  classical
  infer_instance

/-- The zero raw query as a canonical query. -/
def _root_.UniqueGames.SmallQuery.zeroCanonQuery : CanonQuery q r :=
  ⟨0, rfl⟩

instance _root_.UniqueGames.SmallQuery.instNonemptyCanonQuery : Nonempty (CanonQuery q r) :=
  ⟨zeroCanonQuery (q := q) (r := r)⟩

/-- Canonicalize a raw query. -/
def _root_.UniqueGames.SmallQuery.canonQuery (x : SmallQuery q r) : CanonQuery q r :=
  ⟨canonQueryRaw x, by
    simp [canonQueryRaw, queryShift]⟩

@[simp]
theorem _root_.UniqueGames.SmallQuery.canonQuery_val (x : SmallQuery q r) :
    (canonQuery x).val = canonQueryRaw x :=
  rfl

@[simp]
theorem _root_.UniqueGames.SmallQuery.queryShift_addConstRawQuery (c : LongCodeValue q) (x : SmallQuery q r) :
    queryShift (addConstRawQuery c x) = queryShift x + c :=
  rfl

theorem _root_.UniqueGames.SmallQuery.canonQueryRaw_addConstRawQuery
    (c : LongCodeValue q) (x : SmallQuery q r) :
    canonQueryRaw (addConstRawQuery c x) = canonQueryRaw x := by
  funext a
  simp [canonQueryRaw, addConstRawQuery, queryShift]

@[simp]
theorem _root_.UniqueGames.SmallQuery.canonQuery_addConstRawQuery
    (c : LongCodeValue q) (x : SmallQuery q r) :
    canonQuery (addConstRawQuery c x) = canonQuery x := by
  ext a
  simp [canonQuery, canonQueryRaw_addConstRawQuery]

/-- A raw query is its canonical representative plus its base-coordinate shift. -/
theorem _root_.UniqueGames.SmallQuery.rawQuery_eq_canon_add_shift (x : SmallQuery q r) :
    x = addConstRawQuery (queryShift x) (canonQuery x).val := by
  funext a
  simp [addConstRawQuery, canonQuery, canonQueryRaw, queryShift]

/-- Raw queries split uniquely into a canonical query and a global output shift. -/
def _root_.UniqueGames.SmallQuery.rawQueryCanonShiftEquiv :
    SmallQuery q r ≃ CanonQuery q r × LongCodeValue q where
  toFun x := (canonQuery x, queryShift x)
  invFun p := addConstRawQuery p.2 p.1.val
  left_inv x := by
    exact (rawQuery_eq_canon_add_shift (q := q) (r := r) x).symm
  right_inv p := by
    rcases p with ⟨x, c⟩
    apply Prod.ext
    · change canonQuery (addConstRawQuery c x.val) = x
      ext a
      simp [canonQuery, canonQueryRaw, addConstRawQuery, queryShift, x.2]
    · change queryShift (addConstRawQuery c x.val) = c
      simp [queryShift, addConstRawQuery, x.2]

@[simp]
theorem _root_.UniqueGames.SmallQuery.rawQueryCanonShiftEquiv_apply (x : SmallQuery q r) :
    rawQueryCanonShiftEquiv (q := q) (r := r) x = (canonQuery x, queryShift x) :=
  rfl

@[simp]
theorem _root_.UniqueGames.SmallQuery.rawQueryCanonShiftEquiv_symm_apply
    (x : CanonQuery q r) (c : LongCodeValue q) :
    (rawQueryCanonShiftEquiv (q := q) (r := r)).symm (x, c) =
      addConstRawQuery c x.val :=
  rfl

theorem _root_.UniqueGames.SmallQuery.canonQuery_eq_of_base_zero
    (x : SmallQuery q r) (hx : x 0 = 0) :
    canonQuery x = ⟨x, hx⟩ := by
  ext a
  simp [canonQuery, canonQueryRaw, queryShift, hx]

@[simp]
theorem _root_.UniqueGames.SmallQuery.canonQuery_val_eq_self (x : CanonQuery q r) :
    canonQuery x.val = x := by
  cases x with
  | mk val base_zero =>
      exact canonQuery_eq_of_base_zero (q := q) (r := r) val base_zero

/-- Extend a canonical-query labeling to a folded raw-query table. -/
def _root_.UniqueGames.SmallQuery.foldExtend
    (L : CanonQuery q r → LongCodeValue q)
    (x : SmallQuery q r) : LongCodeValue q :=
  L (canonQuery x) + queryShift x

@[simp]
theorem _root_.UniqueGames.SmallQuery.foldExtend_canon
    (L : CanonQuery q r → LongCodeValue q)
    (x : CanonQuery q r) :
    foldExtend L x.val = L x := by
  simp [foldExtend, queryShift, x.2]

/-- The folded extension is equivariant under global output shifts. -/
theorem _root_.UniqueGames.SmallQuery.foldExtend_folded
    (L : CanonQuery q r → LongCodeValue q)
    (x : SmallQuery q r) (c : LongCodeValue q) :
    foldExtend L (addConstRawQuery c x) = foldExtend L x + c := by
  simp [foldExtend, add_assoc]

theorem _root_.UniqueGames.SmallQuery.smallQueryLongCodePointEquiv_add
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (x y : SmallQuery q r) :
    AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := q) (r := r) ιA (x + y)
      =
    AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := q) (r := r) ιA x +
      AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := q) (r := r) ιA y := by
  funext i
  rfl

theorem _root_.UniqueGames.SmallQuery.smallQueryLongCodePointEquiv_symm_add_const
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (x : LongCodePoint q R) (c : LongCodeValue q) :
    (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := q) (r := r) ιA).symm
        (x + longCodeConstPoint (q := q) (R := R) c)
      =
    addConstRawQuery c
      ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
        (q := q) (r := r) ιA).symm x) := by
  funext a
  simp [addConstRawQuery, longCodeConstPoint]

/-- The long-code table induced by a canonical-query labeling is folded. -/
theorem _root_.UniqueGames.SmallQuery.foldExtend_toLongCode_folded
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (L : CanonQuery q r → LongCodeValue q) :
    LongCodeFolded
      (fun x : LongCodePoint q R =>
        foldExtend L
          ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
            (q := q) (r := r) ιA).symm x)) := by
  intro x c
  change
    foldExtend L
        ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := q) (r := r) ιA).symm
          (x + longCodeConstPoint (q := q) (R := R) c))
      =
    foldExtend L
        ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := q) (r := r) ιA).symm x) + c
  rw [smallQueryLongCodePointEquiv_symm_add_const]
  exact foldExtend_folded (q := q) (r := r) L
    ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
      (q := q) (r := r) ιA).symm x) c

end

end

end UniqueGames.ConstantRegime
