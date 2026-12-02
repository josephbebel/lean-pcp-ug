import UniqueGames.ConstantRegime.CompressedQary.Canonical.Table

/-!
# Canonical transport for output-shift quotient table labels

The sampled incidence cross edge transports a raw long-code table by translating its input query.
This file lifts that raw bijection to canonical folded tables modulo global output shifts.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q R : ℕ} [NeZero q]

/-- Translate a long-code table by an additive query shift. -/
def canonicalRawTableTransport
    (η : LongCodePoint q R) (F : LongCodeFunc q R) : LongCodeFunc q R :=
  fun y => F (y - η)

/-- Query transport commutes with global output shifts. -/
theorem canonicalRawTableTransport_outputShift
    (η : LongCodePoint q R) (c : LongCodeValue q) (F : LongCodeFunc q R) :
    canonicalRawTableTransport (q := q) η (longCodeOutputShift c F) =
      longCodeOutputShift c (canonicalRawTableTransport (q := q) η F) := by
  rfl

/-- Translating the domain preserves foldedness. -/
theorem canonicalRawTableTransport_folded
    (η : LongCodePoint q R) (F : LongCodeFunc q R)
    (hF : LongCodeFolded (q := q) (R := R) F) :
    LongCodeFolded (q := q) (R := R) (canonicalRawTableTransport η F) := by
  intro x c
  unfold canonicalRawTableTransport
  have hpoint :
      x + longCodeConstPoint (q := q) (R := R) c - η =
        (x - η) + longCodeConstPoint (q := q) (R := R) c := by
    funext i
    simp [longCodeConstPoint]
    abel
  rw [hpoint]
  exact hF (x - η) c

theorem canonicalRawTableTransport_neg_transport
    (η : LongCodePoint q R) (F : LongCodeFunc q R) :
    canonicalRawTableTransport (q := q) (-η)
        (canonicalRawTableTransport (q := q) η F) = F := by
  funext x
  unfold canonicalRawTableTransport
  congr 1
  funext i
  simp

theorem canonicalRawTableTransport_transport_neg
    (η : LongCodePoint q R) (F : LongCodeFunc q R) :
    canonicalRawTableTransport (q := q) η
        (canonicalRawTableTransport (q := q) (-η) F) = F := by
  funext x
  unfold canonicalRawTableTransport
  congr 1
  funext i
  simp

/-- Raw query translation is a bijection on long-code tables. -/
def canonicalRawTableTransportEquiv
    (η : LongCodePoint q R) : LongCodeFunc q R ≃ LongCodeFunc q R where
  toFun := canonicalRawTableTransport (q := q) η
  invFun := canonicalRawTableTransport (q := q) (-η)
  left_inv := canonicalRawTableTransport_neg_transport (q := q) η
  right_inv := canonicalRawTableTransport_transport_neg (q := q) η

/-- Canonicalize after raw query translation. -/
def canonicalLongCodeTransport
    (η : LongCodePoint q R)
    (T : CanonicalFoldedLongCodeTable q R) :
    CanonicalFoldedLongCodeTable q R :=
  canonFoldedLongCodeTable (q := q) (R := R)
    (canonicalRawTableTransport (q := q) η T.1)
    (canonicalRawTableTransport_folded (q := q) η T.1 T.2.1)

@[simp]
theorem canonicalLongCodeTransport_apply
    (η : LongCodePoint q R)
    (T : CanonicalFoldedLongCodeTable q R) (x : LongCodePoint q R) :
    (canonicalLongCodeTransport (q := q) η T).1 x =
      canonicalRawTableTransport (q := q) η T.1 x -
        canonicalRawTableTransport (q := q) η T.1 (0 : LongCodePoint q R) := by
  simp [canonicalLongCodeTransport]

/-- The inverse canonical transport is induced by the inverse raw query translation. -/
def canonicalLongCodeTransportEquiv
    (η : LongCodePoint q R) :
    CanonicalFoldedLongCodeTable q R ≃ CanonicalFoldedLongCodeTable q R where
  toFun := canonicalLongCodeTransport (q := q) η
  invFun := canonicalLongCodeTransport (q := q) (-η)
  left_inv := by
    intro T
    apply Subtype.ext
    funext x
    simp [canonicalLongCodeTransport, canonicalRawTableTransport, T.2.2]
  right_inv := by
    intro T
    apply Subtype.ext
    funext x
    simp [canonicalLongCodeTransport, canonicalRawTableTransport, T.2.2]

@[simp]
theorem canonicalLongCodeTransportEquiv_apply
    (η : LongCodePoint q R)
    (T : CanonicalFoldedLongCodeTable q R) :
    canonicalLongCodeTransportEquiv (q := q) η T =
      canonicalLongCodeTransport (q := q) η T :=
  rfl

/--
Canonical transport equality is exactly raw transported-table equality modulo one global output
shift.  This is the algebraic bridge from deterministic canonical edge satisfaction to shifted
cross acceptance.
-/
theorem canonicalLongCodeTransport_eq_iff_exists_outputShift
    (η : LongCodePoint q R)
    (T U : CanonicalFoldedLongCodeTable q R) :
    U = canonicalLongCodeTransport (q := q) η T ↔
      ∃ c : LongCodeValue q,
        U.1 = longCodeOutputShift (q := q) (R := R) c
          (canonicalRawTableTransport (q := q) η T.1) := by
  constructor
  · intro h
    have hcan :
        canonFoldedLongCodeTable (q := q) (R := R)
            (canonicalRawTableTransport (q := q) η T.1)
            (canonicalRawTableTransport_folded (q := q) η T.1 T.2.1)
          =
        canonFoldedLongCodeTable (q := q) (R := R) U.1 U.2.1 := by
      change canonicalLongCodeTransport (q := q) η T =
        canonFoldedLongCodeTable (q := q) (R := R) U.1 U.2.1
      rw [← h]
      exact (canonFoldedLongCodeTable_eq_self (q := q) (R := R) U).symm
    exact
      (canonFoldedLongCodeTable_eq_iff_exists_outputShift
        (q := q) (R := R)
        (canonicalRawTableTransport (q := q) η T.1) U.1
        (canonicalRawTableTransport_folded (q := q) η T.1 T.2.1) U.2.1).mp hcan
  · intro h
    have hcan :
        canonFoldedLongCodeTable (q := q) (R := R)
            (canonicalRawTableTransport (q := q) η T.1)
            (canonicalRawTableTransport_folded (q := q) η T.1 T.2.1)
          =
        canonFoldedLongCodeTable (q := q) (R := R) U.1 U.2.1 :=
      (canonFoldedLongCodeTable_eq_iff_exists_outputShift
        (q := q) (R := R)
        (canonicalRawTableTransport (q := q) η T.1) U.1
        (canonicalRawTableTransport_folded (q := q) η T.1 T.2.1) U.2.1).mpr h
    rw [canonFoldedLongCodeTable_eq_self (q := q) (R := R) U] at hcan
    exact hcan.symm

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
