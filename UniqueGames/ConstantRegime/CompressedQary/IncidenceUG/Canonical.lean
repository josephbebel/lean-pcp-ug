import UniqueGames.ConstantRegime.CompressedQary.Canonical.Transport
import UniqueGames.ConstantRegime.CompressedQary.Incidence.TableEquiv

/-!
# Canonical-slice incidence Unique Games surface

This is the deterministic Unique Games surface for the route-2 incidence verifier.  Labels are
canonical folded long-code tables, i.e. folded tables modulo global output shifts.  A sampled
edge transports a label by query translation and then canonicalizes the result.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Incidence-edge canonical transport, using the sampled additive noise as the query shift. -/
def incidenceCanonicalTransportEquiv
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r) :
    CanonicalFoldedLongCodeTable q R ≃ CanonicalFoldedLongCodeTable q R :=
  canonicalLongCodeTransportEquiv (q := q)
    (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)

@[simp]
theorem incidenceCanonicalTransportEquiv_apply
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (T : CanonicalFoldedLongCodeTable q R) :
    incidenceCanonicalTransportEquiv (q := q) (R := R) ιA e T =
      canonicalLongCodeTransport (q := q)
        (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise) T :=
  rfl

/-- Honest local dictator as a canonical folded table. -/
def canonicalLocalQuotientDictator
    (ιA : SmallLabelSpace q r ≃ Fin R) (a : SmallLabelSpace q r) :
    CanonicalFoldedLongCodeTable q R :=
  ⟨localQuotientDictator (q := q) ιA a,
    localQuotientDictator_folded (q := q) ιA a,
    by simp [localQuotientDictator, longCodeDictator]⟩

@[simp]
theorem canonicalLocalQuotientDictator_apply
    (ιA : SmallLabelSpace q r ≃ Fin R) (a : SmallLabelSpace q r)
    (x : LongCodePoint q R) :
    (canonicalLocalQuotientDictator (q := q) (R := R) (r := r) ιA a).1 x =
      localQuotientDictator (q := q) ιA a x := by
  simp [canonicalLocalQuotientDictator, localQuotientDictator, longCodeDictator]

/--
Raw query transport sends a dictator to the same dictator plus a global output shift.  The sign
matches `canonicalRawTableTransport η F y = F (y - η)`.
-/
theorem canonicalRawTableTransport_dictator
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (η : LongCodePoint q R) (a : SmallLabelSpace q r) :
    canonicalRawTableTransport (q := q) η (localQuotientDictator (q := q) ιA a) =
      longCodeOutputShift (q := q) (R := R) (-(η (ιA a)))
        (localQuotientDictator (q := q) ιA a) := by
  funext x
  simp [canonicalRawTableTransport, longCodeOutputShift, localQuotientDictator,
    longCodeDictator, sub_eq_add_neg]

/-- Canonical transport removes the dictator's label-dependent output shift. -/
theorem canonicalLongCodeTransport_dictator
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (η : LongCodePoint q R) (a : SmallLabelSpace q r) :
    canonicalLongCodeTransport (q := q) η
        (canonicalLocalQuotientDictator (q := q) (R := R) (r := r) ιA a)
      =
    canonicalLocalQuotientDictator (q := q) (R := R) (r := r) ιA a := by
  apply Subtype.ext
  funext x
  simp [canonicalLongCodeTransport_apply, canonicalLocalQuotientDictator_apply,
    canonicalRawTableTransport, localQuotientDictator, longCodeDictator, sub_eq_add_neg]

/-- Canonical incidence compressed Unique Games skeleton. -/
def affineProjectionIncidenceCanonicalUG
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal) :
    Games.Unique.UG
      (AffineProjectionIncidenceVertex G r)
      (CanonicalFoldedLongCodeTable q R)
      (AffineProjectionIncidenceCompressedEdge G r) where
  src := leftVertex
  tgt := rightVertex
  π := fun e => incidenceCanonicalTransportEquiv (q := q) (R := R) ιA e
  w := w

/--
A canonical incidence edge is satisfied exactly when the right raw representative equals the
transported left raw representative up to one global output shift.
-/
theorem incidenceCanonicalEdgeSat_iff_exists_outputShift
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R)
    (e : AffineProjectionIncidenceCompressedEdge G r) :
    (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).sat ℓ e ↔
      ∃ c : LongCodeValue q,
        (ℓ (rightVertex e)).1 =
          longCodeOutputShift (q := q) (R := R) c
            (canonicalRawTableTransport (q := q)
              (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
              (ℓ (leftVertex e)).1) := by
  change
    ℓ (rightVertex e) =
        canonicalLongCodeTransport (q := q)
          (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
          (ℓ (leftVertex e)) ↔
      ∃ c : LongCodeValue q,
        (ℓ (rightVertex e)).1 =
          longCodeOutputShift (q := q) (R := R) c
            (canonicalRawTableTransport (q := q)
              (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
              (ℓ (leftVertex e)).1)
  exact canonicalLongCodeTransport_eq_iff_exists_outputShift
    (q := q) (R := R)
    (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
    (ℓ (leftVertex e)) (ℓ (rightVertex e))

/-- Honest canonical labels induced by an affine-projection outer labeling. -/
def incidenceCanonicalHonestLabeling
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    AffineProjectionIncidenceVertex G r → CanonicalFoldedLongCodeTable q R
  | Sum.inl x =>
      canonicalLocalQuotientDictator (q := q) (R := R) (r := r) ιA
        (x.2.2.eval ((G.proj x.1 x.2.1).eval (labU x.1)))
  | Sum.inr y =>
      canonicalLocalQuotientDictator (q := q) (R := R) (r := r) ιA
        (y.2.eval (labV y.1))

/--
On every satisfied outer incidence, the canonical deterministic edge is satisfied exactly.  This
is the completeness fix: query-noise output shifts vanish after canonicalization.
-/
theorem incidenceCanonicalHonest_edge_sat_of_outer_satisfied
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (hsat : (G.proj e.u e.k).eval (labU e.u) = labV (G.edgeVertex e.u e.k)) :
    (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).sat
      (incidenceCanonicalHonestLabeling (G := G) (r := r) ιA labU labV) e := by
  dsimp [Games.Unique.UG.sat, affineProjectionIncidenceCanonicalUG,
    incidenceCanonicalHonestLabeling, leftVertex, rightVertex]
  rw [hsat]
  exact (canonicalLongCodeTransport_dictator
    (q := q) (R := R) (r := r) ιA
    (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
    (e.P.eval (labV (G.edgeVertex e.u e.k)))).symm

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
