import UniqueGames.ConstantRegime.CompressedQary.Core.ChartedQuotientPatch

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.SeparatingMultiQuotient

Separating multi-quotient patches.

This is a calibration layer for the quotient-patch framework.  If a tuple of quotient maps has an
injective combined evaluation map, then any tuple in its image decodes to a unique global affine
label.  This is not the final low-density Grassmann stitching theorem, but it validates the
positive algebraic model in the separating case.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
A tuple of quotient patches whose combined map `F_q^m → (F_q^r)^t` is injective.
-/
structure SeparatingMultiQuotientPatch (q m r t : ℕ) [NeZero q] where
  qs : Fin t → QuotientPatch q m r
  combined_injective :
    Function.Injective (fun lam : AffineLabelSpace q m => fun j => (qs j).eval lam)

namespace SeparatingMultiQuotientPatch

variable {q m r t : ℕ} [NeZero q]

/-- Combined evaluation of all quotients in a separating multi-patch. -/
def combinedEval
    (P : SeparatingMultiQuotientPatch q m r t)
    (lam : AffineLabelSpace q m) : Fin t → SmallLabelSpace q r :=
  fun j => (P.qs j).eval lam

/-- The image of the combined quotient map. -/
def image
    (P : SeparatingMultiQuotientPatch q m r t) :
    Set (Fin t → SmallLabelSpace q r) :=
  Set.range P.combinedEval

/-- Decode a tuple known to lie in the combined image. -/
def decode
    (P : SeparatingMultiQuotientPatch q m r t)
    (b : Fin t → SmallLabelSpace q r) (hb : b ∈ P.image) : AffineLabelSpace q m :=
  Classical.choose (show ∃ lam, P.combinedEval lam = b from by
    simp [image] at hb
    exact hb)

@[simp]
theorem combinedEval_decode
    (P : SeparatingMultiQuotientPatch q m r t)
    (b : Fin t → SmallLabelSpace q r) (hb : b ∈ P.image) :
    P.combinedEval (P.decode b hb) = b := by
  exact Classical.choose_spec (show ∃ lam, P.combinedEval lam = b from by
    simp [image] at hb
    exact hb)

@[simp]
theorem decode_combinedEval
    (P : SeparatingMultiQuotientPatch q m r t)
    (lam : AffineLabelSpace q m) :
    P.decode (P.combinedEval lam) ⟨lam, rfl⟩ = lam := by
  exact P.combined_injective
    (combinedEval_decode P (P.combinedEval lam) ⟨lam, rfl⟩)

end SeparatingMultiQuotientPatch

end

end UniqueGames.ConstantRegime
