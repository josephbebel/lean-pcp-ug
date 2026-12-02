import UniqueGames.ConstantRegime.Reductions.Max3LINCertificate

/-!
# PCP occurrence-growth front-end facts

This file records a PCP-side growth diagnostic: an abstract source-uniform
occurrence bound has no intrinsic quantitative content, because it can always
be weakened to any larger bound.  Any ordinary-soundness Rao/Mossel scalar
feasibility theorem must therefore use growth information from the concrete PCP
construction, not just the bare certificate field.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

universe u w

namespace SourceUniformBoundedOccurrenceMax3LINPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
The occurrence-bound field of a source-uniform bounded-occurrence Max-3LIN PCP
certificate can be replaced by any pointwise larger bound.

This is the formal version of the occurrence-bound weakening observation in
the PCP front-end growth audit: no useful quantitative growth theorem can be
extracted from the abstract field alone, since the same reduction remains a
valid certificate after arbitrarily inflating the bound.
-/
def weakenOccurrenceBound
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w}
      Source IsYes)
    (B' : (η : ℝ) → 0 < η → ℕ)
    (hB : ∀ (η : ℝ) (hη : 0 < η), H.occurrenceBound η hη ≤ B' η hη) :
    SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w}
      Source IsYes where
  reduce := H.reduce
  occurrenceBound := B'
  completenessValue := H.completenessValue
  soundnessValue := H.soundnessValue
  boundedOccurrence := by
    intro η hη φ x
    exact (H.boundedOccurrence η hη φ x).trans (hB η hη)

end SourceUniformBoundedOccurrenceMax3LINPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
