import UniqueGames.ConstantRegime.Reductions.Max3LINCertificate
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterGapFromMax3LINRao

/-!
# Source PCP certificates to affine projection outer gap families

This file is the source-level ConstantRegime endpoint for the PCP and parallel-repetition work:
a uniform bounded-occurrence MAX-3LIN PCP certificate feeds the Max-3LIN-to-affine-projection
construction and the concrete Rao tensor-repetition finalization.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

universe u v w

namespace SourceUniformBoundedOccurrenceMax3LINPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
A uniform bounded-occurrence MAX-3LIN PCP certificate, followed by the local affine-projection
conversion and Rao tensor repetition, gives the reduction-facing affine projection outer gap
family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  H.toBoundedOccurrenceMax3LINHardness.affineProjectionOuterGapReductionFamilyRao
    (by
      intro η hη φ
      change Nonempty (H.reduce η hη φ).I.Constraint
      infer_instance)

end SourceUniformBoundedOccurrenceMax3LINPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
