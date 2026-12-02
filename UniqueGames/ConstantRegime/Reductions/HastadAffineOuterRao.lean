import UniqueGames.ConstantRegime.Reductions.PCPAffineOuterRao
import UniqueGames.ConstantRegime.Reductions.HastadUniformization

/-!
# Håstad source certificates to Rao affine projection outer families

This file gives the front-door endpoints for the ConstantRegime outer layer.  Once a Håstad
source composition is equipped with denominator-cleared sample multiplicities and a source-uniform
occurrence bound, it directly produces the affine-projection outer gap family used downstream.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PCPMax3LIN

open PCP.Hastad

universe u w

variable {Source : Type w} {IsYes : Source → Prop}

namespace SourceHastadSampleMultiplicityUniformizationData

variable {H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/--
Projection-game Håstad sample multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceHastadSampleMultiplicityUniformizationData H S) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceHastadSampleMultiplicityUniformizationData

namespace SourceHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/--
Projection-game edge and rational-noise multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceHastadBoundedEdgeNoiseMultiplicityData H S) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceHastadBoundedEdgeNoiseMultiplicityData

namespace SourceEdgeHastadSampleMultiplicityUniformizationData

variable {H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/--
Edge-projection Håstad sample multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceEdgeHastadSampleMultiplicityUniformizationData H S) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceEdgeHastadSampleMultiplicityUniformizationData

namespace SourceEdgeHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes} {S : GapNoiseSchedule}

/--
Edge-projection hidden-edge and rational-noise multiplicities with a uniform occurrence bound give
the Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceEdgeHastadBoundedEdgeNoiseMultiplicityData H S) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceEdgeHastadBoundedEdgeNoiseMultiplicityData

namespace SourceUniqueHastadSampleMultiplicityUniformizationData

variable {H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes}

/--
Unique-game Håstad sample multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceUniqueHastadSampleMultiplicityUniformizationData H) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceUniqueHastadSampleMultiplicityUniformizationData

namespace SourceUniqueHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes}

/--
Unique-game edge and rational-noise multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceUniqueHastadBoundedEdgeNoiseMultiplicityData

namespace SourceEdgeUniqueHastadSampleMultiplicityUniformizationData

variable {H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes}

/--
Edge-unique Håstad sample multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceEdgeUniqueHastadSampleMultiplicityUniformizationData H) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceEdgeUniqueHastadSampleMultiplicityUniformizationData

namespace SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData

variable {H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes}

/--
Edge-unique hidden-edge and rational-noise multiplicities with a uniform occurrence bound give the
Rao-instantiated affine projection outer gap family.
-/
def toAffineProjectionOuterGapReductionFamilyRao
    (D : SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData H) :
    AffineProjectionOuterGapReductionFamily.{u, u, w} 2 Source IsYes :=
  D.toSourceUniformBoundedOccurrenceMax3LINPCPCertificate
    |>.toAffineProjectionOuterGapReductionFamilyRao

end SourceEdgeUniqueHastadBoundedEdgeNoiseMultiplicityData

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
