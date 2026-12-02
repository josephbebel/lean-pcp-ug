import UniqueGames.ConstantRegime.Reductions.PCPAffineOuterRao
import UniqueGames.ConstantRegime.Reductions.StartingPCPData
import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.FixedAlphabetFrontier

/-!
# Source PCP certificates to fixed-alphabet Unique Games outputs

This file names the final source-level target while keeping the external PCP/reduction data
separate from the compressed inner compiler.

The source certificate supplies a Rao-instantiated binary affine-projection outer family.
The compiler interface requires finite Unique Games outputs with source-independent alphabet
bounds. Supplying such a compiler gives the conditional fixed-alphabet conclusion from either
of the two source-level PCP certificate interfaces.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v w

/--
Final source-level fixed-alphabet Unique Games conclusion.

For every completeness error `ε > 0` and soundness target `δ > 0`, it outputs a finite Unique
Games gap family whose vertex/edge sizes are bounded by `size ε δ φ` and whose label alphabet is
bounded independently of the source instance `φ`.
-/
structure SourceFixedAlphabetUGCTheorem
    (Source : Type w) (IsYes : Source → Prop) where
  size : ℝ → ℝ → Source → ℕ
  output :
    ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (size ε δ) ε δ

/--
Compressed inner compiler from binary affine-projection outer families to fixed-alphabet Unique
Games outputs.

The interface separates the external PCP theorem from compilation and requires the label bound
together with the compiled Unique Games family.
-/
structure AffineProjectionOuterToFixedAlphabetUGCCompiler
    (Source : Type w) (IsYes : Source → Prop) where
  size : ℝ → ℝ → Source → ℕ
  compile :
    ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes →
        LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (size ε δ) ε δ

namespace AffineProjectionOuterToFixedAlphabetUGCCompiler

variable {Source : Type w} {IsYes : Source → Prop}

/-- Run an affine-outer compiler on a concrete affine-projection outer reduction family. -/
def toSourceFixedAlphabetUGCTheorem
    (compiler :
      AffineProjectionOuterToFixedAlphabetUGCCompiler.{u, v, w} Source IsYes)
    (F : AffineProjectionOuterGapReductionFamily.{u, v, w} 2 Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes where
  size := compiler.size
  output := by
    intro ε δ hε hδ
    exact compiler.compile hε hδ F

end AffineProjectionOuterToFixedAlphabetUGCCompiler

namespace PCPMax3LIN

namespace SourceUniformBoundedOccurrenceMax3LINPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
Uniform bounded-occurrence MAX-3LIN source PCP certificate, composed with the compressed
affine-outer compiler, gives the full fixed-alphabet Unique Games output family.
-/
def toFixedAlphabetUGCTheorem
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{u, w} Source IsYes)
    (compiler :
      AffineProjectionOuterToFixedAlphabetUGCCompiler.{u, u, w} Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  compiler.toSourceFixedAlphabetUGCTheorem
    H.toAffineProjectionOuterGapReductionFamilyRao

end SourceUniformBoundedOccurrenceMax3LINPCPCertificate

namespace SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
Starting edge-unique PCP/source certificate with bounded Håstad sample multiplicities, composed
with the compressed affine-outer compiler, gives the full fixed-alphabet Unique Games output
family.
-/
def toFixedAlphabetUGCTheorem
    (H : SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate.{u, w} Source IsYes)
    (compiler :
      AffineProjectionOuterToFixedAlphabetUGCCompiler.{u, u, w} Source IsYes) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  compiler.toSourceFixedAlphabetUGCTheorem
    H.toAffineProjectionOuterGapReductionFamilyRao

end SourceEdgeUniqueGameBoundedMultiplicityPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
