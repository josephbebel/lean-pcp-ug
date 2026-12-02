import Grassmann.Pseudorandom.Lemma72.Frequency.OrderedFirstMass
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# The block-ordered M1 factor in Lemma 3.20 form

The ordered physical M1 source is evaluated as a consecutive
prefix/tail/shared/private tuple.  Fixing the translated prefix then gives the
exact restricted Fourier mass bounded by Lemma 3.20.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

namespace NormalForm.Generated

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The completed M1 rank followed by the unused zoom coordinates is `l`. -/
theorem CompleteBasis26.firstLemma320ZoomLength
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    construction.firstPrefixRank hnormal +
          (construction.firstTailRank +
            (construction.firstSharedRank + construction.firstPrivateRank)) +
        (l - idx.1) =
      l := by
  rw [construction.firstLemma320_rank hnormal]
  omega

/-- A zoom-table frequency in the physical M1 block order. -/
def CompleteBasis26.firstRankLayoutFrequency
    {V : Type v}
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (pref : Fin (construction.firstPrefixRank hnormal) → V)
    (tail : Fin construction.firstTailRank → V)
    (shared : Fin construction.firstSharedRank → V)
    (privateFreq : Fin construction.firstPrivateRank → V) : Fin idx.1 → V :=
  finTupleCast (construction.firstLemma320_rank hnormal)
    (Fin.append pref (Fin.append tail (Fin.append shared privateFreq)))

end


end NormalForm.Generated

namespace MainTheorem.Lemma72

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- Evaluating the zoom table in the completed M1 rank layout fixes exactly
the translated prefix appearing in Lemma 3.20. -/
theorem firstRankLayout_zoomTable
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (construction.firstPrefixRank hnormal)) V)
    (tail : HVertex (Fin construction.firstTailRank) V)
    (shared : HVertex (Fin construction.firstSharedRank) V)
    (privateFreq : HVertex (Fin construction.firstPrivateRank) V) :
    theorem213ZoomLevelTable F idx
        (construction.firstRankLayoutFrequency hnormal pref tail shared privateFreq) =
      lemma320PrefixFunction
        (recastTupleFunction (construction.firstLemma320ZoomLength hnormal) F) pref
        (Fin.append tail (Fin.append shared privateFreq)) := by
  have hrank := zoomLevel_rankCast (construction.firstLemma320_rank hnormal)
    (recastTupleFunction (construction.firstLemma320ZoomLength hnormal) F)
    (Fin.append pref (Fin.append tail (Fin.append shared privateFreq)))
  rw [recastTupleFunction_recastTupleFunction] at hrank
  unfold theorem213ZoomLevelTable lemma320PrefixFunction
    CompleteBasis26.firstRankLayoutFrequency
  exact hrank

/-- Lemma 3.20 uniformly bounds the completed physical M1 first factor at
every translated prefix and every shared `(W,Y,D)` frequency. -/
theorem orderedFirstRestrictedMass_le_final
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) {eps : ℝ}
    (hpr : HPseudorandom F idx.1 eps) (hidx : idx.1 < l)
    (pref : HVertex (Fin (construction.firstPrefixRank hnormal)) V)
    (shared : Fin construction.firstSharedRank → V) :
    lemma320RestrictedFourierMass B
        (lemma320PrefixFunction
          (recastTupleFunction (construction.firstLemma320ZoomLength hnormal) F) pref)
        shared ≤
      lemma320FinalBound idx.1
        (lemma320PrefixDenom
          (construction.firstPrefixRank hnormal) construction.firstTailRank
          construction.firstSharedRank construction.firstPrivateRank (l - idx.1)) eps := by
  let s := construction.firstPrefixRank hnormal
  let t := construction.firstTailRank
  let p := construction.firstSharedRank
  let q := construction.firstPrivateRank
  let n := l - idx.1
  have hrank : s + (t + (p + q)) = idx.1 :=
    construction.firstLemma320_rank hnormal
  have hlen : (s + (t + (p + q))) + n = l :=
    construction.firstLemma320ZoomLength hnormal
  have hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n := by
    omega
  have hF' : BasisInvariant (recastTupleFunction hlen F) :=
    recastTupleFunction_basisInvariant hlen hBasis
  have h01' : ∀ x, recastTupleFunction hlen F x = 0 ∨
      recastTupleFunction hlen F x = 1 := fun x => h01 _
  have hpr' : HPseudorandom (recastTupleFunction hlen F)
      (s + (t + (p + q))) eps :=
    (HPseudorandom.recastTupleFunction hlen hpr).mono_rank (le_of_eq hrank)
  have hbound := lemma320PrefixFunction_le_final hrn B hB hF' hpr' h01' pref shared
  change lemma320RestrictedFourierMass B
      (lemma320PrefixFunction (recastTupleFunction hlen F) pref) shared ≤ _
  exact hbound.trans_eq (by rw [hrank])

end

end MainTheorem.Lemma72

end Grassmann.Pseudorandom
