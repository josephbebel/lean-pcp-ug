import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetGrouping

/-!
# Source-pair form of the Lemma 7.3 fixed-outer aggregate

The signed M1/M3 target amplitude is expanded into its two original source
frequencies.  Summing the target indicator then evaluates the actual M4/M2
amplitude at the uniquely transported source-pair target.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The fixed-outer signed Lemma 7.3 aggregate in original M3/M1 source
frequencies. -/
noncomputable def MainTheorem.Eq30.completeFixedOuterSourcePairing
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ :=
  ∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
    MainTheorem.Eq30.completeRowSourceAmplitude
        construction hnormal B F 2 outer thirdSource *
      MainTheorem.Eq30.completeRowSourceAmplitude
          construction hnormal B F 0 outer firstSource *
        MainTheorem.Eq30.completeFourthSecondLiveAmplitude
          construction hnormal B F outer
            (MainTheorem.Eq30.completeRowLiveFrequency
                construction hnormal 0 firstSource +
              MainTheorem.Eq30.completeRowLiveFrequency
                construction hnormal 2 thirdSource)

/-- Exact signed collapse of the fixed-outer target pairing to its M3/M1
source-frequency form. -/
theorem MainTheorem.Eq30.completeFixedOuterTargetPairing_eq_sourcePairing
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    MainTheorem.Eq30.completeFixedOuterTargetPairing
        construction hnormal B F outer =
      MainTheorem.Eq30.completeFixedOuterSourcePairing
        construction hnormal B F outer := by
  classical
  letI := construction.form18Fintype
  unfold MainTheorem.Eq30.completeFixedOuterTargetPairing
    MainTheorem.Eq30.completeFixedOuterSourcePairing
  simp_rw [MainTheorem.Eq30.completeFirstThirdLiveAmplitude_eq_sourcePairSum
    construction hnormal B hB F outer]
  unfold MainTheorem.Eq30.completeFirstThirdSourceTargetIndicator
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ thirdSource : Fin idx.1 → V,
        ∑ target, ∑ firstSource : Fin idx.1 → V,
          (MainTheorem.Eq30.completeRowSourceAmplitude
                construction hnormal B F 2 outer thirdSource *
              MainTheorem.Eq30.completeRowSourceAmplitude
                construction hnormal B F 0 outer firstSource *
              (if MainTheorem.Eq30.completeRowLiveFrequency
                        construction hnormal 0 firstSource +
                      MainTheorem.Eq30.completeRowLiveFrequency
                        construction hnormal 2 thirdSource = target then 1 else 0)) *
            MainTheorem.Eq30.completeFourthSecondLiveAmplitude
              construction hnormal B F outer target := Finset.sum_comm
    _ = ∑ thirdSource : Fin idx.1 → V,
        ∑ firstSource : Fin idx.1 → V, ∑ target,
          (MainTheorem.Eq30.completeRowSourceAmplitude
                construction hnormal B F 2 outer thirdSource *
              MainTheorem.Eq30.completeRowSourceAmplitude
                construction hnormal B F 0 outer firstSource *
              (if MainTheorem.Eq30.completeRowLiveFrequency
                        construction hnormal 0 firstSource +
                      MainTheorem.Eq30.completeRowLiveFrequency
                        construction hnormal 2 thirdSource = target then 1 else 0)) *
            MainTheorem.Eq30.completeFourthSecondLiveAmplitude
              construction hnormal B F outer target := by
      apply Finset.sum_congr rfl
      intro thirdSource _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro thirdSource _
      apply Finset.sum_congr rfl
      intro firstSource _
      let sourceTarget :=
        MainTheorem.Eq30.completeRowLiveFrequency
            construction hnormal 0 firstSource +
          MainTheorem.Eq30.completeRowLiveFrequency
            construction hnormal 2 thirdSource
      rw [Finset.sum_eq_single sourceTarget]
      · rw [ite_eq_left rfl]
        ring
      · intro target _ htarget
        rw [ite_eq_right (Ne.symm htarget)]
        ring
      · intro hnotmem
        exact (hnotmem (Finset.mem_univ _)).elim

end

end Grassmann.Pseudorandom
