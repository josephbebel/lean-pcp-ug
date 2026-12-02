import Grassmann.Pseudorandom.Zoom.Lemma313

/-!
# Lemma 3.18 for zoom levels

This file turns the averaged-lift identity of Lemma 3.13 into the coefficient-level form of
Lemma 3.18 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). At a linearly independent prefix frequency tuple, the Fourier
coefficient of the `r`th zoom level is exactly the ambient coefficient at the same tuple extended
by a zero tail.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Grassmann.FullRowRankMap Boolean

universe u

/--
The dual action of the coordinate prefix embedding sends a source frequency
tuple to the ambient tuple with zero tail.
-/
theorem dualFrequencyAction_finPrefixFullRowRankMap {r n : ℕ} {V : Type u}
    [AddCommMonoid V] [Module F2 V] (T : Fin r → V) :
    dualFrequencyAction
        ((finPrefixFullRowRankMap (Nat.le_add_right r n)) :
          (Fin r → F2) →ₗ[F2] (Fin (r + n) → F2)) T =
      Fin.append T (fun _ : Fin n => 0) := by
  classical
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [dualFrequencyAction, finPrefixFullRowRankMap, finPrefixLinearMap]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      change (finPrefixLinearMap r (r + n) (Pi.single k 1)) (Fin.castAdd n i) • T k = 0
      have hcoef :
          (finPrefixLinearMap r (r + n) (Pi.single k 1)) (Fin.castAdd n i) = 0 := by
        simp [finPrefixLinearMap]
        exact Ne.symm hki
      rw [hcoef]
      simp
    · intro hi
      simp at hi
  · simp [dualFrequencyAction, finPrefixFullRowRankMap, finPrefixLinearMap]

/--
TR18-006 Lemma 3.18, coefficient form for recursive zoom levels.

For a basis-invariant ambient function and an independent rank-`r` prefix
frequency tuple, the `r`th zoom-level coefficient agrees with the ambient
Fourier coefficient at the zero-tail extension of that tuple.
-/
theorem fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {T : Fin r → V} (hT : LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel r n F) T =
      fourierCoeff B F (Fin.append T (fun _ : Fin n => 0)) := by
  classical
  let A : FullRowRankMap (Fin r) (Fin (r + n)) :=
    finPrefixFullRowRankMap (Nat.le_add_right r n)
  have hTrank : frequencyRank T = r := by
    rw [frequencyRank_eq_card_of_linearIndependent hT]
    simp
  have hcoeff :
      fourierCoeff B
          (FullRowRankMap.averageLift (κ := Fin r) (ι := Fin (r + n)) (V := V)
            (zoomLevel r n F))
          (dualFrequencyAction (A : (Fin r → F2) →ₗ[F2] (Fin (r + n) → F2)) T) =
        fourierCoeff B (zoomLevel r n F) T :=
    FullRowRankMap.fourierCoeff_averageLift_eq_fourierCoeff_of_rank
      B hB (zoomLevel_basisInvariant hF) A hTrank
  have hlemma313 :
      FullRowRankMap.averageLift (κ := Fin r) (ι := Fin (r + n)) (V := V)
          (zoomLevel r n F) =
        fourierLevel B F r :=
    averageLift_zoomLevel_eq_fourierLevel B hB hF
  have htarget :
      dualFrequencyAction (A : (Fin r → F2) →ₗ[F2] (Fin (r + n) → F2)) T =
        Fin.append T (fun _ : Fin n => 0) := by
    exact dualFrequencyAction_finPrefixFullRowRankMap T
  have hlevel :
      fourierCoeff B (fourierLevel B F r) (Fin.append T (fun _ : Fin n => 0)) =
        fourierCoeff B F (Fin.append T (fun _ : Fin n => 0)) := by
    have happendRank : frequencyRank (Fin.append T (fun _ : Fin n => 0)) = r := by
      rw [frequencyRank_append_zero, hTrank]
    exact fourierCoeff_fourierLevel_of_rank B hB F r
      (Fin.append T (fun _ : Fin n => 0)) happendRank
  rw [← hcoeff, hlemma313, htarget, hlevel]

end Grassmann.Pseudorandom
