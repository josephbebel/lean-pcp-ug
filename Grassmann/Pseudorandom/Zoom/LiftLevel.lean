import Grassmann.Pseudorandom.ThreeWise.PairwiseFourier
import Grassmann.Pseudorandom.Fourier.Level

/-!
# Averaged lifts and Fourier levels

This file connects the full-row-rank averaged lift of Lemma 3.13 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), with the
Fourier rank projections of Definition 2.11. Transporting a source frequency tuple by a
full-row-rank map preserves its frequency rank, so averaged lifts of finite character combinations
supported on one level stay on that Fourier level. The file also gives the coefficient formula
for the averaged lift of a Fourier level.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

section
open Grassmann.FullRowRankMap

/--
The averaged lift of a finite character combination supported on one source
rank is fixed by the corresponding target Fourier projection.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierLevel_averageLift_hCharacterCombination_level_of_coeff_ne_zero
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (i : ℕ) (hRank : ∀ s, coeff s ≠ 0 → frequencyRank (T s) = i) :
    fourierLevel P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T)) i =
      averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) := by
  classical
  let c : ℝ := ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹)
  let coeffLift : FullRowRankMap κ ι × σ → ℝ := fun p => c * coeff p.2
  let freqLift : FullRowRankMap κ ι × σ → ι → V := fun p =>
    dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2)
  have hpoint :
      averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) =
        hCharacterCombination P coeffLift freqLift := by
    funext x
    dsimp [coeffLift, freqLift, c]
    rw [averageLift_hCharacterCombination P coeff T x]
    unfold hCharacterCombination
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hRankLift : ∀ p, coeffLift p ≠ 0 → frequencyRank (freqLift p) = i := by
    intro p hp
    have hpcoeff : coeff p.2 ≠ 0 := by
      intro hcoeff
      apply hp
      dsimp [coeffLift]
      rw [hcoeff]
      ring
    dsimp [freqLift]
    rw [frequencyRank_dualFrequencyAction_fullRowRank p.1 (T p.2), hRank p.2 hpcoeff]
  rw [hpoint]
  exact fourierLevel_hCharacterCombination_level_of_coeff_ne_zero P hP coeffLift freqLift i
    hRankLift

/-- Averaging a Fourier level over full-row-rank maps remains on the same target level. -/
theorem _root_.Grassmann.FullRowRankMap.fourierLevel_averageLift_fourierLevel
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (F : HVertex κ V → ℝ) (i : ℕ) :
    fourierLevel P
        (averageLift (κ := κ) (ι := ι) (V := V) (fourierLevel P F i)) i =
      averageLift (κ := κ) (ι := ι) (V := V) (fourierLevel P F i) := by
  change fourierLevel P
        (averageLift (κ := κ) (ι := ι) (V := V)
          (hCharacterCombination P
            (fun T : {T : κ → V // frequencyRank T = i} => fourierCoeff P F T.1)
            (fun T : {T : κ → V // frequencyRank T = i} => T.1))) i =
      averageLift (κ := κ) (ι := ι) (V := V)
        (hCharacterCombination P
          (fun T : {T : κ → V // frequencyRank T = i} => fourierCoeff P F T.1)
          (fun T : {T : κ → V // frequencyRank T = i} => T.1))
  exact fourierLevel_averageLift_hCharacterCombination_level_of_coeff_ne_zero P hP
    (fun T : {T : κ → V // frequencyRank T = i} => fourierCoeff P F T.1)
    (fun T : {T : κ → V // frequencyRank T = i} => T.1) i
    (fun T _ => T.2)

/--
An averaged lift of the source level-`i` Fourier component has no target
Fourier coefficient outside target rank `i`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_zero_of_targetRank_ne
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (F : HVertex κ V → ℝ)
    (i : ℕ) (S : ι → V) (hS : frequencyRank S ≠ i) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (fourierLevel P F i)) S =
      0 := by
  have hlevel :=
    fourierLevel_averageLift_fourierLevel
      (κ := κ) (ι := ι) (V := V) P hP F i
  rw [← hlevel]
  exact fourierCoeff_fourierLevel_eq_zero_of_rank_ne P hP
    (averageLift (κ := κ) (ι := ι) (V := V) (fourierLevel P F i)) i S hS

/--
Coefficient formula for the averaged lift of a source Fourier level. At the transport
`dualFrequencyAction A T₀` of a source tuple `T₀` of rank `i`, the coefficient is
`|FullRowRankMap (Fin i) (Fin i)|⁻¹` times the sum of the coefficients of `F` over the rank-`i`
tuples whose span equals the span of `T₀`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_inv_card_mul_sameSpanSum
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (F : HVertex (Fin i) V → ℝ)
    (A : FullRowRankMap (Fin i) (Fin l)) {T₀ : Fin i → V} (hT₀ : frequencyRank T₀ = i) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P F i))
        (dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀) =
      ((Fintype.card (FullRowRankMap (Fin i) (Fin i)) : ℝ)⁻¹) *
        ∑ T : {T : Fin i → V // frequencyRank T = i},
          fourierCoeff P F T.1 *
            (if Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀) then
              1
            else
              0) := by
  classical
  let coeff : {T : Fin i → V // frequencyRank T = i} → ℝ := fun T => fourierCoeff P F T.1
  let freq : {T : Fin i → V // frequencyRank T = i} → Fin i → V := fun T => T.1
  let target : Fin l → V :=
    dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀
  change fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V)
          (hCharacterCombination P coeff freq)) target =
      ((Fintype.card (FullRowRankMap (Fin i) (Fin i)) : ℝ)⁻¹) *
        ∑ T : {T : Fin i → V // frequencyRank T = i},
          coeff T *
            (if Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀) then
              1
            else
              0)
  rw [fourierCoeff_averageLift_hCharacterCombination P hP coeff freq target]
  congr 1
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  let pred : FullRowRankMap (Fin i) (Fin l) → Prop := fun B =>
    dualFrequencyAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T.1 = target
  change (∑ B : FullRowRankMap (Fin i) (Fin l), coeff T * if pred B then 1 else 0) =
    coeff T *
      (if Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀) then
        1
      else
        0)
  have hTli : LinearIndependent F2 T.1 := by
    apply linearIndependent_of_frequencyRank_eq_card
    rw [T.2]
    simp
  have hT₀li : LinearIndependent F2 T₀ := by
    apply linearIndependent_of_frequencyRank_eq_card
    rw [hT₀]
    simp
  by_cases hspan : Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀)
  · have hfiber :
        Fintype.card {B : FullRowRankMap (Fin i) (Fin l) // pred B} = 1 :=
      card_fullRowRankMap_dualFrequencyAction_fiber_eq_one_of_span_eq_of_linearIndependent
        A hTli hT₀li hspan
    have hsum_indicator :
        (∑ B : FullRowRankMap (Fin i) (Fin l), (if pred B then (1 : ℝ) else 0)) = 1 := by
      have hcard_real : (Fintype.card {B : FullRowRankMap (Fin i) (Fin l) // pred B} : ℝ) =
          1 := by
        exact_mod_cast hfiber
      calc
        (∑ B : FullRowRankMap (Fin i) (Fin l), (if pred B then (1 : ℝ) else 0))
            = (Fintype.card {B : FullRowRankMap (Fin i) (Fin l) // pred B} : ℝ) := by
              rw [Fintype.card_subtype]
              simp [pred]
        _ = 1 := hcard_real
    rw [ite_eq_left hspan]
    calc
      (∑ B : FullRowRankMap (Fin i) (Fin l), coeff T * if pred B then 1 else 0)
          = coeff T * ∑ B : FullRowRankMap (Fin i) (Fin l),
              (if pred B then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ = coeff T * 1 := by
            rw [hsum_indicator]
  · have hno : ∀ B : FullRowRankMap (Fin i) (Fin l), ¬ pred B := by
      intro B hB
      apply hspan
      calc
        Submodule.span F2 (Set.range T.1)
            = Submodule.span F2
                (Set.range
                  (dualFrequencyAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T.1)) := by
              exact (span_dualFrequencyAction_fullRowRank B T.1).symm
        _ = Submodule.span F2 (Set.range target) := by
              rw [hB]
        _ = Submodule.span F2 (Set.range T₀) := by
              exact span_dualFrequencyAction_fullRowRank A T₀
    rw [ite_eq_right hspan]
    have hsum_zero :
        (∑ B : FullRowRankMap (Fin i) (Fin l), coeff T * if pred B then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro B _
      rw [ite_eq_right (hno B)]
      ring
    rw [hsum_zero]
    ring

end

end Grassmann.Pseudorandom
