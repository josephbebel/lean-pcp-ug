import Grassmann.Pseudorandom.Zoom.LiftLevel
import Grassmann.Pseudorandom.Fourier.Parseval
import Grassmann.HGraph.PseudorandomRestriction

/-!
# Restricted Fourier sums

The first lemmas of Section 3.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), used in the `j = 0` base case of Lemma 3.19. For
`i < l` and a basis-invariant source function `G` of `i` vectors, the squared norm of the
rank-`i` Fourier level of `G` is at most `2^(i·i) / 2^(i·l)` times the squared norm of its
full-row-rank averaged lift to `l` vectors, in both function form and Fourier-coefficient form.
The file also records the `L²` bound for pseudorandom indicator functions.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe v

/--
For a `0/1`-valued function `F` that is `(r, ε)`-pseudorandom in the sense of Definition 2.5 of
TR18-006, the mean of `F²` is at most `ε`. This is the `L²` bound used at the start of
Lemma 3.19.
-/
theorem _root_.Grassmann.HPseudorandom.avg_sq_le_eps_of_forall_eq_zero_or_one
    {ell : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ell) V → ℝ} {r : ℕ} {eps : ℝ}
    (hF : HPseudorandom F r eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : HVertex (Fin ell) V => F x ^ 2) ≤ eps := by
  rw [avg_sq_eq_avg_of_forall_eq_zero_or_one F h01]
  exact hF.avg_le_eps

section
open Grassmann.FullRowRankMap

/--
Norm comparison for a single Fourier rank level, the core of the `j = 0` case of Lemma 3.19 of
TR18-006: for `i < l` and basis-invariant `G`, the mean square of the rank-`i` Fourier level of
`G` is at most `2^(i·i) / 2^(i·l)` times the mean square of its averaged lift. The proof applies
the pairwise Fourier beta-ratio estimate to the rank-`i` character combination.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_fourierLevel_sq_le_pow_ratio_mul_avg_averageLift_fourierLevel_sq
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hil : i < l) (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G) :
    Probability.avg (fun y : HVertex (Fin i) V => (fourierLevel P G i y) ^ 2) ≤
      ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
        Probability.avg (fun x : HVertex (Fin l) V =>
          (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i) x) ^ 2) := by
  classical
  let coeff : {T : Fin i → V // frequencyRank T = i} → ℝ := fun T =>
    fourierCoeff P G T.1
  let freq : {T : Fin i → V // frequencyRank T = i} → Fin i → V := fun T => T.1
  have hbound :=
    avg_hCharacterCombination_mul_self_le_pow_ratio_mul_avg_averageLift
      (V := V) hil P hP coeff freq (fourierLevel_basisInvariant P hG i)
      (fun T =>
        linearIndependent_of_frequencyRank_eq_card (by
          rw [T.2]
          simp))
  have hlevel :
      hCharacterCombination P coeff freq = fourierLevel P G i := by
    rfl
  calc
    Probability.avg (fun y : HVertex (Fin i) V => (fourierLevel P G i y) ^ 2)
        = Probability.avg (fun y : HVertex (Fin i) V =>
            hCharacterCombination P coeff freq y * hCharacterCombination P coeff freq y) := by
          rw [hlevel]
          apply Probability.avg_eq_of_const
          intro y
          ring
    _ ≤ ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
          Probability.avg (fun x : HVertex (Fin l) V =>
            averageLift (κ := Fin i) (ι := Fin l) (V := V)
                (hCharacterCombination P coeff freq) x *
              averageLift (κ := Fin i) (ι := Fin l) (V := V)
                (hCharacterCombination P coeff freq) x) := hbound
    _ = ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
          Probability.avg (fun x : HVertex (Fin l) V =>
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i) x) ^ 2) := by
          rw [hlevel]
          congr 1
          apply Probability.avg_eq_of_const
          intro x
          ring

/--
Coefficient-square form of the rank-level comparison: for `i < l` and basis-invariant `G`, the sum
of `fourierCoeff P G T ^ 2` over rank-`i` tuples `T` is at most `2^(i·i) / 2^(i·l)` times the
sum of the squared coefficients of the averaged lift of the rank-`i` level of `G` over rank-`i`
target tuples. This is the Fourier-sum statement used before the pseudorandomness estimate in
Lemma 3.19 of TR18-006.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_fourierCoeff_sq_le_pow_ratio_mul_sum_averageLift_fourierLevel_coeff_sq
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hil : i < l) (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G) :
    (∑ T : {T : Fin i → V // frequencyRank T = i}, (fourierCoeff P G T.1) ^ 2) ≤
      ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
        ∑ S : {S : Fin l → V // frequencyRank S = i},
          (fourierCoeff P
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i))
            S.1) ^ 2 := by
  classical
  let H : HVertex (Fin l) V → ℝ :=
    averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)
  have hnorm :=
    avg_fourierLevel_sq_le_pow_ratio_mul_avg_averageLift_fourierLevel_sq
      (V := V) hil P hP hG
  have hsource :
      Probability.avg (fun y : HVertex (Fin i) V => (fourierLevel P G i y) ^ 2) =
        ∑ T : {T : Fin i → V // frequencyRank T = i}, (fourierCoeff P G T.1) ^ 2 :=
    avg_fourierLevel_sq_eq_sum_fourierCoeff_sq P hP G i
  have htarget :
      Probability.avg (fun x : HVertex (Fin l) V => H x ^ 2) =
        ∑ S : {S : Fin l → V // frequencyRank S = i}, (fourierCoeff P H S.1) ^ 2 := by
    rw [← avg_fourierLevel_sq_eq_sum_fourierCoeff_sq P hP H i]
    have hlevel :
        fourierLevel P H i = H := by
      dsimp [H]
      exact fourierLevel_averageLift_fourierLevel P hP G i
    rw [hlevel]
  calc
    (∑ T : {T : Fin i → V // frequencyRank T = i}, (fourierCoeff P G T.1) ^ 2)
        = Probability.avg (fun y : HVertex (Fin i) V => (fourierLevel P G i y) ^ 2) :=
          hsource.symm
    _ ≤ ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
          Probability.avg (fun x : HVertex (Fin l) V => H x ^ 2) := hnorm
    _ =
        ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
          ∑ S : {S : Fin l → V // frequencyRank S = i}, (fourierCoeff P H S.1) ^ 2 := by
          rw [htarget]

end

end Grassmann.Pseudorandom
