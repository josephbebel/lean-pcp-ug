import Grassmann.Pseudorandom.ThreeWise.PairwiseFourier
import Grassmann.Pseudorandom.Zoom.Lemma319.J5Estimate

/-!
# Pairwise correlations for zoom levels

This file states TR18-006 Lemma 4.1 for Fourier levels and zoom levels.  The core
orthogonality for distinct row spaces is proved for finite character
combinations in `Grassmann.Pseudorandom.ThreeWise.PairwiseFourier`; here we apply it to
Fourier level projections and then to recursive zoom levels.  Lemmas 4.2 and 4.3 for zoom
levels follow.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

section
open Grassmann.FullRowRankMap

/--
Fourier-level pairwise orthogonality over distinct row spaces.

This is the direct level-projection form of TR18-006 Lemma 4.1: after two
different `i`-row spaces act on a common `l`-tuple, the level-`i` components have
zero correlation.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_fourierLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    {i l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    (F G : HVertex (Fin i) V → ℝ)
    (A B : FullRowRankMap (Fin i) (Fin l)) (hrow : A.rowSpace ≠ B.rowSpace) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        fourierLevel P F i
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) *
          fourierLevel P G i
            (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  classical
  change Probability.avg (fun x : HVertex (Fin l) V =>
        hCharacterCombination P
            (fun T : {T : Fin i → V // frequencyRank T = i} => fourierCoeff P F T.1)
            (fun T : {T : Fin i → V // frequencyRank T = i} => T.1)
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) *
          hCharacterCombination P
            (fun T : {T : Fin i → V // frequencyRank T = i} => fourierCoeff P G T.1)
            (fun T : {T : Fin i → V // frequencyRank T = i} => T.1)
            (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) = 0
  exact avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    P hP A B
    (fun T : {T : Fin i → V // frequencyRank T = i} => fourierCoeff P F T.1)
    (fun T : {T : Fin i → V // frequencyRank T = i} => fourierCoeff P G T.1)
    (fun T : {T : Fin i → V // frequencyRank T = i} => T.1)
    (fun T : {T : Fin i → V // frequencyRank T = i} => T.1)
    (fun T =>
      linearIndependent_of_frequencyRank_eq_card (by
        rw [T.2]
        simp))
    (fun T =>
      linearIndependent_of_frequencyRank_eq_card (by
        rw [T.2]
        simp))
    hrow

/--
TR18-006 Lemma 4.1 for recursive zoom levels.

For a basis-invariant source table, `zoomLevel i n F` is exactly its top Fourier
level on `i` coordinates.  Therefore distinct row spaces give zero pairwise
correlation.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A B : FullRowRankMap (Fin i) (Fin (i + n))) (hrow : A.rowSpace ≠ B.rowSpace) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        zoomLevel i n F
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
          zoomLevel i n F
            (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) =
      0 := by
  have hlevel := fourierLevel_zoomLevel_eq_self P hP hF
  rw [← hlevel]
  exact avg_fourierLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    P hP (zoomLevel i n F) (zoomLevel i n F) A B hrow

/--
Equal-row-space half of the TR18-006 Lemma 4.2 pairwise dichotomy for recursive
zoom levels.

If two full-row-rank maps have the same row space, basis invariance lets us
replace one tuple action by the other, and uniform pushforward gives the ordinary
small-space square norm.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_mul_eq_avg_sq_of_rowSpace_eq
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A B : FullRowRankMap (Fin i) (Fin (i + n))) (hrow : A.rowSpace = B.rowSpace) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        zoomLevel i n F
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
          zoomLevel i n F
            (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) =
      Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) := by
  let f : HVertex (Fin i) V → ℝ := zoomLevel i n F
  calc
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        zoomLevel i n F
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
          zoomLevel i n F
            (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x))
        = Probability.avg (fun y : HVertex (Fin i) V => f y * f y) := by
          exact avg_mul_tupleLinearMapAction_of_rowSpace_eq A B hrow f f
            (zoomLevel_basisInvariant hF)
    _ = Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro y
          ring

/--
TR18-006 Lemma 4.2 for recursive zoom levels.

The square norm of `f_=i(Mx)` is the beta ratio times the ambient Fourier
level-`i` norm.  The left side is written with an arbitrary full-row-rank map
`M`; uniform pushforward removes the dependence on `M`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_sq_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin i) (Fin (i + n))) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        (zoomLevel i n F
          (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) =
      ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
        Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) := by
  classical
  let f : HVertex (Fin i) V → ℝ := zoomLevel i n F
  have hpush :
      Probability.avg (fun x : HVertex (Fin (i + n)) V =>
          (f (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) =
        Probability.avg (fun y : HVertex (Fin i) V => (f y) ^ 2) := by
    exact avg_tupleLinearMapAction A (fun y : HVertex (Fin i) V => (f y) ^ 2)
  have hzero :
      ∀ A B : FullRowRankMap (Fin i) (Fin (i + n)), A.rowSpace ≠ B.rowSpace →
        Probability.avg (fun x : HVertex (Fin (i + n)) V =>
          f (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
            f (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) = 0 := by
    intro B C hrow
    exact avg_zoomLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
      P hP hF B C hrow
  have hnorm :
      Probability.avg (fun y : HVertex (Fin i) V => f y * f y) =
        ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V =>
            averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x) := by
    exact avg_mul_self_eq_beta_self_div_beta_mul_avg_averageLift
      (i := i) (l := i + n) (V := V) (by omega) (zoomLevel_basisInvariant hF) hzero
  have hlift :
      averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f =
        fourierLevel P F i := by
    dsimp [f]
    exact averageLift_zoomLevel_eq_fourierLevel P hP hF
  calc
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        (zoomLevel i n F
          (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2)
        = Probability.avg (fun y : HVertex (Fin i) V => (f y) ^ 2) := hpush
    _ = Probability.avg (fun y : HVertex (Fin i) V => f y * f y) := by
          apply Probability.avg_eq_of_const
          intro y
          ring
    _ = ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V =>
            averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x) := hnorm
    _ = ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) := by
          rw [hlift]
          apply congrArg (((beta i i : ℝ) / (beta i (i + n) : ℝ)) * ·)
          apply Probability.avg_eq_of_const
          intro x
          ring

/--
TR18-006 Lemma 4.2 for the intrinsic small-space norm of a recursive zoom level.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_sq_eq_beta_self_div_beta_mul_avg_fourierLevel_sq
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F) :
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) =
      ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
        Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) := by
  classical
  let f : HVertex (Fin i) V → ℝ := zoomLevel i n F
  have hzero :
      ∀ A B : FullRowRankMap (Fin i) (Fin (i + n)), A.rowSpace ≠ B.rowSpace →
        Probability.avg (fun x : HVertex (Fin (i + n)) V =>
          f (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
            f (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) = 0 := by
    intro A B hrow
    exact avg_zoomLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
      P hP hF A B hrow
  have hnorm :
      Probability.avg (fun y : HVertex (Fin i) V => f y * f y) =
        ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V =>
            averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x) := by
    exact avg_mul_self_eq_beta_self_div_beta_mul_avg_averageLift
      (i := i) (l := i + n) (V := V) (by omega) (zoomLevel_basisInvariant hF) hzero
  have hlift :
      averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f =
        fourierLevel P F i := by
    dsimp [f]
    exact averageLift_zoomLevel_eq_fourierLevel P hP hF
  calc
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2)
        = Probability.avg (fun y : HVertex (Fin i) V => f y * f y) := by
          apply Probability.avg_eq_of_const
          intro y
          ring
    _ = ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V =>
            averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x) := hnorm
    _ = ((beta i i : ℝ) / (beta i (i + n) : ℝ)) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) := by
          rw [hlift]
          apply congrArg (((beta i i : ℝ) / (beta i (i + n) : ℝ)) * ·)
          apply Probability.avg_eq_of_const
          intro x
          ring

/--
TR18-006 Lemma 4.3 for recursive zoom levels.

When the ambient tuple length is strictly larger than `i`, the zoom-level norm
is bounded by the paper's coarse beta-ratio estimate.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_sq_le_pow_ratio_mul_avg_fourierLevel_sq
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F) :
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) ≤
      ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * (i + n))) *
        Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) := by
  classical
  let f : HVertex (Fin i) V → ℝ := zoomLevel i n F
  have hzero :
      ∀ A B : FullRowRankMap (Fin i) (Fin (i + n)), A.rowSpace ≠ B.rowSpace →
        Probability.avg (fun x : HVertex (Fin (i + n)) V =>
          f (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x) *
            f (tupleLinearMapAction
              (B : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) = 0 := by
    intro A B hrow
    exact avg_zoomLevel_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
      P hP hF A B hrow
  have hbound :
      Probability.avg (fun y : HVertex (Fin i) V => f y * f y) ≤
        ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * (i + n))) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V =>
            averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x) := by
    exact avg_mul_self_le_pow_ratio_mul_avg_averageLift
      (i := i) (l := i + n) (V := V) (by omega) (zoomLevel_basisInvariant hF) hzero
  have hlift :
      averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f =
        fourierLevel P F i := by
    dsimp [f]
    exact averageLift_zoomLevel_eq_fourierLevel P hP hF
  calc
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2)
        = Probability.avg (fun y : HVertex (Fin i) V => f y * f y) := by
          apply Probability.avg_eq_of_const
          intro y
          ring
    _ ≤ ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * (i + n))) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V =>
            averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin (i + n)) (V := V) f x) := hbound
    _ = ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * (i + n))) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) := by
          rw [hlift]
          congr 1
          apply Probability.avg_eq_of_const
          intro x
          ring

/--
TR18-006 Lemma 4.3 in the paper's displayed quotient form for the intrinsic
small-space norm of `f_=i`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_sq_le_pow_mul_avg_fourierLevel_sq_div
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F) :
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) ≤
      (((2 : ℝ) ^ (i * i) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2)) /
        (2 : ℝ) ^ (i * (i + n))) := by
  have h :=
    avg_zoomLevel_sq_le_pow_ratio_mul_avg_fourierLevel_sq hn P hP hF
  exact h.trans_eq (by ring)

/--
TR18-006 Lemma 4.3 with the ambient Fourier-level norm replaced by any upper
bound `eta`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_sq_le_pow_mul_eta_div
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    {eta : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin (i + n)) V =>
      (fourierLevel P F i x) ^ 2) ≤ eta) :
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) ≤
      (((2 : ℝ) ^ (i * i) * eta) / (2 : ℝ) ^ (i * (i + n))) := by
  have hbase := avg_zoomLevel_sq_le_pow_mul_avg_fourierLevel_sq_div hn P hP hF
  have hnum :
      (2 : ℝ) ^ (i * i) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) ≤
        (2 : ℝ) ^ (i * i) * eta :=
    mul_le_mul_of_nonneg_left heta (by positivity)
  exact hbase.trans (div_le_div_of_nonneg_right hnum (by positivity))

/--
TR18-006 Lemma 4.3 in the paper's displayed quotient form after applying an
arbitrary full-row-rank matrix `M ∈ M[i,ell]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_sq_le_pow_mul_avg_fourierLevel_sq_div
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin i) (Fin (i + n))) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        (zoomLevel i n F
          (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) ≤
      (((2 : ℝ) ^ (i * i) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2)) /
        (2 : ℝ) ^ (i * (i + n))) := by
  let f : HVertex (Fin i) V → ℝ := zoomLevel i n F
  have hpush :
      Probability.avg (fun x : HVertex (Fin (i + n)) V =>
          (zoomLevel i n F
            (tupleLinearMapAction
              (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) =
        Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) := by
    exact avg_tupleLinearMapAction A (fun y : HVertex (Fin i) V => (f y) ^ 2)
  rw [hpush]
  exact avg_zoomLevel_sq_le_pow_mul_avg_fourierLevel_sq_div hn P hP hF

/--
TR18-006 Lemma 4.3 after applying an arbitrary full-row-rank matrix, with the
ambient Fourier-level norm replaced by any upper bound `eta`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_sq_le_pow_mul_eta_div
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin i) (Fin (i + n))) {eta : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin (i + n)) V =>
      (fourierLevel P F i x) ^ 2) ≤ eta) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        (zoomLevel i n F
          (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) ≤
      (((2 : ℝ) ^ (i * i) * eta) / (2 : ℝ) ^ (i * (i + n))) := by
  have hbase :=
    avg_zoomLevel_tupleLinearMapAction_sq_le_pow_mul_avg_fourierLevel_sq_div
      hn P hP hF A
  have hnum :
      (2 : ℝ) ^ (i * i) *
          Probability.avg (fun x : HVertex (Fin (i + n)) V => (fourierLevel P F i x) ^ 2) ≤
        (2 : ℝ) ^ (i * i) * eta :=
    mul_le_mul_of_nonneg_left heta (by positivity)
  exact hbase.trans (div_le_div_of_nonneg_right hnum (by positivity))

end

end Grassmann.Pseudorandom
