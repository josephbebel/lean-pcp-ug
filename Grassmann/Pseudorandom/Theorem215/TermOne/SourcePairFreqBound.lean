import Grassmann.Pseudorandom.Theorem215.TermOne.ShiftedParsevalBound

/-!
# Shifted Parseval bounds with the shift given by a full row

From the proofs of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Term₁ and Term₂ are the two terms of the
Cauchy–Schwarz bound (30): Term₁ pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`), Term₂ pairs `λ₄`
with `λ₂`. In both sums the shift for the `(T₂, T₄)` sum is built from `T₁ + T₃` in two pieces:
coefficients `reprCoeffMapFun s` on the *static* coordinates (held fixed in §7) and the live
coefficient map (`m1LiveCoeffMap` for Term₁, `m4LiveCoeffMap` for Term₂) on the *live*
coordinates (the variables of the `K_s` expansions). The file shows that these pieces assemble
to row 0 (Term₁) and row 3 (Term₂) of the common-ambient coefficient map
`commonAmbientCoeffMap (termOneCreprFin data)`, whose row `s` is the coefficient map of
`M_{s+1}` (Lean indices are 0-based), and deduces, for fixed `T₁, T₃`, that the sum of
`f̂(T₂) f̂(T₄)` over the matching pairs is at most the zoom-square mass, with and without
absolute values. It also contains the absolute-value form of the shifted Parseval bound for an
arbitrary shift, and the Term₁ sum over rank-layout coordinates (the presentation
`(pref, Qt, shared, left)` of `termOneRankLayoutFrequency`) with the assembled indicator.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Absolute-value form of `MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_le_zoomAvgSq`: for an
arbitrary frequency `freq`, the absolute value of the sum of `f̂(T₂) f̂(T₄)` over pairs with
`commonAmbientCoeffMap (termOneCreprFin data) s (T₂ + T₄) = freq` is at most the zoom-square
mass. The proof splits `freq` through `termOneReprSplit` and applies
`MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_abs_le_zoomAvgSq`.
-/
theorem MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4) (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) = freq then
          1 else 0)| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let staticShift :
      CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b → V :=
    fun static => freq ((termOneReprSplit data).symm (Sum.inl static))
  let liveShift :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V :=
    fun live => freq ((termOneReprSplit data).symm (Sum.inr live))
  have hfreq :
      (fun j =>
        Sum.elim staticShift liveShift (termOneReprSplit data j)) = freq := by
    funext j
    cases hsplit : termOneReprSplit data j with
    | inl static =>
        have hj : (termOneReprSplit data).symm (Sum.inl static) = j := by
          rw [← hsplit]
          exact Equiv.symm_apply_apply (termOneReprSplit data) j
        simp [staticShift, liveShift, hj]
    | inr live =>
        have hj : (termOneReprSplit data).symm (Sum.inr live) = j := by
          rw [← hsplit]
          exact Equiv.symm_apply_apply (termOneReprSplit data) j
        simp [staticShift, liveShift, hj]
  rw [← hfreq]
  exact MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_abs_le_zoomAvgSq
    data B hB F s staticShift liveShift

open Boolean
/--
The Term₁ frequency assembled from `reprCoeffMapFun 0` on static coordinates and
`m1LiveCoeffMap` on live coordinates is row 0 of `commonAmbientCoeffMap (termOneCreprFin data)`
at `T`. On live coordinates this is the definition of `m1LiveCoeffMap`.
-/
theorem MainTheorem.Boundary.termOne_m1SplitFreq_eq_rowZero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V) :
    (fun j =>
      Sum.elim
        (fun static =>
          dualFrequencyAction
            (data.reprCoeffMapFun 0 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inl static)))
        (fun live =>
          dualFrequencyAction data.m1LiveCoeffMap T live)
        ((termOneReprSplit data) j)) =
      dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0) T := by
  funext j
  cases hsplit : termOneReprSplit data j with
  | inl static =>
      have hj : (termOneReprSplit data).symm (Sum.inl static) = j := by
        rw [← hsplit]
        exact Equiv.symm_apply_apply (termOneReprSplit data) j
      calc
        Sum.elim
            (fun static =>
              dualFrequencyAction
                (data.reprCoeffMapFun 0 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                T (data.blockSplitEquiv.symm (Sum.inl static)))
            (fun live => dualFrequencyAction data.m1LiveCoeffMap T live)
            (Sum.inl static)
            =
          dualFrequencyAction
            (data.reprCoeffMapFun 0 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inl static)) := by
            simp
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            T ((termOneReprSplit data).symm (Sum.inl static)) := by
            symm
            simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
              (termOneCreprFin_dualFrequencyAction_split_row data 0 T
                (Sum.inl static))
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            T j := by
            rw [hj]
  | inr live =>
      have hj : (termOneReprSplit data).symm (Sum.inr live) = j := by
        rw [← hsplit]
        exact Equiv.symm_apply_apply (termOneReprSplit data) j
      calc
        Sum.elim
            (fun static =>
              dualFrequencyAction
                (data.reprCoeffMapFun 0 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                T (data.blockSplitEquiv.symm (Sum.inl static)))
            (fun live => dualFrequencyAction data.m1LiveCoeffMap T live)
            (Sum.inr live)
            =
          dualFrequencyAction data.m1LiveCoeffMap T live := by
            simp
        _ =
          dualFrequencyAction
            (data.reprCoeffMapFun 0 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inr live)) := by
            rw [data.dualFrequencyAction_m1LiveCoeffMap_apply]
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            T ((termOneReprSplit data).symm (Sum.inr live)) := by
            symm
            simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
              (termOneCreprFin_dualFrequencyAction_split_row data 0 T
                (Sum.inr live))
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            T j := by
            rw [hj]

open Boolean
/--
Indicator form of `MainTheorem.Boundary.termOne_m1SplitFreq_eq_rowZero`: the indicator that row 2
at `T₂ + T₄` equals the assembled Term₁ frequency of `T₁ + T₃` is the indicator that row 2 at
`T₂ + T₄` equals row 0 at `T₁ + T₃`.
-/
theorem MainTheorem.Boundary.termOne_rowTwo_shift_indicator_eq_rowZero_indicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T1 T2 T3 T4 : Fin idx.1 → V) :
    (if dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
          (fun k => T2 k + T4 k) =
        fun j =>
          Sum.elim
            (fun static =>
              dualFrequencyAction
                (data.reprCoeffMapFun 0 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                (fun k => T1 k + T3 k)
                (data.blockSplitEquiv.symm (Sum.inl static)))
            (fun live =>
              dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live)
            ((termOneReprSplit data) j) then
        (1 : ℝ) else 0) =
      (if dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
            (fun k => T2 k + T4 k) =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            (fun k => T1 k + T3 k) then
        (1 : ℝ) else 0) := by
  rw [MainTheorem.Boundary.termOne_m1SplitFreq_eq_rowZero data
    (fun k => T1 k + T3 k)]

open Boolean
/--
For fixed `T₁, T₃`, the sum of `f̂(T₂) f̂(T₄)` over pairs `(T₂, T₄)` with row 2 of
`commonAmbientCoeffMap (termOneCreprFin data)` at `T₂ + T₄` equal to row 0 at `T₁ + T₃` is at most
the zoom-square mass `E_z[f(z)²]`.
-/
theorem MainTheorem.Boundary.termOne_companion_rowZero_sum_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k => T1 k + T3 k) then
          1 else 0)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_le_zoomAvgSq
      data B hB F 2
      (dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
        (fun k => T1 k + T3 k))

open Boolean
/--
Absolute-value form of `MainTheorem.Boundary.termOne_companion_rowZero_sum_le_zoomAvgSq`: for
fixed `T₁, T₃`, the absolute value of the sum of `f̂(T₂) f̂(T₄)` over pairs with row 2 at
`T₂ + T₄` equal to row 0 at `T₁ + T₃` is at most the zoom-square mass.
-/
theorem MainTheorem.Boundary.termOne_companion_rowZero_sum_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k => T1 k + T3 k) then
          1 else 0)| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_abs_le_zoomAvgSq
      data B hB F 2
      (dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
        (fun k => T1 k + T3 k))

open Boolean
/--
The Term₂ frequency assembled from `reprCoeffMapFun 3` on static coordinates and
`m4LiveCoeffMap` on live coordinates is row 3 of `commonAmbientCoeffMap (termOneCreprFin data)`
at `T`.
-/
theorem MainTheorem.Boundary.termTwo_m4SplitFreq_eq_rowThree
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V) :
    (fun j =>
      Sum.elim
        (fun static =>
          dualFrequencyAction
            (data.reprCoeffMapFun 3 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inl static)))
        (fun live =>
          dualFrequencyAction data.m4LiveCoeffMap T live)
        ((termOneReprSplit data) j)) =
      dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3) T := by
  funext j
  cases hsplit : termOneReprSplit data j with
  | inl static =>
      have hj : (termOneReprSplit data).symm (Sum.inl static) = j := by
        rw [← hsplit]
        exact Equiv.symm_apply_apply (termOneReprSplit data) j
      calc
        Sum.elim
            (fun static =>
              dualFrequencyAction
                (data.reprCoeffMapFun 3 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                T (data.blockSplitEquiv.symm (Sum.inl static)))
            (fun live => dualFrequencyAction data.m4LiveCoeffMap T live)
            (Sum.inl static)
            =
          dualFrequencyAction
            (data.reprCoeffMapFun 3 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inl static)) := by
            simp
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
            T ((termOneReprSplit data).symm (Sum.inl static)) := by
            symm
            simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
              (termOneCreprFin_dualFrequencyAction_split_row data 3 T
                (Sum.inl static))
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
            T j := by
            rw [hj]
  | inr live =>
      have hj : (termOneReprSplit data).symm (Sum.inr live) = j := by
        rw [← hsplit]
        exact Equiv.symm_apply_apply (termOneReprSplit data) j
      calc
        Sum.elim
            (fun static =>
              dualFrequencyAction
                (data.reprCoeffMapFun 3 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                T (data.blockSplitEquiv.symm (Sum.inl static)))
            (fun live => dualFrequencyAction data.m4LiveCoeffMap T live)
            (Sum.inr live)
            =
          dualFrequencyAction data.m4LiveCoeffMap T live := by
            simp
        _ =
          dualFrequencyAction
            (data.reprCoeffMapFun 3 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inr live)) := by
            rw [data.dualFrequencyAction_m4LiveCoeffMap_apply]
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
            T ((termOneReprSplit data).symm (Sum.inr live)) := by
            symm
            simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
              (termOneCreprFin_dualFrequencyAction_split_row data 3 T
                (Sum.inr live))
        _ =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
            T j := by
            rw [hj]

open Boolean
/--
Indicator form of `MainTheorem.Boundary.termTwo_m4SplitFreq_eq_rowThree` for the `(3,1)`
pairing: the indicator that row 1 at `T₂ + T₄` equals the assembled Term₂ frequency of `T₁ + T₃`
is the indicator that row 1 at `T₂ + T₄` equals row 3 at `T₁ + T₃`.
-/
theorem MainTheorem.Boundary.termTwo_rowOne_shift_indicator_eq_rowThree_indicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T1 T2 T3 T4 : Fin idx.1 → V) :
    (if dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
          (fun k => T2 k + T4 k) =
        fun j =>
          Sum.elim
            (fun static =>
              dualFrequencyAction
                (data.reprCoeffMapFun 3 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                (fun k => T1 k + T3 k)
                (data.blockSplitEquiv.symm (Sum.inl static)))
            (fun live =>
              dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live)
            ((termOneReprSplit data) j) then
        (1 : ℝ) else 0) =
      (if dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
            (fun k => T2 k + T4 k) =
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
            (fun k => T1 k + T3 k) then
        (1 : ℝ) else 0) := by
  rw [MainTheorem.Boundary.termTwo_m4SplitFreq_eq_rowThree data
    (fun k => T1 k + T3 k)]

open Boolean
/--
For fixed `T₁, T₃`, the sum of `f̂(T₂) f̂(T₄)` over pairs `(T₂, T₄)` with row 1 of
`commonAmbientCoeffMap (termOneCreprFin data)` at `T₂ + T₄` equal to row 3 at `T₁ + T₃` is at most
the zoom-square mass `E_z[f(z)²]`.
-/
theorem MainTheorem.Boundary.termTwo_companion_rowThree_sum_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
              (fun k => T1 k + T3 k) then
          1 else 0)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_le_zoomAvgSq
      data B hB F 1
      (dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
        (fun k => T1 k + T3 k))

open Boolean
/--
Absolute-value form of `MainTheorem.Boundary.termTwo_companion_rowThree_sum_le_zoomAvgSq`: for
fixed `T₁, T₃`, the absolute value of the sum of `f̂(T₂) f̂(T₄)` over pairs with row 1 at
`T₂ + T₄` equal to row 3 at `T₁ + T₃` is at most the zoom-square mass.
-/
theorem MainTheorem.Boundary.termTwo_companion_rowThree_sum_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
              (fun k => T1 k + T3 k) then
          1 else 0)| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_abs_le_zoomAvgSq
      data B hB F 1
      (dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
        (fun k => T1 k + T3 k))

open Boolean
/--
In the Term₁ four-frequency sum over rank-layout coordinates of `T₁, T₃`, the indicator that
row 2 at `T₂ + T₄` equals the assembled Term₁ frequency of `T₁ + T₃` may be replaced by the
indicator that row 2 at `T₂ + T₄` equals row 0 at `T₁ + T₃`. This is
`MainTheorem.Boundary.termOne_rowTwo_shift_indicator_eq_rowZero_indicator` applied to every term.
-/
theorem MainTheorem.Boundary.termOneRankLayoutPair_rowTwoShift_eq_rowZeroFilter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            ∑ left1 :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              fun j =>
                                Sum.elim
                                  (fun static =>
                                    dualFrequencyAction
                                      (data.reprCoeffMapFun 0 :
                                        (Fin idx.1 → F2) →ₗ[F2]
                                          (data.form18BasisIndex → F2))
                                      (fun k => T1 k + T3 k)
                                      (data.blockSplitEquiv.symm (Sum.inl static)))
                                  (fun live =>
                                    dualFrequencyAction data.m1LiveCoeffMap
                                      (fun k => T1 k + T3 k) live)
                                  ((termOneReprSplit data) j) then
                            (1 : ℝ) else 0) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            ∑ left1 :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 0)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  rw [MainTheorem.Boundary.termOne_rowTwo_shift_indicator_eq_rowZero_indicator
    data
    (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1) T2
    (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2) T4]


end Grassmann.Pseudorandom
