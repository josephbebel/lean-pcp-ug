import Grassmann.Pseudorandom.Eq29.CoefficientMaps.SecondFactorInjectiveMap

/-!
# Row coefficients of the third equation-(29) coefficient map

Coefficient facts for the rows `eq29ClearedK3Rows` of the third-factor coefficient map of equation
(29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), with the `σ(·)` shifts removed: the `P0''+Q0''` and `P1+Q1` rows have coefficient
`1` on their own `P` and `Q` coordinates; away from its own source row, the `P0+Q0` row vanishes on
`Q0` and the `P0''+Q0''` and `P1+Q1` rows vanish on their `P` and `Q` coordinates; and no row has a
coefficient on a `Z0` (`z_{Ψ₇a}`), a `Y1` (`y_{Φ₁}`), or any live `a`, `y`, `z` coordinate other
than `A1`–`A4` (`a_{Σ₁}, …, a_{Σ₄}`).  The main result `dualFrequencyAction_eq29ClearedK3Map`
identifies the dual action of `eq29ClearedK3Map` with the cleared frequency map `T₃`
(`eq29ClearedT3`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- Away from its own source row, the `P0+Q0` row vanishes on `Q0`. -/
theorem eq29ClearedK3Rows_PQ0_Q0_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin psi7a)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_PQ0 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_Q0Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_Q0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_Q0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_Q0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_Q0Index,
      Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_PQ0, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      Pi.single, Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKPQ_Q0Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_Q0Index, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- No third-factor row has a coefficient on a `Z0` coordinate. -/
theorem eq29ClearedK3Rows_Z0_coeff_zero
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin psi7a)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_Z0Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_Z0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_Z0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_Z0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_Z0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      cleanKPQ_Z0Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
      cleanKPQ_Z0Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P1Index, cleanKPQ_Q1Index,
      cleanKPQ_Z0Index, Pi.single, Function.update]

/--
The `P0''+Q0''` third-factor row has coefficient `1` on its `P0''`
coordinate.
-/
theorem eq29ClearedK3Rows_PQ0pp_P0pp_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin d0Right) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_PQ0pp i)
        (Sum.inr (cleanKPQ_P0ppIndex i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_PQ0pp,
    cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex, Pi.single, Function.update]

/--
The `P0''+Q0''` third-factor row has coefficient `1` on its `Q0''`
coordinate.
-/
theorem eq29ClearedK3Rows_PQ0pp_Q0pp_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin d0Right) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_PQ0pp i)
        (Sum.inr (cleanKPQ_Q0ppIndex i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_PQ0pp,
    cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex, Pi.single, Function.update]

/-- Away from its own source row, the `P0''+Q0''` row vanishes on `P0''`. -/
theorem eq29ClearedK3Rows_PQ0pp_P0pp_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin d0Right)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_PQ0pp i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_P0ppIndex i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_P0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_P0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_P0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_P0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      cleanKPQ_P0ppIndex, Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_PQ0pp, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
      Pi.single, Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- Away from its own source row, the `P0''+Q0''` row vanishes on `Q0''`. -/
theorem eq29ClearedK3Rows_PQ0pp_Q0pp_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin d0Right)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_PQ0pp i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_Q0ppIndex i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_Q0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_Q0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_Q0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_Q0ppIndex,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_PQ0pp, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
      Pi.single, Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKPQ_Q0ppIndex, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- The `P1+Q1` third-factor row has coefficient `1` on its `P1` coordinate. -/
theorem eq29ClearedK3Rows_PQ1_P1_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin delta1) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_PQ1 i)
        (Sum.inr (cleanKPQ_P1Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_PQ1,
    cleanKPQ_P1Index, cleanKPQ_Q1Index, Pi.single, Function.update]

/-- The `P1+Q1` third-factor row has coefficient `1` on its `Q1` coordinate. -/
theorem eq29ClearedK3Rows_PQ1_Q1_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin delta1) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_PQ1 i)
        (Sum.inr (cleanKPQ_Q1Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_PQ1,
    cleanKPQ_P1Index, cleanKPQ_Q1Index, Pi.single, Function.update]

/-- Away from its own source row, the `P1+Q1` row vanishes on `P1`. -/
theorem eq29ClearedK3Rows_PQ1_P1_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin delta1)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_PQ1 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_P1Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_P1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_P1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_P1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_P1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      cleanKPQ_P1Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
      cleanKPQ_P1Index, Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_PQ1, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKPQ_P1Index, cleanKPQ_Q1Index,
      Pi.single, Function.update, hik]

/-- Away from its own source row, the `P1+Q1` row vanishes on `Q1`. -/
theorem eq29ClearedK3Rows_PQ1_Q1_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin delta1)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_PQ1 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_Q1Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_Q1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_Q1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_Q1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_Q1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
      cleanKPQ_Q1Index, Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_PQ1, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKPQ_P1Index, cleanKPQ_Q1Index,
      Pi.single, Function.update, hik]

/-- No third-factor row has a coefficient on a `Y1` coordinate. -/
theorem eq29ClearedK3Rows_Y1_coeff_zero
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma1)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inl (cleanKAYZ_Y1Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_Y1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKAYZ_Y1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKAYZ_Y1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKAYZ_Y1Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      cleanKAYZ_Y1Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0ppIndex, cleanKPQ_Q0ppIndex,
      cleanKAYZ_Y1Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P1Index, cleanKPQ_Q1Index,
      cleanKAYZ_Y1Index, Pi.single, Function.update]

/--
An `A,Y,Z` clean coordinate that is not one of `A1,A2,A3,A4` receives zero
coefficient from every third-factor equation (29) row.
-/
theorem eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (y : CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (hA1 : ∀ i : Fin sigma1, cleanKAYZ_A1Index i ≠ y)
    (hA2 : ∀ i : Fin sigma2, cleanKAYZ_A2Index i ≠ y)
    (hA3 : ∀ i : Fin sigma3, cleanKAYZ_A3Index i ≠ y)
    (hA4 : ∀ i : Fin sigma4, cleanKAYZ_A4Index i ≠ y)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inl y) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · rw [eq29ClearedK3Rows]
    have hne :
        (Sum.inl (cleanKAYZ_A1Index k) :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1) ≠
          Sum.inl y := by
      intro h
      exact hA1 k (show cleanKAYZ_A1Index k = y from Sum.inl.inj h)
    exact (Pi.single_eq_of_ne
      (M := fun _ : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 => F2) (Ne.symm hne) (1 : F2))
  · rw [eq29ClearedK3Rows]
    have hne :
        (Sum.inl (cleanKAYZ_A2Index k) :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1) ≠
          Sum.inl y := by
      intro h
      exact hA2 k (show cleanKAYZ_A2Index k = y from Sum.inl.inj h)
    exact (Pi.single_eq_of_ne
      (M := fun _ : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 => F2) (Ne.symm hne) (1 : F2))
  · rw [eq29ClearedK3Rows]
    have hne :
        (Sum.inl (cleanKAYZ_A3Index k) :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1) ≠
          Sum.inl y := by
      intro h
      exact hA3 k (show cleanKAYZ_A3Index k = y from Sum.inl.inj h)
    exact (Pi.single_eq_of_ne
      (M := fun _ : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 => F2) (Ne.symm hne) (1 : F2))
  · rw [eq29ClearedK3Rows]
    have hne :
        (Sum.inl (cleanKAYZ_A4Index k) :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1) ≠
          Sum.inl y := by
      intro h
      exact hA4 k (show cleanKAYZ_A4Index k = y from Sum.inl.inj h)
    exact (Pi.single_eq_of_ne
      (M := fun _ : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 => F2) (Ne.symm hne) (1 : F2))
  · simp [eq29ClearedK3Rows, Pi.single_eq_of_ne]
  · simp [eq29ClearedK3Rows, Pi.single_eq_of_ne]
  · simp [eq29ClearedK3Rows, Pi.single_eq_of_ne]

/--
The dual action of the third-factor coefficient map `eq29ClearedK3Map` is the cleared
equation (29) frequency map `T₃` (`eq29ClearedT3`) applied to the seven source blocks.
-/
@[simp] theorem dualFrequencyAction_eq29ClearedK3Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T =
      eq29ClearedT3
        (fun i => T (eq29ClearedK3_A1 i))
        (fun i => T (eq29ClearedK3_A2 i))
        (fun i => T (eq29ClearedK3_A3 i))
        (fun i => T (eq29ClearedK3_A4 i))
        (fun i => T (eq29ClearedK3_PQ0 i))
        (fun i => T (eq29ClearedK3_PQ0pp i))
        (fun i => T (eq29ClearedK3_PQ1 i)) := by
  classical
  let rows :=
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1
  let S :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V :=
    eq29ClearedT3
      (fun i => T (eq29ClearedK3_A1 i))
      (fun i => T (eq29ClearedK3_A2 i))
      (fun i => T (eq29ClearedK3_A3 i))
      (fun i => T (eq29ClearedK3_A4 i))
      (fun i => T (eq29ClearedK3_PQ0 i))
      (fun i => T (eq29ClearedK3_PQ0pp i))
      (fun i => T (eq29ClearedK3_PQ1 i))
  have hit
      (i0 :
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
      (k0 :
        Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1)
      (hone : rows k0 i0 = 1)
      (hzero : ∀ k, k ≠ k0 → rows k i0 = 0) :
      dualFrequencyAction
          (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) T i0 =
        T k0 := by
    simpa [rows, eq29ClearedK3Map] using
      (dualFrequencyAction_frequencyCombination_eq_of_row_coeffs rows T i0 k0
        hone hzero)
  have zero
      (i0 :
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) (hzero : ∀ k, rows k i0 = 0) :
      dualFrequencyAction
          (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) T i0 =
        0 := by
    simpa [rows, eq29ClearedK3Map] using
      (dualFrequencyAction_frequencyCombination_eq_zero_of_row_coeffs rows T i0
        hzero)
  change
    dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T =
      S
  funext x
  rcases x with x | x
  · exact congrFun (show
        (fun y : CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inl y)) =
            fun y => S (Sum.inl y) by
        apply cleanKAYZ_function_ext
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_A1,
            cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A1Index] using
            (hit (Sum.inl (cleanKAYZ_A1Index i))
              (eq29ClearedK3_A1 i)
              (eq29ClearedK3Rows_A1_coeff_one sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_A1_coeff_zero_of_ne sigma1
                  sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y1Index] using
            (zero (Sum.inl (cleanKAYZ_Y1Index i)) (by
              intro k
              exact eq29ClearedK3Rows_Y1_coeff_zero sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i k))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z1Index] using
            (zero (Sum.inl (cleanKAYZ_Z1Index i)) (by
              intro k
              exact eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A sigma1
                sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
                (cleanKAYZ_Z1Index i)
                (by intro j; simp [cleanKAYZ_A1Index, cleanKAYZ_Z1Index])
                (by intro j; simp [cleanKAYZ_A2Index, cleanKAYZ_Z1Index])
                (by intro j; simp [cleanKAYZ_A3Index, cleanKAYZ_Z1Index])
                (by intro j; simp [cleanKAYZ_A4Index, cleanKAYZ_Z1Index]) k))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_A2,
            cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A2Index] using
            (hit (Sum.inl (cleanKAYZ_A2Index i))
              (eq29ClearedK3_A2 i)
              (eq29ClearedK3Rows_A2_coeff_one sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_A2_coeff_zero_of_ne sigma1
                  sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y2Index] using
            (zero (Sum.inl (cleanKAYZ_Y2Index i)) (by
              intro k
              exact eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A sigma1
                sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
                (cleanKAYZ_Y2Index i)
                (by intro j; simp [cleanKAYZ_A1Index, cleanKAYZ_Y2Index])
                (by intro j; simp [cleanKAYZ_A2Index, cleanKAYZ_Y2Index])
                (by intro j; simp [cleanKAYZ_A3Index, cleanKAYZ_Y2Index])
                (by intro j; simp [cleanKAYZ_A4Index, cleanKAYZ_Y2Index]) k))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_A3,
            cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A3Index] using
            (hit (Sum.inl (cleanKAYZ_A3Index i))
              (eq29ClearedK3_A3 i)
              (eq29ClearedK3Rows_A3_coeff_one sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_A3_coeff_zero_of_ne sigma1
                  sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z3Index] using
            (zero (Sum.inl (cleanKAYZ_Z3Index i)) (by
              intro k
              exact eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A sigma1
                sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
                (cleanKAYZ_Z3Index i)
                (by intro j; simp [cleanKAYZ_A1Index, cleanKAYZ_Z3Index])
                (by intro j; simp [cleanKAYZ_A2Index, cleanKAYZ_Z3Index])
                (by intro j; simp [cleanKAYZ_A3Index, cleanKAYZ_Z3Index])
                (by intro j; simp [cleanKAYZ_A4Index, cleanKAYZ_Z3Index]) k))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_A4,
            cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index] using
            (hit (Sum.inl (cleanKAYZ_A4Index i))
              (eq29ClearedK3_A4 i)
              (eq29ClearedK3Rows_A4_coeff_one sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_A4_coeff_zero_of_ne sigma1
                  sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y5Index] using
            (zero (Sum.inl (cleanKAYZ_Y5Index i)) (by
              intro k
              exact eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A sigma1
                sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
                (cleanKAYZ_Y5Index i)
                (by intro j; simp [cleanKAYZ_A1Index, cleanKAYZ_Y5Index])
                (by intro j; simp [cleanKAYZ_A2Index, cleanKAYZ_Y5Index])
                (by intro j; simp [cleanKAYZ_A3Index, cleanKAYZ_Y5Index])
                (by intro j; simp [cleanKAYZ_A4Index, cleanKAYZ_Y5Index]) k))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z5Index] using
            (zero (Sum.inl (cleanKAYZ_Z5Index i)) (by
              intro k
              exact eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A sigma1
                sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
                (cleanKAYZ_Z5Index i)
                (by intro j; simp [cleanKAYZ_A1Index, cleanKAYZ_Z5Index])
                (by intro j; simp [cleanKAYZ_A2Index, cleanKAYZ_Z5Index])
                (by intro j; simp [cleanKAYZ_A3Index, cleanKAYZ_Z5Index])
                (by intro j; simp [cleanKAYZ_A4Index, cleanKAYZ_Z5Index]) k))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y6Index] using
            (zero (Sum.inl (cleanKAYZ_Y6Index i)) (by
              intro k
              exact eq29ClearedK3Rows_AYZ_coeff_zero_of_not_A sigma1
                sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
                (cleanKAYZ_Y6Index i)
                (by intro j; simp [cleanKAYZ_A1Index, cleanKAYZ_Y6Index])
                (by intro j; simp [cleanKAYZ_A2Index, cleanKAYZ_Y6Index])
                (by intro j; simp [cleanKAYZ_A3Index, cleanKAYZ_Y6Index])
                (by intro j; simp [cleanKAYZ_A4Index, cleanKAYZ_Y6Index]) k))) x
  · exact congrFun (show
        (fun y : CleanKPQIndex psi7a d0Right delta1 =>
          dualFrequencyAction
            (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inr y)) =
            fun y => S (Sum.inr y) by
        apply cleanKPQ_function_ext
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_PQ0,
            cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0Index] using
            (hit (Sum.inr (cleanKPQ_P0Index i))
              (eq29ClearedK3_PQ0 i)
              (eq29ClearedK3Rows_PQ0_P0_coeff_one sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_PQ0_P0_coeff_zero_of_ne
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_PQ0,
            cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0Index] using
            (hit (Sum.inr (cleanKPQ_Q0Index i))
              (eq29ClearedK3_PQ0 i)
              (eq29ClearedK3Rows_PQ0_Q0_coeff_one sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_PQ0_Q0_coeff_zero_of_ne
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Z0Index] using
            (zero (Sum.inr (cleanKPQ_Z0Index i)) (by
              intro k
              exact eq29ClearedK3Rows_Z0_coeff_zero sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i k))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_PQ0pp,
            cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0ppIndex] using
            (hit (Sum.inr (cleanKPQ_P0ppIndex i))
              (eq29ClearedK3_PQ0pp i)
              (eq29ClearedK3Rows_PQ0pp_P0pp_coeff_one sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_PQ0pp_P0pp_coeff_zero_of_ne
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_PQ0pp,
            cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0ppIndex] using
            (hit (Sum.inr (cleanKPQ_Q0ppIndex i))
              (eq29ClearedK3_PQ0pp i)
              (eq29ClearedK3Rows_PQ0pp_Q0pp_coeff_one sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_PQ0pp_Q0pp_coeff_zero_of_ne
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_PQ1,
            cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P1Index] using
            (hit (Sum.inr (cleanKPQ_P1Index i))
              (eq29ClearedK3_PQ1 i)
              (eq29ClearedK3Rows_PQ1_P1_coeff_one sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_PQ1_P1_coeff_zero_of_ne
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1 i k hk))
        · intro i
          simpa [S, eq29ClearedT3, rows, eq29ClearedK3Rows,
            Pi.single, Function.update, eq_comm, eq29ClearedK3_PQ1,
            cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q1Index] using
            (hit (Sum.inr (cleanKPQ_Q1Index i))
              (eq29ClearedK3_PQ1 i)
              (eq29ClearedK3Rows_PQ1_Q1_coeff_one sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 i)
              (by
                intro k hk
                exact eq29ClearedK3Rows_PQ1_Q1_coeff_zero_of_ne
                  sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                  delta1 i k hk))) x


end Fourier.NormalForm
end Grassmann.Pseudorandom
