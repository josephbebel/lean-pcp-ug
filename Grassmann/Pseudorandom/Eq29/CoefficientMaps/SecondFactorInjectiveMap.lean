import Grassmann.Pseudorandom.Eq29.CoefficientMaps.ClearedK1MapSourceFrequency

/-!
# Injectivity of the cleared `K₂` map, and the cleared `K₃` map

Part of the proof of equation (29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), with the `σ(·)` shifts removed ("cleared"). The dual
action (the transpose action on frequencies) of the second coefficient map `eq29ClearedK2Map` is
injective on its seven source blocks, and the `lambda_2` cleared frequency `T2` is its dual action
on an explicit source tuple (`T2_eq_dualFrequencyAction_eq29ClearedK2Map`).  The file then defines
the third coefficient map `eq29ClearedK3Map` by its rows and records the coefficients of those rows
on the live coordinates `A1`–`A4` (the `a` variables on `Σ₁, …, Σ₄`) and `P0` (the `p` variables on
`Δ₀'`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
The second-factor equation (29) coefficient map is injective on its seven
source blocks.  Each source coordinate is recovered by reading the dual action
at the corresponding clean target coordinate.
-/
theorem dualFrequencyAction_eq29ClearedK2Map_injective
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) (V := V)) := by
  intro T U h
  funext k
  have hk := congrFun h
    (eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
      (phi6 := phi6) k)
  rw [dualFrequencyAction_eq29ClearedK2Map_target,
    dualFrequencyAction_eq29ClearedK2Map_target] at hk
  exact hk

/--
Source frequency tuple realizing the `lambda_2` cleared frequency `T2 freq` as
the dual action of `eq29ClearedK2Map`.

`W1 -> Z1, Z3 -> Z3, P5 -> Z5, S0 -> Q0, Q0 -> Z0, D0pp -> Q0'', X1 -> Q1`.
-/
def eq29ClearedK2SourceOf
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => freq.W1 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => freq.Z3 i
  | Sum.inl (Sum.inl (Sum.inr i)) => freq.P5 i
  | Sum.inl (Sum.inr (Sum.inl i)) => freq.S0 i
  | Sum.inl (Sum.inr (Sum.inr i)) => freq.Q0 i
  | Sum.inr (Sum.inl i) => freq.D0pp i
  | Sum.inr (Sum.inr i) => freq.X1 i

/--
The `lambda_2` cleared frequency `T2 freq` is the dual action of the second
equation (29) coefficient map on the realizing source tuple.
-/
theorem T2_eq_dualFrequencyAction_eq29ClearedK2Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.T2 freq =
      dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
        (eq29ClearedK2SourceOf freq) := by
  rw [dualFrequencyAction_eq29ClearedK2Map]
  rfl

/--
The index type of the source of the third coefficient map `K₃` of the cleared equation (29),
with blocks `a_Σ1, a_Σ2, a_Σ3, a_Σ4, (p+q)_Δ0', (p+q)_Δ0'', (p+q)_Δ1`.
-/
abbrev Eq29.ClearedK3Index
    (sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ) :=
  ((((Fin sigma1 ⊕ Fin sigma2) ⊕ Fin sigma3) ⊕ Fin sigma4) ⊕
    ((Fin psi7a ⊕ Fin d0Right) ⊕ Fin delta1))

/-- The inclusion of the `a_Σ1` block into the `K₃` source index. -/
def eq29ClearedK3_A1
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma1) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))

/-- The inclusion of the `a_Σ2` block into the `K₃` source index. -/
def eq29ClearedK3_A2
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma2) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The inclusion of the `a_Σ3` block into the `K₃` source index. -/
def eq29ClearedK3_A3
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma3) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inl (Sum.inl (Sum.inr i))

/-- The inclusion of the `a_Σ4` block into the `K₃` source index. -/
def eq29ClearedK3_A4
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma4) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inl (Sum.inr i)

/-- The inclusion of the `(p+q)_Δ0'` block into the `K₃` source index. -/
def eq29ClearedK3_PQ0
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin psi7a) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inr (Sum.inl (Sum.inl i))

/-- The inclusion of the `(p+q)_Δ0''` block into the `K₃` source index. -/
def eq29ClearedK3_PQ0pp
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin d0Right) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inr (Sum.inl (Sum.inr i))

/-- The inclusion of the `(p+q)_Δ1` block into the `K₃` source index. -/
def eq29ClearedK3_PQ1
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (i : Fin delta1) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 :=
  Sum.inr (Sum.inr i)

/--
The rows of the third coefficient map of the cleared equation (29), as vectors on the live
coordinates: the unit vectors `a_1`, …, `a_4`, and the `(p+q)` rows `P0+Q0`, `P0''+Q0''`,
`P1+Q1`, each with two nonzero coordinates.
-/
def eq29ClearedK3Rows
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 → F2 :=
  match k with
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
      Pi.single (Sum.inl (cleanKAYZ_A1Index i)) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Pi.single (Sum.inl (cleanKAYZ_A2Index i)) 1
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      Pi.single (Sum.inl (cleanKAYZ_A3Index i)) 1
  | Sum.inl (Sum.inr i) =>
      Pi.single (Sum.inl (cleanKAYZ_A4Index i)) 1
  | Sum.inr (Sum.inl (Sum.inl i)) =>
      Pi.single (Sum.inr (cleanKPQ_P0Index i)) 1 +
        Pi.single (Sum.inr (cleanKPQ_Q0Index i)) 1
  | Sum.inr (Sum.inl (Sum.inr i)) =>
      Pi.single (Sum.inr (cleanKPQ_P0ppIndex i)) 1 +
        Pi.single (Sum.inr (cleanKPQ_Q0ppIndex i)) 1
  | Sum.inr (Sum.inr i) =>
      Pi.single (Sum.inr (cleanKPQ_P1Index i)) 1 +
        Pi.single (Sum.inr (cleanKPQ_Q1Index i)) 1

/-- The third-factor coefficient map of the cleared equation (29). -/
def eq29ClearedK3Map
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → F2) →ₗ[F2]
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) :=
  frequencyCombination
    (eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1)

/-- The `A1` third-factor row has coefficient `1` on its `A1` coordinate. -/
theorem eq29ClearedK3Rows_A1_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma1) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_A1 i)
        (Sum.inl (cleanKAYZ_A1Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_A1, Pi.single]

/--
Away from its own source row, the `A1` third-factor row coefficient vanishes
on the `A1` coordinate.
-/
theorem eq29ClearedK3Rows_A1_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma1)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_A1 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inl (cleanKAYZ_A1Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_A1, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, Pi.single,
      Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_A2Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_A3Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_A4Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_P0Index,
      cleanKPQ_Q0Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- The `A2` third-factor row has coefficient `1` on its `A2` coordinate. -/
theorem eq29ClearedK3Rows_A2_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma2) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_A2 i)
        (Sum.inl (cleanKAYZ_A2Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_A2, Pi.single]

/--
Away from its own source row, the `A2` third-factor row coefficient vanishes
on the `A2` coordinate.
-/
theorem eq29ClearedK3Rows_A2_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma2)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_A2 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inl (cleanKAYZ_A2Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_A2Index,
      Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_A2, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, Pi.single,
      Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKAYZ_A3Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKAYZ_A4Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_P0Index,
      cleanKPQ_Q0Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- The `A3` third-factor row has coefficient `1` on its `A3` coordinate. -/
theorem eq29ClearedK3Rows_A3_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma3) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_A3 i)
        (Sum.inl (cleanKAYZ_A3Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_A3, Pi.single]

/--
Away from its own source row, the `A3` third-factor row coefficient vanishes
on the `A3` coordinate.
-/
theorem eq29ClearedK3Rows_A3_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma3)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_A3 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inl (cleanKAYZ_A3Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_A3Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKAYZ_A3Index,
      Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_A3, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, Pi.single,
      Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKAYZ_A4Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_P0Index,
      cleanKPQ_Q0Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- The `A4` third-factor row has coefficient `1` on its `A4` coordinate. -/
theorem eq29ClearedK3Rows_A4_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma4) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_A4 i)
        (Sum.inl (cleanKAYZ_A4Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_A4, Pi.single]

/--
Away from its own source row, the `A4` third-factor row coefficient vanishes
on the `A4` coordinate.
-/
theorem eq29ClearedK3Rows_A4_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin sigma4)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_A4 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inl (cleanKAYZ_A4Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKAYZ_A4Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKAYZ_A4Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKAYZ_A4Index,
      Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_A4, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, Pi.single,
      Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_P0Index,
      cleanKPQ_Q0Index, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]

/-- The `P0+Q0` third-factor row has coefficient `1` on its `P0` coordinate. -/
theorem eq29ClearedK3Rows_PQ0_P0_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin psi7a) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_PQ0 i)
        (Sum.inr (cleanKPQ_P0Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_PQ0,
    cleanKPQ_P0Index, cleanKPQ_Q0Index, Pi.single, Function.update]

/-- The `P0+Q0` third-factor row has coefficient `1` on its `Q0` coordinate. -/
theorem eq29ClearedK3Rows_PQ0_Q0_coeff_one
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin psi7a) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 (eq29ClearedK3_PQ0 i)
        (Sum.inr (cleanKPQ_Q0Index i)) =
      1 := by
  simp [eq29ClearedK3Rows, eq29ClearedK3_PQ0,
    cleanKPQ_P0Index, cleanKPQ_Q0Index, Pi.single, Function.update]

/-- Away from its own source row, the `P0+Q0` row vanishes on `P0`. -/
theorem eq29ClearedK3Rows_PQ0_P0_coeff_zero_of_ne
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (i : Fin psi7a)
    (k : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1)
    (hk : k ≠ eq29ClearedK3_PQ0 i) :
    eq29ClearedK3Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k (Sum.inr (cleanKPQ_P0Index i)) =
      0 := by
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · simp [eq29ClearedK3Rows, cleanKAYZ_A1Index, cleanKPQ_P0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A2Index, cleanKPQ_P0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A3Index, cleanKPQ_P0Index,
      Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKAYZ_A4Index, cleanKPQ_P0Index,
      Pi.single, Function.update]
  · have hki : k ≠ i := by
      intro hki
      exact hk (by
        simp [eq29ClearedK3_PQ0, hki])
    have hik : i ≠ k := Ne.symm hki
    simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_Q0Index,
      Pi.single, Function.update, hik]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_P0ppIndex,
      cleanKPQ_Q0ppIndex, Pi.single, Function.update]
  · simp [eq29ClearedK3Rows, cleanKPQ_P0Index, cleanKPQ_P1Index,
      cleanKPQ_Q1Index, Pi.single, Function.update]


end Fourier.NormalForm
end Grassmann.Pseudorandom
