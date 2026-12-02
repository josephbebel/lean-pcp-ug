import Grassmann.Pseudorandom.Eq29.CoefficientMaps.ThirdFactorRowVanishing

/-!
# Source frequency of the cleared `K₃` map, and the cleared `K₄` map

Part of the proof of equation (29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The *cleared* frequency `T₃` of the factor `λ₃` is its
frequency on the live coordinates (`CleanKVariableIndex`, the variables expanded in §7) once the
`σ(·)` shifts are removed by basis invariance. This file gives the source frequency tuple realizing
`T₃` as the dual action (the transpose action on frequencies) of `eq29ClearedK3Map`
(`T3_eq_dualFrequencyAction_eq29ClearedK3Map`).  It then defines the fourth coefficient map
`eq29ClearedK4Map` of the cleared equation (29) by its rows, records for each live coordinate the
unique row that contains it (`eq29ClearedK4Source`), and shows that the dual action of `K₄` is the
cleared frequency map `T₄` (`dualFrequencyAction_eq29ClearedK4Map`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
Source frequency tuple realizing the `lambda_3` cleared frequency `T3 freq` as
the dual action of `eq29ClearedK3Map`.

`W1 -> A1, Y2 -> A2, Z3 -> A3, B4 -> A4, S0 -> (p+q)_Δ0', D0pp -> (p+q)_Δ0'',
X1 -> (p+q)_Δ1`.
-/
def eq29ClearedK3SourceOf
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => freq.W1 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => freq.Y2 i
  | Sum.inl (Sum.inl (Sum.inr i)) => freq.Z3 i
  | Sum.inl (Sum.inr i) => freq.B4 i
  | Sum.inr (Sum.inl (Sum.inl i)) => freq.S0 i
  | Sum.inr (Sum.inl (Sum.inr i)) => freq.D0pp i
  | Sum.inr (Sum.inr i) => freq.X1 i

/--
The `lambda_3` cleared frequency `T3 freq` is the dual action of the third
equation (29) coefficient map on the realizing source tuple.
-/
theorem T3_eq_dualFrequencyAction_eq29ClearedK3Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.T3 freq =
      dualFrequencyAction
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
        (eq29ClearedK3SourceOf freq) := by
  rw [dualFrequencyAction_eq29ClearedK3Map]
  rfl

/--
The index type of the source of the fourth coefficient map `K₄` of the cleared equation (29),
with blocks `a_Σ1+y_Φ1+z_Ψ1, a_Σ2+y_Φ2, a_Σ3+z_Ψ3, a_Σ4, y_Φ5+z_Ψ5, y_Φ6, z_Ψ7a+p_Δ0', p_Δ1`.
-/
abbrev Eq29.ClearedK4Index
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ) :=
  (((((Fin sigma1 ⊕ Fin sigma2) ⊕ Fin sigma3) ⊕ Fin sigma4) ⊕
      Fin phi5) ⊕
    Fin phi6) ⊕
    (Fin psi7a ⊕ Fin delta1)

instance instDecidableEqEq29.ClearedK4Index
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ) :
    DecidableEq
      (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1) := by
  exact Classical.decEq _

/-- The inclusion of the `a_Σ1+y_Φ1+z_Ψ1` block into the `K₄` source index. -/
def eq29ClearedK4_W1
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin sigma1) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))

/-- The inclusion of the `a_Σ2+y_Φ2` block into the `K₄` source index. -/
def eq29ClearedK4_Y2
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin sigma2) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))

/-- The inclusion of the `a_Σ3+z_Ψ3` block into the `K₄` source index. -/
def eq29ClearedK4_Z3
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin sigma3) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))

/-- The inclusion of the `a_Σ4` block into the `K₄` source index. -/
def eq29ClearedK4_B4
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin sigma4) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The inclusion of the `y_Φ5+z_Ψ5` block into the `K₄` source index. -/
def eq29ClearedK4_P5
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin phi5) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inl (Sum.inl (Sum.inr i))

/-- The inclusion of the `y_Φ6` block into the `K₄` source index. -/
def eq29ClearedK4_T6
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin phi6) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inl (Sum.inr i)

/-- The inclusion of the `z_Ψ7a+p_Δ0'` block into the `K₄` source index. -/
def eq29ClearedK4_Q0
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin psi7a) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inr (Sum.inl i)

/-- The inclusion of the `p_Δ1` block into the `K₄` source index. -/
def eq29ClearedK4_N1
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (i : Fin delta1) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 :=
  Sum.inr (Sum.inr i)

/--
The rows of the fourth coefficient map of the cleared equation (29), as vectors on the live
coordinates: `(a+y+z)_1`, `(a+y)_2`, `(a+z)_3`, `a_4`, `(y+z)_5`, `y_6`, `z_Ψ7a+p_Δ0'`, and
`p_Δ1`.
-/
def eq29ClearedK4Rows
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a delta1) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 → F2 :=
  match k with
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) =>
      Pi.single (Sum.inl (cleanKAYZ_A1Index i)) 1 +
        Pi.single (Sum.inl (cleanKAYZ_Y1Index i)) 1 +
          Pi.single (Sum.inl (cleanKAYZ_Z1Index i)) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) =>
      Pi.single (Sum.inl (cleanKAYZ_A2Index i)) 1 +
        Pi.single (Sum.inl (cleanKAYZ_Y2Index i)) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
      Pi.single (Sum.inl (cleanKAYZ_A3Index i)) 1 +
        Pi.single (Sum.inl (cleanKAYZ_Z3Index i)) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Pi.single (Sum.inl (cleanKAYZ_A4Index i)) 1
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      Pi.single (Sum.inl (cleanKAYZ_Y5Index i)) 1 +
        Pi.single (Sum.inl (cleanKAYZ_Z5Index i)) 1
  | Sum.inl (Sum.inr i) =>
      Pi.single (Sum.inl (cleanKAYZ_Y6Index i)) 1
  | Sum.inr (Sum.inl i) =>
      Pi.single (Sum.inr (cleanKPQ_P0Index i)) 1 +
        Pi.single (Sum.inr (cleanKPQ_Z0Index i)) 1
  | Sum.inr (Sum.inr i) =>
      Pi.single (Sum.inr (cleanKPQ_P1Index i)) 1

/--
For each live coordinate, the row of `K₄` that contains it (each live coordinate lies in at most
one row), or `none` if no row of `K₄` contains it.
-/
def eq29ClearedK4Source
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 →
      Option
        (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a delta1) :=
  fun x =>
    match x with
    | Sum.inl y =>
        match y with
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))) =>
            some (eq29ClearedK4_W1 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))) =>
            some (eq29ClearedK4_W1 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) =>
            some (eq29ClearedK4_W1 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))) =>
            some (eq29ClearedK4_Y2 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))) =>
            some (eq29ClearedK4_Y2 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))) =>
            some (eq29ClearedK4_Z3 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr i)))) =>
            some (eq29ClearedK4_Z3 i)
        | Sum.inl (Sum.inl (Sum.inr i)) =>
            some (eq29ClearedK4_B4 i)
        | Sum.inl (Sum.inr (Sum.inl i)) =>
            some (eq29ClearedK4_P5 i)
        | Sum.inl (Sum.inr (Sum.inr i)) =>
            some (eq29ClearedK4_P5 i)
        | Sum.inr i =>
            some (eq29ClearedK4_T6 i)
    | Sum.inr p =>
        match p with
        | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) =>
            some (eq29ClearedK4_Q0 i)
        | Sum.inl (Sum.inl (Sum.inl (Sum.inr _))) =>
            none
        | Sum.inl (Sum.inl (Sum.inr i)) =>
            some (eq29ClearedK4_Q0 i)
        | Sum.inl (Sum.inr (Sum.inl _)) =>
            none
        | Sum.inl (Sum.inr (Sum.inr _)) =>
            none
        | Sum.inr (Sum.inl i) =>
            some (eq29ClearedK4_N1 i)
        | Sum.inr (Sum.inr _) =>
            none

/-- The entry of row `k` of `K₄` at the live coordinate `i` is `1` exactly when
`eq29ClearedK4Source i = some k`. -/
theorem eq29ClearedK4Rows_coeff_eq_source
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a delta1)
    (i :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
    eq29ClearedK4Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 k i =
      if eq29ClearedK4Source sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 i = some k then 1 else 0 := by
  rcases i with i | i
  · rcases i with ((((((i | i) | i) | (i | i)) | (i | i)) | i) | (i | i)) | i
    all_goals
      rcases k with (((((k | k) | k) | k) | k) | k) | (k | k) <;>
        simp [eq29ClearedK4Rows, eq29ClearedK4Source,
          eq29ClearedK4_W1, eq29ClearedK4_Y2,
          eq29ClearedK4_Z3, eq29ClearedK4_B4,
          eq29ClearedK4_P5, eq29ClearedK4_T6, Pi.single,
          Function.update, cleanKAYZ_A1Index, cleanKAYZ_Y1Index,
          cleanKAYZ_Z1Index, cleanKAYZ_A2Index, cleanKAYZ_Y2Index,
          cleanKAYZ_A3Index, cleanKAYZ_Z3Index, cleanKAYZ_A4Index,
          cleanKAYZ_Y5Index, cleanKAYZ_Z5Index, cleanKAYZ_Y6Index]
    all_goals
      split_ifs <;> simp_all
    all_goals
      subst k
      rfl
  · rcases i with ((((i | i) | i) | (i | i)) | (i | i))
    all_goals
      rcases k with (((((k | k) | k) | k) | k) | k) | (k | k) <;>
        simp [eq29ClearedK4Rows, eq29ClearedK4Source,
          eq29ClearedK4_Q0, eq29ClearedK4_N1, Pi.single,
          Function.update, cleanKPQ_P0Index, cleanKPQ_Z0Index,
          cleanKPQ_P1Index]
    all_goals
      split_ifs <;> simp_all
    all_goals
      subst k
      rfl

/-- The fourth-factor coefficient map of the cleared equation (29). -/
def eq29ClearedK4Map
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1 → F2) →ₗ[F2]
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) :=
  frequencyCombination
    (eq29ClearedK4Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1)

/-- The dual action of the fourth coefficient map is the cleared equation (29) frequency map
`T₄`. -/
@[simp] theorem dualFrequencyAction_eq29ClearedK4Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1 → V) :
    dualFrequencyAction
        (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T =
      eq29ClearedT4
        (fun i => T (eq29ClearedK4_W1 i))
        (fun i => T (eq29ClearedK4_Y2 i))
        (fun i => T (eq29ClearedK4_Z3 i))
        (fun i => T (eq29ClearedK4_B4 i))
        (fun i => T (eq29ClearedK4_P5 i))
        (fun i => T (eq29ClearedK4_T6 i))
        (fun i => T (eq29ClearedK4_Q0 i))
        (fun i => T (eq29ClearedK4_N1 i)) := by
  classical
  let rows :=
    eq29ClearedK4Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1
  let source :=
    eq29ClearedK4Source sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1
  let S :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V :=
    eq29ClearedT4
      (fun i => T (eq29ClearedK4_W1 i))
      (fun i => T (eq29ClearedK4_Y2 i))
      (fun i => T (eq29ClearedK4_Z3 i))
      (fun i => T (eq29ClearedK4_B4 i))
      (fun i => T (eq29ClearedK4_P5 i))
      (fun i => T (eq29ClearedK4_T6 i))
      (fun i => T (eq29ClearedK4_Q0 i))
      (fun i => T (eq29ClearedK4_N1 i))
  have hrows :
      ∀ k i, rows k i = if source i = some k then 1 else 0 := by
    intro k i
    simpa [rows, source] using
      (eq29ClearedK4Rows_coeff_eq_source sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 k i)
  have hsource
      (i0 :
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) :
      dualFrequencyAction
          (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) T i0 =
        match source i0 with
        | some k => T k
        | none => 0 := by
    change dualFrequencyAction (frequencyCombination rows) T i0 =
      match source i0 with
      | some k => T k
      | none => 0
    rw [dualFrequencyAction_frequencyCombination_eq_option_source
        (κ := Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a delta1)
        (ι := CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
        (V := V) rows source hrows T i0]
    cases h : source i0 <;> simp
  change
    dualFrequencyAction
        (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T =
      S
  funext x
  rcases x with x | x
  · exact congrFun (show
        (fun y : CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          dualFrequencyAction
            (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inl y)) =
            fun y => S (Sum.inl y) by
        apply cleanKAYZ_function_ext
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A1Index] using
            hsource (Sum.inl (cleanKAYZ_A1Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y1Index] using
            hsource (Sum.inl (cleanKAYZ_Y1Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z1Index] using
            hsource (Sum.inl (cleanKAYZ_Z1Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A2Index] using
            hsource (Sum.inl (cleanKAYZ_A2Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y2Index] using
            hsource (Sum.inl (cleanKAYZ_Y2Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A3Index] using
            hsource (Sum.inl (cleanKAYZ_A3Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z3Index] using
            hsource (Sum.inl (cleanKAYZ_Z3Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index] using
            hsource (Sum.inl (cleanKAYZ_A4Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y5Index] using
            hsource (Sum.inl (cleanKAYZ_Y5Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z5Index] using
            hsource (Sum.inl (cleanKAYZ_Z5Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y6Index] using
            hsource (Sum.inl (cleanKAYZ_Y6Index i))) x
  · exact congrFun (show
        (fun y : CleanKPQIndex psi7a d0Right delta1 =>
          dualFrequencyAction
            (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inr y)) =
            fun y => S (Sum.inr y) by
        apply cleanKPQ_function_ext
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0Index] using
            hsource (Sum.inr (cleanKPQ_P0Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0Index] using
            hsource (Sum.inr (cleanKPQ_Q0Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Z0Index] using
            hsource (Sum.inr (cleanKPQ_Z0Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0ppIndex] using
            hsource (Sum.inr (cleanKPQ_P0ppIndex i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0ppIndex] using
            hsource (Sum.inr (cleanKPQ_Q0ppIndex i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P1Index] using
            hsource (Sum.inr (cleanKPQ_P1Index i))
        · intro i
          simpa [S, source, eq29ClearedK4Source,
            eq29ClearedT4, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q1Index] using
            hsource (Sum.inr (cleanKPQ_Q1Index i))) x


end Fourier.NormalForm
end Grassmann.Pseudorandom
