import Grassmann.Pseudorandom.Eq29.CoefficientMaps.DualActionCoordinateInclusion

/-!
# Source frequency of the cleared `K₁` map, and the cleared `K₂` map

Part of the proof of equation (29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The *cleared* frequency `T₁` of the factor
`λ₁` is its frequency on the live coordinates (`CleanKVariableIndex`, the variables expanded in §7)
once the `σ(·)` shifts are removed by basis
invariance; it is built from the blocks of `Eq29.ClearedFrequency`, named by role letter
(`W, Y, Z, B, P, T, Q, N, S, D, X`) and block. This file gives the source frequency tuple
realizing `T₁` as the dual action (the transpose action on frequencies) of `eq29ClearedK1Map`
(`T1_eq_dualFrequencyAction_eq29ClearedK1Map`).  It then defines the second coefficient map
`eq29ClearedK2Map` of the cleared equation (29): each of its seven source blocks is sent to one
live coordinate by `eq29ClearedK2Target`, and its dual action is the cleared frequency map `T₂`
(`dualFrequencyAction_eq29ClearedK2Map`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
Source frequency tuple realizing the `lambda_1` cleared frequency `T1 freq` as
the dual action of `eq29ClearedK1Map`.

The blocks of a `Eq29.ClearedFrequency` are placed into the seven `K₁`
source coordinates in the order in which `T1` uses them:
`W1 -> Y1, P2 -> Y2, Y5 -> Y5, T6 -> Y6, Q0 -> P0, D0pp -> P0'' , N1 -> P1`.
-/
def eq29ClearedK1SourceOf
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 →
      V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => freq.W1 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => freq.P2 i
  | Sum.inl (Sum.inl (Sum.inr i)) => freq.Y5 i
  | Sum.inl (Sum.inr i) => freq.T6 i
  | Sum.inr (Sum.inl (Sum.inl i)) => freq.Q0 i
  | Sum.inr (Sum.inl (Sum.inr i)) => freq.D0pp i
  | Sum.inr (Sum.inr i) => freq.N1 i

/--
The `lambda_1` cleared frequency `T1 freq` is the dual action of the first
equation (29) coefficient map on the realizing source tuple.
-/
theorem T1_eq_dualFrequencyAction_eq29ClearedK1Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.T1 freq =
      dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
        (eq29ClearedK1SourceOf freq) := by
  rw [dualFrequencyAction_eq29ClearedK1Map]
  rfl

/--
The index type of the source of the second coefficient map `K₂` of the cleared equation (29),
with blocks `z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, q_{Δ₀'}, z_{Ψ₇a}, q_{Δ₀''}, q_{Δ₁}` (the `K₂` of §7); the
first three have sizes `sigma1 = |Ψ₁|`, `sigma3 = |Ψ₃|`, `phi5 = |Ψ₅|`, and the `z_{Ψ₇a}` block
has size `psi7a = |Δ₀'|`.
-/
abbrev Eq29.ClearedK2Index
    (sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ) :=
  ((((Fin sigma1 ⊕ Fin sigma3) ⊕ Fin phi5) ⊕
      (Fin psi7a ⊕ Fin psi7a)) ⊕
    (Fin d0Right ⊕ Fin delta1))

/-- The inclusion of the `z_{Ψ₁}` block into the `K₂` source index. -/
def eq29ClearedK2_Z1
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma1) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))

/-- The inclusion of the `z_{Ψ₃}` block into the `K₂` source index. -/
def eq29ClearedK2_Z3
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin sigma3) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))

/-- The inclusion of the `z_{Ψ₅}` block into the `K₂` source index. -/
def eq29ClearedK2_Z5
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin phi5) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inl (Sum.inl (Sum.inr i))

/-- The inclusion of the `q_Δ0'` block into the `K₂` source index. -/
def eq29ClearedK2_Q0
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin psi7a) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inl (Sum.inr (Sum.inl i))

/-- The inclusion of the `z_{Ψ₇a}` block (the live `Z0` copy) into the `K₂` source index. -/
def eq29ClearedK2_Z0
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin psi7a) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inl (Sum.inr (Sum.inr i))

/-- The inclusion of the `q_Δ0''` block into the `K₂` source index. -/
def eq29ClearedK2_Q0pp
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin d0Right) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inr (Sum.inl i)

/-- The inclusion of the `q_Δ1` block into the `K₂` source index. -/
def eq29ClearedK2_Q1
    {sigma1 sigma3 phi5 psi7a d0Right delta1 : ℕ}
    (i : Fin delta1) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 :=
  Sum.inr (Sum.inr i)

/-- The live coordinate (in `CleanKVariableIndex`) hit by each `K₂` source coordinate. -/
def eq29ClearedK2Target
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => Sum.inl (cleanKAYZ_Z1Index i)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => Sum.inl (cleanKAYZ_Z3Index i)
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inl (cleanKAYZ_Z5Index i)
  | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (cleanKPQ_Q0Index i)
  | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (cleanKPQ_Z0Index i)
  | Sum.inr (Sum.inl i) => Sum.inr (cleanKPQ_Q0ppIndex i)
  | Sum.inr (Sum.inr i) => Sum.inr (cleanKPQ_Q1Index i)

/-- The rows of the second coefficient map of the cleared equation (29): the row of a source
coordinate `k` is the unit vector at `eq29ClearedK2Target k`. -/
def eq29ClearedK2Rows
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k : Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right
      delta1) :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 → F2 :=
  Pi.single (eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
    (phi6 := phi6) k) 1

/-- The second-factor coefficient map of the cleared equation (29). -/
def eq29ClearedK2Map
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        F2) →ₗ[F2]
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) :=
  frequencyCombination
    (eq29ClearedK2Rows sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1)

/-- The target map of `K₂` is injective. -/
theorem eq29ClearedK2Target_injective
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (eq29ClearedK2Target
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)) := by
  intro a b h
  rcases a with (((a | a) | a) | (a | a)) | (a | a) <;>
    rcases b with (((b | b) | b) | (b | b)) | (b | b) <;>
      simp [eq29ClearedK2Target, cleanKAYZ_Z1Index,
        cleanKAYZ_Z3Index, cleanKAYZ_Z5Index, cleanKPQ_Q0Index,
        cleanKPQ_Z0Index, cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index] at h ⊢ <;>
        assumption

/--
The dual action of the second-factor coefficient map at one of its target
coordinates returns the corresponding source frequency.
-/
theorem dualFrequencyAction_eq29ClearedK2Map_target
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        V)
    (k0 :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1) :
    dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T
        (eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
          (phi6 := phi6) k0) =
      T k0 := by
  classical
  let target :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
      (phi6 := phi6)
  have htarget : Function.Injective target := by
    simpa [target] using
      (eq29ClearedK2Target_injective sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1)
  change dualFrequencyAction (frequencyCombination (fun k => Pi.single (target k) 1)) T
      (target k0) =
    T k0
  exact dualFrequencyAction_frequencyCombination_piSingle_target_eq target T k0
    (fun k h => htarget h)

/--
The dual action of the second-factor coefficient map vanishes at every clean
coordinate outside the target image of its seven source blocks.
-/
theorem dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        V)
    (i0 :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1)
    (hmissing :
      ∀ k :
        Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1,
        eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
          (phi6 := phi6) k ≠ i0) :
    dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T i0 =
      0 := by
  classical
  let target :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
      (phi6 := phi6)
  have hmissing' : ∀ k, target k ≠ i0 := by
    intro k
    exact hmissing k
  change dualFrequencyAction (frequencyCombination (fun k => Pi.single (target k) 1)) T i0 =
    0
  exact dualFrequencyAction_frequencyCombination_piSingle_target_eq_zero target T i0 hmissing'

/--
The dual action of the second-factor coefficient map is exactly the cleared
equation (29) frequency map `T₂`.
-/
@[simp] theorem dualFrequencyAction_eq29ClearedK2Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (T :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        V) :
    dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) T =
      eq29ClearedT2
        (fun i => T (eq29ClearedK2_Z1 i))
        (fun i => T (eq29ClearedK2_Z3 i))
        (fun i => T (eq29ClearedK2_Z5 i))
        (fun i => T (eq29ClearedK2_Q0 i))
        (fun i => T (eq29ClearedK2_Z0 i))
        (fun i => T (eq29ClearedK2_Q0pp i))
        (fun i => T (eq29ClearedK2_Q1 i)) := by
  classical
  let S :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V :=
    eq29ClearedT2
      (fun i => T (eq29ClearedK2_Z1 i))
      (fun i => T (eq29ClearedK2_Z3 i))
      (fun i => T (eq29ClearedK2_Z5 i))
      (fun i => T (eq29ClearedK2_Q0 i))
      (fun i => T (eq29ClearedK2_Z0 i))
      (fun i => T (eq29ClearedK2_Q0pp i))
      (fun i => T (eq29ClearedK2_Q1 i))
  let target :
      Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 →
        CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    eq29ClearedK2Target (sigma2 := sigma2) (sigma4 := sigma4)
      (phi6 := phi6)
  change
    dualFrequencyAction
        (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) T =
      S
  funext x
  rcases x with x | x
  · exact congrFun (show
        (fun y : CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 =>
          dualFrequencyAction
            (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inl y)) =
            fun y => S (Sum.inl y) by
        apply cleanKAYZ_function_ext
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A1Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A1Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_A1Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y1Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Y1Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Y1Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Z1, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z1Index] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Z1 i))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A2Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A2Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_A2Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y2Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Y2Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Y2Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A3Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A3Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_A3Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Z3, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z3Index] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Z3 i))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_A4Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_A4Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y5Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Y5Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Y5Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Z5, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Z5Index] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Z5 i))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKAYZAssignmentEquiv, cleanKAYZ_Y6Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inl (cleanKAYZ_Y6Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Y6Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
                    cleanKAYZ_Z5Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))) x
  · exact congrFun (show
        (fun y : CleanKPQIndex psi7a d0Right delta1 =>
          dualFrequencyAction
            (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) T (Sum.inr y)) =
            fun y => S (Sum.inr y) by
        apply cleanKPQ_function_ext
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_P0Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Z1Index, cleanKAYZ_Z3Index, cleanKAYZ_Z5Index,
                    cleanKPQ_P0Index, cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Q0, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0Index] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Q0 i))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Z0, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Z0Index] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Z0 i))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P0ppIndex] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_P0ppIndex i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Z1Index, cleanKAYZ_Z3Index, cleanKAYZ_Z5Index,
                    cleanKPQ_Q0Index, cleanKPQ_Z0Index, cleanKPQ_P0ppIndex,
                    cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Q0pp, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q0ppIndex] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Q0pp i))
        · intro i
          simpa [S, eq29ClearedT2, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_P1Index] using
            (dualFrequencyAction_eq29ClearedK2Map_eq_zero_of_not_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (Sum.inr (cleanKPQ_P1Index i)) (by
                intro k
                rcases k with (((k | k) | k) | (k | k)) | (k | k) <;>
                  simp [eq29ClearedK2Target,
                    cleanKAYZ_Z1Index, cleanKAYZ_Z3Index, cleanKAYZ_Z5Index,
                    cleanKPQ_Q0Index, cleanKPQ_Z0Index,
                    cleanKPQ_Q0ppIndex, cleanKPQ_P1Index, cleanKPQ_Q1Index]))
        · intro i
          simpa [S, eq29ClearedT2, eq29ClearedK2Target,
            eq29ClearedK2_Q1, cleanKVariableAssignmentEquiv,
            cleanKPQAssignmentEquiv, cleanKPQ_Q1Index] using
            (dualFrequencyAction_eq29ClearedK2Map_target
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 T
              (eq29ClearedK2_Q1 i))) x


end Fourier.NormalForm
end Grassmann.Pseudorandom
