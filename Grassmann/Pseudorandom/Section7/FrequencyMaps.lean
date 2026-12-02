import Grassmann.Pseudorandom.Section7.BlockAverages

/-!
# Cleared frequency maps for equation (29)

This file treats the algebraic core of equation (29) in Section 7 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), after the
displayed `σ(·)` shifts have been removed by basis invariance ("cleared"). Each input of (26) is
split as `(J_s, K_s)` and `λ_s` is Fourier-expanded in `K_s`. The coordinates are split into the
cleaned `K` variables (index type `CleanKVariableIndex`, called the *live* coordinates, on which
the characters depend) and the remaining *static* coordinates of the Section 7 ambient index set
`AmbientIndex` (the `d` coordinates of Lemma 7.1).

## Main definitions

* `Eq29.ClearedFrequency`: the thirteen frequency blocks shared by the four characters, namely
  the eleven roles `W, Y, Z, B, P, T, Q, N, S, D, X` of (29) with `P` and `Y` each occurring on
  two index sets.
* `eq29ClearedT1`, ..., `eq29ClearedT4`: the frequencies of the four characters `λ₁, ..., λ₄`,
  and `Eq29.ClearedFrequency.ambientT1`, ... their extensions by zero to `AmbientIndex`.
* `Eq29.ClearedFrequency.indicatorProduct`: the blockwise zero-frequency indicator.

## Main results

* `eq29Cleared_frequency_sum_eq_cleanKCharacterFrequency`: the four frequencies sum to the
  assembled clean-`K` frequency `cleanKCharacterFrequency`.
* `avg_cleanKVariableAssignment_sum_eq29Cleared_hCharacters_eq_sum_indicatorProduct` and
  `avg_ambientIndex_sum_eq29Cleared_hCharacters_eq_sum_indicatorProduct`: averaging a weighted
  sum of products of the four characters, over the live coordinates or over all ambient
  coordinates, gives the weighted sum of indicator products.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- A frequency vector on the cleaned Section 7 `K` variables: a map `CleanKVariableIndex → V`. -/
abbrev CleanKFrequency (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1 : ℕ) :=
  CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
    delta1 → V

/--
The frequency blocks of equation (29) with the `σ(·)` shifts cleared. Each field is one role
letter of (29) on one index set: `W1` on `Σ₁`, `P2`, `Y2` on `Σ₂`, `Z3` on `Σ₃`, `B4` on `Σ₄`,
`Y5`, `P5` on `Φ₅`, `T6` on `Φ₆`, `Q0`, `S0` on `Δ₀'` (`= Ψ₇a` in size), `D0pp` on `Δ₀''` and
`N1`, `X1` on `Δ₁`. Each block is shared by several of the four characters `λ₁, …, λ₄`.
-/
structure Eq29.ClearedFrequency
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) where
  W1 : Fin sigma1 → V
  P2 : Fin sigma2 → V
  Y2 : Fin sigma2 → V
  Z3 : Fin sigma3 → V
  B4 : Fin sigma4 → V
  Y5 : Fin phi5 → V
  P5 : Fin phi5 → V
  T6 : Fin phi6 → V
  Q0 : Fin psi7a → V
  S0 : Fin psi7a → V
  D0pp : Fin d0Right → V
  N1 : Fin delta1 → V
  X1 : Fin delta1 → V
  deriving DecidableEq

/-- The product of the thirteen block types of `Eq29.ClearedFrequency`, in field order. -/
abbrev Eq29.ClearedFrequencyProduct
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :=
  (Fin sigma1 → V) ×
    (Fin sigma2 → V) ×
      (Fin sigma2 → V) ×
        (Fin sigma3 → V) ×
          (Fin sigma4 → V) ×
            (Fin phi5 → V) ×
              (Fin phi5 → V) ×
                (Fin phi6 → V) ×
                  (Fin psi7a → V) ×
                    (Fin psi7a → V) ×
                      (Fin d0Right → V) ×
                        (Fin delta1 → V) ×
                          (Fin delta1 → V)

/-- `Eq29.ClearedFrequency` is equivalent to the product of its thirteen blocks. -/
def eq29ClearedFrequencyEquivProduct
    (V : Type*) (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 : ℕ) :
    Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 ≃
      Eq29.ClearedFrequencyProduct V sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 where
  toFun freq :=
    (freq.W1, freq.P2, freq.Y2, freq.Z3, freq.B4, freq.Y5, freq.P5, freq.T6,
      freq.Q0, freq.S0, freq.D0pp, freq.N1, freq.X1)
  invFun
    | (W1, P2, Y2, Z3, B4, Y5, P5, T6, Q0, S0, D0pp, N1, X1) =>
        {
          W1 := W1
          P2 := P2
          Y2 := Y2
          Z3 := Z3
          B4 := B4
          Y5 := Y5
          P5 := P5
          T6 := T6
          Q0 := Q0
          S0 := S0
          D0pp := D0pp
          N1 := N1
          X1 := X1 }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    intro freq
    rcases freq with ⟨W1, P2, Y2, Z3, B4, Y5, P5, T6, Q0, S0, D0pp, N1, X1⟩
    rfl

instance eq29ClearedFrequencyFintype
    (V : Type*) [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Fintype
      (Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :=
  Fintype.ofEquiv
    (Eq29.ClearedFrequencyProduct V sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1)
    (eq29ClearedFrequencyEquivProduct V sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1).symm

/-- Tuple characters are invariant under relabeling the coordinate index set. -/
theorem hCharacter_comp_equiv
    {ι κ V : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (e : ι ≃ κ) (T : κ → V) (x : κ → V) :
    hCharacter B T x =
      hCharacter B (fun i : ι => T (e i)) (fun i : ι => x (e i)) := by
  classical
  unfold hCharacter
  exact (Fintype.prod_equiv e
    (fun i : ι => walsh B (T (e i)) (x (e i)))
    (fun k : κ => walsh B (T k) (x k))
    (by intro i; rfl)).symm

/--
If a tuple character on the index set `Static ⊕ Live` has zero frequency on `Static`, it equals
the character on `Live` given by the restricted frequency and point.
-/
theorem hCharacter_sum_live_of_static_zero
    {Static Live V : Type*} [Fintype Static] [Fintype Live]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : Static ⊕ Live → V) (x : Static ⊕ Live → V)
    (hstatic : ∀ s : Static, T (Sum.inl s) = 0) :
    hCharacter B T x =
      hCharacter B (fun i : Live => T (Sum.inr i))
        (fun i : Live => x (Sum.inr i)) := by
  classical
  unfold hCharacter
  rw [Fintype.prod_sum_type]
  have hleft :
      (∏ s : Static, walsh B (T (Sum.inl s)) (x (Sum.inl s))) = 1 := by
    apply Finset.prod_eq_one
    intro s _
    rw [hstatic s]
    simp [walsh]
  rw [hleft, one_mul]

/--
After an index set is identified with `Static ⊕ Live`, a character whose frequency is zero on
`Static` equals the character on the `Live` coordinates.
-/
theorem hCharacter_equiv_live_of_static_zero
    {Static Live Ambient V : Type*}
    [Fintype Static] [Fintype Live] [Fintype Ambient]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (e : Static ⊕ Live ≃ Ambient)
    (T : Ambient → V) (x : Ambient → V)
    (hstatic : ∀ s : Static, T (e (Sum.inl s)) = 0) :
    hCharacter B T x =
      hCharacter B (fun i : Live => T (e (Sum.inr i)))
        (fun i : Live => x (e (Sum.inr i))) := by
  rw [hCharacter_comp_equiv B e T x]
  exact hCharacter_sum_live_of_static_zero B
    (fun j : Static ⊕ Live => T (e j)) (fun j : Static ⊕ Live => x (e j))
    hstatic

/-- Multiplying four tuple characters adds their four frequency tuples. -/
theorem hCharacter_mul_four_eq_hCharacter_sum
    {ι : Type*} {V : Type*} [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T1 T2 T3 T4 : ι → V) (x : HVertex ι V) :
    hCharacter B T1 x * hCharacter B T2 x * hCharacter B T3 x *
        hCharacter B T4 x =
      hCharacter B (fun i => T1 i + T2 i + T3 i + T4 i) x := by
  rw [hCharacter_add B (fun i => T1 i + T2 i + T3 i) T4 x]
  rw [hCharacter_add B (fun i => T1 i + T2 i) T3 x]
  rw [hCharacter_add B T1 T2 x]

/--
The cleared equation (29) frequency map for the first factor `λ₁`.

Its nonzero coordinates are `p_{Δ₀'}`, `p_{Δ₀''}`, `p_{Δ₁}`,
`y_{Φ₁}`, `y_{Φ₂}`, `y_{Φ₅}`, and `y_{Φ₆}`.
-/
def eq29ClearedT1
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (W1 : Fin sigma1 → V) (P2 : Fin sigma2 → V)
    (Y5 : Fin phi5 → V) (T6 : Fin phi6 → V)
    (Q0 : Fin psi7a → V) (D0pp : Fin d0Right → V)
    (N1 : Fin delta1 → V) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  (cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1).symm
    ({
      a1 := fun _ => 0
      y1 := W1
      z1 := fun _ => 0
      a2 := fun _ => 0
      y2 := P2
      a3 := fun _ => 0
      z3 := fun _ => 0
      a4 := fun _ => 0
      y5 := Y5
      z5 := fun _ => 0
      y6 := T6 },
    {
      p0 := Q0
      q0 := fun _ => 0
      z0 := fun _ => 0
      p0pp := D0pp
      q0pp := fun _ => 0
      p1 := N1
      q1 := fun _ => 0 })

/--
The cleared equation (29) frequency map for the second factor `λ₂`.

Its nonzero coordinates are `q_{Δ₀'}`, `q_{Δ₀''}`, `q_{Δ₁}`,
`z_{Ψ₁}`, `z_{Ψ₃}`, `z_{Ψ₅}`, and `z_{Ψ₇a}`.
-/
def eq29ClearedT2
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (W1 : Fin sigma1 → V) (Z3 : Fin sigma3 → V)
    (P5 : Fin phi5 → V) (S0 Q0 : Fin psi7a → V)
    (D0pp : Fin d0Right → V) (X1 : Fin delta1 → V) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  (cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1).symm
    ({
      a1 := fun _ => 0
      y1 := fun _ => 0
      z1 := W1
      a2 := fun _ => 0
      y2 := fun _ => 0
      a3 := fun _ => 0
      z3 := Z3
      a4 := fun _ => 0
      y5 := fun _ => 0
      z5 := P5
      y6 := fun _ => 0 },
    {
      p0 := fun _ => 0
      q0 := S0
      z0 := Q0
      p0pp := fun _ => 0
      q0pp := D0pp
      p1 := fun _ => 0
      q1 := X1 })

/--
The cleared equation (29) frequency map for the third factor `λ₃`.

It encodes the frequencies of `a` and of the three `(p+q)` blocks as a single map on the cleaned
`K` variables.
-/
def eq29ClearedT3
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (W1 : Fin sigma1 → V) (Y2 : Fin sigma2 → V)
    (Z3 : Fin sigma3 → V) (B4 : Fin sigma4 → V)
    (S0 : Fin psi7a → V) (D0pp : Fin d0Right → V)
    (X1 : Fin delta1 → V) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  (cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1).symm
    ({
      a1 := W1
      y1 := fun _ => 0
      z1 := fun _ => 0
      a2 := Y2
      y2 := fun _ => 0
      a3 := Z3
      z3 := fun _ => 0
      a4 := B4
      y5 := fun _ => 0
      z5 := fun _ => 0
      y6 := fun _ => 0 },
    {
      p0 := S0
      q0 := S0
      z0 := fun _ => 0
      p0pp := D0pp
      q0pp := D0pp
      p1 := X1
      q1 := X1 })

/--
The cleared equation (29) frequency map for the fourth factor `λ₄`.

This is the map induced by the sum coordinates `(a+y+z)_1`, `(a+y)_2`,
`(a+z)_3`, `(y+z)_5`, `z_{Ψ₇a}+p_{Δ₀'}`, and the extra `p_{Δ₁}`.
-/
def eq29ClearedT4
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (W1 : Fin sigma1 → V) (Y2 : Fin sigma2 → V)
    (Z3 : Fin sigma3 → V) (B4 : Fin sigma4 → V)
    (P5 : Fin phi5 → V) (T6 : Fin phi6 → V)
    (Q0 : Fin psi7a → V) (N1 : Fin delta1 → V) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  (cleanKVariableAssignmentEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
    psi7a d0Right delta1).symm
    ({
      a1 := W1
      y1 := W1
      z1 := W1
      a2 := Y2
      y2 := Y2
      a3 := Z3
      z3 := Z3
      a4 := B4
      y5 := P5
      z5 := P5
      y6 := T6 },
    {
      p0 := Q0
      q0 := fun _ => 0
      z0 := Q0
      p0pp := fun _ => 0
      q0pp := fun _ => 0
      p1 := N1
      q1 := fun _ => 0 })

/--
The algebraic content of equation (29) after clearing the `σ(·)` shifts: the sum of the four
frequency maps `eq29ClearedT1`, ..., `eq29ClearedT4` is the assembled clean-`K` frequency
`cleanKCharacterFrequency`.
-/
theorem eq29Cleared_frequency_sum_eq_cleanKCharacterFrequency
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (W1 : Fin sigma1 → V)
    (P2 Y2 : Fin sigma2 → V)
    (Z3 : Fin sigma3 → V) (B4 : Fin sigma4 → V)
    (Y5 P5 : Fin phi5 → V) (T6 : Fin phi6 → V)
    (Q0 S0 : Fin psi7a → V)
    (D0pp : Fin d0Right → V)
    (N1 X1 : Fin delta1 → V) :
    (fun i =>
        eq29ClearedT1 W1 P2 Y5 T6 Q0 D0pp N1 i +
            eq29ClearedT2 W1 Z3 P5 S0 Q0 D0pp X1 i +
          eq29ClearedT3 W1 Y2 Z3 B4 S0 D0pp X1 i +
            eq29ClearedT4 W1 Y2 Z3 B4 P5 T6 Q0 N1 i) =
      cleanKCharacterFrequency
        W1 W1 W1 W1
        Y2 P2 Y2
        Z3 Z3 Z3
        B4 B4
        Y5 P5 P5
        T6 T6
        Q0 S0 Q0 S0 Q0
        D0pp D0pp D0pp
        N1 X1 X1 N1 := by
  apply cleanKCharacterFrequency_eq_of_block_eq
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A1Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Y1Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Z1Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A2Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Y2Index]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A3Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Z3Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Y5Index]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Z5Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Y6Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_P0Index, add_assoc]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_Q0Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_Z0Index, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_P0ppIndex, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_Q0ppIndex, add_self_eq_zero_of_f2]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_P1Index, add_assoc]
  · intro i
    simp [eq29ClearedT1, eq29ClearedT2, eq29ClearedT3,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_Q1Index, add_self_eq_zero_of_f2]

namespace Eq29.ClearedFrequency

/-- The frequency `eq29ClearedT1` of `λ₁` determined by a cleared frequency tuple. -/
def T1
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  eq29ClearedT1 freq.W1 freq.P2 freq.Y5 freq.T6 freq.Q0 freq.D0pp
    freq.N1

/-- The frequency `eq29ClearedT2` of `λ₂` determined by a cleared frequency tuple. -/
def T2
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  eq29ClearedT2 freq.W1 freq.Z3 freq.P5 freq.S0 freq.Q0 freq.D0pp
    freq.X1

/-- The frequency `eq29ClearedT3` of `λ₃` determined by a cleared frequency tuple. -/
def T3
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  eq29ClearedT3 freq.W1 freq.Y2 freq.Z3 freq.B4 freq.S0 freq.D0pp
    freq.X1

/-- The frequency `eq29ClearedT4` of `λ₄` determined by a cleared frequency tuple. -/
def T4
    {V : Type*} [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 :=
  eq29ClearedT4 freq.W1 freq.Y2 freq.Z3 freq.B4 freq.P5 freq.T6
    freq.Q0 freq.N1

/--
Extends a frequency on the cleaned `K` variables to the Section 7 ambient index set
`AmbientIndex`, with value zero on the static coordinates. The identification is
`cleanKAmbientSplitEquivAmbient`, which needs `psi7a = d0Left`.
-/
def ambientFrequency
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
    AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V :=
  fun i =>
    match (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi).symm i with
    | Sum.inl _ => 0
    | Sum.inr live => T live

@[simp] theorem ambientFrequency_static
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1)
    (s : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b
        hpsi T
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inl s)) =
      0 := by
  simp [ambientFrequency]

@[simp] theorem ambientFrequency_live
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1)
    (i : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1) :
    ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b
        hpsi T
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inr i)) =
      T i := by
  simp [ambientFrequency]

/-- The frequency `T1` of `λ₁`, extended by zero to `AmbientIndex` by `ambientFrequency`. -/
def ambientT1
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V :=
  ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
    gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
    (T1 freq)

/-- The frequency `T2` of `λ₂`, extended by zero to `AmbientIndex` by `ambientFrequency`. -/
def ambientT2
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V :=
  ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
    gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
    (T2 freq)

/-- The frequency `T3` of `λ₃`, extended by zero to `AmbientIndex` by `ambientFrequency`. -/
def ambientT3
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V :=
  ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
    gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
    (T3 freq)

/-- The frequency `T4` of `λ₄`, extended by zero to `AmbientIndex` by `ambientFrequency`. -/
def ambientT4
    {V : Type*} [Zero V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b → V :=
  ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
    gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
    (T4 freq)

/--
The clean-`K` indicator product determined by a shared frequency tuple: the blockwise
zero-frequency test `cleanKIndicatorProduct` that remains after the four cleared characters are
multiplied and averaged.
-/
def indicatorProduct
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) : ℝ :=
  cleanKIndicatorProduct
    freq.W1 freq.W1 freq.W1 freq.W1
    freq.Y2 freq.P2 freq.Y2
    freq.Z3 freq.Z3 freq.Z3
    freq.B4 freq.B4
    freq.Y5 freq.P5 freq.P5
    freq.T6 freq.T6
    freq.Q0 freq.S0 freq.Q0 freq.S0 freq.Q0
    freq.D0pp freq.D0pp freq.D0pp
    freq.N1 freq.X1 freq.X1 freq.N1

/-- The product of the four cleared equation (29) characters for one shared frequency tuple. -/
def characterProduct
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1)
    (live :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V) : ℝ :=
  hCharacter B (T1 freq) live * hCharacter B (T2 freq) live *
    hCharacter B (T3 freq) live * hCharacter B (T4 freq) live

end Eq29.ClearedFrequency

/-- The weighted sum `∑_freq coeff freq · ∏ λᵢ(live)` of products of the four cleared characters. -/
def eq29ClearedCharacterSum
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeff :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (live :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → V) : ℝ :=
  ∑ freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1,
    coeff freq * Eq29.ClearedFrequency.characterProduct B freq live

/-- The weighted sum `∑_freq coeff freq · indicatorProduct freq` of clean-`K` indicator products. -/
def eq29ClearedIndicatorSum
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeff :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) : ℝ :=
  ∑ freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1,
    coeff freq * Eq29.ClearedFrequency.indicatorProduct freq

/--
The indicator (`1` or `0`) that the four cleared frequencies, extended by zero to the ambient
index set, sum to zero at every ambient coordinate.
-/
def eq29ClearedAmbientFrequencySumIndicator
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) : ℝ :=
  if ∀ i :
      AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
        gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b,
      Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right delta1
            deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
        Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right delta1
            deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
          Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right
            delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
            sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
            Eq29.ClearedFrequency.ambientT4 g rRows v d0Left d0Right
              delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
              sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i =
        0
    then 1 else 0

/-- The ambient zero-frequency indicator has absolute value at most `1`. -/
theorem abs_eq29ClearedAmbientFrequencySumIndicator_le_one
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    |eq29ClearedAmbientFrequencySumIndicator g rRows v d0Left d0Right
        delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a psi7b hpsi freq| ≤ 1 := by
  unfold eq29ClearedAmbientFrequencySumIndicator
  by_cases hzero :
      ∀ i :
        AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
          gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          psi7b,
        Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
          Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right
              delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
              sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
            Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right
              delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
              sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
              Eq29.ClearedFrequency.ambientT4 g rRows v d0Left d0Right
                delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i =
          0
  · rw [ite_eq_left hzero]
    simp
  · rw [ite_eq_right hzero]
    simp

/--
One-frequency form of the cleared equation (29) collapse: for an orthogonal pairing, the average
over the cleaned `K` variables of the product of the four characters of a frequency tuple equals
its indicator product.
-/
theorem avg_cleanKVariableAssignment_eq29Cleared_characterProduct_eq_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          Eq29.ClearedFrequency.characterProduct B freq live) =
      Eq29.ClearedFrequency.indicatorProduct freq := by
  let cleanFreq :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 :=
    cleanKCharacterFrequency
      freq.W1 freq.W1 freq.W1 freq.W1
      freq.Y2 freq.P2 freq.Y2
      freq.Z3 freq.Z3 freq.Z3
      freq.B4 freq.B4
      freq.Y5 freq.P5 freq.P5
      freq.T6 freq.T6
      freq.Q0 freq.S0 freq.Q0 freq.S0 freq.Q0
      freq.D0pp freq.D0pp freq.D0pp
      freq.N1 freq.X1 freq.X1 freq.N1
  have hfreq :
      (fun i =>
          Eq29.ClearedFrequency.T1 freq i +
              Eq29.ClearedFrequency.T2 freq i +
            Eq29.ClearedFrequency.T3 freq i +
              Eq29.ClearedFrequency.T4 freq i) =
        cleanFreq := by
    exact eq29Cleared_frequency_sum_eq_cleanKCharacterFrequency
      freq.W1 freq.P2 freq.Y2 freq.Z3 freq.B4 freq.Y5 freq.P5 freq.T6
      freq.Q0 freq.S0 freq.D0pp freq.N1 freq.X1
  have hchar :
      (fun live :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V =>
        Eq29.ClearedFrequency.characterProduct B freq live) =
        fun live :
          CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              d0Right delta1 → V =>
        hCharacter B cleanFreq live := by
    funext live
    unfold Eq29.ClearedFrequency.characterProduct
    rw [hCharacter_mul_four_eq_hCharacter_sum B
      (Eq29.ClearedFrequency.T1 freq)
      (Eq29.ClearedFrequency.T2 freq)
      (Eq29.ClearedFrequency.T3 freq)
      (Eq29.ClearedFrequency.T4 freq)]
    rw [hfreq]
  calc
    Probability.avg
        (fun live :
            CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                d0Right delta1 → V =>
          Eq29.ClearedFrequency.characterProduct B freq live) =
        Probability.avg
          (fun live :
              CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                  d0Right delta1 → V =>
            hCharacter B cleanFreq live) := by
      rw [hchar]
    _ = Eq29.ClearedFrequency.indicatorProduct freq := by
      rw [avg_cleanKVariableAssignment_hCharacter_cleanKCharacterFrequency_eq_indicatorProduct
        B hB
        freq.W1 freq.W1 freq.W1 freq.W1
        freq.Y2 freq.P2 freq.Y2
        freq.Z3 freq.Z3 freq.Z3
        freq.B4 freq.B4
        freq.Y5 freq.P5 freq.P5
        freq.T6 freq.T6
        freq.Q0 freq.S0 freq.Q0 freq.S0 freq.Q0
        freq.D0pp freq.D0pp freq.D0pp
        freq.N1 freq.X1 freq.X1 freq.N1]
      rfl

/--
Weighted form of the cleared equation (29) collapse: averaging `eq29ClearedCharacterSum` over the
cleaned `K` variables gives `eq29ClearedIndicatorSum`.
-/
theorem avg_cleanKVariableAssignment_sum_eq29Cleared_hCharacters_eq_sum_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeff :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    Probability.avg (eq29ClearedCharacterSum B coeff) =
      eq29ClearedIndicatorSum coeff := by
  unfold eq29ClearedCharacterSum eq29ClearedIndicatorSum
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro freq _
  rw [Probability.avg_mul_left]
  rw [avg_cleanKVariableAssignment_eq29Cleared_characterProduct_eq_indicatorProduct
    B hB freq]

/--
Ambient one-frequency form of the cleared equation (29) collapse: averaging the product of the
four characters, evaluated on the live coordinates of a uniformly random ambient point, gives the
same indicator product as the average over the live coordinates alone.
-/
theorem avg_ambientIndex_eq29Cleared_characterProduct_eq_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          Eq29.ClearedFrequency.characterProduct B freq
            (fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right
                delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) =
      Eq29.ClearedFrequency.indicatorProduct freq := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    Eq29.ClearedFrequency.characterProduct B freq
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_eq29Cleared_characterProduct_eq_indicatorProduct
    B hB freq

/--
Ambient summed-character form of the cleared equation (29) collapse. The four ambient frequencies
are the cleared frequencies extended by zero to the static coordinates; the average of the single
character at their sum equals the indicator product.
-/
theorem avg_ambientIndex_eq29Cleared_ambientFrequencySum_eq_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          hCharacter B
            (fun i =>
              Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right
                    delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
                    sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
                Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right
                    delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
                    sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
                  Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right
                    delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
                    sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
                    Eq29.ClearedFrequency.ambientT4 g rRows v d0Left
                      d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
                      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
                      freq i)
            x) =
      Eq29.ClearedFrequency.indicatorProduct freq := by
  let e :=
    cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b hpsi
  let T1a :=
    Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right delta1
      deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a psi7b hpsi freq
  let T2a :=
    Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right delta1
      deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a psi7b hpsi freq
  let T3a :=
    Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right delta1
      deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a psi7b hpsi freq
  let T4a :=
    Eq29.ClearedFrequency.ambientT4 g rRows v d0Left d0Right delta1
      deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a psi7b hpsi freq
  calc
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          hCharacter B (fun i => T1a i + T2a i + T3a i + T4a i) x) =
        Probability.avg
          (fun x :
              AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1
                  omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
                  psi7a psi7b → V =>
            Eq29.ClearedFrequency.characterProduct B freq
              (fun i => x (e (Sum.inr i)))) := by
          apply Probability.avg_eq_of_const
          intro x
          have hstatic :
              ∀ s :
                CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
                  gammaBar w psi7b,
                  (fun i => T1a i + T2a i + T3a i + T4a i) (e (Sum.inl s)) =
                    0 := by
            intro s
            simp [T1a, T2a, T3a, T4a, e, Eq29.ClearedFrequency.ambientT1,
              Eq29.ClearedFrequency.ambientT2,
              Eq29.ClearedFrequency.ambientT3,
              Eq29.ClearedFrequency.ambientT4]
          rw [hCharacter_equiv_live_of_static_zero B e
            (fun i => T1a i + T2a i + T3a i + T4a i) x hstatic]
          have hlive :
              (fun i =>
                  (fun j => T1a j + T2a j + T3a j + T4a j) (e (Sum.inr i))) =
                fun i =>
                  Eq29.ClearedFrequency.T1 freq i +
                    Eq29.ClearedFrequency.T2 freq i +
                      Eq29.ClearedFrequency.T3 freq i +
                        Eq29.ClearedFrequency.T4 freq i := by
            funext i
            simp [T1a, T2a, T3a, T4a, e, Eq29.ClearedFrequency.ambientT1,
              Eq29.ClearedFrequency.ambientT2,
              Eq29.ClearedFrequency.ambientT3,
              Eq29.ClearedFrequency.ambientT4]
          rw [hlive]
          rw [← hCharacter_mul_four_eq_hCharacter_sum B
            (Eq29.ClearedFrequency.T1 freq)
            (Eq29.ClearedFrequency.T2 freq)
            (Eq29.ClearedFrequency.T3 freq)
            (Eq29.ClearedFrequency.T4 freq) (fun i => x (e (Sum.inr i)))]
          rfl
    _ = Eq29.ClearedFrequency.indicatorProduct freq := by
        simpa [e] using
          avg_ambientIndex_eq29Cleared_characterProduct_eq_indicatorProduct
            B hB g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
            gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
            freq

/--
The ambient zero-frequency indicator `eq29ClearedAmbientFrequencySumIndicator` equals the clean-`K`
indicator product.
-/
theorem eq29ClearedAmbientFrequencySumIndicator_eq_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    eq29ClearedAmbientFrequencySumIndicator g rRows v d0Left d0Right
        delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a psi7b hpsi freq =
      Eq29.ClearedFrequency.indicatorProduct freq := by
  let T :
      AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        psi7b → V :=
    fun i =>
      Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right delta1
            deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
        Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right delta1
            deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
          Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right
            delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
            sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i +
            Eq29.ClearedFrequency.ambientT4 g rRows v d0Left d0Right
              delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2
              sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq i
  change (if ∀ i, T i = 0 then 1 else 0) =
    Eq29.ClearedFrequency.indicatorProduct freq
  have h :=
    avg_ambientIndex_eq29Cleared_ambientFrequencySum_eq_indicatorProduct
      B hB g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq
  change Probability.avg (fun x => hCharacter B T x) =
    Eq29.ClearedFrequency.indicatorProduct freq at h
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB] at h
  by_cases hzero : ∀ i, T i = 0
  · rw [ite_eq_left hzero] at h ⊢
    exact h
  · rw [ite_eq_right hzero] at h ⊢
    exact h

/--
Weighted form of `eq29ClearedAmbientFrequencySumIndicator_eq_indicatorProduct`: the weighted sum
of ambient zero-frequency indicators equals `eq29ClearedIndicatorSum`.
-/
theorem sum_eq29ClearedAmbientFrequencySumIndicator_eq_sum_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (coeff :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    (∑ freq :
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1,
      coeff freq *
        eq29ClearedAmbientFrequencySumIndicator g rRows v d0Left d0Right
          delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a psi7b hpsi freq) =
      eq29ClearedIndicatorSum coeff := by
  unfold eq29ClearedIndicatorSum
  apply Finset.sum_congr rfl
  intro freq _
  rw [eq29ClearedAmbientFrequencySumIndicator_eq_indicatorProduct
    B hB g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar
    w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq]

/--
Weighted ambient summed-character form of the cleared equation (29) collapse: averaging over
ambient points the weighted sum, over shared frequency tuples, of the character at the sum of the
four ambient frequencies gives `eq29ClearedIndicatorSum`.
-/
theorem avg_ambientIndex_sum_eq29Cleared_ambientFrequencySum_eq_sum_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (coeff :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          ∑ freq :
              Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5
                phi6 psi7a d0Right delta1,
            coeff freq *
              hCharacter B
                (fun i =>
                  Eq29.ClearedFrequency.ambientT1 g rRows v d0Left
                        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
                        sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
                        freq i +
                    Eq29.ClearedFrequency.ambientT2 g rRows v d0Left
                        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
                        sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
                        freq i +
                      Eq29.ClearedFrequency.ambientT3 g rRows v d0Left
                        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
                        sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
                        freq i +
                        Eq29.ClearedFrequency.ambientT4 g rRows v d0Left
                          d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
                          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b
                          hpsi freq i)
                x) =
      eq29ClearedIndicatorSum coeff := by
  unfold eq29ClearedIndicatorSum
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro freq _
  rw [Probability.avg_mul_left]
  rw [avg_ambientIndex_eq29Cleared_ambientFrequencySum_eq_indicatorProduct
    B hB g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar
    w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi freq]

/--
Ambient form of the cleared equation (29) collapse: averaging `eq29ClearedCharacterSum`, evaluated
on the live coordinates of a uniformly random ambient point, gives `eq29ClearedIndicatorSum`.
-/
theorem avg_ambientIndex_sum_eq29Cleared_hCharacters_eq_sum_indicatorProduct
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (coeff :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    Probability.avg
        (fun x :
            AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
                gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
                psi7b → V =>
          eq29ClearedCharacterSum B coeff
            (fun i =>
              x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
                deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) =
      eq29ClearedIndicatorSum coeff := by
  let F :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ :=
    eq29ClearedCharacterSum B coeff
  change Probability.avg
      (fun x :
          AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
              gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
              psi7b → V =>
        F
          (fun i =>
            x (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
              deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a psi7b hpsi (Sum.inr i)))) = _
  refine (avg_ambientIndex_cleanKLiveFunction_eq_avg_live
    g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi F).trans ?_
  exact avg_cleanKVariableAssignment_sum_eq29Cleared_hCharacters_eq_sum_indicatorProduct
    B hB coeff

end Fourier.NormalForm
end Grassmann.Pseudorandom
