import Grassmann.Pseudorandom.Eq29.Fourier.Reindex

/-!
# Role decompositions of the eleven equation-(29) blocks for equation (30)

This file regroups the eleven paper frequency blocks of TR18-006 equation (29) into the
`(shared, left, residual)` roles of Lemma 7.2 (`productEquivTermOneRoles`) and Lemma 7.3
(`productEquivTermTwoRoles`). Unlike the nine-block forced-support decomposition of the module
`Grassmann.Pseudorandom.Eq30.IndicatorReshape.RoleDecompositions`, which sets the `S` and `X`
blocks to zero, the residual roles here retain `S` and `X`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

namespace Eq29.PaperFrequency

/-- Lemma 7.2 residual K3 blocks `(Z,B,S,X)`. -/
structure TermOneResidual
    (V : Type*) (sigma3 sigma4 psi7a delta1 : ℕ) where
  Z : Fin sigma3 → V
  B : Fin sigma4 → V
  S : Fin psi7a → V
  X : Fin delta1 → V

/-- `TermOneResidual` as an iterated product type, used for its `Fintype` instance. -/
abbrev TermOneResidualTuple
    (V : Type*) (sigma3 sigma4 psi7a delta1 : ℕ) :=
  (Fin sigma3 → V) × (Fin sigma4 → V) ×
    (Fin psi7a → V) × (Fin delta1 → V)

/-- `TermOneResidual` is equivalent to the product `TermOneResidualTuple`. -/
def termOneResidualEquivTuple
    (V : Type*) (sigma3 sigma4 psi7a delta1 : ℕ) :
    TermOneResidual V sigma3 sigma4 psi7a delta1 ≃
      TermOneResidualTuple V sigma3 sigma4 psi7a delta1 where
  toFun freq := (freq.Z, freq.B, freq.S, freq.X)
  invFun
    | (Z, B, S, X) => { Z := Z, B := B, S := S, X := X }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    rintro ⟨Z, B, S, X⟩
    rfl

instance instFintypeTermOneResidual
    (V : Type*) [Fintype V] (sigma3 sigma4 psi7a delta1 : ℕ) :
    Fintype (TermOneResidual V sigma3 sigma4 psi7a delta1) :=
  Fintype.ofEquiv (TermOneResidualTuple V sigma3 sigma4 psi7a delta1)
    (termOneResidualEquivTuple V sigma3 sigma4 psi7a delta1).symm

/-- Lemma 7.3 residual K2 blocks `(D,S,X)`. -/
structure TermTwoResidual
    (V : Type*) (d0Right psi7a delta1 : ℕ) where
  D : Fin d0Right → V
  S : Fin psi7a → V
  X : Fin delta1 → V

/-- `TermTwoResidual` as an iterated product type, used for its `Fintype` and additive group
instances. -/
abbrev TermTwoResidualTuple
    (V : Type*) (d0Right psi7a delta1 : ℕ) :=
  (Fin d0Right → V) × (Fin psi7a → V) × (Fin delta1 → V)

/-- `TermTwoResidual` is equivalent to the product `TermTwoResidualTuple`. -/
def termTwoResidualEquivTuple
    (V : Type*) (d0Right psi7a delta1 : ℕ) :
    TermTwoResidual V d0Right psi7a delta1 ≃
      TermTwoResidualTuple V d0Right psi7a delta1 where
  toFun freq := (freq.D, freq.S, freq.X)
  invFun
    | (D, S, X) => { D := D, S := S, X := X }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    rintro ⟨D, S, X⟩
    rfl

instance instFintypeTermTwoResidual
    (V : Type*) [Fintype V] (d0Right psi7a delta1 : ℕ) :
    Fintype (TermTwoResidual V d0Right psi7a delta1) :=
  Fintype.ofEquiv (TermTwoResidualTuple V d0Right psi7a delta1)
    (termTwoResidualEquivTuple V d0Right psi7a delta1).symm

instance instAddCommGroupTermTwoResidual
    (V : Type*) [AddCommGroup V] (d0Right psi7a delta1 : ℕ) :
    AddCommGroup (TermTwoResidual V d0Right psi7a delta1) :=
  (termTwoResidualEquivTuple V d0Right psi7a delta1).addCommGroup

@[simp] theorem TermTwoResidual.add_D
    {V : Type*} [AddCommGroup V] {d0Right psi7a delta1 : ℕ}
    (x y : TermTwoResidual V d0Right psi7a delta1) :
    (x + y).D = x.D + y.D := by
  rcases x with ⟨D, S, X⟩
  rcases y with ⟨D', S', X'⟩
  simp [Equiv.add_def, termTwoResidualEquivTuple]

@[simp] theorem TermTwoResidual.add_S
    {V : Type*} [AddCommGroup V] {d0Right psi7a delta1 : ℕ}
    (x y : TermTwoResidual V d0Right psi7a delta1) :
    (x + y).S = x.S + y.S := by
  rcases x with ⟨D, S, X⟩
  rcases y with ⟨D', S', X'⟩
  simp [Equiv.add_def, termTwoResidualEquivTuple]

@[simp] theorem TermTwoResidual.add_X
    {V : Type*} [AddCommGroup V] {d0Right psi7a delta1 : ℕ}
    (x y : TermTwoResidual V d0Right psi7a delta1) :
    (x + y).X = x.X + y.X := by
  rcases x with ⟨D, S, X⟩
  rcases y with ⟨D', S', X'⟩
  simp [Equiv.add_def, termTwoResidualEquivTuple]

/-- Regroup the eleven paper blocks for Lemma 7.2.  The first-factor private
frequencies are sheared to `Q' = S+Q` and `N' = X+N`; the companion residual
retains `S,X`. -/
def productEquivTermOneRoles
    (V : Type*) [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          TermOneResidual V sigma3 sigma4 psi7a delta1) where
  toFun freq :=
    ({ W := freq.W1, Y := freq.Y2, D := freq.D0pp },
      { Q := fun i => freq.S0 i + freq.Q0 i
        N := fun i => freq.X1 i + freq.N1 i
        P := freq.Y5
        T := freq.T6 },
      { Z := freq.Z3, B := freq.B4, S := freq.S0, X := freq.X1 })
  invFun
    | (shared, left, residual) =>
        { W1 := shared.W
          Y2 := shared.Y
          Z3 := residual.Z
          B4 := residual.B
          Y5 := left.P
          T6 := left.T
          S0 := residual.S
          Q0 := fun i => residual.S i + left.Q i
          D0pp := shared.D
          X1 := residual.X
          N1 := fun i => residual.X i + left.N i }
  left_inv := by
    rintro ⟨W1, Y2, Z3, B4, Y5, T6, S0, Q0, D0pp, X1, N1⟩
    have hQ : (fun i => S0 i + (S0 i + Q0 i)) = Q0 := by
      funext i
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    have hN : (fun i => X1 i + (X1 i + N1 i)) = N1 := by
      funext i
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    simp [hQ, hN]
  right_inv := by
    rintro ⟨⟨W, Y, D⟩, ⟨Q, N, P, T⟩, ⟨Z, B, S, X⟩⟩
    have hQ : (fun i => S i + (S i + Q i)) = Q := by
      funext i
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    have hN : (fun i => X i + (X i + N i)) = N := by
      funext i
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    simp [hQ, hN]

/-- Regroup the eleven paper blocks for Lemma 7.3.  The K2-only `S,X` blocks
remain in the residual frequency together with `D`. -/
def productEquivTermTwoRoles
    (V : Type*)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
      (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
          TermTwoResidual V d0Right psi7a delta1) where
  toFun freq :=
    ({ W := freq.W1, Z := freq.Z3, P := freq.Y5, Q := freq.Q0 },
      { Y := freq.Y2, B := freq.B4, T := freq.T6, N := freq.N1 },
      { D := freq.D0pp, S := freq.S0, X := freq.X1 })
  invFun
    | (shared, left, residual) =>
        { W1 := shared.W
          Y2 := left.Y
          Z3 := shared.Z
          B4 := left.B
          Y5 := shared.P
          T6 := left.T
          S0 := residual.S
          Q0 := shared.Q
          D0pp := residual.D
          X1 := residual.X
          N1 := left.N }
  left_inv := by
    intro freq
    cases freq
    rfl
  right_inv := by
    rintro ⟨shared, left, residual⟩
    cases shared
    cases left
    cases residual
    rfl

end Eq29.PaperFrequency
end Fourier.NormalForm
end Grassmann.Pseudorandom
