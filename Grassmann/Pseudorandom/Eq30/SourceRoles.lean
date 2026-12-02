import Grassmann.Pseudorandom.Eq30.Roles

/-!
# Source-role separation for TR18-006 equation (30)

After the paper's `S,Q` and `X,N` shears, the two Fourier sources paired in Lemma 7.2 (K1 and K3)
and in Lemma 7.3 (K4 and K2) depend on disjoint roles: one source sees the shared and private-left
roles, the other the shared and residual roles. This file proves the corresponding irrelevance,
injectivity and surjectivity statements.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

namespace Eq29.PaperFrequency
/-- The K1 Fourier source of the paper frequency with Lemma 7.2 roles `(shared, left, residual)`. -/

def termOneK1SourceOfRoles
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual : TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V :=
  (kSourceFourOfProduct
    ((productEquivTermOneRoles V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1).symm (shared, left, residual))).1

/-- The K3 Fourier source of the paper frequency with Lemma 7.2 roles `(shared, left, residual)`. -/
def termOneK3SourceOfRoles
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual : TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 → V :=
  (kSourceFourOfProduct
    ((productEquivTermOneRoles V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1).symm (shared, left, residual))).2.2.1

theorem termOneK1SourceOfRoles_residual_irrel
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual residual' : TermOneResidual V sigma3 sigma4 psi7a delta1) :
    termOneK1SourceOfRoles shared left residual =
      termOneK1SourceOfRoles shared left residual' := by
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [termOneK1SourceOfRoles, kSourceFourOfProduct,
      productEquivTermOneRoles, eq29PaperK1SourceOf,
      eq29ClearedK1SourceOf, ofProduct, ← add_assoc,
      add_self_eq_zero_of_f2]

/-- The first Fourier source recovers exactly the shared and private-left
roles.  Its seven blocks are `(W,Y,P,T,Q,D,N)`. -/
theorem termOneK1SourceOfRoles_injective_shared_left
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (residual : TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Function.Injective
      (fun pair :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 =>
        termOneK1SourceOfRoles pair.1 pair.2 residual) := by
  rintro ⟨⟨W, Y, D⟩, ⟨Q, N, P, T⟩⟩
    ⟨⟨W', Y', D'⟩, ⟨Q', N', P', T'⟩⟩ h
  have hW : W = W' := by
    funext i
    exact congrFun h (eq29ClearedK1_Y1 i)
  have hY : Y = Y' := by
    funext i
    exact congrFun h (eq29ClearedK1_Y2 i)
  have hP : P = P' := by
    funext i
    exact congrFun h (eq29ClearedK1_Y5 i)
  have hT : T = T' := by
    funext i
    exact congrFun h (eq29ClearedK1_Y6 i)
  have hQ : Q = Q' := by
    funext i
    simpa [termOneK1SourceOfRoles, kSourceFourOfProduct,
      productEquivTermOneRoles, eq29PaperK1SourceOf,
      eq29ClearedK1SourceOf, ofProduct, ← add_assoc,
      add_self_eq_zero_of_f2, eq29ClearedK1_P0] using
        congrFun h (eq29ClearedK1_P0 i)
  have hD : D = D' := by
    funext i
    exact congrFun h (eq29ClearedK1_P0pp i)
  have hN : N = N' := by
    funext i
    simpa [termOneK1SourceOfRoles, kSourceFourOfProduct,
      productEquivTermOneRoles, eq29PaperK1SourceOf,
      eq29ClearedK1SourceOf, ofProduct, ← add_assoc,
      add_self_eq_zero_of_f2, eq29ClearedK1_P1] using
        congrFun h (eq29ClearedK1_P1 i)
  subst W'
  subst Y'
  subst P'
  subst T'
  subst Q'
  subst D'
  subst N'
  rfl

/-- Every first Fourier source is represented by a unique shared/private-left
role pair. -/
theorem termOneK1SourceOfRoles_surjective
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (residual : TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Function.Surjective
      (fun pair :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 =>
        termOneK1SourceOfRoles pair.1 pair.2 residual) := by
  intro source
  let shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right :=
    { W := fun i => source (eq29ClearedK1_Y1 i)
      Y := fun i => source (eq29ClearedK1_Y2 i)
      D := fun i => source (eq29ClearedK1_P0pp i) }
  let left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 :=
    { Q := fun i => source (eq29ClearedK1_P0 i)
      N := fun i => source (eq29ClearedK1_P1 i)
      P := fun i => source (eq29ClearedK1_Y5 i)
      T := fun i => source (eq29ClearedK1_Y6 i) }
  refine ⟨(shared, left), ?_⟩
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [shared, left, termOneK1SourceOfRoles, kSourceFourOfProduct,
      productEquivTermOneRoles, eq29PaperK1SourceOf,
      eq29ClearedK1SourceOf, ofProduct, ← add_assoc,
      add_self_eq_zero_of_f2, eq29ClearedK1_Y1,
      eq29ClearedK1_Y2, eq29ClearedK1_Y5, eq29ClearedK1_Y6,
      eq29ClearedK1_P0, eq29ClearedK1_P0pp, eq29ClearedK1_P1]

theorem termOneK3SourceOfRoles_left_irrel
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual : TermOneResidual V sigma3 sigma4 psi7a delta1) :
    termOneK3SourceOfRoles shared left residual =
      termOneK3SourceOfRoles shared left' residual := by
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    rfl

/-- The Lemma 7.2 shared and residual roles (with `S`, `X` retained) are recovered from the
third Fourier source.  This is the source-side injection used by the M3
Parseval fold. -/
theorem termOneK3SourceOfRoles_injective_shared_residual
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Function.Injective
      (fun pair :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            TermOneResidual V sigma3 sigma4 psi7a delta1 =>
        termOneK3SourceOfRoles pair.1 left pair.2) := by
  rintro ⟨⟨W, Y, D⟩, ⟨Z, B, S, X⟩⟩
    ⟨⟨W', Y', D'⟩, ⟨Z', B', S', X'⟩⟩ h
  have hW : W = W' := by
    funext i
    exact congrFun h (eq29ClearedK3_A1 i)
  have hY : Y = Y' := by
    funext i
    exact congrFun h (eq29ClearedK3_A2 i)
  have hZ : Z = Z' := by
    funext i
    exact congrFun h (eq29ClearedK3_A3 i)
  have hB : B = B' := by
    funext i
    exact congrFun h (eq29ClearedK3_A4 i)
  have hS : S = S' := by
    funext i
    exact congrFun h (eq29ClearedK3_PQ0 i)
  have hD : D = D' := by
    funext i
    exact congrFun h (eq29ClearedK3_PQ0pp i)
  have hX : X = X' := by
    funext i
    exact congrFun h (eq29ClearedK3_PQ1 i)
  subst W'
  subst Y'
  subst Z'
  subst B'
  subst S'
  subst D'
  subst X'
  rfl

/-- Every K3 source frequency is represented by a unique shared/residual role
pair.  The seven source blocks are exactly `(W,Y,Z,B,S,D,X)`. -/
theorem termOneK3SourceOfRoles_surjective
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Function.Surjective
      (fun pair :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            TermOneResidual V sigma3 sigma4 psi7a delta1 =>
        termOneK3SourceOfRoles pair.1 left pair.2) := by
  intro source
  let shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right :=
    { W := fun i => source (eq29ClearedK3_A1 i)
      Y := fun i => source (eq29ClearedK3_A2 i)
      D := fun i => source (eq29ClearedK3_PQ0pp i) }
  let residual : TermOneResidual V sigma3 sigma4 psi7a delta1 :=
    { Z := fun i => source (eq29ClearedK3_A3 i)
      B := fun i => source (eq29ClearedK3_A4 i)
      S := fun i => source (eq29ClearedK3_PQ0 i)
      X := fun i => source (eq29ClearedK3_PQ1 i) }
  refine ⟨(shared, residual), ?_⟩
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;> rfl

/-- The K2 Fourier source of the paper frequency with Lemma 7.3 roles `(shared, left, residual)`. -/
def termTwoK2SourceOfRoles
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (residual : TermTwoResidual V d0Right psi7a delta1) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V :=
  (kSourceFourOfProduct
    ((productEquivTermTwoRoles V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1).symm (shared, left, residual))).2.1

/-- The K4 Fourier source of the paper frequency with Lemma 7.3 roles `(shared, left, residual)`. -/
def termTwoK4SourceOfRoles
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (residual : TermTwoResidual V d0Right psi7a delta1) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 → V :=
  (kSourceFourOfProduct
    ((productEquivTermTwoRoles V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1).symm (shared, left, residual))).2.2.2

theorem termTwoK2SourceOfRoles_left_irrel
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (residual : TermTwoResidual V d0Right psi7a delta1) :
    termTwoK2SourceOfRoles shared left residual =
      termTwoK2SourceOfRoles shared left' residual := by
  funext k
  rcases k with ((((i | i) | i) | (i | i)) | (i | i)) <;>
    rfl

/-- The Lemma 7.3 shared and residual roles (with `S`, `X` retained) are recovered from the
second Fourier source.  This is the source-side injection used by the M2
Parseval fold. -/
theorem termTwoK2SourceOfRoles_injective_shared_residual
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
      delta1) :
    Function.Injective
      (fun pair :
          Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
              psi7a ×
            TermTwoResidual V d0Right psi7a delta1 =>
        termTwoK2SourceOfRoles pair.1 left pair.2) := by
  rintro ⟨⟨W, Z, P, Q⟩, ⟨D, S, X⟩⟩
    ⟨⟨W', Z', P', Q'⟩, ⟨D', S', X'⟩⟩ h
  have hW : W = W' := by
    funext i
    exact congrFun h (eq29ClearedK2_Z1 i)
  have hZ : Z = Z' := by
    funext i
    exact congrFun h (eq29ClearedK2_Z3 i)
  have hP : P = P' := by
    funext i
    exact congrFun h (eq29ClearedK2_Z5 i)
  have hS : S = S' := by
    funext i
    exact congrFun h (eq29ClearedK2_Q0 i)
  have hQ : Q = Q' := by
    funext i
    exact congrFun h (eq29ClearedK2_Z0 i)
  have hD : D = D' := by
    funext i
    exact congrFun h (eq29ClearedK2_Q0pp i)
  have hX : X = X' := by
    funext i
    exact congrFun h (eq29ClearedK2_Q1 i)
  subst W'
  subst Z'
  subst P'
  subst S'
  subst Q'
  subst D'
  subst X'
  rfl

/-- Every K2 source frequency is represented by a unique shared/residual role
pair.  The seven source blocks are exactly `(W,Z,P,S,Q,D,X)`. -/
theorem termTwoK2SourceOfRoles_surjective
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1) :
    Function.Surjective
      (fun pair :
          Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
            TermTwoResidual V d0Right psi7a delta1 =>
        termTwoK2SourceOfRoles pair.1 left pair.2) := by
  intro source
  let shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a :=
    { W := fun i => source (eq29ClearedK2_Z1 i)
      Z := fun i => source (eq29ClearedK2_Z3 i)
      P := fun i => source (eq29ClearedK2_Z5 i)
      Q := fun i => source (eq29ClearedK2_Z0 i) }
  let residual : TermTwoResidual V d0Right psi7a delta1 :=
    { D := fun i => source (eq29ClearedK2_Q0pp i)
      S := fun i => source (eq29ClearedK2_Q0 i)
      X := fun i => source (eq29ClearedK2_Q1 i) }
  refine ⟨(shared, residual), ?_⟩
  funext k
  rcases k with ((((i | i) | i) | (i | i)) | (i | i)) <;> rfl

theorem termTwoK4SourceOfRoles_residual_irrel
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (residual residual' : TermTwoResidual V d0Right psi7a delta1) :
    termTwoK4SourceOfRoles shared left residual =
      termTwoK4SourceOfRoles shared left residual' := by
  funext k
  rcases k with ((((((i | i) | i) | i) | i) | i) | (i | i)) <;>
    rfl

end Eq29.PaperFrequency
end Fourier.NormalForm
end Grassmann.Pseudorandom
