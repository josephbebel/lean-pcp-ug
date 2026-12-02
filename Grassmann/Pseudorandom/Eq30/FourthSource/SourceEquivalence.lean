import Grassmann.Pseudorandom.Eq30.SourceRoles

/-!
# Lemma 7.3 fourth-source roles

The eight K4 source blocks are exactly the shared `(W,Z,P,Q)` and private
`(Y,B,T,N)` roles.  Unlike the full equation-(29) frequency product, this
source does not carry the companion M2 residual `(D,S,X)`.
-/

noncomputable section

namespace Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.PaperFrequency

/-- The fourth equation-(29) source is equivalent to the two role families
which it actually contains. -/
def termTwoFourthSourceEquiv
    (V : Type*)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ) :
    (Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1 → V) ≃
      (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1) where
  toFun source :=
    ({ W := fun index => source (eq29ClearedK4_W1 index)
       Z := fun index => source (eq29ClearedK4_Z3 index)
       P := fun index => source (eq29ClearedK4_P5 index)
       Q := fun index => source (eq29ClearedK4_Q0 index) },
      { Y := fun index => source (eq29ClearedK4_Y2 index)
        B := fun index => source (eq29ClearedK4_B4 index)
        T := fun index => source (eq29ClearedK4_T6 index)
        N := fun index => source (eq29ClearedK4_N1 index) })
  invFun roles
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl index))))) =>
        roles.1.W index
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr index))))) =>
        roles.2.Y index
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr index)))) => roles.1.Z index
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr index))) => roles.2.B index
    | Sum.inl (Sum.inl (Sum.inr index)) => roles.1.P index
    | Sum.inl (Sum.inr index) => roles.2.T index
    | Sum.inr (Sum.inl index) => roles.1.Q index
    | Sum.inr (Sum.inr index) => roles.2.N index
  left_inv source := by
    funext index
    rcases index with ((((((index | index) | index) | index) | index) | index) |
      index | index) <;> rfl
  right_inv roles := by
    rcases roles with ⟨⟨W, Z, P, Q⟩, ⟨Y, B, T, N⟩⟩
    rfl

/-- The role equivalence reconstructs the same K4 source as the full paper
role decomposition, for every companion M2 residual. -/
theorem termTwoFourthSourceEquiv_symm
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (residual : TermTwoResidual V d0Right psi7a delta1) :
    (termTwoFourthSourceEquiv V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a delta1).symm (shared, left) =
      termTwoK4SourceOfRoles shared left residual := by
  funext index
  rcases index with ((((((index | index) | index) | index) | index) | index) |
    index | index) <;> rfl

end Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.PaperFrequency
