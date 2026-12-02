import Grassmann.Pseudorandom.Eq30.SourceRoles
import Grassmann.Pseudorandom.Eq30.ResidualTranslation

/-!
# Lemma 7.2: affine reindexing of the Term1 roles

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the first frequency contains all seven
`(W,Y,D,Q,N,P,T)` role coordinates, so these roles may be translated by an arbitrary K1
frequency.  This file sets up that finite change of variables, which removes the residual `sigma`
terms from `V₁`, and the analogous translation by a K3 frequency.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The K1 component of the residual source shift at `source` is the residual vector
`fourthResidualAfterThirdShear` evaluated at the corresponding K1 target coordinate
`eq29ClearedK1Target source` (true by definition). -/
theorem MainTheorem.Eq30.firstResidualSourceShift_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (source : Eq29.ClearedK1Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.firstResidualSourceShift data hnormal frequency source =
      data.source.fourthResidualAfterThirdShear
          A hnormal data.hUsup frequency
        (eq29ClearedK1Target
          (sigma3 := data.source.sharedA2.n3)
          (sigma4 := data.source.sharedA2.n4) source) := by
  rfl

/-- The shared and private Term1 roles are exactly the seven K1 frequency
blocks. -/
noncomputable def MainTheorem.Eq30.termOneK1RolesEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ≃
      (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → V) :=
  Equiv.ofBijective
    (fun roles =>
      Eq29.PaperFrequency.termOneK1SourceOfRoles
        roles.1 roles.2 residual)
    ⟨Eq29.PaperFrequency.termOneK1SourceOfRoles_injective_shared_left
        residual,
      Eq29.PaperFrequency.termOneK1SourceOfRoles_surjective residual⟩

/-- Translation by a frequency is an involution over `F₂`. -/
def MainTheorem.Eq30.f2TranslationEquiv
    {W : Type*} [AddCommGroup W] [Module F2 W] (shift : W) : W ≃ W where
  toFun value := value + shift
  invFun value := value + shift
  left_inv value := by
    change (value + shift) + shift = value
    rw [add_assoc, add_self_eq_zero_of_f2, add_zero]
  right_inv value := by
    change (value + shift) + shift = value
    rw [add_assoc, add_self_eq_zero_of_f2, add_zero]

/-- Translate the shared/private Term1 roles by a prescribed K1 residual
frequency. -/
noncomputable def MainTheorem.Eq30.termOneK1RoleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)
    (shift :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → V) :
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ≃
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :=
  (MainTheorem.Eq30.termOneK1RolesEquiv residual).trans
    ((MainTheorem.Eq30.f2TranslationEquiv shift).trans
      (MainTheorem.Eq30.termOneK1RolesEquiv residual).symm)

/-- Evaluating the translated roles gives the original K1 frequency plus the
prescribed residual shift. -/
theorem MainTheorem.Eq30.termOneK1Source_roleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)
    (shift :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → V)
    (roles :
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Eq29.PaperFrequency.termOneK1SourceOfRoles
        (MainTheorem.Eq30.termOneK1RoleTranslation
          residual shift roles).1
        (MainTheorem.Eq30.termOneK1RoleTranslation
          residual shift roles).2 residual =
      Eq29.PaperFrequency.termOneK1SourceOfRoles
          roles.1 roles.2 residual + shift := by
  change MainTheorem.Eq30.termOneK1RolesEquiv residual
      (MainTheorem.Eq30.termOneK1RoleTranslation
        residual shift roles) =
    MainTheorem.Eq30.termOneK1RolesEquiv residual roles + shift
  unfold MainTheorem.Eq30.termOneK1RoleTranslation
  simp only [Equiv.trans_apply]
  change MainTheorem.Eq30.termOneK1RolesEquiv residual
      ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
        (MainTheorem.Eq30.termOneK1RolesEquiv residual roles + shift)) =
    MainTheorem.Eq30.termOneK1RolesEquiv residual roles + shift
  rw [Equiv.apply_symm_apply]

/-- The shared and residual Term1 roles are exactly the seven K3 frequency
blocks. -/
noncomputable def MainTheorem.Eq30.termOneK3RolesEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) ≃
      (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :=
  Equiv.ofBijective
    (fun roles =>
      Eq29.PaperFrequency.termOneK3SourceOfRoles
        roles.1 left roles.2)
    ⟨Eq29.PaperFrequency.termOneK3SourceOfRoles_injective_shared_residual
        left,
      Eq29.PaperFrequency.termOneK3SourceOfRoles_surjective left⟩

/-- Translate the shared/residual Term1 roles by a prescribed K3 frequency. -/
noncomputable def MainTheorem.Eq30.termOneK3RoleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (shift :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) ≃
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :=
  (MainTheorem.Eq30.termOneK3RolesEquiv left).trans
    ((MainTheorem.Eq30.f2TranslationEquiv shift).trans
      (MainTheorem.Eq30.termOneK3RolesEquiv left).symm)

/-- Evaluating the translated roles gives the original K3 frequency plus the
prescribed shift. -/
theorem MainTheorem.Eq30.termOneK3Source_roleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (left :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (shift :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (roles :
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.PaperFrequency.termOneK3SourceOfRoles
        (MainTheorem.Eq30.termOneK3RoleTranslation
          left shift roles).1
        left
        (MainTheorem.Eq30.termOneK3RoleTranslation
          left shift roles).2 =
      Eq29.PaperFrequency.termOneK3SourceOfRoles
          roles.1 left roles.2 + shift := by
  change MainTheorem.Eq30.termOneK3RolesEquiv left
      (MainTheorem.Eq30.termOneK3RoleTranslation left shift roles) =
    MainTheorem.Eq30.termOneK3RolesEquiv left roles + shift
  unfold MainTheorem.Eq30.termOneK3RoleTranslation
  simp only [Equiv.trans_apply]
  change MainTheorem.Eq30.termOneK3RolesEquiv left
      ((MainTheorem.Eq30.termOneK3RolesEquiv left).symm
        (MainTheorem.Eq30.termOneK3RolesEquiv left roles + shift)) =
    MainTheorem.Eq30.termOneK3RolesEquiv left roles + shift
  rw [Equiv.apply_symm_apply]

/-- Translation of the complete Term1 role tuple by a K1 frequency depending on the residual
role, which is left fixed. -/
noncomputable def MainTheorem.Eq30.termOneK1AggregateRoleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shift :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
        (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → V)) :
    ((Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) ≃
    ((Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) where
  toFun roles :=
    (MainTheorem.Eq30.termOneK1RoleTranslation
      roles.2 (shift roles.2) roles.1, roles.2)
  invFun roles :=
    ((MainTheorem.Eq30.termOneK1RoleTranslation
      roles.2 (shift roles.2)).symm roles.1, roles.2)
  left_inv roles := by
    apply Prod.ext
    · exact (MainTheorem.Eq30.termOneK1RoleTranslation
        roles.2 (shift roles.2)).symm_apply_apply roles.1
    · rfl
  right_inv roles := by
    apply Prod.ext
    · exact (MainTheorem.Eq30.termOneK1RoleTranslation
        roles.2 (shift roles.2)).apply_symm_apply roles.1
    · rfl

/-- The residual-dependent role translation adds the prescribed shift to the K1 source and
leaves the residual role unchanged. -/
theorem MainTheorem.Eq30.termOneK1Source_aggregateRoleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shift :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
        (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → V))
    (roles :
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ×
        Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    let translated :=
      MainTheorem.Eq30.termOneK1AggregateRoleTranslation shift roles
    Eq29.PaperFrequency.termOneK1SourceOfRoles
        translated.1.1 translated.1.2 translated.2 =
      Eq29.PaperFrequency.termOneK1SourceOfRoles
          roles.1.1 roles.1.2 roles.2 + shift roles.2 := by
  exact MainTheorem.Eq30.termOneK1Source_roleTranslation
    roles.2 (shift roles.2) roles.1

/-- Translation of the complete Term1 role tuple by a K3 frequency depending on the private
left role, which is left fixed. -/
noncomputable def MainTheorem.Eq30.termOneK3AggregateRoleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shift :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 →
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V)) :
    ((Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) ≃
    ((Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ×
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) where
  toFun roles :=
    let translated :=
      MainTheorem.Eq30.termOneK3RoleTranslation
        roles.1.2 (shift roles.1.2) (roles.1.1, roles.2)
    ((translated.1, roles.1.2), translated.2)
  invFun roles :=
    let translated :=
      (MainTheorem.Eq30.termOneK3RoleTranslation
        roles.1.2 (shift roles.1.2)).symm (roles.1.1, roles.2)
    ((translated.1, roles.1.2), translated.2)
  left_inv roles := by
    rcases roles with ⟨⟨shared, left⟩, residual⟩
    change
      let translated :=
        MainTheorem.Eq30.termOneK3RoleTranslation
          left (shift left) (shared, residual)
      let restored :=
        (MainTheorem.Eq30.termOneK3RoleTranslation
          left (shift left)).symm translated
      ((restored.1, left), restored.2) = ((shared, left), residual)
    simp
  right_inv roles := by
    rcases roles with ⟨⟨shared, left⟩, residual⟩
    change
      let translated :=
        (MainTheorem.Eq30.termOneK3RoleTranslation
          left (shift left)).symm (shared, residual)
      let restored :=
        MainTheorem.Eq30.termOneK3RoleTranslation
          left (shift left) translated
      ((restored.1, left), restored.2) = ((shared, left), residual)
    simp

/-- The left-dependent role translation adds the prescribed shift to the K3 source and leaves
the private left role unchanged. -/
theorem MainTheorem.Eq30.termOneK3Source_aggregateRoleTranslation
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shift :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 →
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V))
    (roles :
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) ×
        Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    let translated :=
      MainTheorem.Eq30.termOneK3AggregateRoleTranslation shift roles
    Eq29.PaperFrequency.termOneK3SourceOfRoles
        translated.1.1 translated.1.2 translated.2 =
      Eq29.PaperFrequency.termOneK3SourceOfRoles
          roles.1.1 roles.1.2 roles.2 + shift roles.1.2 := by
  exact MainTheorem.Eq30.termOneK3Source_roleTranslation
    roles.1.2 (shift roles.1.2) (roles.1.1, roles.2)

/-- The K1 residual frequency shift depends on the static and paper frequencies only through
the full fourth frequency `Eq29.fullFourthFrequency`: two pairs with the same full fourth
frequency give the same shift.  So the affine reindex must move the K4 and retained static
blocks together. -/
theorem MainTheorem.Eq30.firstResidualFrequencyShift_eq_of_fourthFrequency_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static static' : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper paper' : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (hfourth :
      Eq29.fullFourthFrequency
          (Eq29.PaperFrequency.kSourceFourOfProduct paper, static) =
        Eq29.fullFourthFrequency
          (Eq29.PaperFrequency.kSourceFourOfProduct paper', static')) :
    MainTheorem.Eq30.firstResidualFrequencyShift data hnormal static paper =
      MainTheorem.Eq30.firstResidualFrequencyShift
        data hnormal static' paper' := by
  classical
  unfold MainTheorem.Eq30.firstResidualFrequencyShift
  exact congrArg
    (dualFrequencyAction
      (MainTheorem.Eq30.firstResidualSourceShift data hnormal))
    hfourth

end Grassmann.Pseudorandom
