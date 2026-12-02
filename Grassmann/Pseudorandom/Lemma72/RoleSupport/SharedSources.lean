import Grassmann.Pseudorandom.Lemma72.RoleSupport.OrthogonalityMass

/-!
# Lemma 7.2: the shared `(W,Y,D)` block of the role support

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), the eleven primal
role equations determine a unique common `(W,Y,D)` block: the frequency blocks of equation (29)
read by both the `M₁` and the `M₃` factor. This file proves that characterization
(`termOneRoleSupport_iff_existsUnique_sharedSources`) and regroups the role orthogonality
products as sums over that block, both for the basis-(26) role counts and for the normal-form
counts. The K1 and K3 *paper sources* are the frequencies on the blocks `K₁`, `K₃` (the inputs
of `λ₁`, `λ₃` that are Fourier-expanded in §7) built from the roles.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The common `(W,Y,D)` role read directly from the K1 side of a supported
M₁/M₃ role pair. -/
noncomputable def MainTheorem.Eq30.termOneSharedOfK1Readout
    {V : Type v}
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V) :
    Eq29.ClearedFrequency.TermOneShared V
      sigma1 sigma2 d0Right :=
  { W := fun i => first (eq29ClearedK1_Y1 i)
    Y := fun i => first (eq29ClearedK1_Y2 i)
    D := fun i => first (eq29ClearedK1_P0pp i) }

/-- If the eleven-role orthogonality product is nonzero, then `first` and `third` are the K1 and
K3 paper sources built from the common role `termOneSharedOfK1Readout first` with zero
private-left and residual roles. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityProduct_nonzero_eq_sharedSources
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V)
    (hsupport : termOneRoleOrthogonalityProduct first third ≠ 0) :
    let shared := MainTheorem.Eq30.termOneSharedOfK1Readout first
    Eq29.PaperFrequency.termOneK1SourceOfRoles shared
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              psi7a delta1 phi5 phi6)
          ({ Z := 0, B := 0, S := 0, X := 0 } :
            Eq29.PaperFrequency.TermOneResidual V
              sigma3 sigma4 psi7a delta1) = first ∧
      Eq29.PaperFrequency.termOneK3SourceOfRoles shared
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              psi7a delta1 phi5 phi6)
          ({ Z := 0, B := 0, S := 0, X := 0 } :
            Eq29.PaperFrequency.TermOneResidual V
              sigma3 sigma4 psi7a delta1) = third := by
  dsimp only
  obtain ⟨hW, hY, hD⟩ :=
    MainTheorem.Eq30.termOneRoleOrthogonalityProduct_nonzero_sharedReadouts
      first third hsupport
  obtain ⟨hP0, hP1, hY5, hY6, hA3, hA4, hPQ0, hPQ1⟩ :=
    MainTheorem.Eq30.termOneRoleOrthogonalityProduct_nonzero_privateResidual
      first third hsupport
  have hP0_apply (i) :
      first (Sum.inr (Sum.inl (Sum.inl i))) = 0 := by
    change first (eq29ClearedK1_P0 i) = 0
    exact congrFun hP0 i
  have hP1_apply (i) : first (Sum.inr (Sum.inr i)) = 0 := by
    change first (eq29ClearedK1_P1 i) = 0
    exact congrFun hP1 i
  have hY5_apply (i) :
      first (Sum.inl (Sum.inl (Sum.inr i))) = 0 := by
    change first (eq29ClearedK1_Y5 i) = 0
    exact congrFun hY5 i
  have hY6_apply (i) : first (Sum.inl (Sum.inr i)) = 0 := by
    change first (eq29ClearedK1_Y6 i) = 0
    exact congrFun hY6 i
  have hA3_apply (i) :
      third (Sum.inl (Sum.inl (Sum.inr i))) = 0 := by
    change third (eq29ClearedK3_A3 i) = 0
    exact congrFun hA3 i
  have hA4_apply (i) : third (Sum.inl (Sum.inr i)) = 0 := by
    change third (eq29ClearedK3_A4 i) = 0
    exact congrFun hA4 i
  have hPQ0_apply (i) :
      third (Sum.inr (Sum.inl (Sum.inl i))) = 0 := by
    change third (eq29ClearedK3_PQ0 i) = 0
    exact congrFun hPQ0 i
  have hPQ1_apply (i) : third (Sum.inr (Sum.inr i)) = 0 := by
    change third (eq29ClearedK3_PQ1 i) = 0
    exact congrFun hPQ1 i
  constructor
  · funext k
    rcases k with (((i | i) | i) | i) | ((i | i) | i)
    all_goals
      simp [Eq29.PaperFrequency.termOneK1SourceOfRoles,
        MainTheorem.Eq30.termOneSharedOfK1Readout,
        Eq29.PaperFrequency.kSourceFourOfProduct,
        Eq29.PaperFrequency.productEquivTermOneRoles,
        eq29PaperK1SourceOf, eq29ClearedK1SourceOf,
        Eq29.PaperFrequency.ofProduct, eq29ClearedK1_Y1,
        eq29ClearedK1_Y2, eq29ClearedK1_P0pp,
        hP0_apply, hP1_apply, hY5_apply, hY6_apply]
  · funext k
    rcases k with (((i | i) | i) | i) | ((i | i) | i)
    all_goals
      simp [Eq29.PaperFrequency.termOneK3SourceOfRoles,
        MainTheorem.Eq30.termOneSharedOfK1Readout,
        Eq29.PaperFrequency.kSourceFourOfProduct,
        Eq29.PaperFrequency.productEquivTermOneRoles,
        eq29ClearedK3SourceOf, Eq29.PaperFrequency.ofProduct,
        eq29ClearedK3_A1, eq29ClearedK3_A2, eq29ClearedK3_PQ0pp,
        hW, hY, hD, hA3_apply, hA4_apply,
        hPQ0_apply, hPQ1_apply]

/-- The eleven primal role equations `termOneRoleSupport first third` hold if and only if there is
exactly one common `(W,Y,D)` block `shared` whose K1 and K3 paper sources, with all four
private-left and all four residual roles zero, are `first` and `third`. -/
theorem MainTheorem.Eq30.termOneRoleSupport_iff_existsUnique_sharedSources
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V) :
    MainTheorem.Eq30.termOneRoleSupport first third ↔
      ∃! shared : Eq29.ClearedFrequency.TermOneShared V
          sigma1 sigma2 d0Right,
        Eq29.PaperFrequency.termOneK1SourceOfRoles shared
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  psi7a delta1 phi5 phi6)
              ({ Z := 0, B := 0, S := 0, X := 0 } :
                Eq29.PaperFrequency.TermOneResidual V
                  sigma3 sigma4 psi7a delta1) = first ∧
          Eq29.PaperFrequency.termOneK3SourceOfRoles shared
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  psi7a delta1 phi5 phi6)
              ({ Z := 0, B := 0, S := 0, X := 0 } :
                Eq29.PaperFrequency.TermOneResidual V
                  sigma3 sigma4 psi7a delta1) = third := by
  classical
  let zeroLeft : Eq29.ClearedFrequency.TermOneLeft V
      psi7a delta1 phi5 phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  let zeroResidual : Eq29.PaperFrequency.TermOneResidual V
      sigma3 sigma4 psi7a delta1 :=
    { Z := 0, B := 0, S := 0, X := 0 }
  constructor
  · intro hsupport
    have hproduct : termOneRoleOrthogonalityProduct first third ≠ 0 := by
      rw [MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_supportIndicator]
      unfold MainTheorem.Eq30.termOneRoleSupportIndicator
      rw [ite_eq_left hsupport, mul_one]
      exact MainTheorem.Eq30.termOneRoleOrthogonalityMass_ne_zero
        V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    let shared := MainTheorem.Eq30.termOneSharedOfK1Readout first
    have hcanonical :=
      MainTheorem.Eq30.termOneRoleOrthogonalityProduct_nonzero_eq_sharedSources
        first third hproduct
    change Eq29.PaperFrequency.termOneK1SourceOfRoles
          (MainTheorem.Eq30.termOneSharedOfK1Readout first)
            zeroLeft zeroResidual = first ∧
        Eq29.PaperFrequency.termOneK3SourceOfRoles
          (MainTheorem.Eq30.termOneSharedOfK1Readout first)
            zeroLeft zeroResidual = third at hcanonical
    refine ⟨shared, hcanonical, ?_⟩
    intro other hother
    have hpairs : (other, zeroLeft) = (shared, zeroLeft) :=
      Eq29.PaperFrequency.termOneK1SourceOfRoles_injective_shared_left
        zeroResidual
        (show Eq29.PaperFrequency.termOneK1SourceOfRoles
              other zeroLeft zeroResidual =
            Eq29.PaperFrequency.termOneK1SourceOfRoles
              shared zeroLeft zeroResidual by
          rw [hother.1, hcanonical.1])
    exact congrArg Prod.fst hpairs
  · rintro ⟨shared, hcanonical, _⟩
    rw [← hcanonical.1, ← hcanonical.2]
    unfold MainTheorem.Eq30.termOneRoleSupport
    simp [
      Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.termOneK3SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      Eq29.PaperFrequency.ofProduct, eq29PaperK1SourceOf,
      eq29ClearedK1SourceOf, eq29ClearedK3SourceOf,
      eq29ClearedK1_Y1, eq29ClearedK1_Y2, eq29ClearedK1_P0pp,
      eq29ClearedK1_P0, eq29ClearedK1_P1, eq29ClearedK1_Y5,
      eq29ClearedK1_Y6, eq29ClearedK3_A1, eq29ClearedK3_A2,
      eq29ClearedK3_PQ0pp, eq29ClearedK3_A3, eq29ClearedK3_A4,
      eq29ClearedK3_PQ0, eq29ClearedK3_PQ1]
    repeat' apply And.intro
    all_goals rfl

/-- The eleven-role orthogonality product equals `termOneRoleOrthogonalityMass` times the number
of common `(W,Y,D)` blocks whose K1 and K3 sources, with zero left and residual roles, are `first`
and `third` (by `termOneRoleSupport_iff_existsUnique_sharedSources` this number is 0 or 1). This is
the primal form of the paper's disintegration at a fixed common frequency. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_sum_sharedSources
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V) :
    termOneRoleOrthogonalityProduct first third =
      MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 *
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            sigma1 sigma2 d0Right,
          if Eq29.PaperFrequency.termOneK1SourceOfRoles shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    psi7a delta1 phi5 phi6)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    sigma3 sigma4 psi7a delta1) = first ∧
              Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    psi7a delta1 phi5 phi6)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    sigma3 sigma4 psi7a delta1) = third
            then 1 else 0 := by
  classical
  let zeroLeft : Eq29.ClearedFrequency.TermOneLeft V
      psi7a delta1 phi5 phi6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  let zeroResidual : Eq29.PaperFrequency.TermOneResidual V
      sigma3 sigma4 psi7a delta1 :=
    { Z := 0, B := 0, S := 0, X := 0 }
  let pred := fun shared : Eq29.ClearedFrequency.TermOneShared V
      sigma1 sigma2 d0Right =>
    Eq29.PaperFrequency.termOneK1SourceOfRoles
          shared zeroLeft zeroResidual = first ∧
      Eq29.PaperFrequency.termOneK3SourceOfRoles
          shared zeroLeft zeroResidual = third
  have hsupportUnique :
      MainTheorem.Eq30.termOneRoleSupport first third ↔
        ∃! shared, pred shared := by
    simpa [pred, zeroLeft, zeroResidual] using
      MainTheorem.Eq30.termOneRoleSupport_iff_existsUnique_sharedSources
        first third
  have unique_of_pred (shared) (hshared : pred shared) :
      ∃! other, pred other := by
    refine ⟨shared, hshared, ?_⟩
    intro other hother
    have hpairs : (other, zeroLeft) = (shared, zeroLeft) :=
      Eq29.PaperFrequency.termOneK1SourceOfRoles_injective_shared_left
        zeroResidual (by
          change Eq29.PaperFrequency.termOneK1SourceOfRoles
              other zeroLeft zeroResidual =
            Eq29.PaperFrequency.termOneK1SourceOfRoles
              shared zeroLeft zeroResidual
          rw [hother.1, hshared.1])
    exact congrArg Prod.fst hpairs
  rw [MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_supportIndicator]
  unfold MainTheorem.Eq30.termOneRoleSupportIndicator
  change _ = _ * ∑ shared, if pred shared then 1 else 0
  by_cases hsupport : MainTheorem.Eq30.termOneRoleSupport first third
  · obtain ⟨shared, hshared, hunique⟩ := hsupportUnique.mp hsupport
    have hsum : (∑ other, if pred other then (1 : ℝ) else 0) = 1 := by
      calc
        _ = ∑ other, if other = shared then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro other _
          by_cases hother : other = shared
          · subst other
            simp [hshared]
          · have hnot : ¬ pred other := by
              intro hpred
              exact hother (hunique other hpred)
            simp [hother, hnot]
        _ = 1 := by simp
    rw [ite_eq_left hsupport, hsum]
  · have hnone : ∀ shared, ¬ pred shared := by
      intro shared hshared
      exact hsupport (hsupportUnique.mpr (unique_of_pred shared hshared))
    rw [ite_eq_right hsupport]
    simp [hnone]

/-- The regrouping `termOneRoleOrthogonalityProduct_eq_sum_sharedSources` applied to the K1 and K3
images of two live differences, with the role counts of the basis-(26) source data
`data.source`. -/
theorem MainTheorem.Eq30.semanticRoleOrthogonalityProduct_eq_sum_sharedSources
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (firstDifference thirdDifference :
      HVertex data.source.simultaneousLiveIndex V) :
    termOneRoleOrthogonalityProduct
        (tupleLinearMapAction
          (Basis26.FirstRow.k1Map data) firstDifference)
        (tupleLinearMapAction
          (Basis26.ThirdRow.k3Map data) thirdDifference) =
      MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count *
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.a7ComplementCount,
          if Eq29.PaperFrequency.termOneK1SourceOfRoles shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.source.a7Rank data.source.delta1Count
                    data.source.sharedA2.n5 data.source.sharedA2.n6)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count) =
                  tupleLinearMapAction
                    (Basis26.FirstRow.k1Map data) firstDifference ∧
              Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.source.a7Rank data.source.delta1Count
                    data.source.sharedA2.n5 data.source.sharedA2.n6)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count) =
                  tupleLinearMapAction
                    (Basis26.ThirdRow.k3Map data) thirdDifference
            then 1 else 0 := by
  exact
    MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_sum_sharedSources
      _ _

/-- The regrouping of `semanticRoleOrthogonalityProduct_eq_sum_sharedSources` with the role counts
of the normal form `data.HN.carriers`: both the mass normalization and the `(W,Y,D)` sum are
transported along the basis-(26) count equalities. -/
theorem MainTheorem.Eq30.semanticRoleOrthogonalityProduct_eq_sum_normalFormSharedSources
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (firstDifference thirdDifference :
      HVertex data.source.simultaneousLiveIndex V) :
    termOneRoleOrthogonalityProduct
        (tupleLinearMapAction
          (Basis26.FirstRow.k1Map data) firstDifference)
        (tupleLinearMapAction
          (Basis26.ThirdRow.k3Map data) thirdDifference) =
      MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 *
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          if Eq29.PaperFrequency.termOneK1SourceOfRoles
                ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.source.a7Rank data.source.delta1Count
                    data.source.sharedA2.n5 data.source.sharedA2.n6)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count) =
                  tupleLinearMapAction
                    (Basis26.FirstRow.k1Map data) firstDifference ∧
              Eq29.PaperFrequency.termOneK3SourceOfRoles
                ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.source.a7Rank data.source.delta1Count
                    data.source.sharedA2.n5 data.source.sharedA2.n6)
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count) =
                  tupleLinearMapAction
                    (Basis26.ThirdRow.k3Map data) thirdDifference
            then 1 else 0 := by
  let e := MainTheorem.Eq30.sharedCountEquiv data V
  let pred : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount → ℝ :=
    fun shared =>
      if Eq29.PaperFrequency.termOneK1SourceOfRoles shared
            ({ Q := 0, N := 0, P := 0, T := 0 } :
              Eq29.ClearedFrequency.TermOneLeft V
                data.source.a7Rank data.source.delta1Count
                data.source.sharedA2.n5 data.source.sharedA2.n6)
            ({ Z := 0, B := 0, S := 0, X := 0 } :
              Eq29.PaperFrequency.TermOneResidual V
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.a7Rank data.source.delta1Count) =
              tupleLinearMapAction
                (Basis26.FirstRow.k1Map data) firstDifference ∧
          Eq29.PaperFrequency.termOneK3SourceOfRoles shared
            ({ Q := 0, N := 0, P := 0, T := 0 } :
              Eq29.ClearedFrequency.TermOneLeft V
                data.source.a7Rank data.source.delta1Count
                data.source.sharedA2.n5 data.source.sharedA2.n6)
            ({ Z := 0, B := 0, S := 0, X := 0 } :
              Eq29.PaperFrequency.TermOneResidual V
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.a7Rank data.source.delta1Count) =
              tupleLinearMapAction
                (Basis26.ThirdRow.k3Map data) thirdDifference
      then 1 else 0
  rw [
    MainTheorem.Eq30.semanticRoleOrthogonalityProduct_eq_sum_sharedSources
      data firstDifference thirdDifference]
  change
    MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count * ∑ shared, pred shared =
      MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 * ∑ shared, pred (e.symm shared)
  rw [MainTheorem.Eq30.termOneRoleOrthogonalityMass_source_eq_normalForm]
  apply congrArg (fun value : ℝ =>
    MainTheorem.Eq30.termOneRoleOrthogonalityMass V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 * value)
  calc
    (∑ shared, pred shared) =
        ∑ shared, pred (e.symm (e shared)) := by simp
    _ = ∑ shared, pred (e.symm shared) :=
      Equiv.sum_comp e (fun shared => pred (e.symm shared))

/-- The sum over shared roles `(W,Y,D)` of the product of their characters on the combined K1/K3
readouts, times the private/residual support mass and the K3-complement zero-mass indicator,
equals `termOneD1RoleOrthogonalityProduct data first third` times the same K3-complement
indicator. -/
theorem MainTheorem.Eq30.sum_sharedCharacters_mul_support_eq_fullRoleSupport
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first third : HVertex (termOneD1LiveIndex data) V) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
      hCharacter B shared.W
              (fun i =>
                termOneD1K1RoleReadout data first (eq29ClearedK1_Y1 i) +
                  termOneD1K3RoleReadout data third (eq29ClearedK3_A1 i)) *
            hCharacter B shared.Y
              (fun i =>
                termOneD1K1RoleReadout data first (eq29ClearedK1_Y2 i) +
                  termOneD1K3RoleReadout data third (eq29ClearedK3_A2 i)) *
          hCharacter B shared.D
            (fun i =>
              termOneD1K1RoleReadout data first (eq29ClearedK1_P0pp i) +
                termOneD1K3RoleReadout data third (eq29ClearedK3_PQ0pp i)) *
        termOnePrivateResidualSupportMass
          (termOneD1K1RoleReadout data first)
          (termOneD1K3RoleReadout data third) *
      characterZeroMass (termOneD1K3ComplementReadout data third)) =
      termOneD1RoleOrthogonalityProduct data first third *
        characterZeroMass (termOneD1K3ComplementReadout data third) := by
  simp_rw [←
    termOnePrivateResidualOrthogonalityProduct_eq_characterZeroMass]
  calc
    _ = ∑ shared, ∑ left,
        hCharacter B (termOneD1RoleLiveShift data (shared, left)) first *
          ∑ residual, ∑ complement,
            hCharacter B
              (eq29ClearedK3TargetPAssemble
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.phi5 data.HN.carriers.phi6
                data.HN.carriers.psi7a data.HN.carriers.d0Right
                data.HN.carriers.delta1
                (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                  ({ Q := 0, N := 0, P := 0, T := 0 } :
                    Eq29.ClearedFrequency.TermOneLeft V
                      data.HN.carriers.psi7a data.HN.carriers.delta1
                      data.HN.carriers.phi5 data.HN.carriers.phi6)
                  residual)
                complement)
              third := by
      apply Finset.sum_congr rfl
      intro shared _
      exact
        (sum_termOneD1PrivateResidualComplementCharacters_eq_shared_mul
          data B hB shared first third).symm
    _ = _ :=
      sum_termOneD1RoleComplementCharacters_eq_orthogonalityProduct
        data B hB first third


end Grassmann.Pseudorandom
