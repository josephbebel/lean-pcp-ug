import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FirstThird.ShearMass

/-!
# Equation (30) shared-frequency regrouping

This leaf performs the Lemma 7.2 regrouping of the actual basis-(26) M1/M3
square weight.  At a clean equation-(29) source, M1 depends only on the shared
`(W,Y,D)` and private `(Q,N,P,T)` roles, while M3 depends only on the same
shared role and the residual `(Z,B,S,X)` role.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

local instance
    {V : Type*} [Zero V] {psi7a delta1 phi5 phi6 : ℕ} :
    Zero (Fourier.NormalForm.Eq29.ClearedFrequency.TermOneLeft V
      psi7a delta1 phi5 phi6) :=
  ⟨{ Q := 0, N := 0, P := 0, T := 0 }⟩

local instance
    {V : Type*} [Zero V] {sigma3 sigma4 psi7a delta1 : ℕ} :
    Zero (Fourier.NormalForm.Eq29.PaperFrequency.TermOneResidual V
      sigma3 sigma4 psi7a delta1) :=
  ⟨{ Z := 0, B := 0, S := 0, X := 0 }⟩

namespace Fourier.NormalForm.Eq29.PaperFrequency

/-- The clean Lemma 7.2 roles are recovered from their paired K1/K3
sources.  K1 determines the common and private-left blocks, after which K3
determines the residual blocks. -/
theorem termOneSourcePair_injective
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Function.Injective
      (fun roles :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
              TermOneResidual V sigma3 sigma4 psi7a delta1 =>
        (termOneK1SourceOfRoles roles.1 roles.2.1 roles.2.2,
          termOneK3SourceOfRoles roles.1 roles.2.1 roles.2.2)) := by
  rintro ⟨shared, left, residual⟩ ⟨shared', left', residual'⟩ h
  have hfirst := congrArg Prod.fst h
  have hthird := congrArg Prod.snd h
  change termOneK1SourceOfRoles shared left residual =
    termOneK1SourceOfRoles shared' left' residual' at hfirst
  change termOneK3SourceOfRoles shared left residual =
    termOneK3SourceOfRoles shared' left' residual' at hthird
  have hk1 :
      termOneK1SourceOfRoles shared left residual =
        termOneK1SourceOfRoles shared' left' residual :=
    hfirst.trans
      (termOneK1SourceOfRoles_residual_irrel shared' left' residual' residual)
  have hsharedLeft : (shared, left) = (shared', left') :=
    termOneK1SourceOfRoles_injective_shared_left residual hk1
  cases hsharedLeft
  have hsharedResidual : (shared, residual) = (shared, residual') :=
    termOneK3SourceOfRoles_injective_shared_residual left hthird
  cases hsharedResidual
  rfl

end Fourier.NormalForm.Eq29.PaperFrequency

/-- TR18-006 Lemma 7.2 shared-frequency disintegration for the concrete
basis-(26) M1/M3 square weight.  The two private-Delta averages and the two
`GammaBar` assignments remain separate throughout. -/
theorem MainTheorem.Eq30.sum_cleanFirstThirdWeight_eq_sharedRoleProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (firstGammaBar thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    (∑ roles : MainTheorem.Eq30.TermOneRoles data V,
        MainTheorem.Eq30.firstThirdConstraintWeight data hnormal B F outer
          firstGammaBar thirdGammaBar
          (Eq29.PaperFrequency.kSourceFourOfProduct
            ((Eq29.PaperFrequency.productEquivTermOneRoles V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count).symm roles), fourthStatic)) =
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.a7ComplementCount,
        (∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.source.a7Rank data.source.delta1Count data.source.sharedA2.n5
            data.source.sharedA2.n6,
          Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRowSourceFiber data B F
                (data.paperRows hnormal) 0
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  firstGammaBar 0 delta 0)
                (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                  (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
                    (0 : Eq29.PaperFrequency.TermOneResidual V
                      data.source.sharedA2.n3 data.source.sharedA2.n4
                      data.source.a7Rank data.source.delta1Count))) ^ 2)) *
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count,
            Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.paperRowSourceFiber data B F
                  (data.paperRows hnormal) 2
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    thirdGammaBar 0 0 delta)
                  (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
                    (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                      (0 : Eq29.ClearedFrequency.TermOneLeft V
                        data.source.a7Rank data.source.delta1Count
                        data.source.sharedA2.n5 data.source.sharedA2.n6)
                      residual)) ^ 2) := by
  classical
  simp only [MainTheorem.Eq30.TermOneRoles, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro shared _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro left _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro residual _
  unfold MainTheorem.Eq30.firstThirdConstraintWeight
  change
    Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              firstGammaBar 0 delta 0)
            (dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
                residual)) ^ 2) *
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              thirdGammaBar 0 0 delta)
            (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
              (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left
                residual)) ^ 2) = _
  rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
    shared left residual 0]
  rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
    shared left 0 residual]

/-- The two independent `GammaBar` expectations in equation (30) may be
pushed into their respective M1 and M3 shared-frequency factors.  The common
`(W,Y,D)` frequency remains outside both expectations. -/
theorem MainTheorem.Eq30.avg_gammaBar_cleanFirstThirdWeight_eq_sharedRoleProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun firstGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
        ∑ roles : MainTheorem.Eq30.TermOneRoles data V,
          MainTheorem.Eq30.firstThirdConstraintWeight data hnormal B F outer
            firstGammaBar thirdGammaBar
            (Eq29.PaperFrequency.kSourceFourOfProduct
              ((Eq29.PaperFrequency.productEquivTermOneRoles V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count).symm roles), fourthStatic))) =
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.a7ComplementCount,
        Probability.avg (fun firstGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
          ∑ left : Eq29.ClearedFrequency.TermOneLeft V
              data.source.a7Rank data.source.delta1Count
              data.source.sharedA2.n5 data.source.sharedA2.n6,
            Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.paperRowSourceFiber data B F
                  (data.paperRows hnormal) 0
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    firstGammaBar 0 delta 0)
                  (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                    (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
                      (0 : Eq29.PaperFrequency.TermOneResidual V
                        data.source.sharedA2.n3 data.source.sharedA2.n4
                        data.source.a7Rank data.source.delta1Count))) ^ 2)) *
          Probability.avg (fun thirdGammaBar : MainTheorem.Eq30.StaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.a7Rank data.source.delta1Count,
              Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
                MainTheorem.Eq30.paperRowSourceFiber data B F
                    (data.paperRows hnormal) 2
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      thirdGammaBar 0 0 delta)
                    (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
                      (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                        (0 : Eq29.ClearedFrequency.TermOneLeft V
                          data.source.a7Rank data.source.delta1Count
                          data.source.sharedA2.n5 data.source.sharedA2.n6)
                        residual)) ^ 2)) := by
  classical
  simp_rw [MainTheorem.Eq30.sum_cleanFirstThirdWeight_eq_sharedRoleProduct
    data hnormal B F outer]
  apply Eq.trans
  · apply congrArg Probability.avg
    funext firstGammaBar
    rw [Probability.avg_sum_comm]
  · rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro shared _
    exact avg_avg_mul_separable _ _

end Grassmann.Pseudorandom
