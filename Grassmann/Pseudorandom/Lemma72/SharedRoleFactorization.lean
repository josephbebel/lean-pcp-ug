import Grassmann.Pseudorandom.Eq30.FirstThird.Mass

/-!
# Lemma 7.2: factoring Term1 at the shared `(W,Y,D)` role

The first step of the proof of Lemma 7.2 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann
graph have near-perfect expansion" (ECCC TR18-006), groups the equation-(30) Term1 frequencies by
their common `(W,Y,D)` role. The M1 square does not depend on the residual `(Z,B,S,X)` role and
the M3 square does not depend on the private `(Q,N,P,T)` role, so by finite Fubini the remaining
two sums factor (`MainTheorem.Eq30.firstThirdRoleMass_eq_sharedRoleProduct`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The M1 square mass at a fixed outer assignment and shared `(W,Y,D)`
frequency, summed over its private `(Q,N,P,T)` frequency. -/
noncomputable def MainTheorem.Eq30.firstSharedSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount) : ℝ :=
  ∑ left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6,
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 delta 0)
            (dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
                ({ Z := 0, B := 0, S := 0, X := 0 } :
                  Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count))) ^ 2))

/-- The M3 square mass at a fixed outer assignment and shared `(W,Y,D)`
frequency, summed over its residual `(Z,B,S,X)` frequency. -/
noncomputable def MainTheorem.Eq30.thirdSharedSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount) : ℝ :=
  ∑ residual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count,
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceFiber data B F
            (data.paperRows hnormal) 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 delta)
            (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
              (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.source.a7Rank data.source.delta1Count
                    data.source.sharedA2.n5 data.source.sharedA2.n6)
                residual)) ^ 2))

/-- Lemma 7.2 of Khot–Minzer–Safra, first displayed equality: `firstThirdRoleMass` equals the
average over static outer assignments of the sum over shared `(W,Y,D)` frequencies of
`firstSharedSquareMass * thirdSharedSquareMass`. This is the factorization of Term1 at the common
frequency before Lemma A.5 is applied. -/
theorem MainTheorem.Eq30.firstThirdRoleMass_eq_sharedRoleProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.firstThirdRoleMass data hnormal B F =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.a7ComplementCount,
          MainTheorem.Eq30.firstSharedSquareMass
              data hnormal B F outer shared *
            MainTheorem.Eq30.thirdSharedSquareMass
              data hnormal B F outer shared) := by
  classical
  unfold MainTheorem.Eq30.firstThirdRoleMass
    MainTheorem.Eq30.firstSharedSquareMass
    MainTheorem.Eq30.thirdSharedSquareMass
  apply congrArg Probability.avg
  funext outer
  simp only [MainTheorem.Eq30.TermOneRoles, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro shared _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro left _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro residual _
  change
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceFiber data B F
              (data.paperRows hnormal) 0
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 delta 0)
              (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                (Eq29.PaperFrequency.termOneK1SourceOfRoles
                  shared left residual)) ^ 2)) *
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceFiber data B F
              (data.paperRows hnormal) 2
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 delta)
              (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
                (Eq29.PaperFrequency.termOneK3SourceOfRoles
                  shared left residual)) ^ 2)) = _
  rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
    shared left residual
      ({ Z := 0, B := 0, S := 0, X := 0 } :
        Eq29.PaperFrequency.TermOneResidual V
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.delta1Count)]
  rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
    shared left
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.source.a7Rank data.source.delta1Count
          data.source.sharedA2.n5 data.source.sharedA2.n6)
    residual]

end Grassmann.Pseudorandom
