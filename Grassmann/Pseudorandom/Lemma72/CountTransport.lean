import Grassmann.Pseudorandom.Eq30.FirstThird.Mass

/-!
# Lemma 7.2 frequency-count transport

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the basis (26) (`Basis26.NormalForm`) and the
equation-(29) normal form attach the same nine block sizes to different finite types. This file
gives the simultaneous reindexing (`sharedCountEquiv`, `leftCountEquiv`, `residualCountEquiv`) of
the paper's shared, private and residual frequency roles between the two presentations, proves
that the pair of dual frequencies under `Basis26.FirstRow.k1Map` and `Basis26.ThirdRow.k3Map`
determines the three roles, and records the finite Fubini identity for the resulting split
(`avg_rolePairSourceFubini`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

namespace MainTheorem.Eq30

/-- Reindex the common `(W,Y,D)` role to the normal-form counts. -/
def sharedCountEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.ClearedFrequency.TermOneShared V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.a7ComplementCount ≃
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right :=
  Equiv.cast (by
    rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma2_eq,
      data.countsMatch.d0Right_eq])

/-- Reindex the private M1 role `(Q,N,P,T)` to the normal-form counts. -/
def leftCountEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.ClearedFrequency.TermOneLeft V
        data.source.a7Rank data.source.delta1Count
        data.source.sharedA2.n5 data.source.sharedA2.n6 ≃
      Eq29.ClearedFrequency.TermOneLeft V
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6 :=
  Equiv.cast (by
    rw [data.countsMatch.psi7a_eq, data.countsMatch.delta1_eq,
      data.countsMatch.phi5_eq, data.countsMatch.phi6_eq])

/-- Reindex the residual M3 role `(Z,B,S,X)` to the normal-form counts. -/
def residualCountEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    Eq29.PaperFrequency.TermOneResidual V
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.a7Rank data.source.delta1Count ≃
      Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 :=
  Equiv.cast (by
    rw [data.countsMatch.sigma3_eq, data.countsMatch.sigma4_eq,
      data.countsMatch.psi7a_eq, data.countsMatch.delta1_eq])

/-- The pair of dual frequencies under `Basis26.FirstRow.k1Map` (with residual role zero) and
`Basis26.ThirdRow.k3Map` (with private role zero) determines the shared, private and residual
equation-(29) roles: the map from roles to this pair is injective. -/
theorem semanticRoleLivePair_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective
      (fun roles :
          ((Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6) ×
            Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1) =>
        (dualFrequencyAction (Basis26.FirstRow.k1Map data)
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              ((sharedCountEquiv data V).symm roles.1.1)
              ((leftCountEquiv data V).symm roles.1.2)
              ({ Z := 0, B := 0, S := 0, X := 0 } :
                Eq29.PaperFrequency.TermOneResidual V
                  data.source.sharedA2.n3 data.source.sharedA2.n4
                  data.source.a7Rank data.source.delta1Count)),
          dualFrequencyAction (Basis26.ThirdRow.k3Map data)
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              ((sharedCountEquiv data V).symm roles.1.1)
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.source.a7Rank data.source.delta1Count
                  data.source.sharedA2.n5 data.source.sharedA2.n6)
              ((residualCountEquiv data V).symm roles.2)))) := by
  have hinjective1 :
      Function.Injective
        (dualFrequencyAction (Basis26.FirstRow.k1Map data) (V := V)) := by
    unfold Basis26.FirstRow.k1Map
    exact dualFrequencyAction_eq29ClearedK1Map_injective
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  have hinjective3 :
      Function.Injective
        (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
          (V := V)) := by
    intro first second heq
    apply dualFrequencyAction_eq29ClearedK3Map_injective
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
    rw [← data.source.dualFrequencyAction_a4YShear_thirdRow
      A hnormal data.hUsup first]
    rw [← data.source.dualFrequencyAction_a4YShear_thirdRow
      A hnormal data.hUsup second]
    exact congrArg
      (dualFrequencyAction
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap)
      heq
  rintro ⟨⟨firstShared, firstLeft⟩, firstResidual⟩
    ⟨⟨secondShared, secondLeft⟩, secondResidual⟩ h
  have hk1 := hinjective1 (congrArg Prod.fst h)
  have hk3 := hinjective3 (congrArg Prod.snd h)
  let zeroResidual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count :=
    { Z := 0, B := 0, S := 0, X := 0 }
  let zeroLeft : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6 :=
    { Q := 0, N := 0, P := 0, T := 0 }
  have hsharedLeft :=
    (Eq29.PaperFrequency.termOneK1SourceOfRoles_injective_shared_left
      zeroResidual)
      (a₁ := ((sharedCountEquiv data V).symm firstShared,
        (leftCountEquiv data V).symm firstLeft))
      (a₂ := ((sharedCountEquiv data V).symm secondShared,
        (leftCountEquiv data V).symm secondLeft)) hk1
  have hsharedResidual :=
    (Eq29.PaperFrequency.termOneK3SourceOfRoles_injective_shared_residual
      zeroLeft)
      (a₁ := ((sharedCountEquiv data V).symm firstShared,
        (residualCountEquiv data V).symm firstResidual))
      (a₂ := ((sharedCountEquiv data V).symm secondShared,
        (residualCountEquiv data V).symm secondResidual)) hk3
  have hshared : firstShared = secondShared := by
    exact (sharedCountEquiv data V).symm.injective
      (congrArg Prod.fst hsharedLeft)
  have hleft : firstLeft = secondLeft := by
    exact (leftCountEquiv data V).symm.injective
      (congrArg Prod.snd hsharedLeft)
  have hresidual : firstResidual = secondResidual := by
    exact (residualCountEquiv data V).symm.injective
      (congrArg Prod.snd hsharedResidual)
  exact Prod.ext (Prod.ext hshared hleft) hresidual

/-- Finite Fubini for the shared/private/residual role split: the average over `outer` of
`∑_shared (∑ first) · (∑ third)` is the sum over shared, private and residual roles (reindexed
by the three equivalences) and the four source blocks of the average of the product. -/
theorem avg_rolePairSourceFubini
    {Outer Shared Shared' Left Left' Residual Residual'
      S1 S2 S3 S4 : Type*}
    [Fintype Outer] [Fintype Shared] [Fintype Shared']
    [Fintype Left] [Fintype Left']
    [Fintype Residual] [Fintype Residual']
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    (sharedEquiv : Shared ≃ Shared')
    (leftEquiv : Left ≃ Left')
    (residualEquiv : Residual ≃ Residual')
    (first : Outer → Shared → Left → S4 → S3 → ℝ)
    (third : Outer → Shared → Residual → S2 → S1 → ℝ) :
    Probability.avg (fun outer =>
      ∑ shared, (∑ left, ∑ source4, ∑ source3,
          first outer shared left source4 source3) *
        ∑ residual, ∑ source2, ∑ source1,
          third outer shared residual source2 source1) =
      ∑ shared, ∑ left, ∑ residual,
        ∑ source1, ∑ source2, ∑ source3, ∑ source4,
          Probability.avg (fun outer =>
            first outer (sharedEquiv.symm shared)
                (leftEquiv.symm left) source4 source3 *
              third outer (sharedEquiv.symm shared)
                (residualEquiv.symm residual) source2 source1) := by
  rw [Probability.avg_sum_comm]
  rw [← Equiv.sum_comp sharedEquiv.symm]
  apply Finset.sum_congr rfl
  intro shared _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Probability.avg_sum_comm]
  rw [← Equiv.sum_comp leftEquiv.symm]
  apply Finset.sum_congr rfl
  intro left _
  calc
    (∑ source4, ∑ source3, ∑ residual, ∑ source2, ∑ source1,
        Probability.avg (fun outer =>
          first outer (sharedEquiv.symm shared)
              (leftEquiv.symm left) source4 source3 *
            third outer (sharedEquiv.symm shared)
              residual source2 source1)) =
        ∑ source4, ∑ residual, ∑ source3, ∑ source2, ∑ source1,
          Probability.avg (fun outer =>
            first outer (sharedEquiv.symm shared)
                (leftEquiv.symm left) source4 source3 *
              third outer (sharedEquiv.symm shared)
                residual source2 source1) := by
      apply Finset.sum_congr rfl
      intro source4 _
      rw [Finset.sum_comm]
    _ = ∑ residual, ∑ source4, ∑ source3, ∑ source2, ∑ source1,
          Probability.avg (fun outer =>
            first outer (sharedEquiv.symm shared)
                (leftEquiv.symm left) source4 source3 *
              third outer (sharedEquiv.symm shared)
                residual source2 source1) := by
      rw [Finset.sum_comm]
    _ = ∑ residual, ∑ source4, ∑ source3, ∑ source2, ∑ source1,
          Probability.avg (fun outer =>
            first outer (sharedEquiv.symm shared)
                (leftEquiv.symm left) source4 source3 *
              third outer (sharedEquiv.symm shared)
                (residualEquiv.symm residual) source2 source1) := by
      rw [← Equiv.sum_comp residualEquiv.symm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro residual _
      calc
        (∑ source4, ∑ source3, ∑ source2, ∑ source1,
            Probability.avg (fun outer =>
              first outer (sharedEquiv.symm shared)
                  (leftEquiv.symm left) source4 source3 *
                third outer (sharedEquiv.symm shared)
                  (residualEquiv.symm residual) source2 source1)) =
            ∑ source4, ∑ source3, ∑ source1, ∑ source2,
              Probability.avg (fun outer =>
                first outer (sharedEquiv.symm shared)
                    (leftEquiv.symm left) source4 source3 *
                  third outer (sharedEquiv.symm shared)
                    (residualEquiv.symm residual) source2 source1) := by
          apply Finset.sum_congr rfl
          intro source4 _
          apply Finset.sum_congr rfl
          intro source3 _
          rw [Finset.sum_comm]
        _ = ∑ source4, ∑ source1, ∑ source3, ∑ source2,
              Probability.avg (fun outer =>
                first outer (sharedEquiv.symm shared)
                    (leftEquiv.symm left) source4 source3 *
                  third outer (sharedEquiv.symm shared)
                    (residualEquiv.symm residual) source2 source1) := by
          apply Finset.sum_congr rfl
          intro source4 _
          rw [Finset.sum_comm]
        _ = ∑ source1, ∑ source4, ∑ source3, ∑ source2,
              Probability.avg (fun outer =>
                first outer (sharedEquiv.symm shared)
                    (leftEquiv.symm left) source4 source3 *
                  third outer (sharedEquiv.symm shared)
                    (residualEquiv.symm residual) source2 source1) := by
          rw [Finset.sum_comm]
        _ = ∑ source1, ∑ source4, ∑ source2, ∑ source3,
              Probability.avg (fun outer =>
                first outer (sharedEquiv.symm shared)
                    (leftEquiv.symm left) source4 source3 *
                  third outer (sharedEquiv.symm shared)
                    (residualEquiv.symm residual) source2 source1) := by
          apply Finset.sum_congr rfl
          intro source1 _
          apply Finset.sum_congr rfl
          intro source4 _
          rw [Finset.sum_comm]
        _ = ∑ source1, ∑ source2, ∑ source4, ∑ source3,
              Probability.avg (fun outer =>
                first outer (sharedEquiv.symm shared)
                    (leftEquiv.symm left) source4 source3 *
                  third outer (sharedEquiv.symm shared)
                    (residualEquiv.symm residual) source2 source1) := by
          apply Finset.sum_congr rfl
          intro source1 _
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro source1 _
          apply Finset.sum_congr rfl
          intro source2 _
          rw [Finset.sum_comm]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
