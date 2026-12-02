import Grassmann.Pseudorandom.Basis26.FirstRow.Normalization
import Grassmann.Pseudorandom.Basis26.ThirdRow.Normalization
import Grassmann.Pseudorandom.Eq29.Fourier.K2TargetAssembly
import Grassmann.Pseudorandom.Eq30.Physical.TargetGrouping

/-!
# First/third support on the shared K2 coordinates

The first and third equation-(29) frequencies translate only the residual
part of the second-row source.  This is the support fact needed before the
target-level Cauchy--Schwarz step in equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The clean live coordinate occupied by one entry of the Lemma 7.3 shared
`(W,Z,P,Q)` frequency. -/
def MainTheorem.Eq30.k2SharedLiveCoordinate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    TermTwoPIndex data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank →
      data.source.simultaneousLiveIndex
  | Sum.inl (Sum.inl (Sum.inl i)) =>
      eq29ClearedK2Target
        (sigma2 := data.source.sharedA2.n2)
        (sigma4 := data.source.sharedA2.n4)
        (phi6 := data.source.sharedA2.n6) (eq29ClearedK2_Z1 i)
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      eq29ClearedK2Target
        (sigma2 := data.source.sharedA2.n2)
        (sigma4 := data.source.sharedA2.n4)
        (phi6 := data.source.sharedA2.n6) (eq29ClearedK2_Z3 i)
  | Sum.inl (Sum.inr i) =>
      eq29ClearedK2Target
        (sigma2 := data.source.sharedA2.n2)
        (sigma4 := data.source.sharedA2.n4)
        (phi6 := data.source.sharedA2.n6) (eq29ClearedK2_Z5 i)
  | Sum.inr i =>
      eq29ClearedK2Target
        (sigma2 := data.source.sharedA2.n2)
        (sigma4 := data.source.sharedA2.n4)
        (phi6 := data.source.sharedA2.n6) (eq29ClearedK2_Z0 i)

/-- Every sum of a normalized M1 source frequency and a physical M3 source
frequency vanishes on the shared K2 coordinates.  In particular, an M1/M3
target can translate only the residual `(D,S,X)` part of the M2 frequency. -/
theorem MainTheorem.Eq30.firstThirdSourceFrequency_k2Shared_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first :
      Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count → V)
    (third :
      Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count → V)
    (shared : TermTwoPIndex data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank) :
    (dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)
        (MainTheorem.Eq30.k2SharedLiveCoordinate data shared) = 0 := by
  have hmissing (y : data.source.YIndex) :
      data.source.yLiveTarget y ≠
        MainTheorem.Eq30.k2SharedLiveCoordinate data shared := by
    rcases y with ((y | y) | y) | y <;>
      rcases shared with ((shared | shared) | shared) | shared <;>
        simp [Basis26.Source.yLiveTarget, Basis26.Source.a2YK1Index,
          MainTheorem.Eq30.k2SharedLiveCoordinate, eq29ClearedK1Target,
          eq29ClearedK2Target, eq29ClearedK1_Y1, eq29ClearedK1_Y2,
          eq29ClearedK1_Y5, eq29ClearedK1_Y6, eq29ClearedK2_Z1,
          eq29ClearedK2_Z3, eq29ClearedK2_Z5, eq29ClearedK2_Z0,
          cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
          cleanKAYZ_Y6Index, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
          cleanKAYZ_Z5Index, cleanKPQ_Z0Index]
  have hshear (j : Fin data.source.sharedA2.n4) :
      Finsupp.mapDomain data.source.yLiveTarget
          (data.source.a4ShearCoefficients A hnormal data.hUsup j)
          (MainTheorem.Eq30.k2SharedLiveCoordinate data shared) = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, hy⟩
    exact hmissing y hy
  have hshearAction :
      dualFrequencyAction
          (frequencyCombination
            (data.source.a4YShearRows A hnormal data.hUsup)) third
          (MainTheorem.Eq30.k2SharedLiveCoordinate data shared) = 0 := by
    unfold dualFrequencyAction
    apply Finset.sum_eq_zero
    intro j _
    rcases j with (((j | j) | j) | j) | ((j | j) | j) <;>
      simp [frequencyCombination, Basis26.Source.a4YShearRows, hshear]
  unfold Basis26.FirstRow.k1Map Basis26.ThirdRow.k3Map
  rw [data.source.thirdRowMap_eq_k3Map_add_a4YShear A hnormal data.hUsup]
  rw [dualFrequencyAction_addMap]
  simp only [Pi.add_apply]
  rw [dualFrequencyAction_eq29ClearedK1Map,
    dualFrequencyAction_eq29ClearedK3Map, hshearAction]
  rcases shared with ((shared | shared) | shared) | shared <;>
    simp [MainTheorem.Eq30.k2SharedLiveCoordinate, eq29ClearedT1,
      eq29ClearedT3, eq29ClearedK2Target, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
      eq29ClearedK2_Z1, eq29ClearedK2_Z3, eq29ClearedK2_Z5,
      eq29ClearedK2_Z0, cleanKAYZ_Z1Index, cleanKAYZ_Z3Index,
      cleanKAYZ_Z5Index, cleanKPQ_Z0Index]

/-- A nonzero signed M1/M3 target amplitude is supported only on residual K2
coordinates: its projection to the shared `(W,Z,P,Q)` block is zero. -/
theorem MainTheorem.Eq30.paperFirstThirdTargetAmplitude_k2Shared_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfirstLive : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hthirdLive : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : data.source.simultaneousLiveIndex → V)
    (htarget : MainTheorem.Eq30.paperFirstThirdTargetAmplitude
      data B F rows static target ≠ 0)
    (shared : TermTwoPIndex data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank) :
    target (MainTheorem.Eq30.k2SharedLiveCoordinate data shared) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperFirstThirdTargetAmplitude at htarget
  obtain ⟨third, _, hthirdSum⟩ := Finset.exists_ne_zero_of_sum_ne_zero htarget
  obtain ⟨first, _, hsummand⟩ := Finset.exists_ne_zero_of_sum_ne_zero hthirdSum
  have hindicator : (if third + first = target then (1 : ℝ) else 0) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hsummand
    exact hsummand rfl
  have htargetEq : third + first = target := by
    by_contra hne
    rw [ite_eq_right hne] at hindicator
    exact hindicator rfl
  have hfirstCoeff :
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static) first ≠ 0 := by
    intro hzero
    simp [hzero] at hsummand
  have hthirdCoeff :
      fourierCoeff B
          (MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static) third ≠ 0 := by
    intro hzero
    simp [hzero] at hsummand
  change MainTheorem.Eq30.paperSplitRowFourierCoeff
      data B F rows 0 static first ≠ 0 at hfirstCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff
      data B F rows 2 static third ≠ 0 at hthirdCoeff
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F rows 0 static first] at hfirstCoeff
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F rows 2 static third] at hthirdCoeff
  unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue at hfirstCoeff hthirdCoeff
  obtain ⟨firstSource, _, hfirstSource⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero hfirstCoeff
  obtain ⟨thirdSource, _, hthirdSource⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero hthirdCoeff
  have hfirstFrequency :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0 firstSource = first := by
    by_contra hne
    rw [ite_eq_right hne] at hfirstSource
    exact hfirstSource rfl
  have hthirdFrequency :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2 thirdSource = third := by
    by_contra hne
    rw [ite_eq_right hne] at hthirdSource
    exact hthirdSource rfl
  have hfirstRepr :
      first = dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (dualFrequencyAction (Basis26.FirstRow.sourceMap data) firstSource) := by
    rw [← hfirstFrequency]
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
    rw [hfirstLive, dualFrequencyAction_comp]
  have hthirdRepr :
      third = dualFrequencyAction (Basis26.ThirdRow.k3Map data)
        (dualFrequencyAction (Basis26.ThirdRow.sourceMap data hnormal)
          thirdSource) := by
    rw [← hthirdFrequency]
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
    rw [hthirdLive, dualFrequencyAction_comp]
  let coordinate := MainTheorem.Eq30.k2SharedLiveCoordinate data shared
  calc
    target coordinate = (third + first) coordinate :=
      (congrFun htargetEq coordinate).symm
    _ = third coordinate + first coordinate := rfl
    _ = first coordinate + third coordinate := add_comm _ _
    _ = 0 := by
      rw [hfirstRepr, hthirdRepr]
      exact MainTheorem.Eq30.firstThirdSourceFrequency_k2Shared_eq_zero
        data hnormal
          (dualFrequencyAction (Basis26.FirstRow.sourceMap data) firstSource)
          (dualFrequencyAction (Basis26.ThirdRow.sourceMap data hnormal)
            thirdSource) shared

end Grassmann.Pseudorandom
