import Grassmann.Pseudorandom.Eq30.SourceMass.FirstThirdTargetSupport

/-!
# Residual K2 support of the signed first/third target

A nonzero M1/M3 target has zero shared K2 projection.  Consequently its
entire selected K2 source is represented by the residual `(D,S,X)` role.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The K2 projection of a nonzero signed M1/M3 target is exactly a residual
`(D,S,X)` source with zero shared `(W,Z,P,Q)` frequency. -/
theorem MainTheorem.Eq30.paperFirstThirdTargetAmplitude_k2Projection_eq_residual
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
      data B F rows static target ≠ 0) :
    let zeroShared : Eq29.ClearedFrequency.TermTwoShared V
        data.source.sharedA2.n1 data.source.sharedA2.n3
        data.source.sharedA2.n5 data.source.a7Rank :=
      { W := 0, Z := 0, P := 0, Q := 0 }
    let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
        data.source.sharedA2.n2 data.source.sharedA2.n4
        data.source.sharedA2.n6 data.source.delta1Count :=
      { Y := 0, B := 0, T := 0, N := 0 }
    ∃ residual : Eq29.PaperFrequency.TermTwoResidual V
        data.source.a7ComplementCount data.source.a7Rank
        data.source.delta1Count,
      (eq29ClearedK2TargetSplitEquiv data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count target).1 =
        Eq29.PaperFrequency.termTwoK2SourceOfRoles zeroShared zeroLeft residual := by
  classical
  dsimp only
  let zeroShared : Eq29.ClearedFrequency.TermTwoShared V
      data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank :=
    { W := 0, Z := 0, P := 0, Q := 0 }
  let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
      data.source.sharedA2.n2 data.source.sharedA2.n4
      data.source.sharedA2.n6 data.source.delta1Count :=
    { Y := 0, B := 0, T := 0, N := 0 }
  let selected :=
    (eq29ClearedK2TargetSplitEquiv data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count target).1
  obtain ⟨⟨shared, residual⟩, hsource⟩ :=
    Eq29.PaperFrequency.termTwoK2SourceOfRoles_surjective zeroLeft selected
  have hW : shared.W = 0 := by
    funext i
    calc
      shared.W i = selected (eq29ClearedK2_Z1 i) := by
        rw [← congrFun hsource (eq29ClearedK2_Z1 i)]
        rfl
      _ = target (MainTheorem.Eq30.k2SharedLiveCoordinate data
          (Sum.inl (Sum.inl (Sum.inl i)))) := rfl
      _ = 0 := MainTheorem.Eq30.paperFirstThirdTargetAmplitude_k2Shared_eq_zero
        data hnormal B hB F rows hfirstLive hthirdLive static target htarget _
  have hZ : shared.Z = 0 := by
    funext i
    calc
      shared.Z i = selected (eq29ClearedK2_Z3 i) := by
        rw [← congrFun hsource (eq29ClearedK2_Z3 i)]
        rfl
      _ = target (MainTheorem.Eq30.k2SharedLiveCoordinate data
          (Sum.inl (Sum.inl (Sum.inr i)))) := rfl
      _ = 0 := MainTheorem.Eq30.paperFirstThirdTargetAmplitude_k2Shared_eq_zero
        data hnormal B hB F rows hfirstLive hthirdLive static target htarget _
  have hP : shared.P = 0 := by
    funext i
    calc
      shared.P i = selected (eq29ClearedK2_Z5 i) := by
        rw [← congrFun hsource (eq29ClearedK2_Z5 i)]
        rfl
      _ = target (MainTheorem.Eq30.k2SharedLiveCoordinate data
          (Sum.inl (Sum.inr i))) := rfl
      _ = 0 := MainTheorem.Eq30.paperFirstThirdTargetAmplitude_k2Shared_eq_zero
        data hnormal B hB F rows hfirstLive hthirdLive static target htarget _
  have hQ : shared.Q = 0 := by
    funext i
    calc
      shared.Q i = selected (eq29ClearedK2_Z0 i) := by
        rw [← congrFun hsource (eq29ClearedK2_Z0 i)]
        rfl
      _ = target (MainTheorem.Eq30.k2SharedLiveCoordinate data (Sum.inr i)) := rfl
      _ = 0 := MainTheorem.Eq30.paperFirstThirdTargetAmplitude_k2Shared_eq_zero
        data hnormal B hB F rows hfirstLive hthirdLive static target htarget _
  have hshared : shared = zeroShared := by
    cases shared with
    | mk W Z P Q =>
      change W = 0 at hW
      change Z = 0 at hZ
      change P = 0 at hP
      change Q = 0 at hQ
      subst W
      subst Z
      subst P
      subst Q
      rfl
  refine ⟨residual, ?_⟩
  change selected = _
  rw [← hsource, hshared]

end Grassmann.Pseudorandom
