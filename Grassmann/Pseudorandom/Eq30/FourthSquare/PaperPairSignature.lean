import Grassmann.Pseudorandom.Eq30.FourthSquare.GuardedSignature
import Grassmann.Pseudorandom.Eq30.Psi.Orthogonality
import Grassmann.Pseudorandom.Eq30.StaticBatch.DeltaCharacter

/-!
# Fourth-source signature for M₄ frequency pairs

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). When the `M₄` square is expanded
over pairs of fourth-row frequencies, the surviving pairs have equal live (or `K4`) frequencies
and equal `Psi7b` frequencies (`Psi7b`: the `z_{Ψ₇b}` coordinates of the rows `A₇b` of the §5.5
Step 2 split of `A₇`). This file transports these equalities to the canonical complete fourth
coefficient sources `Canonical.fourthSource`, where the fourth-frequency signature gives the
private-tail shear relation (private P-tail = Lemma A.3 tail shear of the private Q-tail, on the
static `p_{Δ[2:m]}` and `q_{Δ[2:m]}` coordinates) used in the private-Delta translation. With
equal private-Q frequencies it follows that the private-P frequencies are equal too.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For two fourth-row frequencies with equal live frequencies and equal `Psi7b` frequencies,
the private P-tail frequency of the sum of their canonical fourth sources is the tail shear
`fourthTailShearFrequency` of its private Q-tail frequency. -/
theorem MainTheorem.Eq30.fourthPaperPairPrivateDeltaFrequency_p_eq_tailShear_q
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V)
    (hlive :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 first =
        MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    (fun j : data.source.finePartition.deltaTail =>
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal first +
          MainTheorem.Eq30.Canonical.fourthSource data hnormal second)
        (Sum.inl (data.source.deltaTailIndexEquiv j))) =
      data.source.fourthTailShearFrequency
        (fun j : data.source.finePartition.deltaTail =>
          data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal first +
              MainTheorem.Eq30.Canonical.fourthSource data hnormal second)
            (Sum.inr (data.source.deltaTailIndexEquiv j))) := by
  classical
  apply data.source.fourthPairPrivateDeltaFrequency_p_eq_tailShear_q
    A hnormal data.hUsup
  · let liveMap :=
      data.source.fourthSourceLiveMap A hnormal data.hUsup
    have hpaperMap :
        data.paperLiveMap (data.paperRows hnormal 3) =
          data.physicalLiveMap hnormal (data.HN.normalForm.C 3) := by
      apply LinearMap.ext
      intro frequency
      funext live
      exact data.paperLiveMap_paperRow_apply hnormal
        (data.HN.normalForm.C 3) frequency live
    calc
      data.source.fourthLiveFrequency A hnormal data.hUsup
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal first) =
        dualFrequencyAction
          (liveMap.comp (data.fourthCoefficientSourceMap hnormal)) first := by
            unfold Basis26.Source.fourthLiveFrequency
              MainTheorem.Eq30.Canonical.fourthSource
            rw [← dualFrequencyAction_comp]
      _ = MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 first := by
            unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
            rw [← data.fourthLiveMap_factorization hnormal, ← hpaperMap]
      _ = MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 second := hlive
      _ = dualFrequencyAction
          (liveMap.comp (data.fourthCoefficientSourceMap hnormal)) second := by
            unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
            rw [hpaperMap, data.fourthLiveMap_factorization hnormal]
      _ = data.source.fourthLiveFrequency A hnormal data.hUsup
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal second) := by
            unfold Basis26.Source.fourthLiveFrequency
              MainTheorem.Eq30.Canonical.fourthSource
            rw [← dualFrequencyAction_comp]
  · funext psi
    calc
      data.source.fourthPsiFrequency A hnormal data.hUsup
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal first) psi =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) psi := by
              exact (data.fourthSourceStaticFrequency_psi
                hnormal first psi).symm
      _ = MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second) psi := congrFun hpsi psi
      _ = data.source.fourthPsiFrequency A hnormal data.hUsup
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal second) psi := by
              exact data.fourthSourceStaticFrequency_psi hnormal second psi

/-- Variant of `fourthPaperPairPrivateDeltaFrequency_p_eq_tailShear_q` for the row-specific
M₄ partial Fourier transform: the hypothesis of equal live frequencies is replaced by equal `K4`
source frequencies (`fourthK4SourceMap`). -/
theorem MainTheorem.Eq30.fourthPaperK4PairPrivateDeltaFrequency_p_eq_tailShear_q
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V)
    (hk4 :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    (fun j : data.source.finePartition.deltaTail =>
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal first +
          MainTheorem.Eq30.Canonical.fourthSource data hnormal second)
        (Sum.inl (data.source.deltaTailIndexEquiv j))) =
      data.source.fourthTailShearFrequency
        (fun j : data.source.finePartition.deltaTail =>
          data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal first +
              MainTheorem.Eq30.Canonical.fourthSource data hnormal second)
            (Sum.inr (data.source.deltaTailIndexEquiv j))) := by
  classical
  let firstSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal first
  let secondSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal second
  have hk4Source :
      (fun k : Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition => firstSource (Sum.inl k)) =
        fun k => secondSource (Sum.inl k) := by
    funext k
    have hk := congrFun hk4 k
    change
      dualFrequencyAction
          ((LinearMap.funLeft F2 F2 Sum.inl).comp
            (data.fourthCoefficientSourceMap hnormal)) first k =
        dualFrequencyAction
          ((LinearMap.funLeft F2 F2 Sum.inl).comp
            (data.fourthCoefficientSourceMap hnormal)) second k at hk
    rw [← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply] at hk
    exact hk
  have hk4Zero :
      (fun k : Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition =>
          (firstSource + secondSource) (Sum.inl k)) = 0 := by
    funext k
    change firstSource (Sum.inl k) + secondSource (Sum.inl k) = 0
    rw [congrFun hk4Source k]
    exact add_self_eq_zero_of_f2 _
  have hpsiSource :
      data.source.fourthPsiFrequency A hnormal data.hUsup
          (firstSource + secondSource) = 0 := by
    unfold Basis26.Source.fourthPsiFrequency
    funext psi
    change
      dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            data.source.fourthSourcePsiReadout
              A hnormal data.hUsup psi))
          (fun input => firstSource input + secondSource input) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPsiFrequency A hnormal data.hUsup firstSource psi +
        data.source.fourthPsiFrequency A hnormal data.hUsup secondSource psi = 0
    unfold firstSource secondSource
    rw [← data.fourthSourceStaticFrequency_psi hnormal first psi]
    rw [← data.fourthSourceStaticFrequency_psi hnormal second psi]
    have hpsiAt := congrFun hpsi psi
    change
      MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 first (Sum.inr psi) =
        MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 second (Sum.inr psi) at hpsiAt
    rw [hpsiAt]
    exact add_self_eq_zero_of_f2 _
  exact data.source.fourthPrivateDeltaFrequency_p_eq_tailShear_q_of_k4_psi_zero
    A hnormal data.hUsup (firstSource + secondSource) hk4Zero hpsiSource

/-- Triangular source signature: two fourth-row frequencies with equal live, `Psi7b` and
private-Q frequencies have equal private-P frequencies. This is the form needed after
private-Q orthogonality. -/
theorem MainTheorem.Eq30.fourthPaperPair_pDelta_eq_of_live_psi_q
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V)
    (hlive :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 first =
        MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second))
    (hq :
      MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    MainTheorem.Eq30.staticPDeltaFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 first) =
      MainTheorem.Eq30.staticPDeltaFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 second) := by
  classical
  let firstSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal first
  let secondSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal second
  have htail :=
    MainTheorem.Eq30.fourthPaperPairPrivateDeltaFrequency_p_eq_tailShear_q
      data hnormal first second hlive hpsi
  have hsourceQ (delta : Fin data.source.deltaTailCount) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inr delta) =
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inr delta) := by
    unfold firstSource secondSource
    rw [← data.fourthSourceStaticFrequency_privateDelta
      hnormal first (Sum.inr delta)]
    rw [← data.fourthSourceStaticFrequency_privateDelta
      hnormal second (Sum.inr delta)]
    exact congrFun hq delta
  have hqSum :
      (fun tail : data.source.finePartition.deltaTail =>
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          (firstSource + secondSource)
          (Sum.inr (data.source.deltaTailIndexEquiv tail))) = 0 := by
    funext tail
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    change dualFrequencyAction
      (LinearMap.pi (fun _ : Unit =>
        data.source.fourthSourcePrivateDeltaReadout A hnormal data.hUsup
          (Sum.inr (data.source.deltaTailIndexEquiv tail))))
      (fun input => firstSource input + secondSource input) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inr (data.source.deltaTailIndexEquiv tail)) +
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inr (data.source.deltaTailIndexEquiv tail)) = 0
    rw [hsourceQ]
    exact add_self_eq_zero_of_f2 _
  have hpSum (tail : data.source.finePartition.deltaTail) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          (firstSource + secondSource)
          (Sum.inl (data.source.deltaTailIndexEquiv tail)) = 0 := by
    rw [congrFun htail tail, hqSum]
    unfold Basis26.Source.fourthTailShearFrequency dualFrequencyAction
    simp
  have hsourceP (delta : Fin data.source.deltaTailCount) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inl delta) =
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inl delta) := by
    let tail := data.source.deltaTailIndexEquiv.symm delta
    have hz := hpSum tail
    rw [data.source.deltaTailIndexEquiv.apply_symm_apply] at hz
    unfold Basis26.Source.fourthPrivateDeltaFrequency at hz
    change dualFrequencyAction
      (LinearMap.pi (fun _ : Unit =>
        data.source.fourthSourcePrivateDeltaReadout A hnormal data.hUsup
          (Sum.inl delta)))
      (fun input => firstSource input + secondSource input) () = 0 at hz
    rw [dualFrequencyAction_add] at hz
    exact (add_eq_zero_iff_eq_of_f2 _ _).mp hz
  funext delta
  change
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 first
        (data.source.privateDeltaStaticIndex A (Sum.inl delta)) =
      MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 second
        (data.source.privateDeltaStaticIndex A (Sum.inl delta))
  rw [data.fourthSourceStaticFrequency_privateDelta
    hnormal first (Sum.inl delta)]
  rw [data.fourthSourceStaticFrequency_privateDelta
    hnormal second (Sum.inl delta)]
  exact hsourceP delta

/-- Variant of `fourthPaperPair_pDelta_eq_of_live_psi_q` with equal `K4` source frequencies in
place of equal live frequencies: equal `K4`, `Psi7b` and private-Q frequencies force equal
private-P frequencies. -/
theorem MainTheorem.Eq30.fourthPaperPair_pDelta_eq_of_k4_psi_q
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V)
    (hk4 :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second))
    (hq :
      MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    MainTheorem.Eq30.staticPDeltaFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 first) =
      MainTheorem.Eq30.staticPDeltaFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 second) := by
  classical
  let firstSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal first
  let secondSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal second
  have htail :=
    MainTheorem.Eq30.fourthPaperK4PairPrivateDeltaFrequency_p_eq_tailShear_q
      data hnormal first second hk4 hpsi
  have hsourceQ (delta : Fin data.source.deltaTailCount) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inr delta) =
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inr delta) := by
    unfold firstSource secondSource
    rw [← data.fourthSourceStaticFrequency_privateDelta
      hnormal first (Sum.inr delta)]
    rw [← data.fourthSourceStaticFrequency_privateDelta
      hnormal second (Sum.inr delta)]
    exact congrFun hq delta
  have hqSum :
      (fun tail : data.source.finePartition.deltaTail =>
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          (firstSource + secondSource)
          (Sum.inr (data.source.deltaTailIndexEquiv tail))) = 0 := by
    funext tail
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    change dualFrequencyAction
      (LinearMap.pi (fun _ : Unit =>
        data.source.fourthSourcePrivateDeltaReadout A hnormal data.hUsup
          (Sum.inr (data.source.deltaTailIndexEquiv tail))))
      (fun input => firstSource input + secondSource input) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inr (data.source.deltaTailIndexEquiv tail)) +
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inr (data.source.deltaTailIndexEquiv tail)) = 0
    rw [hsourceQ]
    exact add_self_eq_zero_of_f2 _
  have hpSum (tail : data.source.finePartition.deltaTail) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          (firstSource + secondSource)
          (Sum.inl (data.source.deltaTailIndexEquiv tail)) = 0 := by
    rw [congrFun htail tail, hqSum]
    unfold Basis26.Source.fourthTailShearFrequency dualFrequencyAction
    simp
  have hsourceP (delta : Fin data.source.deltaTailCount) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inl delta) =
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inl delta) := by
    let tail := data.source.deltaTailIndexEquiv.symm delta
    have hz := hpSum tail
    rw [data.source.deltaTailIndexEquiv.apply_symm_apply] at hz
    unfold Basis26.Source.fourthPrivateDeltaFrequency at hz
    change dualFrequencyAction
      (LinearMap.pi (fun _ : Unit =>
        data.source.fourthSourcePrivateDeltaReadout A hnormal data.hUsup
          (Sum.inl delta)))
      (fun input => firstSource input + secondSource input) () = 0 at hz
    rw [dualFrequencyAction_add] at hz
    exact (add_eq_zero_iff_eq_of_f2 _ _).mp hz
  funext delta
  change
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 first
        (data.source.privateDeltaStaticIndex A (Sum.inl delta)) =
      MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 second
        (data.source.privateDeltaStaticIndex A (Sum.inl delta))
  rw [data.fourthSourceStaticFrequency_privateDelta
    hnormal first (Sum.inl delta)]
  rw [data.fourthSourceStaticFrequency_privateDelta
    hnormal second (Sum.inl delta)]
  exact hsourceP delta

end Grassmann.Pseudorandom
