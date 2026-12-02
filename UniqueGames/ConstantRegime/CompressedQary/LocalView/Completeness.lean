import UniqueGames.ConstantRegime.CompressedQary.LocalView.EndpointRoute

/-!
# UniqueGames.ConstantRegime.CompressedQary.LocalView.Completeness

Honest completeness for local-view payload bundles.

The generic endpoint route takes a `CompletenessLift`.  This file proves that lift from two concrete
local-view hypotheses:

* nonpayload coordinates are consistency coordinates, hence every honest global labeling satisfies
  them automatically;
* the distinguished payload-edge sampler lower-approximates the base UG edge distribution.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace LocalViewPayloadBundleData

variable {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
variable [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {α β δ₀ δ ε₀ ε σ κ : ℝ}

/--
All nonpayload coordinates are honest consistency coordinates.

For an honest global base labeling, every nonpayload coordinate base edge in every compressed edge
is automatically satisfied.  The payload coordinate is the only verifier edge that can fail.
-/
def NonpayloadAlwaysSat
    (D : LocalViewPayloadBundleData H K) : Prop :=
  ∀ (F : V → Label) (c : D.EdgeC) (i : Fin K),
    i ≠ D.payloadCoord c → H.sat F (D.baseEdge c i)

/--
The payload edge sampler lower-approximates the base UG acceptance probability.

Together with `PayloadSamplerDomination`, this is the two-sided sampler approximation needed by
the final compressed gap theorem.  Completeness only uses this lower direction.
-/
def PayloadSamplerCompleteness
    (D : LocalViewPayloadBundleData H K) (κ : ℝ) : Prop :=
  ∀ F : V → Label,
    letI : Fintype D.EdgeC := D.fintypeEdgeC
    H.val F ≤
      ugEdgeWeightedAvg D.compressedUG
          (fun c => if H.sat F (D.payloadEdge c) then 1 else 0) +
        κ

lemma compressedSat_restrictLabel_of_payloadSat
    (D : LocalViewPayloadBundleData H K)
    (hcons : D.NonpayloadAlwaysSat)
    (F : V → Label) (c : D.EdgeC)
    (hpayload : H.sat F (D.payloadEdge c)) :
    D.compressedUG.sat (D.restrictLabel F) c := by
  refine D.compressedSat_restrictLabel_of_forall_baseSat F c ?_
  intro i
  by_cases hi : i = D.payloadCoord c
  · subst i
    simpa [payloadEdge] using hpayload
  · exact hcons F c i hi

lemma payloadSatIndicator_le_restrictCompressedSatIndicator
    (D : LocalViewPayloadBundleData H K)
    (hcons : D.NonpayloadAlwaysSat)
    (F : V → Label) (c : D.EdgeC) :
    (if H.sat F (D.payloadEdge c) then 1 else 0 : ℝ) ≤
      ugEdgeSatIndicator D.compressedUG (D.restrictLabel F) c := by
  by_cases hpayload : H.sat F (D.payloadEdge c)
  · have hcomp : D.compressedUG.sat (D.restrictLabel F) c :=
      D.compressedSat_restrictLabel_of_payloadSat hcons F c hpayload
    simp [ugEdgeSatIndicator, hpayload, hcomp]
  · have hnonneg :
        0 ≤ ugEdgeSatIndicator D.compressedUG (D.restrictLabel F) c :=
      ugEdgeSatIndicator_nonneg D.compressedUG (D.restrictLabel F) c
    simpa [hpayload] using hnonneg

theorem sampledPayloadAcceptance_le_honestCompressedValue
    (D : LocalViewPayloadBundleData H K)
    (hcons : D.NonpayloadAlwaysSat)
    (F : V → Label) :
    letI : Fintype D.View := D.fintypeView
    letI : Fintype D.EdgeC := D.fintypeEdgeC
    ugEdgeWeightedAvg D.compressedUG
        (fun c => if H.sat F (D.payloadEdge c) then 1 else 0)
      ≤
    D.compressedUG.val (D.restrictLabel F) := by
  let : Fintype D.View := D.fintypeView
  let : Fintype D.EdgeC := D.fintypeEdgeC
  calc
    ugEdgeWeightedAvg D.compressedUG
        (fun c => if H.sat F (D.payloadEdge c) then 1 else 0)
        ≤
      ugEdgeWeightedAvg D.compressedUG
        (ugEdgeSatIndicator D.compressedUG (D.restrictLabel F)) := by
          exact ugEdgeWeightedAvg_mono D.compressedUG D.compressedUG_tot_pos
            (D.payloadSatIndicator_le_restrictCompressedSatIndicator hcons F)
    _ = D.compressedUG.val (D.restrictLabel F) := by
      exact ugEdgeWeightedAvg_satIndicator_eq_val D.compressedUG
        (D.restrictLabel F) D.compressedUG_tot_pos

theorem toPayloadBundleUG_completenessLift_of_payloadSamplerCompleteness
    (D : LocalViewPayloadBundleData H K)
    (σ κ ε₀ ε : ℝ)
    (hsampler : D.PayloadSamplerDomination σ)
    (hcons : D.NonpayloadAlwaysSat)
    (hpayloadComplete : D.PayloadSamplerCompleteness κ)
    (hbudget : ε₀ + κ ≤ ε) :
    (D.toPayloadBundleUG σ hsampler).CompletenessLift ε₀ ε := by
  intro F hF
  refine ⟨D.restrictLabel F, ?_⟩
  let : Fintype D.View := D.fintypeView
  let : Fintype D.EdgeC := D.fintypeEdgeC
  change 1 - ε < D.compressedUG.val (D.restrictLabel F)
  let payloadAvg : ℝ :=
    ugEdgeWeightedAvg D.compressedUG
      (fun c => if H.sat F (D.payloadEdge c) then 1 else 0)
  have hpayload_le_val :
      payloadAvg ≤ D.compressedUG.val (D.restrictLabel F) := by
    exact D.sampledPayloadAcceptance_le_honestCompressedValue hcons F
  have hbase_le_payload : H.val F ≤ payloadAvg + κ := by
    simpa [PayloadSamplerCompleteness, payloadAvg] using hpayloadComplete F
  have hpayload_gt : 1 - ε₀ - κ < payloadAvg := by
    linarith
  have htarget : 1 - ε < payloadAvg := by
    linarith
  exact lt_of_lt_of_le htarget hpayload_le_val

/--
Final local-view route with honest completeness discharged by payload sampler completeness and
nonpayload consistency.
-/
def toCompressedOutput_of_baseGap_and_localEndpointAgreement_with_honestCompleteness
    [Nonempty Label]
    (D : LocalViewPayloadBundleData H K)
    (σ κ : ℝ)
    (hsampler : D.PayloadSamplerDomination σ)
    (hcons : D.NonpayloadAlwaysSat)
    (hpayloadComplete : D.PayloadSamplerCompleteness κ)
    {p : Prop}
    (hone : D.OneStepLocalEndpointAgreement α β)
    (hβ : 0 < β)
    (hcompleteBudget : ε₀ + κ ≤ ε)
    (hsoundBudget :
      α + ((Nat.ceil (1 / β) + 1 : ℕ) : ℝ) * (σ + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀) :
    LongCodeCompressedUGGapOutput p ε δ :=
  D.toCompressedOutput_of_baseGap_and_localEndpointAgreement σ hsampler
    (D.toPayloadBundleUG_completenessLift_of_payloadSamplerCompleteness
      σ κ ε₀ ε hsampler hcons hpayloadComplete hcompleteBudget)
    hone hβ hsoundBudget hbaseComplete hbaseSound

end LocalViewPayloadBundleData

end

end UniqueGames.ConstantRegime
