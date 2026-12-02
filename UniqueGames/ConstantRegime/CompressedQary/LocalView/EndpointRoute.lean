import UniqueGames.ConstantRegime.CompressedQary.LocalView.PayloadBundle

/-!
# UniqueGames.ConstantRegime.CompressedQary.LocalView.EndpointRoute

Local-view endpoint-agreement route.

This file defines endpoint agreement in the coordinates of `LocalViewPayloadBundleData` and
transfers that condition to generic payload endpoint agreement. The compressed gap output
assumes this local agreement condition, sampler domination, and a completeness lift.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace LocalViewPayloadBundleData

variable {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
variable [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {α β δ₀ δ ε₀ ε : ℝ}

/-- Normalized compressed-edge mass using the local-view compressed game weights. -/
def compressedEdgeMass
    (D : LocalViewPayloadBundleData H K) (U : D.EdgeC → Prop) : ℝ :=
  letI : Fintype D.EdgeC := D.fintypeEdgeC
  ugEdgeWeightedAvg D.compressedUG (fun c => if U c then 1 else 0)

/-- A global base labeling agrees with a local-table labeling at both payload endpoints. -/
def payloadEndpointAgrees
    (D : LocalViewPayloadBundleData H K)
    (F : V → Label) (ℓ : D.View → TableLabel Label K) (c : D.EdgeC) : Prop :=
  F (H.src (D.payloadEdge c)) = ℓ (D.leftView c) (D.payloadCoord c) ∧
    F (H.tgt (D.payloadEdge c)) =
      ℓ (D.rightView c) (D.coordPerm c (D.payloadCoord c))

/--
Local-view one-step endpoint agreement.

The condition requires every accepted compressed-edge set of mass greater than `α` to have a
global base labeling agreeing with both payload endpoint local values on at least `β` mass.
-/
def OneStepLocalEndpointAgreement
    (D : LocalViewPayloadBundleData H K) (α β : ℝ) : Prop :=
  ∀ ℓ : D.View → TableLabel Label K,
    ∀ U : D.EdgeC → Prop,
      α < D.compressedEdgeMass U →
        (∀ c, U c → D.compressedUG.sat ℓ c) →
          ∃ F : V → Label,
            β ≤ D.compressedEdgeMass (fun c => U c ∧ D.payloadEndpointAgrees F ℓ c)

lemma compressedEdgeMass_eq_toPayloadBundleUG_edgeMass
    (D : LocalViewPayloadBundleData H K)
    (σ : ℝ)
    (hsampler : D.PayloadSamplerDomination σ)
    (U : D.EdgeC → Prop) :
    D.compressedEdgeMass U = (D.toPayloadBundleUG σ hsampler).edgeMass U := by
  unfold compressedEdgeMass PayloadBundleUG.edgeMass PayloadBundleUG.edgeSetIndicator
  simp [toPayloadBundleUG]
  rfl

lemma payloadEndpointAgrees_iff_payloadBundle_endpointAgrees
    (D : LocalViewPayloadBundleData H K)
    (σ : ℝ)
    (hsampler : D.PayloadSamplerDomination σ)
    (F : V → Label) (ℓ : D.View → TableLabel Label K) (c : D.EdgeC) :
    (D.payloadEndpointData σ hsampler).endpointAgrees F ℓ c ↔
      D.payloadEndpointAgrees F ℓ c := by
  unfold PayloadBundleUG.PayloadEndpointData.endpointAgrees
  unfold PayloadBundleUG.PayloadEndpointData.leftAgrees
  unfold PayloadBundleUG.PayloadEndpointData.rightAgrees
  simp [payloadEndpointAgrees, payloadEndpointData, toPayloadBundleUG, compressedUG, payloadEdge]

theorem payloadBundle_oneStepEndpointAgreement_of_local
    (D : LocalViewPayloadBundleData H K)
    (σ : ℝ)
    (hsampler : D.PayloadSamplerDomination σ)
    (hone : D.OneStepLocalEndpointAgreement α β) :
    (D.payloadEndpointData σ hsampler).OneStepPayloadEndpointAgreement α β := by
  intro ℓ U hmass hacc
  change D.View → TableLabel Label K at ℓ
  change D.EdgeC → Prop at U
  have hmassD : α < D.compressedEdgeMass U := by
    rw [D.compressedEdgeMass_eq_toPayloadBundleUG_edgeMass σ hsampler U]
    exact hmass
  have haccD : ∀ c, U c → D.compressedUG.sat ℓ c := by
    intro c hc
    simpa [toPayloadBundleUG] using hacc c hc
  rcases hone ℓ U hmassD haccD with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  convert hF using 2
  · rw [D.compressedEdgeMass_eq_toPayloadBundleUG_edgeMass σ hsampler]
    unfold PayloadBundleUG.edgeMass PayloadBundleUG.edgeSetIndicator
    unfold ugEdgeWeightedAvg
    apply congrArg (fun x : ℝ => x / _)
    apply Finset.sum_congr rfl
    intro c _hc
    congr 1

/--
Full compressed gap output from local-view endpoint agreement.

The construction combines sampler domination, a completeness lift, and local one-step endpoint
agreement with the base game's completeness and soundness bounds.
-/
def toCompressedOutput_of_baseGap_and_localEndpointAgreement
    [Nonempty Label]
    (D : LocalViewPayloadBundleData H K)
    (σ : ℝ)
    (hsampler : D.PayloadSamplerDomination σ)
    {p : Prop}
    (hcompleteLift : (D.toPayloadBundleUG σ hsampler).CompletenessLift ε₀ ε)
    (hone : D.OneStepLocalEndpointAgreement α β)
    (hβ : 0 < β)
    (hbudget :
      α + ((Nat.ceil (1 / β) + 1 : ℕ) : ℝ) * (σ + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀) :
    LongCodeCompressedUGGapOutput p ε δ :=
  (D.toPayloadBundleUG σ hsampler).toCompressedOutput_of_baseGap_and_endpointAgreement
    (D.payloadEndpointData σ hsampler) hcompleteLift
    (D.payloadBundle_oneStepEndpointAgreement_of_local σ hsampler hone)
    hβ (by simpa [toPayloadBundleUG] using hbudget) hbaseComplete hbaseSound

end LocalViewPayloadBundleData

end

end UniqueGames.ConstantRegime
