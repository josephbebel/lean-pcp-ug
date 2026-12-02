import UniqueGames.ConstantRegime.CompressedQary.Payload.EndpointAgreement

/-!
# UniqueGames.ConstantRegime.CompressedQary.Payload.EndpointRoute

Final abstract Route B bridge from endpoint-agreement decoding to a compressed UG gap output.

This is the theorem a future concrete Grassmann/local-view decoder should feed: once it supplies
`OneStepPayloadEndpointAgreement` with parameter `β`, the generic greedy extraction and payload
soundness transfer produce the compressed gap, with the explicit budget
`α + L * (σ + δ₀) ≤ δ` for `L = Nat.ceil (1 / β) + 1`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PayloadBundleUG

variable {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
variable [DecidableEq Label] [Nonempty Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {α β δ₀ δ ε₀ ε : ℝ}

/--
Compressed gap output from a one-step endpoint-agreement decoder.

This is the abstract endpoint-agreement route: the only future Grassmann-specific input is
`hone`, while all analytic/base-game soundness remains in `hbaseSound`.
-/
def toCompressedOutput_of_baseGap_and_endpointAgreement
    (S : PayloadBundleUG H K)
    (D : PayloadEndpointData S)
    {p : Prop}
    (hcompleteLift : S.CompletenessLift ε₀ ε)
    (hone : D.OneStepPayloadEndpointAgreement α β)
    (hβ : 0 < β)
    (hbudget :
      α + ((Nat.ceil (1 / β) + 1 : ℕ) : ℝ) *
          (S.payloadDominationError + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀) :
    LongCodeCompressedUGGapOutput p ε δ :=
  S.toCompressedOutput_of_baseGap_and_listCover hcompleteLift
    (D.acceptedPayloadListCover_of_oneStepPayloadEndpointAgreement hone hβ)
    hbudget hbaseComplete hbaseSound

theorem toCompressedOutput_of_baseGap_and_endpointAgreement_sizeBounds
    (S : PayloadBundleUG H K)
    (D : PayloadEndpointData S)
    {p : Prop}
    (hcompleteLift : S.CompletenessLift ε₀ ε)
    (hone : D.OneStepPayloadEndpointAgreement α β)
    (hβ : 0 < β)
    (hbudget :
      α + ((Nat.ceil (1 / β) + 1 : ℕ) : ℝ) *
          (S.payloadDominationError + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀)
    (B : ℕ)
    (hView :
      letI : Fintype S.View := S.fintypeView
      Fintype.card S.View ≤ B)
    (hLabel : Fintype.card (Fin K → Label) ≤ B)
    (hEdge :
      letI : Fintype S.EdgeC := S.fintypeEdgeC
      Fintype.card S.EdgeC ≤ B) :
    LongCodeCompressedUGGapOutputSizeBounds
      (S.toCompressedOutput_of_baseGap_and_endpointAgreement D hcompleteLift hone hβ
        hbudget hbaseComplete hbaseSound) B := by
  exact
    S.toCompressedOutput_of_baseGap_and_listCover_sizeBounds hcompleteLift
      (D.acceptedPayloadListCover_of_oneStepPayloadEndpointAgreement hone hβ)
      hbudget hbaseComplete hbaseSound B hView hLabel hEdge

end PayloadBundleUG

end

end UniqueGames.ConstantRegime
