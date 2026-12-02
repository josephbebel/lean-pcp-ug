import UniqueGames.ConstantRegime.CompressedQary.Payload.BundleGreedy

/-!
# UniqueGames.ConstantRegime.CompressedQary.Payload.EndpointAgreement

Endpoint-agreement bridge for future Grassmann/local-view payload bundles.

The concrete Grassmann theorem should produce global base labelings that agree with many accepted
compressed edges at the two payload endpoints.  This file proves the generic step from such endpoint
agreement to payload satisfaction, hence to the one-step accepted-payload decoder used by the
greedy list-cover theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace PayloadBundleUG

variable {V Label E : Type} [Fintype V] [Fintype E] [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {α β : ℝ}

/--
Payload-coordinate compatibility for a compressed local-table edge.

For each compressed edge, `srcCoord` and `tgtCoord` name the source and target local-table
coordinates carrying the distinguished payload edge.  The compatibility axiom says that the
compressed table constraint transports that source coordinate exactly by the base payload
constraint.
-/
structure PayloadEndpointData
    (S : PayloadBundleUG H K) where
  srcCoord : S.EdgeC → Fin K
  tgtCoord : S.EdgeC → Fin K
  payload_coord :
    ∀ c : S.EdgeC, ∀ f : TableLabel Label K,
      S.game.π c f (tgtCoord c) =
        H.π (S.payload c) (f (srcCoord c))

namespace PayloadEndpointData

variable {S : PayloadBundleUG H K}

/-- Agreement of a global base labeling with the source endpoint local value of a compressed edge. -/
def leftAgrees
    (D : PayloadEndpointData S)
    (F : V → Label) (ℓ : S.View → TableLabel Label K) (c : S.EdgeC) : Prop :=
  F (H.src (S.payload c)) = ℓ (S.game.src c) (D.srcCoord c)

/-- Agreement of a global base labeling with the target endpoint local value of a compressed edge. -/
def rightAgrees
    (D : PayloadEndpointData S)
    (F : V → Label) (ℓ : S.View → TableLabel Label K) (c : S.EdgeC) : Prop :=
  F (H.tgt (S.payload c)) = ℓ (S.game.tgt c) (D.tgtCoord c)

/-- Agreement with both payload endpoint local values. -/
def endpointAgrees
    (D : PayloadEndpointData S)
    (F : V → Label) (ℓ : S.View → TableLabel Label K) (c : S.EdgeC) : Prop :=
  D.leftAgrees F ℓ c ∧ D.rightAgrees F ℓ c

/--
Accepted compressed edge plus payload endpoint agreement implies payload-edge satisfaction.
-/
lemma payloadSat_of_compressedSat_and_payloadEndpointAgreement
    (D : PayloadEndpointData S)
    {F : V → Label} {ℓ : S.View → TableLabel Label K} {c : S.EdgeC}
    (hcomp : S.game.sat ℓ c)
    (hagree : D.endpointAgrees F ℓ c) :
    S.payloadSat F c := by
  unfold PayloadBundleUG.payloadSat Games.Unique.UG.sat
  unfold endpointAgrees leftAgrees rightAgrees at hagree
  rw [hagree.2]
  rw [hcomp]
  rw [D.payload_coord]
  rw [← hagree.1]

/--
One-step endpoint-agreement decoder: every sufficiently dense accepted compressed-edge set has a
global labeling agreeing with both payload endpoints on at least `β` mass.
-/
def OneStepPayloadEndpointAgreement
    (D : PayloadEndpointData S) (α β : ℝ) : Prop :=
  ∀ ℓ : S.View → TableLabel Label K,
    ∀ U : S.EdgeC → Prop,
      α < S.edgeMass U →
        (∀ c, U c → S.game.sat ℓ c) →
          ∃ F : V → Label,
            β ≤ S.edgeMass (fun c => U c ∧ D.endpointAgrees F ℓ c)

theorem oneStepAcceptedPayloadDecoder_of_oneStepPayloadEndpointAgreement
    (D : PayloadEndpointData S)
    (hone : D.OneStepPayloadEndpointAgreement α β) :
    S.OneStepAcceptedPayloadDecoder α β := by
  intro ℓ U hmass hacc
  rcases hone ℓ U hmass hacc with ⟨F, hF⟩
  refine ⟨F, le_trans hF ?_⟩
  refine S.edgeMass_mono ?_
  intro c hc
  exact ⟨hc.1, D.payloadSat_of_compressedSat_and_payloadEndpointAgreement (hacc c hc.1) hc.2⟩

theorem acceptedPayloadListCover_of_oneStepPayloadEndpointAgreement
    [Nonempty Label]
    (D : PayloadEndpointData S)
    (hone : D.OneStepPayloadEndpointAgreement α β)
    (hβ : 0 < β) :
    AcceptedPayloadListCover S (Nat.ceil (1 / β) + 1) α :=
  S.acceptedPayloadListCover_of_oneStepAcceptedPayloadDecoder
    (D.oneStepAcceptedPayloadDecoder_of_oneStepPayloadEndpointAgreement hone) hβ

end PayloadEndpointData

end PayloadBundleUG

end

end UniqueGames.ConstantRegime
