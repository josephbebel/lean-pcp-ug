import UniqueGames.ConstantRegime.CompressedQary.LocalView.Completeness

/-!
# UniqueGames.ConstantRegime.CompressedQary.LocalView.Sampler

Payload marginal sampler lemmas for local-view bundles.

A future Grassmann/shortcode sampler should prove set-mass comparison for the distinguished payload
edge marginal.  This file turns those finite marginal comparison statements into the
function-level sampler domination/completeness hypotheses used by the local-view Route B theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace LocalViewPayloadBundleData

variable {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
variable [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}
variable {α β δ₀ δ ε₀ ε σ κ : ℝ}

/-- Payload-edge marginal mass of a base-edge set under the compressed edge sampler. -/
def payloadSetMass
    (D : LocalViewPayloadBundleData H K) (U : E → Prop) : ℝ :=
  letI : Fintype D.EdgeC := D.fintypeEdgeC
  ugEdgeWeightedAvg D.compressedUG (fun c => if U (D.payloadEdge c) then 1 else 0)

/-- Base-game edge mass of a base-edge set. -/
def baseEdgeSetMass
    (H : Games.Unique.UG V Label E) (U : E → Prop) : ℝ :=
  ugEdgeWeightedAvg H (fun e => if U e then 1 else 0)

/-- Upper marginal comparison for the payload edge sampler. -/
def PayloadMarginalDomination
    (D : LocalViewPayloadBundleData H K) (σ : ℝ) : Prop :=
  ∀ U : E → Prop,
    D.payloadSetMass U ≤ baseEdgeSetMass H U + σ

/-- Lower marginal comparison for the payload edge sampler. -/
def PayloadMarginalCompleteness
    (D : LocalViewPayloadBundleData H K) (κ : ℝ) : Prop :=
  ∀ U : E → Prop,
    baseEdgeSetMass H U ≤ D.payloadSetMass U + κ

/-- Exact payload marginal matching. -/
def PayloadMarginalExact
    (D : LocalViewPayloadBundleData H K) : Prop :=
  ∀ U : E → Prop,
    D.payloadSetMass U = baseEdgeSetMass H U

lemma payloadSetMass_sat_eq_payloadAcceptance
    (D : LocalViewPayloadBundleData H K)
    (F : V → Label) :
    D.payloadSetMass (fun e => H.sat F e) =
      (letI : Fintype D.EdgeC := D.fintypeEdgeC
       ugEdgeWeightedAvg D.compressedUG
        (fun c => if H.sat F (D.payloadEdge c) then 1 else 0)) := by
  -- `payloadSetMass` takes a bare `E → Prop`, so its `ite` carries
  -- `Classical.propDecidable`, while the right-hand side now uses the real
  -- `Games.Unique.UG.satDecidable`; `congr!` bridges the subsingleton `Decidable` argument.
  unfold payloadSetMass
  congr!

omit [Fintype Label] in
lemma baseEdgeSetMass_sat_eq_val
    (H : Games.Unique.UG V Label E)
    (hHpos : 0 < (H.tot : ℝ))
    (F : V → Label) :
    baseEdgeSetMass H (fun e => H.sat F e) = H.val F := by
  unfold baseEdgeSetMass
  -- `baseEdgeSetMass` takes a bare `E → Prop`, so its `ite` carries
  -- `Classical.propDecidable`, while `ugEdgeSatIndicator` uses the real
  -- `Games.Unique.UG.satDecidable`; `congr!` bridges the subsingleton `Decidable` argument.
  refine Eq.trans (by unfold ugEdgeSatIndicator; congr!)
    (ugEdgeWeightedAvg_satIndicator_eq_val H F hHpos)

theorem payloadSamplerDomination_of_marginalDomination
    (D : LocalViewPayloadBundleData H K)
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginal : D.PayloadMarginalDomination σ) :
    D.PayloadSamplerDomination σ := by
  intro F
  have h := hmarginal (fun e => H.sat F e)
  rw [D.payloadSetMass_sat_eq_payloadAcceptance F] at h
  rw [baseEdgeSetMass_sat_eq_val H hHpos F] at h
  exact h

theorem payloadSamplerCompleteness_of_marginalCompleteness
    (D : LocalViewPayloadBundleData H K)
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginal : D.PayloadMarginalCompleteness κ) :
    D.PayloadSamplerCompleteness κ := by
  intro F
  have h := hmarginal (fun e => H.sat F e)
  rw [D.payloadSetMass_sat_eq_payloadAcceptance F] at h
  rw [baseEdgeSetMass_sat_eq_val H hHpos F] at h
  exact h

theorem payloadSamplerDomination_zero_of_marginalExact
    (D : LocalViewPayloadBundleData H K)
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginal : D.PayloadMarginalExact) :
    D.PayloadSamplerDomination 0 := by
  refine D.payloadSamplerDomination_of_marginalDomination hHpos ?_
  intro U
  rw [hmarginal U]
  simp

theorem payloadSamplerCompleteness_zero_of_marginalExact
    (D : LocalViewPayloadBundleData H K)
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginal : D.PayloadMarginalExact) :
    D.PayloadSamplerCompleteness 0 := by
  refine D.payloadSamplerCompleteness_of_marginalCompleteness hHpos ?_
  intro U
  rw [hmarginal U]
  simp

/--
Final local-view route where sampler hypotheses are supplied as payload marginal comparisons.
-/
def toCompressedOutput_of_baseGap_and_localEndpointAgreement_with_marginalSampler
    [Nonempty Label]
    (D : LocalViewPayloadBundleData H K)
    (σ κ : ℝ)
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginalSound : D.PayloadMarginalDomination σ)
    (hmarginalComplete : D.PayloadMarginalCompleteness κ)
    (hcons : D.NonpayloadAlwaysSat)
    {p : Prop}
    (hone : D.OneStepLocalEndpointAgreement α β)
    (hβ : 0 < β)
    (hcompleteBudget : ε₀ + κ ≤ ε)
    (hsoundBudget :
      α + ((Nat.ceil (1 / β) + 1 : ℕ) : ℝ) * (σ + δ₀) ≤ δ)
    (hbaseComplete : p → ∃ F : V → Label, 1 - ε₀ < H.val F)
    (hbaseSound : ¬ p → ∀ F : V → Label, H.val F ≤ δ₀) :
    LongCodeCompressedUGGapOutput p ε δ :=
  let hsampler : D.PayloadSamplerDomination σ :=
    D.payloadSamplerDomination_of_marginalDomination hHpos hmarginalSound
  D.toCompressedOutput_of_baseGap_and_localEndpointAgreement_with_honestCompleteness
    σ κ hsampler hcons
    (D.payloadSamplerCompleteness_of_marginalCompleteness hHpos hmarginalComplete)
    hone hβ hcompleteBudget hsoundBudget hbaseComplete hbaseSound

end LocalViewPayloadBundleData

end

end UniqueGames.ConstantRegime
