import UniqueGames.ConstantRegime.CompressedQary.LocalView.ContextSoundness
import UniqueGames.ConstantRegime.CompressedQary.LocalView.Sampler

/-!
# UniqueGames.ConstantRegime.CompressedQary.LocalView.ContextSampler

Set-level sampler hypotheses for the context-wise local-view route.

The context soundness theorem consumes `ContextualPayloadDomination`, which is stated for
label-dependent accepting edge sets.  For concrete samplers it is usually easier to prove a
set-level marginal statement: within each context fiber, the payload-edge distribution is dominated
by the base edge distribution, up to an additive error.  This file turns that set-level statement
into the label-dependent domination theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace LocalViewPayloadBundleData

variable {V Label E Context : Type}
variable [Fintype V] [Fintype Label] [Fintype E] [DecidableEq Label]
variable {H : Games.Unique.UG V Label E} {K : ℕ}

/--
Context-fiber payload marginal domination.

For each context `C`, the mass of sampled compressed edges in that context whose payload edge lies
in any base-edge set `U` is bounded by the context mass times the base-game mass of `U`, up to
additive error `σ`.
-/
def ContextualPayloadMarginalDomination
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (σ : ℝ) : Prop :=
  ∀ C : Context,
    ∀ U : E → Prop,
      D.compressedEdgeMass (fun c => ctx c = C ∧ U (D.payloadEdge c))
        ≤ D.contextMass ctx C * (baseEdgeSetMass H U + σ)

/--
A context-fiber payload marginal bound implies context-wise payload domination for any rounding
map.
-/
theorem contextualPayloadDomination_of_contextualPayloadMarginalDomination
    (D : LocalViewPayloadBundleData H K)
    (ctx : D.EdgeC → Context)
    (round : (D.View → TableLabel Label K) → Context → V → Label)
    {σ : ℝ}
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginal : D.ContextualPayloadMarginalDomination ctx σ) :
    D.ContextualPayloadDomination ctx round σ := by
  intro ℓ C
  have h :=
    hmarginal C (fun e => H.sat (round ℓ C) e)
  rw [baseEdgeSetMass_sat_eq_val H hHpos (round ℓ C)] at h
  exact h

end LocalViewPayloadBundleData

end

end UniqueGames.ConstantRegime
