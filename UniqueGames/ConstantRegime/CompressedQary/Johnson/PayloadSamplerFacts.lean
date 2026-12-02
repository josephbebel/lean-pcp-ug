import UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadSampler
import UniqueGames.ConstantRegime.CompressedQary.LocalView.Completeness
import UniqueGames.ConstantRegime.CompressedQary.LocalView.ContextSampler

/-!
# UniqueGames.ConstantRegime.CompressedQary.Johnson.PayloadSamplerFacts

Basic facts about the concrete Johnson-swap payload sampler.

The nonpayload coordinates are zero-weight identity loops in the augmented base game, so every
honest global labeling satisfies them automatically.  The context-wise soundness theorem is also
specialized to the Johnson context-rounding map.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace JohnsonPayloadSampler

variable {X Label E : Type}
variable {H : Games.Unique.UG X Label E} {K : ℕ}
variable [Fintype X] [Fintype Label] [Fintype E] [DecidableEq Label]

/-- All nonpayload coordinates in the Johnson sampler are identity loops. -/
theorem nonpayloadAlwaysSat
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (w : JohnsonPayloadEdge H K → NNReal)
    (hweight : 0 < ((∑ c : JohnsonPayloadEdge H K, w c) : ℝ)) :
    (data πEquiv hπ w hweight).NonpayloadAlwaysSat := by
  intro F c i hi
  dsimp [LocalViewPayloadBundleData.NonpayloadAlwaysSat, data]
  rw [baseEdge_nonpayload c hi]
  exact Games.Unique.UG.withZeroIdentityLoops_loop_sat H F (c.left.point i)

/--
Concrete Johnson context-wise soundness from a contextual payload domination hypothesis.

This is the sampler-specific endpoint of the currently proved Route B context layer: once a
weighted Johnson sampler proves contextual domination, base-game soundness transfers directly to
the compressed local-view game.
-/
theorem compressedUG_soundness_of_contextualPayloadDomination
    [Inhabited Label]
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (w : JohnsonPayloadEdge H K → NNReal)
    (hweight : 0 < ((∑ c : JohnsonPayloadEdge H K, w c) : ℝ))
    {σ δ₀ : ℝ}
    (hdom :
      (data πEquiv hπ w hweight).ContextualPayloadDomination
        context
        (fun ℓ C => JohnsonPayloadContext.round ℓ C)
        σ)
    (hbase : ∀ F : X → Label, H.val F ≤ δ₀)
    (ℓ : JohnsonPatch X K → TableLabel Label K) :
    (data πEquiv hπ w hweight).compressedUG.val ℓ ≤ δ₀ + σ := by
  have hsound :
      (data πEquiv hπ w hweight).ContextRoundingPayloadSound
        context
        (fun ℓ C => JohnsonPayloadContext.round ℓ C) :=
    contextRoundingPayloadSound πEquiv hπ w hweight
  have hbase_aug :
      ∀ F : X → Label, H.withZeroIdentityLoops.val F ≤ δ₀ := by
    intro F
    simpa using hbase F
  let : Fintype (JohnsonPayloadContext X K) := inferInstance
  let : DecidableEq (JohnsonPayloadContext X K) := Classical.decEq _
  exact
    (data πEquiv hπ w hweight).compressedUG_soundness_of_contextualPayloadDomination
      context
      (fun ℓ C => JohnsonPayloadContext.round ℓ C)
      hsound
      hdom
      hbase_aug
      ℓ

/--
Concrete Johnson context-wise soundness from a set-level contextual marginal bound.

This is the form expected from a concrete weighted sampler or endpoint-atom estimate.
-/
theorem compressedUG_soundness_of_contextualPayloadMarginalDomination
    [Inhabited Label]
    (πEquiv : E → Equiv.Perm Label)
    (hπ : ∀ e x, πEquiv e x = H.π e x)
    (w : JohnsonPayloadEdge H K → NNReal)
    (hweight : 0 < ((∑ c : JohnsonPayloadEdge H K, w c) : ℝ))
    {σ δ₀ : ℝ}
    (hHpos : 0 < (H.tot : ℝ))
    (hmarginal :
      (data πEquiv hπ w hweight).ContextualPayloadMarginalDomination
        context
        σ)
    (hbase : ∀ F : X → Label, H.val F ≤ δ₀)
    (ℓ : JohnsonPatch X K → TableLabel Label K) :
    (data πEquiv hπ w hweight).compressedUG.val ℓ ≤ δ₀ + σ := by
  have hHpos_aug : 0 < (H.withZeroIdentityLoops.tot : ℝ) := by
    simpa using hHpos
  have hdom :
      (data πEquiv hπ w hweight).ContextualPayloadDomination
        context
        (fun ℓ C => JohnsonPayloadContext.round ℓ C)
        σ :=
    (data πEquiv hπ w hweight).contextualPayloadDomination_of_contextualPayloadMarginalDomination
      context
      (fun ℓ C => JohnsonPayloadContext.round ℓ C)
      hHpos_aug
      hmarginal
  exact
    compressedUG_soundness_of_contextualPayloadDomination
      πEquiv hπ w hweight hdom hbase ℓ

end JohnsonPayloadSampler

end

end UniqueGames.ConstantRegime
