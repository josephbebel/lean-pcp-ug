import Probability.Events.SpanningTupleCount
import Probability.Events.TotalProbability
import Probability.Events.QuotientPushforward
import UniqueGames.ConstantRegime.DHKBridge.Sampler.LocalConsistencyDefs
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Case1
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Case2

/-!
# Supported-subspace local-consistency lemma (note §4)

This file assembles the local-consistency estimate of
`UniqueGames/ConstantRegime/docs/notes/supported_subspace_bad_event_theorem_proof.md` §4 for the supported sampler
`S = T ⊔ span{X₁,X₂,X₃}` (with `X₁,X₂,X₃` uniform in a finite `F`-vector space `H`):

`Pr[ d_S ≠ 0 on S  ∧  d_S(X₁) = 0 ] ≤ 1/|F|`,

where `d` is a family of functionals depending only on the subspace.  This is the `1/q`
`hLocal` input consumed by `UniqueGames.ConstantRegime.SupportedBadEvent.badEvent_le_three_delta`.

The total-probability reduction (over the value of `S`, via
`eventProb_le_of_fiberwise`) is here; the per-subspace bound is split into

* **Case 1** (`Case1.lean`, `supportedLocalConsistency_perSubspace_caseT`): `d_U` nonzero on `T` ⇒
  conditioned on `S = U` the `T`-component of `X₁` is uniform and `d_U` is a nonconstant affine
  functional on its coset, giving `1/q` via `DHK.affineFunctionalOnCoset_eventProb_of_linear_ne_zero`;
* **Case 2** (`Case2.lean`, `supportedLocalConsistency_perSubspace_caseQuot`): `d_U` vanishes on `T`,
  descends to a nonzero `d̄ : H⧸T → F`; conditioning `S = U` makes `(mkQ Xᵢ)` a uniform spanning
  tuple of `U⧸T`, and the bound is `condSpan_eventProb` over `U⧸T` (through `eventProb_comp_mkQ`).

If the functional vanishes on the sampled subspace, the bad event is empty.
-/

namespace UniqueGames.ConstantRegime
namespace SamplerGeometry
open Probability.SamplerGeometry

open scoped Classical

noncomputable section

variable {F H : Type*} [Field F] [Fintype F] [AddCommGroup H] [Module F H] [Fintype H]

/-- Submodules of a finite vector space form a finite type (image of the injective coercion to
sets), so we may total-probability-decompose by the value of the sampled subspace. -/
local instance instFintypeSubmodule : Fintype (Submodule F H) :=
  Fintype.ofInjective (fun W : Submodule F H => (W : Set H)) SetLike.coe_injective

/-- The local-consistency bad event: `d_S` is nonzero on `S` yet vanishes at the consistency point
`X₁`. -/
def localBadEvent (T : Submodule F H) (dfam : Submodule F H → (H →ₗ[F] F))
    (x : H × H × H) : Prop :=
  (∃ s ∈ suppSubspace T x, dfam (suppSubspace T x) s ≠ 0) ∧ dfam (suppSubspace T x) x.1 = 0

/--
**Per-subspace conditional bound (note §4).**  Reduces to the two case lemmas above plus the trivial
case where `dfam U` is identically zero on `U` (then the bad event is empty). -/
theorem supportedLocalConsistency_perSubspace
    (T : Submodule F H) (dfam : Submodule F H → (H →ₗ[F] F)) (U : Submodule F H) :
    Probability.eventProb (fun x : H × H × H => localBadEvent T dfam x ∧ suppSubspace T x = U)
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun x : H × H × H => suppSubspace T x = U) := by
  by_cases hUne : ∃ s ∈ U, dfam U s ≠ 0
  · -- Reduce the bad event to the consistency event `dfam U X₁ = 0`.
    have hev : (fun x : H × H × H => localBadEvent T dfam x ∧ suppSubspace T x = U)
        = (fun x : H × H × H => dfam U x.1 = 0 ∧ suppSubspace T x = U) := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨_, hdf⟩, hS⟩
        rw [hS] at hdf
        exact ⟨hdf, hS⟩
      · rintro ⟨hdf, hS⟩
        refine ⟨⟨?_, ?_⟩, hS⟩
        · rw [hS]; exact hUne
        · rw [hS]; exact hdf
    rw [hev]
    by_cases hT : ∃ t ∈ T, dfam U t ≠ 0
    · exact supportedLocalConsistency_perSubspace_caseT T dfam U hT
    · push Not at hT
      exact supportedLocalConsistency_perSubspace_caseQuot T dfam U hT hUne
  · -- `dfam U` zero on `U`: the bad event is empty.
    refine le_trans (le_trans (Probability.eventProb_mono ?_) (le_of_eq Probability.eventProb_false)) ?_
    · intro x hx
      obtain ⟨⟨⟨s, hs, hne⟩, _⟩, hS⟩ := hx
      rw [hS] at hs hne
      exact hUne ⟨s, hs, hne⟩
    · exact mul_nonneg (by positivity) (Probability.eventProb_nonneg _)

/--
**Supported-subspace local consistency (note §4).**  `Pr[ d_S ≠ 0 on S ∧ d_S(X₁) = 0 ] ≤ 1/|F|`.

The total-probability decomposition over the value of `S` is discharged here by
`eventProb_le_of_fiberwise`; the per-fiber bound is `supportedLocalConsistency_perSubspace`. -/
theorem supportedLocalConsistency
    (T : Submodule F H) (dfam : Submodule F H → (H →ₗ[F] F)) :
    Probability.eventProb (fun x : H × H × H => localBadEvent T dfam x)
      ≤ 1 / (Fintype.card F : ℝ) := by
  have hc : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by positivity
  exact eventProb_le_of_fiberwise (suppSubspace T) (localBadEvent T dfam) hc
    (supportedLocalConsistency_perSubspace T dfam)

end

end SamplerGeometry
end UniqueGames.ConstantRegime
