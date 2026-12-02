import Games.MoshkovitzSSE.RareEventConditioning

/-!
# Withdrawn claims, recorded in prose and never asserted

Moshkovitz, *Strong Parallel Repetition for Unique Games on Small Set Expanders*
(arXiv:2103.08743 / ECCC TR21-042), has been withdrawn by its author.

This file exists so that the withdrawn claims are *visible* rather than silently absent, and so
that they are clearly separated from the formalized parts. It declares nothing (see the closing
section for why). The component's `ERRATA.md` (entry E102) records the failing step in detail.

## The bug, in one paragraph

A Raz-style coordinate-simulation argument gives an *additive* total-variation estimate
`d_TV(P, Q) ≤ τ` between a typical conditioned coordinate `P` and the original question
distribution `Q`.  The fortification argument then needs the *conditional* laws given a "the
distinguished coordinate was taken" event `A` to remain close.  By
`Games.MoshkovitzSSE.tv_cond_le` (and that bound is tight) this requires `τ = o(Q(A))`.  In the
construction `Q(A) ≈ γ = 2^{-Θ(l)} = δ^{Θ(1/δ)}`, while the available estimate is only
`τ = O(δ)`.  Since `γ ≪ δ`, the additive error swamps the event entirely.  The gap is
exponential in `1/δ`; no choice of constants repairs it.

## What a repair would need

Either total-variation control at the rare-event scale, `d_TV(P, Q) ≤ O(γΔ)`, or a
likelihood-ratio (`L²`) estimate `‖dP/dQ − 1‖_{L²(Q)} ≤ η` with `η = O(Δ√γ)`; ordinary
coordinate total variation is not enough.  Concretely, one of: a sampler with multiplicative
control on the distinguished coordinate; a structural theorem restricting which sparse "taken"
events arise from valid shuffled-game strategies; a verifier making the local event have
constant rather than `γ`-scale probability; or a decoding that avoids conditioning altogether.
-/

/-!
## Why there are no declarations in this file

Writing `theorem multipleRoundsFortifiedSoundness : … := sorry` would assert a statement the
author's own retraction says is unsupported, and a `sorry`-backed declaration is still a
declaration other files can use.  Recording the withdrawn claims in prose keeps them
visible without putting a single unsupported name into the environment.

The withdrawn claims:

* the multiple-rounds fortification soundness lemma, Lemma 3.9 (this is where the bug is);
* the final multiple-rounds soundness theorem, which invokes it;
* both fortification theorems, Theorems 1.17 and 1.18, whose soundness is stated as following
  from it;
* both main gap-amplification theorems, Theorems 1.13 and 1.14, which depend on those.

The shuffling *fortified soundness* half (Lemma 3.7) also falls here; the shuffling *size
estimate* and *completeness* halves do not, and the size estimate is formalized in the module
`Games.MoshkovitzSSE.Shuffling`.
-/
