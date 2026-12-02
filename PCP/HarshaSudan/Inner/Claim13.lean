import PCP.HarshaSudan.Inner.AppendixDReduction

/-!
# Harsha–Sudan §4: Claim 13, the soundness of the inner verifier

This file proves Claim 13 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

> **Claim 13.**  For every `ε > 0` there exists a `δ > 0` such that if
> `V_inner^{A₁,…,A_p,B}` accepts with probability at least `1/2 + ε`, then there exist
> `a₁,…,a_p ∈ 𝒜` with `C(a₁,…,a_p) = -1` and `|Â_{i,{aᵢ}}| ≥ δ` for every `i`.

The paper leaves `δ` existentially quantified in the statement, but its own proof
produces the explicit value `δ = 2ε` — "Thus choosing `δ = 2ε`, we have that
the acceptance probability of `V_inner` is less than `1/2 + ε`" — and that explicit value is what
the composition step in §4 uses ("where `δ` is from Claim 13 above", entering
the outer soundness `ε · δ^{2p}`).  So `claim13` below states the explicit `δ = 2ε` form, which is
strictly stronger than the paper's `∃ δ > 0` and is what Lemma 6 needs.

## Proof structure

By contradiction.  Negating the conclusion gives exactly the paper's restated assumption: "for
every `β ⊆ ℬ` with `|β| = 1` there exists an `i` such that `|Â_{i,π_i(β)}| < δ`".  That
assumption gives

1. `acceptanceProb_le_fourierBound` — the Fourier bound (4), then
2. `fourierBound_le_half_add_half_delta` — Appendix D,

yielding `acceptanceProb O ≤ 1/2 + δ/2`, which at `δ = 2ε` contradicts `1/2 + ε ≤ acceptanceProb`.

Two points of care.

* **Strictness.**  Both steps above are non-strict, so `δ = 2ε` alone would only give
  `acceptanceProb ≤ 1/2 + ε`, which does *not* contradict `1/2 + ε ≤ acceptanceProb`.  The paper's
  own wording is strict ("*less than* `1/2 + ε`"), and the strictness comes from the
  negated hypothesis, whose per-`x` bounds are strict.  `exists_uniform_small_threshold` turns
  those pointwise strict bounds into a single uniform threshold `δ' < 2ε` by taking the maximum
  over the finite set `ℬ` and moving halfway to `2ε`.
* **The degenerate case `ℬ = ∅`.**  If `SatSet C` were empty the conclusion `∃ x : SatSet C, …`
  would be unprovable, and the maximum above would not exist.  It is `hB` that rules this out:
  a folded table on an empty index type cannot exist (`false_of_folded_isEmpty`), because
  `PCP.BoolCube.neg` is the identity there and folding would force `T x ≠ T x`.

## Where the ingredients are

Bound (4) itself is `PCP.HarshaSudan.Inner.acceptanceProb_le_fourierBound`
(module `PCP.HarshaSudan.Inner.FourierBound`); the paper gives no derivation for it ("can be shown
by standard Fourier analysis techniques to be at most").  Appendix D's reduction is in the module
`PCP.HarshaSudan.Inner.AppendixDReduction`, the real-analysis endpoint in
`PCP.HarshaSudan.Inner.AppendixDPolynomial`, and the Fourier coefficients and weights in
`PCP.HarshaSudan.Inner.Fourier`.
-/

namespace PCP.HarshaSudan
section
namespace Inner

open PCP.HarshaSudan Boolean.CubeFourier

open scoped BigOperators

noncomputable section

section Claim13

variable {p : ℕ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {C : (Fin p → 𝒜) → Bool}

/-- Uniformize the negated Claim 13 hypothesis.

The negation supplies, for each `x ∈ ℬ`, *some* index `i` with `|Â_{i,{π_i(x)}}| < δ`, strictly.
Since `ℬ` is finite and nonempty, those strict bounds admit a single threshold `δ' < δ` that works
uniformly: take the maximum of the chosen coefficients and move halfway to `δ`.  This is what
makes the paper's conclusion "less than `1/2 + ε`" strict. -/
theorem exists_uniform_small_threshold [Nonempty (SatSet C)] (O : Oracles C) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ x : SatSet C, ∃ i : Fin p, |Acoef O i {proj C i x}| < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧ ∀ x : SatSet C, ∃ i : Fin p, |Acoef O i {proj C i x}| < δ' := by
  classical
  choose ι hι using hsmall
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x : SatSet C => |Acoef O (ι x) {proj C (ι x) x}|)
  have hmax : ∀ x : SatSet C,
      |Acoef O (ι x) {proj C (ι x) x}| ≤ |Acoef O (ι x₀) {proj C (ι x₀) x₀}| := hx₀
  have hM0 : (0 : ℝ) ≤ |Acoef O (ι x₀) {proj C (ι x₀) x₀}| := abs_nonneg _
  have hMlt : |Acoef O (ι x₀) {proj C (ι x₀) x₀}| < δ := hι x₀
  refine ⟨(|Acoef O (ι x₀) {proj C (ι x₀) x₀}| + δ) / 2, by linarith, by linarith, fun x => ?_⟩
  exact ⟨ι x, lt_of_le_of_lt (hmax x) (by linarith)⟩

/-- **Claim 13** (§4): if `B` is folded and the inner verifier accepts with probability at least
`1/2 + ε` (`ε > 0`), then some satisfying assignment `x ∈ ℬ` has all `p` of its singleton Fourier
coefficients `|Â_{i,{xᵢ}}|` at least `2ε`.

The paper states this as "there exists a `δ > 0`", but its proof produces
`δ = 2ε`, which is what the composition step in §4 uses ("where `δ` is
from Claim 13"); the explicit form stated here is stronger and is what Lemma 6 needs. -/
theorem claim13 (O : Oracles C)
    (hB : PCP.BoolCube.Folded O.B)
    (ε : ℝ) (hε : 0 < ε) (hacc : 1 / 2 + ε ≤ acceptanceProb O) :
    ∃ x : SatSet C, ∀ i : Fin p, 2 * ε ≤ |Acoef O i {proj C i x}| := by
  classical
  -- `ℬ = ∅` is impossible: a folded table on an empty index type cannot exist.
  rcases isEmpty_or_nonempty (SatSet C) with _ | _
  · exact absurd hB (fun h => false_of_folded_isEmpty h)
  by_contra hcon
  -- The paper's restated assumption.
  push Not at hcon
  obtain ⟨δ, hδpos, hδlt, hsmall⟩ :=
    exists_uniform_small_threshold O (by linarith : (0 : ℝ) < 2 * ε) hcon
  have hb := fourierBound_le_half_add_half_delta O δ hδpos hB hsmall
  have hacc' := (acceptanceProb_le_fourierBound O).trans hb
  linarith

end Claim13

end

end Inner
end
end PCP.HarshaSudan
