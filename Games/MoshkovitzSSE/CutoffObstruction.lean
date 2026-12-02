import Games.MoshkovitzSSE.TakeItOrLeaveIt

/-!
# Why the published take-it-or-leave-it completeness bound does not follow

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn. The results
here are part of entry E14 of the component's `Games/MoshkovitzSSE/ERRATA.md`.

The proof of take-it-or-leave-it completeness (Lemma 3.1) appears to need only an explicit
derandomization of the shared cutoff. That derandomization is
`Games.MoshkovitzSSE.exists_cutoff_ball_disagreement_le`. This file shows that the derandomization
is not what is missing: two independent obstructions block the published conclusion

`Pr[1_A(X) ≠ 1_A(Y)] = O(γ·δ)`,  `γ = Pr[X ∈ A] = 2^{−Θ(l)}`.

The results in this file show that the *published derivation* does not establish this bound, and
give the quantitative reason to expect the bound itself to fail.  The refutation of the bound for
the manuscript's strategy is proved in other modules, as follows.

**Analytic input.**  `NoisyCube.stab_le_meas_rpow` (module `Games.MoshkovitzSSE.NoisyCube.SSE`)
proves the hypercontractive small-set expansion bound `Stab_{1−δ}(A) ≤ μ(A)^{1+δ/4}` for the
`(1−δ)`-noisy hypercube, and `NoisyCube.paper_parameters_refute_published_bound` (module
`Games.MoshkovitzSSE.NoisyCube.Boundary`) derives from it that, on the label graph of the
take-it-or-leave-it construction and at the manuscript's own parameters
(`l = ⌈10 log₂(1/δ)/δ⌉`, `γ ≤ 2^{−0.9 l}`), the relative boundary of any measure-`γ` set is at
least `2(1−δ)·γ`, so no absolute constant `C` makes `Pr[1_A(X) ≠ 1_A(Y)] ≤ C·δ·γ` true.

These are label-graph bounds. `Games.MoshkovitzSSE.GameCubeBridge` identifies the game's
disagreement event for label-pullback strategies with the label-graph event, and
`manuscript_strategy_completeness_false` (module `Games.MoshkovitzSSE.BallVolume`) uses this to
refute the claimed bound for the manuscript's strategy. The bare existential over all strategies
is not refuted.

**Shared random cutoff.** For the manuscript's shared random `α ∈ [0.001, 0.01]`, the module
`Games.MoshkovitzSSE.RandomCutoff` supplies the averaging lemmas (`exists_le_of_weighted_le`,
`weighted_mul_lt_of_forall`) and, on the label graph, the randomized refutation:
`NoisyCube.random_cutoff_refutes_published_bound` and
`NoisyCube.paper_parameters_refute_published_bound_random`. These hold for an arbitrary
cutoff-indexed family of taken sets under an arbitrary cutoff law, so the bound fails on the label
graph for every shared random cutoff. The game-level result for the manuscript's randomized cutoff
strategy is `manuscript_strategy_random_cutoff_completeness_false`.

## Obstruction 1: the factor `1/(b − a)` is not available

The manuscript bounds the disagreement probability, *conditioned on one prover accepting*, by

`|Diff₁ − Diff₂| / (0.01 − 0.001)l ≤ 3δl / 0.009l = O(δ)`,

i.e. it divides the distance discrepancy by the *length of the cutoff window*.  That is the
probability that a *uniform* cutoff separates the two distances, but the conditioning on
acceptance re-weights the cutoff, since a larger cutoff accepts exponentially more often.  What
averaging gives (`exists_cutoff_ball_disagreement_le`) is a denominator equal to the
*window sum* `W = ∑_{s} Pr[take at s]` of take probabilities, and `W ≥ (b − a)·Pr[take at t]`
holds only when the take probabilities are roughly flat across the window.

`window_average_gain_fails` shows the gain can be exactly `1` rather than `b − a`, for a window
of any length and distances differing by exactly one.  In the intended application the take
probabilities are Hamming-ball volumes `∑_{j ≤ t} C(l,j)/2^l` at radii `t ≈ αl` with
`α ≤ 0.01`; consecutive terms grow by a factor `(l − t)/t ≥ 99`, so `W` is within a constant
factor of its largest term and the averaging gain is `O(1)`, not `Ω(l)`.

Consequently the derandomized bound carries the constant `E[|Diff₁ − Diff₂|]/W ≈ Θ(δ·l)`, which
at `l = Θ(log(1/δ)/δ)` is `Θ(log(1/δ)) ≫ 2`, while `sepProb_le_takeProb_add` shows that the
constant `2` holds trivially.  So the averaging argument, correctly executed, gives nothing at the
paper's parameters.

## Obstruction 2: the systematic drift

`|Diff₁ − Diff₂| ≤ 3δl` (a Chernoff bound, correct) compares the discrepancy to the window
length.  The relevant comparison is instead to the scale on which the ball volume changes by a
constant factor, which is one step, because the binomial tail below `αl` is geometric with
ratio `(l − t)/t ≥ 99`.

Moreover, the discrepancy is not centred.  Conditioned on `Diff₁ ≤ t ≈ αl ≪ l/2`, essentially all
coordinates agree with the fixed labeling, so each of the `≈ δl` noisy coordinates *raises*
`Diff₂`: the drift `Diff₂ − Diff₁` is `≈ δl/2 = Θ(log(1/δ))`, positive and much larger than one.

`sepProb_ge_of_drift` and `sepProb_ge_of_drift_ae` turn a drift of size `k` into a *lower*
bound on the disagreement: it is at least `Pr[d₁ ≤ t] − Pr[d₁ ≤ t − k]`.  With ball volumes and
`k = Θ(log(1/δ))` the subtracted term is smaller by a factor `99^{−k} = δ^{Θ(1)}`, so the
disagreement is at least `(1 − δ^{Θ(1)})·γ`, the *opposite* of `O(δ·γ)`.

This is consistent with the paper's own soundness input: the label graph is the `(1−δ)`-noisy
hypercube on `l` bits, whose `2/(2−δ)`-hypercontractivity (the exponent used in the "uniform
number of labels" lemma) bounds the conditional agreement of *any* set of measure `γ` by
`γ^{δ/(2−δ)}`, which at `γ = 2^{−Θ(l)}`, `l = Θ(log(1/δ)/δ)` is `δ^{Θ(1)}`, not `1 − O(δ)`.

That step is formalized both in the slightly lossy form `Stab_{1−δ}(A) ≤ μ(A)^{1+δ/4}`
(`NoisyCube.stab_le_meas_rpow`, which is all the argument needs and is what the game-level
refutation uses) and in the sharp form `Stab_{1−δ}(A) ≤ μ(A)^{2/(2−δ)}` invoked by the manuscript
itself (`NoisyCube.stab_le_meas_rpow_sharp`, module `Games.MoshkovitzSSE.NoisyCube.Sharp`). Its
consequence is `NoisyCube.disagree_ge_of_small`.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-! ## Separation implies that one side takes -/

/-- If the two sides decide differently, then at least one of them takes.  In particular the
disagreement probability never exceeds the sum of the two take probabilities, so any bound of
the form `sep(t) ≤ C · take(t)` with `C ≥ 2` holds trivially when the two take probabilities
agree. -/
theorem sepProb_le_takeProb_add (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (t : ℕ) :
    sepProb μ d₁ d₂ t ≤ takeProb μ d₁ t + takeProb μ d₂ t := by
  classical
  refine le_trans (μ.prob_mono (E := fun ω => ¬ ((d₁ ω ≤ t) ↔ (d₂ ω ≤ t)))
    (F := fun ω => d₁ ω ≤ t ∨ d₂ ω ≤ t) ?_) ?_
  · intro ω hω
    by_cases h : d₁ ω ≤ t
    · exact Or.inl h
    · right
      by_contra h2
      exact hω (by constructor <;> intro hx <;> [exact absurd hx h; exact absurd hx h2])
  · exact prob_or_le μ _ _

/-! ## Obstruction 1: the window-average gain can be trivial -/

/-- The point law on `Unit`. -/
def pointLaw : FDist Unit where
  p := fun _ => 1
  mass_one := by simp

@[simp]
theorem pointLaw_prob (E : Unit → Prop) [DecidablePred E] :
    pointLaw.prob E = if E () then 1 else 0 := by
  classical
  by_cases h : E () <;> simp [prob_eq_sum, pointLaw, h]

/-- **The averaging gain of `1/(b − a)` is not available.**

For a cutoff window `[0, K)` of any length `K > 0` there are two distances differing by exactly
`1` everywhere for which the threshold strategy disagrees with probability equal to its take
probability, at every cutoff in the window (and the window sum of take probabilities is positive).
The manuscript's step "the probability that the threshold fell between `Diff₁` and `Diff₂` is at
most `|Diff₁ − Diff₂|/(window length)`" is therefore invalid: here it would give `1/K`, while the
truth is `1`.

The mechanism is the one operating in the intended application: all of the take probability sits
at the *top* of the window, so conditioning on acceptance pins the cutoff there instead of
spreading it uniformly. -/
theorem window_average_gain_fails (K : ℕ) (hK : 0 < K) :
    ∃ d₁ d₂ : Unit → ℕ,
      (∀ u, Nat.dist (d₁ u) (d₂ u) = 1) ∧
      (∀ t ∈ Finset.Ico 0 K, sepProb pointLaw d₁ d₂ t = takeProb pointLaw d₁ t) ∧
      0 < ∑ s ∈ Finset.Ico 0 K, takeProb pointLaw d₁ s := by
  classical
  refine ⟨fun _ => K - 1, fun _ => K, ?_, ?_, ?_⟩
  · intro _
    show Nat.dist (K - 1) K = 1
    unfold Nat.dist
    omega
  · intro t ht
    rw [Finset.mem_Ico] at ht
    unfold sepProb takeProb
    rw [pointLaw_prob, pointLaw_prob]
    have hiff : (¬ ((K - 1 ≤ t) ↔ (K ≤ t))) ↔ (K - 1 ≤ t) := by omega
    simp only [hiff]
  · have hmem : K - 1 ∈ Finset.Ico 0 K := by
      rw [Finset.mem_Ico]; omega
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (f := fun s => takeProb pointLaw (fun _ : Unit => K - 1) s)
        (fun s _ => takeProb_nonneg _ _ s) hmem)
    unfold takeProb
    rw [pointLaw_prob]
    simp

/-! ## Obstruction 2: a systematic drift forces large disagreement -/

/-- If the second distance always exceeds the first by at least `k`, the second side takes only
when the first side is inside the *smaller* ball of radius `t − k`. -/
theorem takeProb_le_of_drift (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (k t : ℕ)
    (h : ∀ ω, d₁ ω + k ≤ d₂ ω) :
    takeProb μ d₂ t ≤ takeProb μ d₁ (t - k) := by
  classical
  refine μ.prob_mono ?_
  intro ω hω
  have := h ω
  omega

/-- The same, allowing the drift to fail on an event of probability at most `η`. -/
theorem takeProb_le_of_drift_ae (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (k t : ℕ) {η : ℝ}
    (h : μ.prob (fun ω => ¬ (d₁ ω + k ≤ d₂ ω)) ≤ η) :
    takeProb μ d₂ t ≤ takeProb μ d₁ (t - k) + η := by
  classical
  have hsub : takeProb μ d₂ t
      ≤ μ.prob (fun ω => d₁ ω ≤ t - k ∨ ¬ (d₁ ω + k ≤ d₂ ω)) := by
    refine μ.prob_mono ?_
    intro ω hω
    by_cases hd : d₁ ω + k ≤ d₂ ω
    · left; omega
    · right; exact hd
  refine le_trans hsub ?_
  refine le_trans (prob_or_le μ _ _) ?_
  unfold takeProb
  gcongr

/-- **A systematic drift forces the disagreement to be comparable to the take probability.**

If the noisy distance exceeds the clean distance by at least `k` (outside an event of
probability `η`), then at every cutoff `t`

`Pr[disagree at t] ≥ Pr[d₁ ≤ t] − Pr[d₁ ≤ t − k] − η`.

In the take-it-or-leave-it construction `k ≈ δl/2 = Θ(log(1/δ))` and the take probabilities are
Hamming-ball volumes whose consecutive ratio is at least `99`, so `Pr[d₁ ≤ t − k]` is smaller
than `Pr[d₁ ≤ t]` by a factor `δ^{Θ(1)}`: the disagreement is `(1 − o(1))·γ`, not `O(δ·γ)`. -/
theorem sepProb_ge_of_drift_ae (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (k t : ℕ) {η : ℝ}
    (h : μ.prob (fun ω => ¬ (d₁ ω + k ≤ d₂ ω)) ≤ η) :
    takeProb μ d₁ t - takeProb μ d₁ (t - k) - η ≤ sepProb μ d₁ d₂ t := by
  classical
  have hsplit : takeProb μ d₁ t ≤ takeProb μ d₂ t + sepProb μ d₁ d₂ t := by
    have hmono : takeProb μ d₁ t
        ≤ μ.prob (fun ω => d₂ ω ≤ t ∨ ¬ ((d₁ ω ≤ t) ↔ (d₂ ω ≤ t))) := by
      refine μ.prob_mono ?_
      intro ω hω
      by_cases hd : d₂ ω ≤ t
      · exact Or.inl hd
      · right
        intro hiff
        exact hd (hiff.mp hω)
    exact le_trans hmono (prob_or_le μ _ _)
  have hdrift := takeProb_le_of_drift_ae μ d₁ d₂ k t h
  linarith

/-- The pointwise-drift special case. -/
theorem sepProb_ge_of_drift (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (k t : ℕ)
    (h : ∀ ω, d₁ ω + k ≤ d₂ ω) :
    takeProb μ d₁ t - takeProb μ d₁ (t - k) ≤ sepProb μ d₁ d₂ t := by
  classical
  have h0 : μ.prob (fun ω => ¬ (d₁ ω + k ≤ d₂ ω)) ≤ 0 := by
    have : μ.prob (fun ω => ¬ (d₁ ω + k ≤ d₂ ω)) = 0 := by
      rw [prob_eq_sum]
      refine Finset.sum_eq_zero ?_
      intro ω _
      simp [h ω]
    exact le_of_eq this
  have := sepProb_ge_of_drift_ae μ d₁ d₂ k t h0
  linarith

/-- **Relative disagreement from a drift.**  A drift of `k` together with a ball-volume ratio
`Pr[d₁ ≤ t − k] ≤ ρ · Pr[d₁ ≤ t]` forces relative disagreement at least `1 − ρ`.  With the
construction's `ρ = δ^{Θ(1)}` this contradicts the published `O(δ)`. -/
theorem relative_disagreement_ge_of_drift (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (k t : ℕ) {ρ : ℝ}
    (hdrift : ∀ ω, d₁ ω + k ≤ d₂ ω)
    (hratio : takeProb μ d₁ (t - k) ≤ ρ * takeProb μ d₁ t) :
    (1 - ρ) * takeProb μ d₁ t ≤ sepProb μ d₁ d₂ t := by
  have h := sepProb_ge_of_drift μ d₁ d₂ k t hdrift
  nlinarith [h, hratio]

end

end Games.MoshkovitzSSE
