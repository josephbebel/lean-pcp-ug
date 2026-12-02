import Games.MoshkovitzSSE.CutoffObstruction
import Games.MoshkovitzSSE.NoisyCube.Boundary

/-!
# The shared *random* cutoff: averaging over the cutoff

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.

The withdrawn manuscript's take-it-or-leave-it *completeness* claim is a statement about a
**shared random cutoff**: the two provers agree in advance on a distribution on radii (the paper
takes `α` uniform in `[0.001, 0.01]` and uses the Hamming ball of radius `α·l`), draw one radius
`α` from it, and each takes its suggestion iff the suggestion lies in the ball of radius `α`.
The asserted bound is a statement about the *joint* law of `(α, X, Y)`:

`Pr_{α,X,Y}[1_{A_α}(X) ≠ 1_{A_α}(Y)] ≤ C·δ·Pr_{α,X}[X ∈ A_α]`.

The module `Games.MoshkovitzSSE.NoisyCube.Boundary` refutes this for a *fixed* set `A`.  This
file supplies the averaging step in both directions, so that the fixed-cutoff analysis applies to
the randomized claim:

* `exists_le_of_weighted_le`: the pigeonhole: a weighted inequality is realized at some index of
  positive weight.  Hence a randomized bound *implies* a fixed-cutoff bound
  (`exists_cutoff_of_randSepProb_le`, `exists_cutoff_of_random_disagreement_le`), which is the
  direction in which a per-cutoff refutation refutes the randomized claim.
* `weighted_mul_lt_of_forall`: the converse: a bound that fails at *every* cutoff of the window
  fails for the random cutoff too (`randSepProb_gt_of_forall`,
  `random_disagreement_gt_of_forall`).

These are then combined with the noisy-hypercube small-set expansion bound to give the
random-cutoff refutation on the label graph, `NoisyCube.random_cutoff_refutes_published_bound`,
and its paper-parameter instance `NoisyCube.paper_parameters_refute_published_bound_random`: for
*any* family `A : ℕ → Finset (Ω ι)` of taken sets indexed by the cutoff and *any* distribution on
the cutoff supported on small sets, the joint disagreement probability is at least
`2(1−δ)·Pr[X ∈ A_α]`, so no absolute constant `C` makes the published bound true.

## Scope

The refutation here is not for a single set and a single cutoff, but for an arbitrary
cutoff-indexed family under an arbitrary cutoff distribution, which is the shape of the paper's
own strategy.  It is a statement about the label graph.  The game-level quantities
(`randDisagreement`, `randTakenMeasure` and the two averaging theorems for them) are defined here;
the identification of the game's "one prover takes, the other does not" event with the
label-graph disagreement event is in `Games.MoshkovitzSSE.GameCubeBridge`, and the randomized
game-level refutation is `Games.MoshkovitzSSE.manuscript_strategy_random_cutoff_completeness_false`
(module `Games.MoshkovitzSSE.BallVolume`), which uses `exists_cutoff_of_random_disagreement_le`
below.  Together: the published statement is false for the label graph and for the game, for a
fixed cutoff and for a shared random one (entry E14 of `Games/MoshkovitzSSE/ERRATA.md`).
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## Weighted averaging over a set of cutoffs

`w` is an arbitrary nonnegative weight on the cutoff window `s`; taking `w ≡ 1/(b−a)` on
`s = [a, b)` recovers the paper's uniform shared random cutoff, and every statement below is
invariant under rescaling `w`, so the unnormalized `w ≡ 1` may be used instead. -/

section Weighted

variable {s : Finset ℕ} {w f g : ℕ → ℝ}

/-- Scalars move through a weighted sum. -/
theorem mul_weighted_sum (c : ℝ) (w f : ℕ → ℝ) (s : Finset ℕ) :
    c * ∑ t ∈ s, w t * f t = ∑ t ∈ s, w t * (c * f t) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- A pointwise inequality on the window averages to a weighted inequality. -/
theorem weighted_le_of_forall (hw : ∀ t ∈ s, 0 ≤ w t) (h : ∀ t ∈ s, f t ≤ g t) :
    ∑ t ∈ s, w t * f t ≤ ∑ t ∈ s, w t * g t :=
  Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (hw t ht)

/-- **Averaging over the cutoff, lower-bound direction.**  If `K·g ≤ f` at *every* cutoff of the
window, then `K·(weighted average of g) ≤ (weighted average of f)`. -/
theorem weighted_mul_le_of_forall (K : ℝ) (hw : ∀ t ∈ s, 0 ≤ w t)
    (h : ∀ t ∈ s, K * g t ≤ f t) :
    K * ∑ t ∈ s, w t * g t ≤ ∑ t ∈ s, w t * f t := by
  rw [mul_weighted_sum]
  exact weighted_le_of_forall hw h

/-- **Averaging over the cutoff, strict lower-bound direction.**  If `K·g < f` at every cutoff of
the window and some cutoff has positive weight, then `K·(weighted sum of g) < (weighted sum of f)`:
a bound that fails at every cutoff fails for the random cutoff too. -/
theorem weighted_mul_lt_of_forall (K : ℝ) (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (h : ∀ t ∈ s, K * g t < f t) :
    K * ∑ t ∈ s, w t * g t < ∑ t ∈ s, w t * f t := by
  obtain ⟨t₀, ht₀s, ht₀⟩ := hne
  rw [mul_weighted_sum]
  refine Finset.sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left (le_of_lt (h t ht)) (hw t ht))
    ⟨t₀, ht₀s, ?_⟩
  exact mul_lt_mul_of_pos_left (h t₀ ht₀s) ht₀

/-- **The averaging pigeonhole.**  A weighted inequality over the window is realized at some
single cutoff of positive weight.  This is the step that lets a *fixed*-cutoff analysis refute a
*randomized* claim. -/
theorem exists_le_of_weighted_le (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (h : ∑ t ∈ s, w t * f t ≤ ∑ t ∈ s, w t * g t) :
    ∃ t ∈ s, 0 < w t ∧ f t ≤ g t := by
  by_contra hcon
  push Not at hcon
  have hstrict : ∀ t ∈ s, 0 < w t → g t < f t := by
    intro t ht hwt
    exact hcon t ht hwt
  obtain ⟨t₀, ht₀s, ht₀⟩ := hne
  have hlt : ∑ t ∈ s, w t * g t < ∑ t ∈ s, w t * f t := by
    refine Finset.sum_lt_sum (fun t ht => ?_) ⟨t₀, ht₀s, ?_⟩
    · rcases lt_or_eq_of_le (hw t ht) with hpos | hzero
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hstrict t ht hpos)) (hw t ht)
      · rw [← hzero]; simp
    · exact mul_lt_mul_of_pos_left (hstrict t₀ ht₀s ht₀) ht₀
  linarith

end Weighted

/-! ## The random cutoff at the level of a threshold strategy -/

variable {Ω : Type*} [Fintype Ω]

/-- `Pr_{α,X}[X takes at cutoff α]` for a shared random cutoff `α ∼ w` supported on `s`. -/
def randTakeProb (μ : FDist Ω) (d : Ω → ℕ) (w : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s, w t * takeProb μ d t

/-- `Pr_{α,X,Y}[the two sides decide differently at cutoff α]` for a shared random cutoff
`α ∼ w`. -/
def randSepProb (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (w : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s, w t * sepProb μ d₁ d₂ t

/-- **Derandomizing the shared cutoff.**  If the randomized bound
`Pr[disagree] ≤ c·Pr[take]` holds, then it already holds at some *fixed* cutoff of the window.
Contrapositively: to refute the randomized claim it suffices to refute it at every fixed
cutoff. -/
theorem exists_cutoff_of_randSepProb_le (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (w : ℕ → ℝ) (s : Finset ℕ)
    {c : ℝ} (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (h : randSepProb μ d₁ d₂ w s ≤ c * randTakeProb μ d₁ w s) :
    ∃ t ∈ s, 0 < w t ∧ sepProb μ d₁ d₂ t ≤ c * takeProb μ d₁ t := by
  unfold randSepProb randTakeProb at h
  rw [mul_weighted_sum] at h
  exact exists_le_of_weighted_le hw hne h

/-- **Averaging over the shared random cutoff.**  If the bound `Pr[sep] ≤ c·Pr[take]` fails at
every cutoff of the window (`c·Pr[take] < Pr[sep]`) and some cutoff has positive weight, it fails
for the random cutoff. -/
theorem randSepProb_gt_of_forall (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (w : ℕ → ℝ) (s : Finset ℕ)
    {c : ℝ} (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (h : ∀ t ∈ s, c * takeProb μ d₁ t < sepProb μ d₁ d₂ t) :
    c * randTakeProb μ d₁ w s < randSepProb μ d₁ d₂ w s :=
  weighted_mul_lt_of_forall c hw hne h

/-- The uniform shared cutoff on the window `[a, b)`, in unnormalized form: dividing both sides
by `b − a` turns the sums into the joint probabilities `Pr_{α,X,Y}[…]` and `Pr_{α,X}[…]` for `α`
uniform on `[a, b)`, so the inequality below *is* the randomized claim. -/
theorem exists_cutoff_of_uniform_window (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) {a b : ℕ} (hab : a < b)
    {c : ℝ}
    (h : (∑ t ∈ Finset.Ico a b, sepProb μ d₁ d₂ t)
          ≤ c * ∑ t ∈ Finset.Ico a b, takeProb μ d₁ t) :
    ∃ t ∈ Finset.Ico a b, sepProb μ d₁ d₂ t ≤ c * takeProb μ d₁ t := by
  have hne : ∃ t ∈ Finset.Ico a b, (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) t := by
    refine ⟨a, ?_, by norm_num⟩
    rw [Finset.mem_Ico]; exact ⟨le_rfl, hab⟩
  have h' : randSepProb μ d₁ d₂ (fun _ => 1) (Finset.Ico a b)
      ≤ c * randTakeProb μ d₁ (fun _ => 1) (Finset.Ico a b) := by
    unfold randSepProb randTakeProb
    simpa using h
  obtain ⟨t, htmem, _, ht⟩ :=
    exists_cutoff_of_randSepProb_le μ d₁ d₂ (fun _ => 1) (Finset.Ico a b)
      (fun t _ => by norm_num) hne h'
  exact ⟨t, htmem, ht⟩

/-! ## The random cutoff at the level of the take-it-or-leave-it game

These are the same two averaging statements, written in terms of the game quantities of
`Games.MoshkovitzSSE.TakeItOrLeaveIt`. `Games.MoshkovitzSSE.GameCubeBridge` identifies them with
label-graph quantities, and `Games.MoshkovitzSSE.BallVolume` uses this to refute the manuscript's
randomized cutoff bound for the manuscript's strategy (not the bare existential over all
strategies). -/

variable {V : Type*} [Fintype V]

/-- `Pr_{α,X}[X ∈ ball(α)]` for the shared random cutoff `α ∼ w` — the paper's `γ` for the
randomized threshold strategy. -/
def randTakenMeasure (G : BoolUniqueGame V) (L : V → Bool) (ε : NNReal) (hε : ε ≤ 1) (l : ℕ)
    (w : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s, w t * takenMeasure G ε hε (ballTaken (l := l) L t)

/-- `Pr_{α,X,Y}[1_{A_α}(X) ≠ 1_{A_α}(Y)]` for the shared random cutoff `α ∼ w` — the quantity the
withdrawn manuscript claims is `O(γ·δ)`. -/
def randDisagreement (G : BoolUniqueGame V) (L : V → Bool) (ε : NNReal) (hε : ε ≤ 1) (l : ℕ)
    (w : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s, w t * disagreement G ε hε (ballTaken (l := l) L t)

/-- **Derandomizing the shared cutoff, at the level of the game.**  If the manuscript's randomized
completeness bound holds for the shared random cutoff `α ∼ w`, then it already holds at some
*fixed* cutoff of the window.

Together with `exists_cutoff_ball_disagreement_le` (which produces an upper bound at a fixed
cutoff, with the constant `Θ(δ·l)`) this pins down what the averaging step can and cannot
do: it moves *between* the randomized and the fixed-cutoff formulations at no loss, and therefore
supplies nothing towards the claimed gain of a factor `b − a`. -/
theorem exists_cutoff_of_random_disagreement_le (G : BoolUniqueGame V) (L : V → Bool)
    (ε : NNReal) (hε : ε ≤ 1) (l : ℕ) (w : ℕ → ℝ) (s : Finset ℕ) {c : ℝ}
    (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (h : randDisagreement G L ε hε l w s ≤ c * randTakenMeasure G L ε hε l w s) :
    ∃ t ∈ s, 0 < w t ∧
      disagreement G ε hε (ballTaken (l := l) L t)
        ≤ c * takenMeasure G ε hε (ballTaken (l := l) L t) := by
  unfold randDisagreement randTakenMeasure at h
  rw [mul_weighted_sum] at h
  exact exists_le_of_weighted_le hw hne h

/-- **Averaging over the cutoff, at the level of the game.**  If the completeness bound fails at
every fixed cutoff of the window and some cutoff has positive weight, it fails for the shared
random cutoff too.

This is the statement that makes a per-cutoff refutation a refutation of the manuscript's
randomized claim.  The per-cutoff refutation for the game is
`Games.MoshkovitzSSE.manuscript_strategy_completeness_false` (module
`Games.MoshkovitzSSE.BallVolume`), and `NoisyCube.random_cutoff_refutes_published_bound` below is
the label-graph version. -/
theorem random_disagreement_gt_of_forall (G : BoolUniqueGame V) (L : V → Bool)
    (ε : NNReal) (hε : ε ≤ 1) (l : ℕ) (w : ℕ → ℝ) (s : Finset ℕ) {c : ℝ}
    (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (h : ∀ t ∈ s, c * takenMeasure G ε hε (ballTaken (l := l) L t)
          < disagreement G ε hε (ballTaken (l := l) L t)) :
    c * randTakenMeasure G L ε hε l w s < randDisagreement G L ε hε l w s :=
  weighted_mul_lt_of_forall c hw hne h

end

end Games.MoshkovitzSSE

/-! ## The random-cutoff refutation on the label graph -/

namespace Games.MoshkovitzSSE.NoisyCube

open Boolean.Cube
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Pr_{α,X}[X ∈ A_α]` for a cutoff-indexed family of sets and a cutoff law `w` on `s`. -/
def randMeas (w : ℕ → ℝ) (s : Finset ℕ) (A : ℕ → Finset (Ω ι)) : ℝ :=
  ∑ t ∈ s, w t * meas (ι := ι) (A t)

/-- `Pr_{α,X,Y}[1_{A_α}(X) ≠ 1_{A_α}(Y)]` for a cutoff-indexed family of sets and a cutoff law `w`
on `s`; here `(X, Y)` is the `ρ`-correlated pair on the cube. -/
def randDisagree (ρ : ℝ) (w : ℕ → ℝ) (s : Finset ℕ) (A : ℕ → Finset (Ω ι)) : ℝ :=
  ∑ t ∈ s, w t * disagree ρ (A t)

/-- **The relative boundary bound survives averaging over the cutoff.**

If every set in the family is small (`μ(A_t)^{δ/4} ≤ δ`), then for *any* law `w` on the cutoff

`Pr_{α,X,Y}[1_{A_α}(X) ≠ 1_{A_α}(Y)] ≥ 2(1−δ)·Pr_{α,X}[X ∈ A_α]`. -/
theorem randDisagree_ge_of_small {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (w : ℕ → ℝ) (s : Finset ℕ)
    (A : ℕ → Finset (Ω ι)) (hw : ∀ t ∈ s, 0 ≤ w t)
    (hsmall : ∀ t ∈ s, (meas (ι := ι) (A t)) ^ (δ / 4) ≤ δ) :
    2 * (1 - δ) * randMeas (ι := ι) w s A ≤ randDisagree (ι := ι) (1 - δ) w s A := by
  unfold randMeas randDisagree
  refine MoshkovitzSSE.weighted_mul_le_of_forall (2 * (1 - δ)) hw ?_
  intro t ht
  have h := disagree_ge_of_small (ι := ι) h0 h1 (A t) (hsmall t ht)
  linarith [h]

/-- **The published completeness bound fails for the shared *random* cutoff, on the label graph.**

Let `A : ℕ → Finset (Ω ι)` be any family of "taken" sets indexed by the cutoff, and let `w` be any
nonnegative weight on a finite set `s` of cutoffs (normalize it to make it a law; every quantity
below is homogeneous of degree one in `w`, so no normalization is needed).  Assume every set in
the family is small, `μ(A_t)^{δ/4} ≤ δ`, and that the randomized taken measure is positive.  Then
any `C` for which the manuscript's

`Pr_{α,X,Y}[1_{A_α}(X) ≠ 1_{A_α}(Y)] ≤ C·δ·Pr_{α,X}[X ∈ A_α]`

holds must satisfy `C ≥ 2(1 − δ)/δ`, which diverges as `δ → 0`.  So no absolute constant works,
for any shared random cutoff: this is the fixed-cutoff refutation
`published_bound_forces_large_constant` extended to the randomized strategy the manuscript uses.

This is a statement about the `(1−δ)`-noisy hypercube (the label graph of the
take-it-or-leave-it construction), not about the game; the game-level version is
`Games.MoshkovitzSSE.manuscript_strategy_random_cutoff_completeness_false`. -/
theorem random_cutoff_refutes_published_bound {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (w : ℕ → ℝ) (s : Finset ℕ) (A : ℕ → Finset (Ω ι)) (hw : ∀ t ∈ s, 0 ≤ w t)
    (hsmall : ∀ t ∈ s, (meas (ι := ι) (A t)) ^ (δ / 4) ≤ δ)
    (hpos : 0 < randMeas (ι := ι) w s A)
    (hpub : randDisagree (ι := ι) (1 - δ) w s A ≤ C * δ * randMeas (ι := ι) w s A) :
    2 * (1 - δ) ≤ C * δ := by
  have hlow := randDisagree_ge_of_small (ι := ι) (le_of_lt h0) h1 w s A hw hsmall
  have hchain : 2 * (1 - δ) * randMeas (ι := ι) w s A
      ≤ C * δ * randMeas (ι := ι) w s A := le_trans hlow hpub
  exact le_of_mul_le_mul_right (by linarith [hchain]) hpos

/-- The same for the manuscript's own *uniform* cutoff window `[a, b)` (it takes
`[a, b) = [0.001·l, 0.01·l)`), in unnormalized form: dividing both sides by `b − a` turns the sums
into the joint probabilities for `α` uniform on `[a, b)`, so the hypothesis `hpub` *is* the
published randomized claim. -/
theorem uniform_window_refutes_published_bound {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {a b : ℕ} (A : ℕ → Finset (Ω ι))
    (hsmall : ∀ t ∈ Finset.Ico a b, (meas (ι := ι) (A t)) ^ (δ / 4) ≤ δ)
    (hpos : 0 < ∑ t ∈ Finset.Ico a b, meas (ι := ι) (A t))
    (hpub : (∑ t ∈ Finset.Ico a b, disagree (1 - δ) (A t))
              ≤ C * δ * ∑ t ∈ Finset.Ico a b, meas (ι := ι) (A t)) :
    2 * (1 - δ) ≤ C * δ := by
  have hmeas : randMeas (ι := ι) (fun _ => 1) (Finset.Ico a b) A
      = ∑ t ∈ Finset.Ico a b, meas (ι := ι) (A t) := by
    unfold randMeas; simp
  have hdis : randDisagree (ι := ι) (1 - δ) (fun _ => 1) (Finset.Ico a b) A
      = ∑ t ∈ Finset.Ico a b, disagree (1 - δ) (A t) := by
    unfold randDisagree; simp
  refine random_cutoff_refutes_published_bound h0 h1 (fun _ => 1) (Finset.Ico a b) A
    (fun t _ => by norm_num) hsmall ?_ ?_
  · rw [hmeas]; exact hpos
  · rw [hmeas, hdis]; exact hpub

/-- **The published completeness bound fails at the manuscript's own parameters, for the shared
random cutoff, on the label graph.**

This is `paper_parameters_refute_published_bound` extended from a single set and a single cutoff
to the randomized strategy the manuscript uses: an arbitrary cutoff-indexed family
`A : ℕ → Finset (Ω ι)` of taken sets, each obeying the manuscript's own bound `γ ≤ 2^{−0.9 l}` on
the taken measure, and an arbitrary law `w` on the cutoff.  The conclusion is that any `C` with

`Pr_{α,X,Y}[1_{A_α}(X) ≠ 1_{A_α}(Y)] ≤ C·δ·Pr_{α,X}[X ∈ A_α]`

satisfies `C ≥ 2(1 − δ)/δ`, so no absolute constant works.

The `log₂` reading of the manuscript's `l = ⌈10 log(1/δ)/δ⌉` is used; see
`NoisyCube.meas_rpow_le_of_paper_parameters_ln` for the natural-log reading, which also suffices.
The Hamming-ball volume bound `γ ≤ 2^{−0.9 l}` is a hypothesis on the input family here; it is
proved for Hamming balls by `Games.MoshkovitzSSE.meas_hammingBall_le`.  This is a statement about
the label graph, not the game. -/
theorem paper_parameters_refute_published_bound_random {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (l : ℝ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ l)
    (w : ℕ → ℝ) (s : Finset ℕ) (A : ℕ → Finset (Ω ι)) (hw : ∀ t ∈ s, 0 ≤ w t)
    (hA : ∀ t ∈ s, meas (ι := ι) (A t) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l))
    (hpos : 0 < randMeas (ι := ι) w s A)
    (hpub : randDisagree (ι := ι) (1 - δ) w s A ≤ C * δ * randMeas (ι := ι) w s A) :
    2 * (1 - δ) ≤ C * δ :=
  random_cutoff_refutes_published_bound h0 h1 w s A hw
    (fun t ht => meas_rpow_le_of_paper_parameters h0 h1 l hl (A t) (hA t ht)) hpos hpub

end

end Games.MoshkovitzSSE.NoisyCube
