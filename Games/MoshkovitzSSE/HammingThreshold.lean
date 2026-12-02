import Mathlib.Data.Nat.Dist
import Probability.FDist.Partition

/-!
# The shared random cutoff, derandomized by averaging

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.

The completeness half of the *take-it-or-leave-it* construction (Lemma 3.1 of the
paper) uses a **threshold strategy**: the two provers fix a
labeling of the base game, each measures the Hamming distance `d` from that labeling to the
suggestion it received, and *takes* the suggestion when `d ≤ t` for a shared random cutoff
`t`.  The two distances differ only in the coordinates where the base edge rejects the labeling
or where the label noise fired.

This file isolates the *cutoff* half of that argument, for an arbitrary finite law `μ` on a
sample space `Ω` and arbitrary "distance" observables `d₁ d₂ : Ω → ℕ`.  Two facts:

* `card_sepFinset_le_dist`: for a fixed sample, the number of cutoffs in a window `[a, b)` that
  *separate* `d₁` from `d₂` is at most `|d₁ − d₂|` (and at most the window length).
* `exists_threshold_sep_le`: an explicit derandomization of the shared cutoff: some cutoff
  `t` in the window achieves a separation probability at most the *window-average ratio* times
  its own take probability.

The averaging does not give the paper's claimed gain of a full factor `1 / (b − a)`: see
`Games.MoshkovitzSSE.CutoffObstruction`, where the loss is quantified and shown to be
unavoidable.  The denominator obtained is `∑ₜ Pr[d₁ ≤ t]`, which is bounded below by
`(b − a) · Pr[d₁ ≤ a]` (`window_sum_takeProb_ge`), the *smallest* window take probability, not the
one at the chosen cutoff.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-! ## Probabilities as explicit real sums -/

/-- `FDist.prob` written as an explicit real-valued sum of point masses. -/
theorem prob_eq_sum (μ : FDist Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.prob E = ∑ ω, if E ω then (μ.p ω : ℝ) else 0 := by
  classical
  unfold FDist.prob FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases h : E ω <;> simp [h]

/-! ## Separating cutoffs -/

/-- The cutoffs in the window `[a, b)` that separate `d₁` from `d₂`, i.e. those `t` for which
exactly one of `d₁ ≤ t`, `d₂ ≤ t` holds.  These are exactly the cutoffs at which a threshold
strategy makes *different* decisions on two suggestions at distances `d₁` and `d₂`. -/
def sepFinset (a b d₁ d₂ : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun t => ¬ ((d₁ ≤ t) ↔ (d₂ ≤ t))

theorem mem_sepFinset {a b d₁ d₂ t : ℕ} :
    t ∈ sepFinset a b d₁ d₂ ↔ (a ≤ t ∧ t < b) ∧ ¬ ((d₁ ≤ t) ↔ (d₂ ≤ t)) := by
  simp [sepFinset, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- A separating cutoff lies in `[min d₁ d₂, max d₁ d₂)`. -/
theorem sepFinset_subset_Ico (a b d₁ d₂ : ℕ) :
    sepFinset a b d₁ d₂ ⊆ Finset.Ico (min d₁ d₂) (max d₁ d₂) := by
  intro t ht
  rw [mem_sepFinset] at ht
  simp only [Finset.mem_Ico]
  omega

/-- **The separation is bounded by the distance discrepancy.**  For a fixed sample, at most
`|d₁ − d₂|` cutoffs separate the two distances: the two provers can disagree only at cutoffs
lying between the two Hamming distances. -/
theorem card_sepFinset_le_dist (a b d₁ d₂ : ℕ) :
    (sepFinset a b d₁ d₂).card ≤ Nat.dist d₁ d₂ := by
  refine le_trans (Finset.card_le_card (sepFinset_subset_Ico a b d₁ d₂)) ?_
  rw [Nat.card_Ico]
  unfold Nat.dist
  omega

/-- At most `b − a` cutoffs of the window `[a, b)` separate, trivially. -/
theorem card_sepFinset_le_window (a b d₁ d₂ : ℕ) :
    (sepFinset a b d₁ d₂).card ≤ b - a := by
  refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
  rw [Nat.card_Ico]

/-- If some cutoff in the window separates, then at that cutoff *one of the two sides takes*:
the smaller distance is below the cutoff.  Separation is therefore an event contained in
"at least one endpoint is taken". -/
theorem min_le_of_mem_sepFinset {a b d₁ d₂ t : ℕ} (ht : t ∈ sepFinset a b d₁ d₂) :
    min d₁ d₂ ≤ t := by
  rw [mem_sepFinset] at ht
  omega

/-! ## The threshold strategy at a fixed cutoff -/

/-- The probability that the threshold strategy with cutoff `t` **takes**. -/
def takeProb (μ : FDist Ω) (d : Ω → ℕ) (t : ℕ) : ℝ :=
  μ.prob fun ω => d ω ≤ t

/-- The probability that the threshold strategy with cutoff `t` makes **different** decisions on
the two correlated sides — the completeness error at cutoff `t`. -/
def sepProb (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (t : ℕ) : ℝ :=
  μ.prob fun ω => ¬ ((d₁ ω ≤ t) ↔ (d₂ ω ≤ t))

theorem takeProb_nonneg (μ : FDist Ω) (d : Ω → ℕ) (t : ℕ) : 0 ≤ takeProb μ d t :=
  μ.prob_nonneg _

theorem sepProb_nonneg (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (t : ℕ) : 0 ≤ sepProb μ d₁ d₂ t :=
  μ.prob_nonneg _

/-- Take probabilities increase with the cutoff. -/
theorem takeProb_mono (μ : FDist Ω) (d : Ω → ℕ) {s t : ℕ} (hst : s ≤ t) :
    takeProb μ d s ≤ takeProb μ d t := by
  classical
  rw [takeProb, takeProb, prob_eq_sum, prob_eq_sum]
  refine Finset.sum_le_sum ?_
  intro ω _
  by_cases h : d ω ≤ s
  · simp [h, le_trans h hst]
  · simp only [h]
    positivity

/-! ## Averaging over the window -/

/-- The window sum of separation probabilities is the expected number of separating cutoffs. -/
theorem sum_sepProb_eq (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (a b : ℕ) :
    ∑ t ∈ Finset.Ico a b, sepProb μ d₁ d₂ t
      = ∑ ω, (μ.p ω : ℝ) * ((sepFinset a b (d₁ ω) (d₂ ω)).card : ℝ) := by
  classical
  have hstep : ∀ t : ℕ, sepProb μ d₁ d₂ t
      = ∑ ω, if ¬ ((d₁ ω ≤ t) ↔ (d₂ ω ≤ t)) then (μ.p ω : ℝ) else 0 := by
    intro t; rw [sepProb, prob_eq_sum]
  simp only [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro ω _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- **The expected-separation bound.**  Averaging over the window of cutoffs, the total
separation probability is at most the expected distance discrepancy. -/
theorem sum_sepProb_le_expected_dist (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) (a b : ℕ) :
    ∑ t ∈ Finset.Ico a b, sepProb μ d₁ d₂ t
      ≤ ∑ ω, (μ.p ω : ℝ) * (Nat.dist (d₁ ω) (d₂ ω) : ℝ) := by
  rw [sum_sepProb_eq]
  refine Finset.sum_le_sum ?_
  intro ω _
  have := card_sepFinset_le_dist a b (d₁ ω) (d₂ ω)
  have hcast : ((sepFinset a b (d₁ ω) (d₂ ω)).card : ℝ) ≤ (Nat.dist (d₁ ω) (d₂ ω) : ℝ) := by
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_left hcast (by positivity)

/-! ## Derandomization -/

/-- **Averaging pigeonhole.**  If `∑ f / ∑ g` is the window-average ratio, some index achieves it
(in the division-free form `f i · ∑ g ≤ ∑ f · g i`). -/
theorem exists_le_ratio {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) :
    ∃ i ∈ s, f i * (∑ j ∈ s, g j) ≤ (∑ j ∈ s, f j) * g i := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ i ∈ s, (∑ j ∈ s, f j) * g i < f i * (∑ j ∈ s, g j) := hcon
  have hsum : ∑ i ∈ s, (∑ j ∈ s, f j) * g i < ∑ i ∈ s, f i * (∑ j ∈ s, g j) :=
    Finset.sum_lt_sum_of_nonempty hs hlt
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  exact lt_irrefl _ hsum

/-- **Derandomized shared cutoff.**  If `a < b` and the window sum of take probabilities is
positive, there is a single cutoff `t ∈ [a, b)` whose separation probability is at most the
window-average ratio times its own take probability.

The numerator is the expected distance discrepancy (`O(δ·l)` in the intended application); the
denominator is the *window sum* of take probabilities.  It is not `(b − a) · Pr[take at t]`: see
`Games.MoshkovitzSSE.CutoffObstruction`. -/
theorem exists_threshold_sep_le (μ : FDist Ω) (d₁ d₂ : Ω → ℕ) {a b : ℕ}
    (hab : a < b) (hpos : 0 < ∑ s ∈ Finset.Ico a b, takeProb μ d₁ s) :
    ∃ t ∈ Finset.Ico a b,
      sepProb μ d₁ d₂ t
        ≤ ((∑ ω, (μ.p ω : ℝ) * (Nat.dist (d₁ ω) (d₂ ω) : ℝ))
            / (∑ s ∈ Finset.Ico a b, takeProb μ d₁ s)) * takeProb μ d₁ t := by
  have hne : (Finset.Ico a b).Nonempty := by
    rw [Finset.nonempty_Ico]; exact hab
  obtain ⟨t, htmem, ht⟩ :=
    exists_le_ratio hne (fun s => sepProb μ d₁ d₂ s) (fun s => takeProb μ d₁ s)
  refine ⟨t, htmem, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine le_trans ht ?_
  exact mul_le_mul_of_nonneg_right (sum_sepProb_le_expected_dist μ d₁ d₂ a b)
    (takeProb_nonneg μ d₁ t)

/-- The window sum of take probabilities is at least `(b − a)` times the take probability at the
*bottom* of the window.  Combined with `exists_threshold_sep_le`, this gives the paper's "divide by
the window length" step with the bottom-of-window take probability in place of the take
probability at the chosen cutoff. -/
theorem window_sum_takeProb_ge (μ : FDist Ω) (d : Ω → ℕ) (a b : ℕ) :
    ((b - a : ℕ) : ℝ) * takeProb μ d a ≤ ∑ s ∈ Finset.Ico a b, takeProb μ d s := by
  classical
  calc ((b - a : ℕ) : ℝ) * takeProb μ d a
      = ∑ _s ∈ Finset.Ico a b, takeProb μ d a := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.Ico a b, takeProb μ d s := by
        refine Finset.sum_le_sum ?_
        intro s hs
        exact takeProb_mono μ d (Finset.mem_Ico.mp hs).1

end

end Games.MoshkovitzSSE
