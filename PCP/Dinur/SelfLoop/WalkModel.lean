import PCP.Dinur.SelfLoop.Eq9Binomial

/-!
# The self-loop (lazy) walk-count model and the Eq-(9) binomial comparison

`PCP.Dinur.SelfLoop.Eq9Binomial` reduces Dinur's per-vertex Eq-(9) lower bounds
(`prefixVertexMatch`/`suffixVertexMatch ≥ (τ/|Σ|)·dᵏ`) to the hypothesis `hbridge`: the
self-loop binomial-mixture ratio between the length-`(i-1)` and length-`ballRadius t`
reading counts. Over the loopless `SimpleGraph` `toGraph` that ratio bound is false in
general (on a bipartite `toGraph` the odd-length walk counts vanish by parity), so
`eq9_prefix_bound_of_bridge` takes it as a hypothesis.

This module builds Dinur's self-loop (lazy) walk model, in which the comparison is a
theorem:

* A lazy walk of length `k` *holds* at its current vertex with probability `1 - p`
  at each step and moves with probability `p`; the number `j` of moves is
  `Binomial(k, p)`-distributed.
* Given `j` moves, the moves form a uniform length-`j` walk on the base
  (loopless) graph, so the conditional reading probability is the loopless
  `readProb j m a = readCount j m a / dʲ`.
* Hence the lazy-walk reading probability decomposes as the binomial mixture
  `selfLoopReadProb p k m a = ∑_{j ≤ k} binomPMF k p j · readProb j m a`,
  with the `k`-independent, nonnegative mixture weights `q j = readProb j m a`.

This decomposition is the *definition* of `selfLoopReadProb` here (the lazy-walk
semantics built at the probability level from the loopless `readCount`), so the mixture
hypothesis of `Binomial.bridge_ratio_of_mixture` holds by `rfl`. Applying
`bridge_ratio_of_mixture` (which uses `Binomial.lemma_6_4`) gives the ratio
`τ · selfLoopReadProb (ballRadius t) ≤ selfLoopReadProb (i-1)`, `selfLoopBridge_ratio`.

## Main results

* `selfLoopReadProb`: the lazy-walk reading probability (binomial mixture), with
  `selfLoopReadProb_nonneg` and the ball-restricted variant `selfLoopReadProbSeated`.
* `selfLoopBridge_ratio`: for `p ∈ (0,1)`, `c > 0`, on Lemma 6.4's size and window
  relations between the two lengths,
  `τ · selfLoopReadProb p (ballRadius t) m a ≤ selfLoopReadProb p (i-1) m a`. The support
  condition is the predicate `inSelfLoopWindow`.
* `selfLoopReadProbSeated_ge_sub_moveTail`, `selfLoopReadProb_restricted_ge`,
  `selfLoopReadProb_le_restricted_add_tail`: Chebyshev-tail estimates used for the
  restricted-window comparisons in `PCP.Dinur.SelfLoop.Powering`.
* `selfLoopPopular`, `inv_card_le_selfLoopPopular`: the lazy-walk argmax and Eq (5).
* `selfLoop_eq9_prob_bound`: the self-loop Eq-(9) probability bound.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The lazy-walk (self-loop) reading probability as a binomial mixture -/

/-- **Lazy-walk reading probability.** A length-`k` lazy walk holds at each step with
probability `1 - p` and moves with probability `p`, so its number `j` of moves is
`Binomial(k, p)`. Given `j` moves, those moves form a uniform length-`j` walk on the
loopless base graph, reading `m` at symbol `a` with the loopless probability
`readProb j m a = readCount j m a / dʲ`. Marginalising over `j`:

  `selfLoopReadProb p k m a = ∑_{j ≤ k} binomPMF k p j · readProb j m a`.

This is Dinur's self-loop model, built at the probability level from the loopless
`readCount`. -/
noncomputable def selfLoopReadProb [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) (a : S) :
    ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a

omit [Fintype S] in
/-- `selfLoopReadProb` unfolds to the binomial mixture whose weight for `j` moves is the loopless
reading probability `readProb j m a`; these weights do not depend on `k`, which is the form
`bridge_ratio_of_mixture` requires. -/
theorem selfLoopReadProb_eq_mixture [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) (a : S) :
    P.selfLoopReadProb t sigmaTilde p k m a =
      ∑ j ∈ Finset.range (k + 1),
        Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a := rfl

/-- **Ball-restricted lazy-walk reading probability** (Dinur Def 6.1: the opinion
`~σ(u)_m` is defined only when `m ∈ ball(u)`). The self-loop analogue of
`selfLoopReadProb` with each mixture weight the *seated* loopless reading probability
`readProbSeated j m a`:

  `selfLoopReadProbSeated p k m a = ∑_{j ≤ k} binomPMF k p j · readProbSeated j m a`. -/
noncomputable def selfLoopReadProbSeated [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) (a : S) :
    ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Binomial.binomPMF k p j * P.readProbSeated t sigmaTilde j m a

omit [Fintype S] in
/-- **The ball restriction does not change the lazy mixture for `k ≤ ballRadius t`.** Every
move count `j ≤ k ≤ ballRadius t`, so `readProbSeated j = readProb j` termwise
(`readProbSeated_eq_readProb`), and the two mixtures coincide. In general
`selfLoopReadProbSeated` does filter by membership in the ball; the coincidence below the
radius is the formal content of "opinion defined in the ball". -/
theorem selfLoopReadProbSeated_eq_selfLoopReadProb [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V)
    (a : S) (hk : k ≤ ballRadius t) :
    P.selfLoopReadProbSeated t sigmaTilde p k m a =
      P.selfLoopReadProb t sigmaTilde p k m a := by
  unfold selfLoopReadProbSeated selfLoopReadProb
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [P.readProbSeated_eq_readProb t sigmaTilde j m a (by omega : j ≤ ballRadius t)]

omit [Fintype S] in
/-- The seated lazy-walk reading probability is nonnegative (for `0 ≤ p ≤ 1`, `d > 0`). -/
theorem selfLoopReadProbSeated_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hd : 0 < P.d) (k : ℕ) (m : V) (a : S) :
    0 ≤ P.selfLoopReadProbSeated t sigmaTilde p k m a := by
  unfold selfLoopReadProbSeated
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (Binomial.binomPMF_nonneg hp0 hp1 j)
    (P.readProbSeated_nonneg t sigmaTilde hd j m a)

omit [Fintype S] in
/-- The loopless reading probability `readProb j m a = readCount j m a / dʲ` is
nonnegative (a count over a positive power). -/
theorem readProb_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (j : ℕ) (m : V)
    (a : S) :
    0 ≤ P.readProb t sigmaTilde j m a := by
  unfold readProb
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  positivity

omit [Fintype S] in
/-- The lazy-walk reading probability is nonnegative (for `0 ≤ p ≤ 1` and `d > 0`). -/
theorem selfLoopReadProb_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hd : 0 < P.d) (k : ℕ) (m : V) (a : S) :
    0 ≤ P.selfLoopReadProb t sigmaTilde p k m a := by
  unfold selfLoopReadProb
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (Binomial.binomPMF_nonneg hp0 hp1 j)
    (P.readProb_nonneg t sigmaTilde hd j m a)

/-! ## The window predicate and the bridge ratio

The comparison uses Lemma 6.4's *size relation* on the two lengths together with a
*support condition*: every move count `j` carrying mixture mass lies in the concentration
window `|j - p·n| ≤ c·√n` and is `≤ m`. The support condition (over the full mixture
support `range (k+1)`) is a hypothesis. It includes `j = 0`, so it forces `p·n ≤ c·√n`
and fails for large `n`; the restricted-window estimates later in this file and in
`PCP.Dinur.SelfLoop.Powering` avoid it. -/

/-- The support condition for the lazy-walk mixture: every move count
`j ∈ range (m₂ + 1)` (the longer length's support) lies in the concentration
window `|j - p·n| ≤ c·√n` of the shorter length `n` and is `≤ m₂`. This is the
hypothesis of `Binomial.bridge_ratio_of_mixture` with its window `W := range (m₂ + 1)`. -/
def inSelfLoopWindow (p c n : ℝ) (m₂ : ℕ) : Prop :=
  ∀ j ∈ Finset.range (m₂ + 1),
    |(j : ℝ) - p * n| ≤ c * Real.sqrt n ∧ j ≤ m₂

omit [Fintype S] in
/-- **Extending the lazy-walk mixture to a larger window by zero terms.** Since
`binomPMF k p j = 0` for `j > k` (`binomPMF_zero_of_lt`), the length-`k` lazy-walk
mixture over `range (k+1)` equals the same mixture summed over any larger window
`range (M+1)` with `k ≤ M`:

  `selfLoopReadProb p k m a = ∑_{j ∈ range (M+1)} binomPMF k p j · readProb j m a`.

This aligns the two lengths' mixtures onto the common window `range (m₂+1)` that
`bridge_ratio_of_mixture` uses. -/
theorem selfLoopReadProb_eq_sum_range [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) {k M : ℕ} (hkM : k ≤ M)
    (m : V) (a : S) :
    P.selfLoopReadProb t sigmaTilde p k m a =
      ∑ j ∈ Finset.range (M + 1),
        Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a := by
  unfold selfLoopReadProb
  refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ M + 1)) ?_
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  rw [Binomial.binomPMF_zero_of_lt (by omega : k < j), zero_mul]

/-- **The loopless reading probability is at most `1`.**  Each `readCount j m a` is one
value-fibre of the total length-`j` walk count `d^j` (`sum_readCount_eq_pow`), so it is at
most `d^j`, and `readProb = readCount / d^j ≤ 1`. -/
theorem readProb_le_one [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (j : ℕ) (m : V) (a : S) :
    P.readProb t sigmaTilde j m a ≤ 1 := by
  unfold readProb
  have hpow : (0 : ℝ) < (P.d : ℝ) ^ j := by
    have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
    positivity
  rw [div_le_one hpow]
  have hle : P.readCount t sigmaTilde j m a ≤ P.d ^ j := by
    calc P.readCount t sigmaTilde j m a
        ≤ ∑ b : S, P.readCount t sigmaTilde j m b :=
          Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
      _ = P.d ^ j := P.sum_readCount_eq_pow t sigmaTilde j m
  exact_mod_cast hle

/-- **Seated vs ball-free lazy mixture (Chebyshev move tail).**
The *seated* lazy-walk reading probability differs from the ball-free one only on
move counts `j > ballRadius t`; those are binomially rare (the move count is
`Binomial(k, p)`-concentrated below the radius). For `0 ≤ p ≤ 1`, `0 < d` and
`p·k < ballRadius t`,

  `selfLoopReadProb p k m a − k·p·(1−p)/((ballRadius t) − p·k)² ≤ selfLoopReadProbSeated p k m a`.

Unlike `selfLoopReadProbSeated_eq_selfLoopReadProb` (which needs `k ≤ ballRadius t`), this
holds for every `k` (in particular on the middle window, where `k = i−1` can exceed the
radius). Proof: on the low part `j ≤ ballRadius t` the seated weight equals the
ball-free one (`readProbSeated_eq_readProb`); the high part is dropped by
`readProbSeated ≥ 0`, and its ball-free contribution is bounded, via `readProb ≤ 1`, by the
move-count Chebyshev tail (`binomPMF_tail_le`, one-sided `ballRadius t < j` into two-sided
`(ballRadius t − p·k) < |j − p·k|`). -/
theorem selfLoopReadProbSeated_ge_sub_moveTail [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hd : 0 < P.d) (k : ℕ) (m : V) (a : S)
    (hrad : p * (k : ℝ) < (ballRadius t : ℝ)) :
    P.selfLoopReadProb t sigmaTilde p k m a
        - (k : ℝ) * p * (1 - p) / ((ballRadius t : ℝ) - p * (k : ℝ)) ^ 2
      ≤ P.selfLoopReadProbSeated t sigmaTilde p k m a := by
  classical
  set D : ℝ := (ballRadius t : ℝ) - p * (k : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; linarith
  -- Seated ≥ its low part (`j ≤ ballRadius t`).
  have hseat_ge :
      (∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ ballRadius t),
          Binomial.binomPMF k p j * P.readProbSeated t sigmaTilde j m a)
        ≤ P.selfLoopReadProbSeated t sigmaTilde p k m a := by
    unfold selfLoopReadProbSeated
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro j _ _
    exact mul_nonneg (Binomial.binomPMF_nonneg hp0 hp1 j)
      (P.readProbSeated_nonneg t sigmaTilde hd j m a)
  -- On the low part, seated weight = ball-free weight.
  have hlow_eq :
      (∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ ballRadius t),
          Binomial.binomPMF k p j * P.readProbSeated t sigmaTilde j m a)
        = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ ballRadius t),
          Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [P.readProbSeated_eq_readProb t sigmaTilde j m a hj.2]
  -- Ball-free full = low + high.
  have hsplit :
      P.selfLoopReadProb t sigmaTilde p k m a
        = (∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ ballRadius t),
            Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a)
          + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ (j ≤ ballRadius t)),
            Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a := by
    unfold selfLoopReadProb
    rw [Finset.sum_filter_add_sum_filter_not]
  -- The high part is bounded by the move-count Chebyshev tail.
  have hhigh_le :
      (∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ (j ≤ ballRadius t)),
          Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a)
        ≤ (k : ℝ) * p * (1 - p) / D ^ 2 := by
    have hstep1 :
        (∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ (j ≤ ballRadius t)),
            Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a)
          ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ (j ≤ ballRadius t)),
            Binomial.binomPMF k p j := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a
          ≤ Binomial.binomPMF k p j * 1 :=
            mul_le_mul_of_nonneg_left (P.readProb_le_one t sigmaTilde hd j m a)
              (Binomial.binomPMF_nonneg hp0 hp1 j)
        _ = Binomial.binomPMF k p j := mul_one _
    have hsub :
        (Finset.range (k + 1)).filter (fun j => ¬ (j ≤ ballRadius t))
          ⊆ (Finset.range (k + 1)).filter (fun j : ℕ => D < |(j : ℝ) - p * (k : ℝ)|) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hjb : ballRadius t < j := Nat.lt_of_not_le hj.2
      have hjR : (ballRadius t : ℝ) < (j : ℝ) := by exact_mod_cast hjb
      rw [hDdef, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (j : ℝ) - p * (k : ℝ))]
      linarith
    have hstep2 :
        (∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬ (j ≤ ballRadius t)),
            Binomial.binomPMF k p j)
          ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => D < |(j : ℝ) - p * (k : ℝ)|),
            Binomial.binomPMF k p j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => Binomial.binomPMF_nonneg hp0 hp1 j)
    have hcheb := Binomial.binomPMF_tail_le (n := k) hp0 hp1 hD
    linarith [hstep1, hstep2, hcheb]
  -- Combine: ballfree − tail ≤ low(ballfree) = low(seated) ≤ seated.
  have hcomb : P.selfLoopReadProb t sigmaTilde p k m a - (k : ℝ) * p * (1 - p) / D ^ 2
      ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ ballRadius t),
          Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a := by
    rw [hsplit]; linarith [hhigh_le]
  rw [hlow_eq] at hseat_ge
  linarith [hcomb, hseat_ge]

omit [Fintype S] in
/-- **Restricted-window lower bound for the lazy mixture.**  Dropping the off-window
(nonnegative) terms, the length-`n` lazy mixture restricted to the concentration window
`J := (range (m₂+1)).filter (|j - p·n| ≤ c·√n)` lower-bounds the full length-`n`
lazy mixture. -/
theorem selfLoopReadProb_restricted_ge [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 < P.d) (c : ℝ) (n m₂ : ℕ) (hnm : n ≤ m₂) (m : V) (a : S) :
    (∑ j ∈ (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF n p j * P.readProb t sigmaTilde j m a)
      ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
  rw [P.selfLoopReadProb_eq_sum_range t sigmaTilde p hnm m a]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro j _ _
  exact mul_nonneg (Binomial.binomPMF_nonneg hp0 hp1 j)
    (P.readProb_nonneg t sigmaTilde hd j m a)

/-- **Restricted-window upper bound with Chebyshev tail.**  The full length-`m₂` lazy
mixture splits into its concentration-window part (over `J`) and the complementary tail;
using `readProb ≤ 1` on the tail, the tail contribution is bounded by the pure binomial
tail mass `∑_{c√n < |j - p·n|} binomPMF m₂ p j`. -/
theorem selfLoopReadProb_le_restricted_add_tail [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hd : 0 < P.d) (c : ℝ) (n m₂ : ℕ) (m : V) (a : S) :
    P.selfLoopReadProb t sigmaTilde p m₂ m a ≤
      (∑ j ∈ (Finset.range (m₂ + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF m₂ p j * P.readProb t sigmaTilde j m a)
      + (∑ j ∈ (Finset.range (m₂ + 1)).filter
          (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|),
          Binomial.binomPMF m₂ p j) := by
  rw [P.selfLoopReadProb_eq_sum_range t sigmaTilde p (le_refl m₂) m a]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m₂ + 1))
    (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n)
    (fun j => Binomial.binomPMF m₂ p j * P.readProb t sigmaTilde j m a)]
  gcongr
  -- the ¬(≤) filter is the (c√n <) filter; bound each term by binomPMF via readProb ≤ 1.
  have hfilter_eq : (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => ¬ (|(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n))
      = (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|) := by
    apply Finset.filter_congr
    intro j _
    simp only [not_le]
  rw [hfilter_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  calc Binomial.binomPMF m₂ p j * P.readProb t sigmaTilde j m a
      ≤ Binomial.binomPMF m₂ p j * 1 :=
        mul_le_mul_of_nonneg_left (P.readProb_le_one t sigmaTilde hd j m a)
          (Binomial.binomPMF_nonneg hp0 hp1 j)
    _ = Binomial.binomPMF m₂ p j := mul_one _

omit [Fintype S] in
/-- **The self-loop binomial comparison (fixed lengths).** In the
lazy-walk model, for `p ∈ (0,1)`, `c > 0` and two lengths `n` (shorter, the prefix
length `i-1`) and `m₂` (longer, `ballRadius t`) with `n ≤ m₂`, there is a Lemma-6.4
constant `0 < τ < 1` and threshold `n₀` such that, given the size relation
`n₀ < n - √n ≤ m₂ < n + √n` and the support condition `inSelfLoopWindow`, the two
lazy-walk reading probabilities satisfy

  `τ · selfLoopReadProb p m₂ m a ≤ selfLoopReadProb p n m a`.

Proved by `Binomial.bridge_ratio_of_mixture` (which uses `Binomial.lemma_6_4`) at the
window `W := range (m₂ + 1)` and the `k`-independent mixture weights
`q j := readProb j m a ≥ 0`. Both probabilities are aligned to the common window
`range (m₂+1)` by `selfLoopReadProb_eq_sum_range`. In the loopless model this comparison is
the hypothesis `hbridge` of `eq9_prefix_bound_of_bridge`.

As stated, `n₀` is chosen after `n` and `m₂`, so the conclusion is satisfied trivially by any
`n₀ ≥ n - √n`. -/
theorem selfLoopBridge_ratio [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d) (m : V) (a : S)
    (n m₂ : ℕ) (hnm : n ≤ m₂) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m₂ : ℝ) →
        (m₂ : ℝ) < (n : ℝ) + Real.sqrt n →
        inSelfLoopWindow p c (n : ℝ) m₂ →
          τ * P.selfLoopReadProb t sigmaTilde p m₂ m a
            ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
  set q : ℕ → ℝ := fun j => P.readProb t sigmaTilde j m a with hq
  obtain ⟨τ, hτ0, hτ1, n₀, hbr⟩ :=
    Binomial.bridge_ratio_of_mixture (W := Finset.range (m₂ + 1)) hp0 hp1 hc q
      (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a)
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0 hwin1 hwin2 hwin
  -- align both probabilities onto the common window `range (m₂+1)`.
  rw [P.selfLoopReadProb_eq_sum_range t sigmaTilde p hnm m a,
    P.selfLoopReadProb_eq_sum_range t sigmaTilde p (le_refl m₂) m a]
  -- `bridge_ratio_of_mixture` uses the window/support hypotheses.
  exact hbr n m₂ hn0 hwin1 hwin2 (fun j hj => hwin j hj)

/-! ## The lazy-walk reading distribution and its argmax (Eq (5) in the self-loop model)

The Eq-(9) probability bound in the self-loop model needs the analogue of Dinur's Eq (5),
that the popular value's reading probability is at least the average `1/|Σ|`, for the
lazy-walk reading probability rather than the loopless `readCount`. Since
`selfLoopReadProb p k m ·` is a probability distribution over the alphabet `S` (it sums to
`1`), its maximum is `≥ 1/|Σ|`. We define `selfLoopPopular` as that maximiser and bound it. -/

/-- The loopless reading probabilities sum to `1` over the alphabet:
`∑_a readProb j m a = (∑_a readCount j m a)/dʲ = dʲ/dʲ = 1`
(via `sum_readCount_eq_pow`). -/
theorem sum_readProb_eq_one [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) (j : ℕ) (m : V) :
    ∑ a : S, P.readProb t sigmaTilde j m a = 1 := by
  unfold readProb
  rw [← Finset.sum_div]
  have hpow : (0 : ℝ) < (P.d : ℝ) ^ j := by
    have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
    positivity
  rw [div_eq_one_iff_eq (ne_of_gt hpow)]
  have h := P.sum_readCount_eq_pow t sigmaTilde j m
  rw [← Nat.cast_sum]
  rw [h]
  push_cast
  ring

/-- **The lazy-walk reading probability is a distribution over `S`** (sums to `1`).
Swapping the `a`/`j` sums, `∑_a selfLoopReadProb p k m a = ∑_j binomPMF k p j · 1 = 1`
by `sum_readProb_eq_one` and `sum_binomPMF`. -/
theorem sum_selfLoopReadProb_eq_one [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (hd : 0 < P.d)
    (k : ℕ) (m : V) :
    ∑ a : S, P.selfLoopReadProb t sigmaTilde p k m a = 1 := by
  unfold selfLoopReadProb
  rw [Finset.sum_comm]
  have hstep : ∀ j ∈ Finset.range (k + 1),
      (∑ a : S, Binomial.binomPMF k p j * P.readProb t sigmaTilde j m a)
        = Binomial.binomPMF k p j := by
    intro j _
    rw [← Finset.mul_sum, P.sum_readProb_eq_one t sigmaTilde hd j m, mul_one]
  rw [Finset.sum_congr rfl hstep]
  exact Binomial.sum_binomPMF k p

/-- The **lazy-walk popular value** `selfLoopPopular p k m`: a symbol maximising the
lazy-walk reading probability `selfLoopReadProb p k m ·` over `S` (the self-loop
analogue of Dinur's Eq 4 popular opinion, w.r.t. the lazy-walk distribution). -/
noncomputable def selfLoopPopular [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) : S :=
  ((Finset.univ : Finset S).exists_max_image
    (P.selfLoopReadProb t sigmaTilde p k m) Finset.univ_nonempty).choose

/-- `selfLoopPopular` maximises `selfLoopReadProb p k m ·` over `S`. -/
theorem selfLoopReadProb_le_selfLoopPopular [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V)
    (a : S) :
    P.selfLoopReadProb t sigmaTilde p k m a ≤
      P.selfLoopReadProb t sigmaTilde p k m (P.selfLoopPopular t sigmaTilde p k m) := by
  have hspec := ((Finset.univ : Finset S).exists_max_image
    (P.selfLoopReadProb t sigmaTilde p k m) Finset.univ_nonempty).choose_spec
  exact hspec.2 a (Finset.mem_univ a)

/-- **Eq (5) in the self-loop model (argmax / averaging).** The lazy-walk popular
value's reading probability is at least the average `1/|Σ|`:

  `1/|Σ| ≤ selfLoopReadProb p k m (selfLoopPopular p k m)`.

Proof: `selfLoopReadProb p k m ·` is a distribution over `S`
(`sum_selfLoopReadProb_eq_one`) maximised by `selfLoopPopular`, so the max is at
least the average of the `|Σ|` values, which sum to `1`. -/
theorem inv_card_le_selfLoopPopular [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (hd : 0 < P.d)
    (k : ℕ) (m : V) :
    (Fintype.card S : ℝ)⁻¹ ≤
      P.selfLoopReadProb t sigmaTilde p k m (P.selfLoopPopular t sigmaTilde p k m) := by
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  set σm := P.selfLoopPopular t sigmaTilde p k m with hσm
  -- 1 = ∑_a selfLoopReadProb a ≤ ∑_a selfLoopReadProb σm = |Σ| · selfLoopReadProb σm
  have hsum : (1 : ℝ) ≤ (Fintype.card S : ℝ) * P.selfLoopReadProb t sigmaTilde p k m σm := by
    calc (1 : ℝ) = ∑ a : S, P.selfLoopReadProb t sigmaTilde p k m a :=
          (P.sum_selfLoopReadProb_eq_one t sigmaTilde p hd k m).symm
      _ ≤ ∑ _a : S, P.selfLoopReadProb t sigmaTilde p k m σm :=
          Finset.sum_le_sum fun a _ =>
            P.selfLoopReadProb_le_selfLoopPopular t sigmaTilde p k m a
      _ = (Fintype.card S : ℝ) * P.selfLoopReadProb t sigmaTilde p k m σm := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [inv_le_iff_one_le_mul₀ hcardS, mul_comm]
  exact hsum

/-- **The fixed anchor decoder.** The decoded assignment obtained by evaluating the
lazy-walk plurality `selfLoopPopular` at the fixed radius `ballRadius t`, rather than at an
`i`-dependent length. The anchor Eq-(4)/Eq-(9) bounds of `PCP.Dinur.SelfLoop.Powering`
decode to it: they reach `selfLoopPopularOpinion` through the symbol-uniform comparison
`selfLoopBridge_ratio_uniform` (a bound that holds for every symbol simultaneously, not
just the length-`i` argmax), and so do not need the hypothesis, false in general, that the
argmax of `selfLoopPopular` is independent of the length `k`. -/
noncomputable def selfLoopPopularOpinion [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) : Assignment V S :=
  fun m => P.selfLoopPopular t sigmaTilde p (ballRadius t) m

/-- `selfLoopPopularOpinion` is `selfLoopPopular` evaluated at the fixed radius
`ballRadius t`, so `inv_card_le_selfLoopPopular` at that radius transports directly:
the anchor decoder's reading probability is at least the average `1/|Σ|`. -/
theorem inv_card_le_selfLoopPopularOpinion [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (hd : 0 < P.d) (m : V) :
    (Fintype.card S : ℝ)⁻¹ ≤
      P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
        (P.selfLoopPopularOpinion t sigmaTilde p m) := by
  unfold selfLoopPopularOpinion
  exact P.inv_card_le_selfLoopPopular t sigmaTilde p hd (ballRadius t) m

/-! ## The self-loop Eq-(9) probability bound

Combining the comparison `selfLoopBridge_ratio` with the argmax bound
`inv_card_le_selfLoopPopular` gives the self-loop analogue of Dinur's Eq (9): the
length-`(i-1)` lazy-walk reading probability of `m` at the lazy-walk popular value is at
least `τ/|Σ|`. The bound below needs no comparison hypothesis like `hbridge` of
`eq9_prefix_bound_of_bridge`, but it assumes that the popular values at the two lengths
agree, which is false in general; the anchor bounds of `PCP.Dinur.SelfLoop.Powering` avoid
this by decoding with `selfLoopPopularOpinion`. -/

set_option linter.unusedVariables false in
/-- **The self-loop Eq-(9) probability bound.** Fix `p ∈ (0,1)`, `c > 0` and two lengths
`n ≤ m₂` (in the application `n = i-1` and `m₂ = ballRadius t`), and assume `hpop`: the
lazy-walk popular value of `m` is the same at lengths `n` and `m₂`. Then there are
`0 < τ < 1` (Lemma 6.4's constant) and `n₀` such that, whenever
`n₀ < n - √n ≤ m₂ < n + √n` and `inSelfLoopWindow p c n m₂` hold,

  `τ/|Σ| ≤ selfLoopReadProb p n m (selfLoopPopular p n m)`.

Proof: `selfLoopBridge_ratio` lower-bounds the length-`n` reading probability at the popular
value by `τ ·` its length-`m₂` value, which `inv_card_le_selfLoopPopular` bounds below by
`τ · (1/|Σ|)`. As in `selfLoopBridge_ratio`, `n₀` is chosen after `n` and `m₂`, so the
statement is satisfied trivially by any `n₀ ≥ n - √n`. -/
theorem selfLoop_eq9_prob_bound [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d) (m : V) (n m₂ : ℕ)
    (hnm : n ≤ m₂)
    (hpop : P.selfLoopPopular t sigmaTilde p m₂ m =
      P.selfLoopPopular t sigmaTilde p n m) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m₂ : ℝ) →
        (m₂ : ℝ) < (n : ℝ) + Real.sqrt n →
        inSelfLoopWindow p c (n : ℝ) m₂ →
          τ * (Fintype.card S : ℝ)⁻¹ ≤
            P.selfLoopReadProb t sigmaTilde p n m
              (P.selfLoopPopular t sigmaTilde p n m) := by
  have hbr := P.selfLoopBridge_ratio t sigmaTilde hp0 hp1 hc hd m
    (P.selfLoopPopular t sigmaTilde p n m) n m₂ hnm
  obtain ⟨τ, hτ0, hτ1, n₀, hbr⟩ := hbr
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0 hwin1 hwin2 hwin
  have hbridge := hbr hn0 hwin1 hwin2 hwin
  -- argmax at length m₂ for the m₂-popular value, which equals the length-`n` one.
  have hargmax : (Fintype.card S : ℝ)⁻¹ ≤
      P.selfLoopReadProb t sigmaTilde p m₂ m
        (P.selfLoopPopular t sigmaTilde p n m) := by
    rw [← hpop]
    exact P.inv_card_le_selfLoopPopular t sigmaTilde p hd m₂ m
  -- τ/|Σ| ≤ τ · selfLoopReadProb m₂ ≤ selfLoopReadProb n
  calc τ * (Fintype.card S : ℝ)⁻¹
      ≤ τ * P.selfLoopReadProb t sigmaTilde p m₂ m
          (P.selfLoopPopular t sigmaTilde p n m) :=
        mul_le_mul_of_nonneg_left hargmax (le_of_lt hτ0)
    _ ≤ P.selfLoopReadProb t sigmaTilde p n m
          (P.selfLoopPopular t sigmaTilde p n m) := hbridge

end PoweringData

end
end PCP.Dinur
