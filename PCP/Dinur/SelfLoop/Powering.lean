import PCP.Dinur.SelfLoop.WalkModel

/-!
# Self-loop walk counts and the Eq-(9) count bounds (Dinur §6.1)

`PCP.Dinur.SelfLoop.WalkModel` defines the lazy (self-loop) reading **probability**
`selfLoopReadProb p k m a` as a binomial mixture and proves:

* `sum_selfLoopReadProb_eq_one`: it is a probability distribution over the alphabet `S`;
* `inv_card_le_selfLoopPopular`: its maximizer `selfLoopPopular` has reading
  probability `≥ 1/|Σ|` (the self-loop version of the Eq-(5) argmax);
* `selfLoopBridge_ratio` / `selfLoop_eq9_prob_bound`: the self-loop binomial comparison
  of two lengths, and the per-vertex Eq-(9) **probability** lower bound
  `τ/|Σ| ≤ selfLoopReadProb p (i-1) m (selfLoopPopular …)`.

This file converts these probability statements into walk *counts*, with the shape of the
loopless `prefixVertexMatch`/`suffixVertexMatch`
(`PCP.Dinur.Amplification.FirstMomentFactorization`), as needed for the first moment
bound `expectNi ≥ c0²·ρ` on the lazy walk space.

## Main definitions and results

* **Lazy walk counts.** `selfLoopReadCount p k m a := dᵏ · selfLoopReadProb p k m a`,
  the lazy-walk reading *count* (the self-loop analogue of the loopless
  `readCount k m a`), with `selfLoopReadCount_eq` (the `rfl` identity
  `selfLoopReadCount = dᵏ · selfLoopReadProb`), `selfLoopReadCount_nonneg`, and
  `sum_selfLoopReadCount_eq_pow` (`∑_a selfLoopReadCount p k m a = dᵏ`, from
  `sum_selfLoopReadProb_eq_one`).

* **The self-loop per-vertex marginals and their Eq-(9) lower bounds.**
  `selfLoopPrefixVertexMatch p i m := selfLoopReadCount p (i-1) m (selfLoopPopular …)`
  and `selfLoopSuffixVertexMatch p i m' := selfLoopReadCount p (t-i) m' (selfLoopPopular …)`,
  with ball-restricted (`Seated`) and `σ`-generic (`On`) variants. Their Eq-(9) lower bounds
  `(τ/|Σ|)·d^{i-1} ≤ selfLoopPrefixVertexMatch …` follow from `selfLoop_eq9_prob_bound`
  by multiplying by `dᵏ > 0`. Several versions are proved, under successively weaker side
  conditions: the full-support bounds assuming `SelfLoopWindowInputs`, the anchor bounds
  decoding to the fixed symbol `selfLoopPopularOpinion`, and the restricted-window bounds
  (`_v2`, `_v3`) that control the binomial tail by Chebyshev instead.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Lazy walk counts -/

/-- **Lazy-walk reading count.** The self-loop analogue
of the loopless `readCount k m a`: the lazy-walk reading *count* of `m` at symbol
`a`, defined as `dᵏ` times the lazy-walk reading *probability*
`selfLoopReadProb p k m a`. In the lazy walk model there are `dᵏ` length-`k` lazy
walks from `m`, and a `selfLoopReadProb`-fraction of them read `m` at `a`, so this
is their count. -/
noncomputable def selfLoopReadCount [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) (a : S) :
    ℝ :=
  (P.d : ℝ) ^ k * P.selfLoopReadProb t sigmaTilde p k m a

omit [Fintype S] in
/-- **Row-marginal identity (definitional).** `selfLoopReadCount p k m a` is
`dᵏ · selfLoopReadProb p k m a`: the count is the probability times the total
lazy-walk count. -/
theorem selfLoopReadCount_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) (a : S) :
    P.selfLoopReadCount t sigmaTilde p k m a =
      (P.d : ℝ) ^ k * P.selfLoopReadProb t sigmaTilde p k m a := rfl

/-- **Ball-restricted lazy-walk reading count** (Dinur Def 6.1): the analogue of
`selfLoopReadCount` for opinions defined inside the ball, `dᵏ` times the *seated* lazy-walk
reading probability `selfLoopReadProbSeated`. -/
noncomputable def selfLoopReadCountSeated [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V) (a : S) :
    ℝ :=
  (P.d : ℝ) ^ k * P.selfLoopReadProbSeated t sigmaTilde p k m a

omit [Fintype S] in
/-- **The ball restriction does not change the lazy reading count for `k ≤ ballRadius t`**,
by `selfLoopReadProbSeated_eq_selfLoopReadProb`. -/
theorem selfLoopReadCountSeated_eq_selfLoopReadCount [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V)
    (a : S) (hk : k ≤ ballRadius t) :
    P.selfLoopReadCountSeated t sigmaTilde p k m a =
      P.selfLoopReadCount t sigmaTilde p k m a := by
  unfold selfLoopReadCountSeated selfLoopReadCount
  rw [P.selfLoopReadProbSeated_eq_selfLoopReadProb t sigmaTilde p k m a hk]

omit [Fintype S] in
/-- The seated lazy-walk reading count is nonnegative (for `0 ≤ p ≤ 1`, `d > 0`). -/
theorem selfLoopReadCountSeated_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hd : 0 < P.d) (k : ℕ) (m : V) (a : S) :
    0 ≤ P.selfLoopReadCountSeated t sigmaTilde p k m a := by
  unfold selfLoopReadCountSeated
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  exact mul_nonneg (by positivity)
    (P.selfLoopReadProbSeated_nonneg t sigmaTilde hp0 hp1 hd k m a)

omit [Fintype S] in
/-- The lazy-walk reading count is nonnegative (for `0 ≤ p ≤ 1`, `d > 0`). -/
theorem selfLoopReadCount_nonneg [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hd : 0 < P.d) (k : ℕ) (m : V) (a : S) :
    0 ≤ P.selfLoopReadCount t sigmaTilde p k m a := by
  unfold selfLoopReadCount
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  exact mul_nonneg (by positivity)
    (P.selfLoopReadProb_nonneg t sigmaTilde hp0 hp1 hd k m a)

/-- **Total lazy walk-count `= dᵏ`.** The lazy-walk
reading counts sum over the alphabet to the full lazy-walk count `dᵏ`:
`∑_a selfLoopReadCount p k m a = dᵏ · ∑_a selfLoopReadProb p k m a = dᵏ · 1 = dᵏ`,
the self-loop analogue of the loopless `sum_readCount_eq_pow`. -/
theorem sum_selfLoopReadCount_eq_pow [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (hd : 0 < P.d)
    (k : ℕ) (m : V) :
    ∑ a : S, P.selfLoopReadCount t sigmaTilde p k m a = (P.d : ℝ) ^ k := by
  unfold selfLoopReadCount
  rw [← Finset.mul_sum, P.sum_selfLoopReadProb_eq_one t sigmaTilde p hd k m, mul_one]

/-- **Argmax of the lazy walk-count.**  `selfLoopPopular p k m` maximises the
lazy-walk reading *count* too (it maximises the probability, and the count is the
probability scaled by `dᵏ ≥ 0`). -/
theorem selfLoopReadCount_le_selfLoopPopular [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (k : ℕ) (m : V)
    (a : S) :
    P.selfLoopReadCount t sigmaTilde p k m a ≤
      P.selfLoopReadCount t sigmaTilde p k m (P.selfLoopPopular t sigmaTilde p k m) := by
  unfold selfLoopReadCount
  exact mul_le_mul_of_nonneg_left
    (P.selfLoopReadProb_le_selfLoopPopular t sigmaTilde p k m a) (by positivity)

/-! ## The self-loop per-vertex marginals -/

/-- **The self-loop prefix per-vertex marginal** at the edge-start `m = v_{i-1}`:
the lazy-walk reading count of `m` at the lazy-walk popular value, at the prefix
length `i-1`. This is the self-loop analogue of the loopless `prefixVertexMatch`
(`= readCount (i-1) m σ(m)`, `eq9_prefix_bound_of_bridge`), with the count taken in the
lazy model. -/
noncomputable def selfLoopPrefixVertexMatch [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m : V) :
    ℝ :=
  P.selfLoopReadCount t sigmaTilde p (i - 1) m
    (P.selfLoopPopular t sigmaTilde p (i - 1) m)

/-- **The `σ`-generic self-loop prefix per-vertex marginal.** Same shape as
`selfLoopPrefixVertexMatch`, reading the given assignment `σ`'s symbol at `m` instead of
the length-`(i-1)` argmax. -/
noncomputable def selfLoopPrefixVertexMatchOn [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (p : ℝ) (i : ℕ) (m : V) : ℝ :=
  P.selfLoopReadCount t sigmaTilde p (i - 1) m (σ m)

/-- `selfLoopPrefixVertexMatch` is `selfLoopPrefixVertexMatchOn` at the `i`-dependent
decoder `fun v => selfLoopPopular p (i-1) v`. -/
theorem selfLoopPrefixVertexMatch_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m : V) :
    P.selfLoopPrefixVertexMatch t sigmaTilde p i m =
      P.selfLoopPrefixVertexMatchOn t sigmaTilde
        (fun v => P.selfLoopPopular t sigmaTilde p (i - 1) v) p i m := rfl

/-- **The self-loop suffix per-vertex marginal** at the post-edge vertex `m' = v_i`:
the lazy-walk reading count of `m'` at the lazy-walk popular value, at the suffix
length `t-i`.  Symmetric to `selfLoopPrefixVertexMatch`. -/
noncomputable def selfLoopSuffixVertexMatch [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m' : V) :
    ℝ :=
  P.selfLoopReadCount t sigmaTilde p (t - i) m'
    (P.selfLoopPopular t sigmaTilde p (t - i) m')

/-- **The `σ`-generic self-loop suffix per-vertex marginal.** Same shape as
`selfLoopSuffixVertexMatch`, reading the given assignment `σ`'s symbol at `m'` instead of
the length-`(t-i)` argmax. -/
noncomputable def selfLoopSuffixVertexMatchOn [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (p : ℝ) (i : ℕ) (m' : V) : ℝ :=
  P.selfLoopReadCount t sigmaTilde p (t - i) m' (σ m')

/-- `selfLoopSuffixVertexMatch` is `selfLoopSuffixVertexMatchOn` at the `i`-dependent
decoder `fun v => selfLoopPopular p (t-i) v`. -/
theorem selfLoopSuffixVertexMatch_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m' : V) :
    P.selfLoopSuffixVertexMatch t sigmaTilde p i m' =
      P.selfLoopSuffixVertexMatchOn t sigmaTilde
        (fun v => P.selfLoopPopular t sigmaTilde p (t - i) v) p i m' := rfl

/-- **The ball-restricted self-loop prefix per-vertex marginal** (Dinur Def 6.1): the
seated reading count of `m` at the lazy-walk popular value, at prefix length `i-1`. It
matches the ball conjunct of `hitByEdgeSL` in `lazyNi`. -/
noncomputable def selfLoopPrefixVertexMatchSeated [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m : V) :
    ℝ :=
  P.selfLoopReadCountSeated t sigmaTilde p (i - 1) m
    (P.selfLoopPopular t sigmaTilde p (i - 1) m)

/-- **The `σ`-generic ball-restricted self-loop prefix per-vertex marginal.** Same shape as
`selfLoopPrefixVertexMatchSeated`, reading the given assignment `σ`'s symbol at `m`. -/
noncomputable def selfLoopPrefixVertexMatchSeatedOn [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (p : ℝ) (i : ℕ) (m : V) : ℝ :=
  P.selfLoopReadCountSeated t sigmaTilde p (i - 1) m (σ m)

/-- `selfLoopPrefixVertexMatchSeated` is `selfLoopPrefixVertexMatchSeatedOn` at the
`i`-dependent decoder `fun v => selfLoopPopular p (i-1) v`. -/
theorem selfLoopPrefixVertexMatchSeated_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m : V) :
    P.selfLoopPrefixVertexMatchSeated t sigmaTilde p i m =
      P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde
        (fun v => P.selfLoopPopular t sigmaTilde p (i - 1) v) p i m := rfl

/-- **The ball-restricted self-loop suffix per-vertex marginal** (Dinur Def 6.1).
Symmetric to `selfLoopPrefixVertexMatchSeated`; matches the second ball conjunct of
`hitByEdgeSL`. -/
noncomputable def selfLoopSuffixVertexMatchSeated [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m' : V) :
    ℝ :=
  P.selfLoopReadCountSeated t sigmaTilde p (t - i) m'
    (P.selfLoopPopular t sigmaTilde p (t - i) m')

/-- **The `σ`-generic ball-restricted self-loop suffix per-vertex marginal.** Same shape as
`selfLoopSuffixVertexMatchSeated`, reading the given assignment `σ`'s symbol at `m'`. -/
noncomputable def selfLoopSuffixVertexMatchSeatedOn [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (p : ℝ) (i : ℕ) (m' : V) : ℝ :=
  P.selfLoopReadCountSeated t sigmaTilde p (t - i) m' (σ m')

/-- `selfLoopSuffixVertexMatchSeated` is `selfLoopSuffixVertexMatchSeatedOn` at the
`i`-dependent decoder `fun v => selfLoopPopular p (t-i) v`. -/
theorem selfLoopSuffixVertexMatchSeated_eq_on [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m' : V) :
    P.selfLoopSuffixVertexMatchSeated t sigmaTilde p i m' =
      P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde
        (fun v => P.selfLoopPopular t sigmaTilde p (t - i) v) p i m' := rfl

/-- **On-window equality of the seated and ball-free prefix marginals.** For
`i - 1 ≤ ballRadius t` every walk of length `i - 1` stays inside the ball, so the
ball-restricted marginal coincides with the ball-free one
(`selfLoopReadCountSeated_eq_selfLoopReadCount`). The seated marginal does filter by the
ball in general; this is the formal content of Dinur's "opinion defined in the ball" at
lengths below the radius. -/
theorem selfLoopPrefixVertexMatchSeated_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m : V)
    (hi : i - 1 ≤ ballRadius t) :
    P.selfLoopPrefixVertexMatchSeated t sigmaTilde p i m =
      P.selfLoopPrefixVertexMatch t sigmaTilde p i m := by
  unfold selfLoopPrefixVertexMatchSeated selfLoopPrefixVertexMatch
  rw [P.selfLoopReadCountSeated_eq_selfLoopReadCount t sigmaTilde p (i - 1) m _ hi]

omit [Fintype S] in
/-- **The `σ`-generic on-window equality of the seated and ball-free prefix
marginals.** Same underlying fact as `selfLoopPrefixVertexMatchSeated_eq`
(`selfLoopReadCountSeated_eq_selfLoopReadCount` holds for every symbol), applied at the
symbol `σ m`. -/
theorem selfLoopPrefixVertexMatchSeated_eq_On [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) (p : ℝ)
    (i : ℕ) (m : V) (hi : i - 1 ≤ ballRadius t) :
    P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde σ p i m =
      P.selfLoopPrefixVertexMatchOn t sigmaTilde σ p i m := by
  unfold selfLoopPrefixVertexMatchSeatedOn selfLoopPrefixVertexMatchOn
  rw [P.selfLoopReadCountSeated_eq_selfLoopReadCount t sigmaTilde p (i - 1) m _ hi]

/-- **On-window equality of the seated and ball-free suffix marginals.** Symmetric to
`selfLoopPrefixVertexMatchSeated_eq`, for `t - i ≤ ballRadius t`. -/
theorem selfLoopSuffixVertexMatchSeated_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (p : ℝ) (i : ℕ) (m' : V)
    (hi : t - i ≤ ballRadius t) :
    P.selfLoopSuffixVertexMatchSeated t sigmaTilde p i m' =
      P.selfLoopSuffixVertexMatch t sigmaTilde p i m' := by
  unfold selfLoopSuffixVertexMatchSeated selfLoopSuffixVertexMatch
  rw [P.selfLoopReadCountSeated_eq_selfLoopReadCount t sigmaTilde p (t - i) m' _ hi]

omit [Fintype S] in
/-- **The `σ`-generic on-window equality of the seated and ball-free suffix
marginals.** Symmetric to `selfLoopPrefixVertexMatchSeated_eq_On`. -/
theorem selfLoopSuffixVertexMatchSeated_eq_On [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) (p : ℝ)
    (i : ℕ) (m' : V) (hi : t - i ≤ ballRadius t) :
    P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde σ p i m' =
      P.selfLoopSuffixVertexMatchOn t sigmaTilde σ p i m' := by
  unfold selfLoopSuffixVertexMatchSeatedOn selfLoopSuffixVertexMatchOn
  rw [P.selfLoopReadCountSeated_eq_selfLoopReadCount t sigmaTilde p (t - i) m' _ hi]

/-- **The self-loop Eq-(9) support conditions** at a prefix length `n := i-1` (resp.
`n := t-i` for the suffix): the binomial-concentration side conditions used by
`selfLoop_eq9_prob_bound`, namely the size and window relations between the two lengths
`n` and `m₂ := ballRadius t` for the threshold `n₀` of the comparison, and the mixture
support condition `inSelfLoopWindow`. The latter asks for `|j - p·n| ≤ c·√n` at *every*
`j ≤ m₂`, including `j = 0`, so it forces `p·n ≤ c·√n` and fails once `n > (c/p)²`; the
bounds that assume this structure are therefore vacuous for long walks, and the
restricted-window bounds later in this file do not assume it. (The length-stability of the
lazy-walk popular value, `selfLoopPopular m₂ = selfLoopPopular n`, is the separate
hypothesis `hpop` of the Eq-(9) lemmas.) `p c` are the self-loop probability and the
Lemma-6.4 window slack; `n m₂` the two lengths; `n₀` the threshold. -/
structure SelfLoopWindowInputs (p c : ℝ) (n m₂ : ℕ) (n₀ : ℝ) : Prop where
  /-- The threshold relation `n₀ < n - √n`. -/
  hn0 : n₀ < (n : ℝ) - Real.sqrt n
  /-- The lower window relation `n - √n ≤ m₂`. -/
  hwin1 : (n : ℝ) - Real.sqrt n ≤ (m₂ : ℝ)
  /-- The upper window relation `m₂ < n + √n`. -/
  hwin2 : (m₂ : ℝ) < (n : ℝ) + Real.sqrt n
  /-- The mixture support condition on the common window `range (m₂+1)`. -/
  hwin : inSelfLoopWindow p c (n : ℝ) m₂

/-! ### The uniform-`τ` self-loop bridge and Eq-(9) probability bound

`selfLoopBridge_ratio`/`selfLoop_eq9_prob_bound` each state Lemma 6.4's constant
`τ` inside an existential, so the `τ` they produce is, formally, vertex- and
symbol-dependent. But Lemma 6.4's `τ`, `n₀` come from `lemma_6_4_pointwise hp0 hp1 hc`
and depend only on `p, c`; they are uniform across the vertex `m`, the symbol `a`, and the
lengths. The first-moment sum needs one `τ` for the whole edge sum, so the comparison is
restated here with `τ` chosen first and quantified over all `m, a` simultaneously (same
proof as `selfLoopBridge_ratio`). -/

omit [Fintype S] in
/-- **Uniform-`τ` self-loop bridge ratio.**  One Lemma-6.4 constant `τ ∈ (0,1)` and
threshold `n₀` work for *every* vertex `m` and symbol `a`: on the size+window
relations, `τ · selfLoopReadProb p m₂ m a ≤ selfLoopReadProb p n m a`.  Proven exactly
as `selfLoopBridge_ratio`, but with `τ, n₀` from `lemma_6_4_pointwise` (which is
`m`/`a`-independent) extracted *before* the `∀ m a` quantifier. -/
theorem selfLoopBridge_ratio_uniform [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d) (n m₂ : ℕ) (hnm : n ≤ m₂) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m₂ : ℝ) →
        (m₂ : ℝ) < (n : ℝ) + Real.sqrt n →
        inSelfLoopWindow p c (n : ℝ) m₂ →
          ∀ (m : V) (a : S),
            τ * P.selfLoopReadProb t sigmaTilde p m₂ m a
              ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0 hwin1 hwin2 hwin m a
  -- align both probabilities onto the common window `range (m₂+1)` and apply the
  -- pointwise weight ratio termwise (the mixture weights `readProb j m a ≥ 0`).
  rw [P.selfLoopReadProb_eq_sum_range t sigmaTilde p hnm m a,
    P.selfLoopReadProb_eq_sum_range t sigmaTilde p (le_refl m₂) m a]
  refine Binomial.windowed_mixture_ratio (Finset.range (m₂ + 1))
    (fun j => Binomial.binomPMF n p j) (fun j => Binomial.binomPMF m₂ p j)
    (fun j => P.readProb t sigmaTilde j m a)
    (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a) ?_
  intro j hj
  obtain ⟨hjwin, hjm⟩ := hwin j hj
  exact hpt n m₂ hn0 hwin1 hwin2 j hjwin hjm

/-- **Uniform-`τ` self-loop Eq-(9) probability bound.** A single Lemma-6.4 constant
`τ ∈ (0,1)` and threshold `n₀` give, for *every* vertex `m`, the per-vertex Eq-(9)
probability bound `τ/|Σ| ≤ selfLoopReadProb p n m (selfLoopPopular …)`, provided the
lazy-walk popular value is length-stable at `m` (`hpop m`) and the binomial support
conditions hold. Proved from `selfLoopBridge_ratio_uniform` and the uniform argmax
`inv_card_le_selfLoopPopular`, as `selfLoop_eq9_prob_bound` but with `τ` chosen first. -/
theorem selfLoop_eq9_prob_bound_uniform [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d) (n m₂ : ℕ) (hnm : n ≤ m₂)
    (hpop : ∀ m : V, P.selfLoopPopular t sigmaTilde p m₂ m =
      P.selfLoopPopular t sigmaTilde p n m) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c n m₂ n₀ →
          ∀ m : V,
            (τ / (Fintype.card S : ℝ)) ≤
              P.selfLoopReadProb t sigmaTilde p n m
                (P.selfLoopPopular t sigmaTilde p n m) := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbr⟩ :=
    P.selfLoopBridge_ratio_uniform t sigmaTilde hp0 hp1 hc hd n m₂ hnm
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hin m
  have hbridge := hbr hin.hn0 hin.hwin1 hin.hwin2 hin.hwin m
    (P.selfLoopPopular t sigmaTilde p n m)
  -- argmax at length m₂ for the m₂-popular value, which equals the length-`n` one.
  have hargmax : (Fintype.card S : ℝ)⁻¹ ≤
      P.selfLoopReadProb t sigmaTilde p m₂ m
        (P.selfLoopPopular t sigmaTilde p n m) := by
    rw [← hpop m]
    exact P.inv_card_le_selfLoopPopular t sigmaTilde p hd m₂ m
  -- τ/|Σ| ≤ τ · selfLoopReadProb m₂ ≤ selfLoopReadProb n
  rw [div_eq_mul_inv]
  calc τ * (Fintype.card S : ℝ)⁻¹
      ≤ τ * P.selfLoopReadProb t sigmaTilde p m₂ m
          (P.selfLoopPopular t sigmaTilde p n m) :=
        mul_le_mul_of_nonneg_left hargmax (le_of_lt hτ0)
    _ ≤ P.selfLoopReadProb t sigmaTilde p n m
          (P.selfLoopPopular t sigmaTilde p n m) := hbridge

/-- **The self-loop Eq-(9) prefix count bound.** Multiplying the probability bound
`selfLoop_eq9_prob_bound` (`τ/|Σ| ≤ selfLoopReadProb p (i-1) m (selfLoopPopular …)`) by
`d^{i-1} > 0` gives the per-vertex *count* lower bound

  `(τ/|Σ|) · d^{i-1} ≤ selfLoopPrefixVertexMatch p i m`,

with Dinur's constant `c0 = τ/|Σ|`. Unlike `eq9_prefix_bound_of_bridge`, which takes the
binomial comparison as a hypothesis `hbridge`, this uses the proved comparison
`selfLoopBridge_ratio`; the remaining hypotheses are the support conditions
`SelfLoopWindowInputs`. -/
theorem selfLoop_eq9_prefix_count_bound [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d) (m : V)
    (hir : i - 1 ≤ ballRadius t)
    (hpop : P.selfLoopPopular t sigmaTilde p (ballRadius t) m =
      P.selfLoopPopular t sigmaTilde p (i - 1) m) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c (i - 1) (ballRadius t) n₀ →
          (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1) ≤
            P.selfLoopPrefixVertexMatch t sigmaTilde p i m := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbound⟩ :=
    P.selfLoop_eq9_prob_bound t sigmaTilde hp0 hp1 hc hd m (i - 1) (ballRadius t) hir hpop
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hin
  have hprob := hbound hin.hn0 hin.hwin1 hin.hwin2 hin.hwin
  -- count = d^{i-1} · prob; multiply the probability bound by d^{i-1} ≥ 0.
  unfold selfLoopPrefixVertexMatch selfLoopReadCount
  have hdpow : (0 : ℝ) ≤ (P.d : ℝ) ^ (i - 1) := by
    have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
    positivity
  calc (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1)
      = (P.d : ℝ) ^ (i - 1) * (τ * (Fintype.card S : ℝ)⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (P.d : ℝ) ^ (i - 1) *
          P.selfLoopReadProb t sigmaTilde p (i - 1) m
            (P.selfLoopPopular t sigmaTilde p (i - 1) m) :=
        mul_le_mul_of_nonneg_left hprob hdpow

/-- **The self-loop Eq-(9) suffix count bound.** Symmetric to
`selfLoop_eq9_prefix_count_bound`, at the suffix length `t-i`:

  `(τ/|Σ|) · d^{t-i} ≤ selfLoopSuffixVertexMatch p i m'`,

by multiplying `selfLoop_eq9_prob_bound` (at length `t-i`) by `d^{t-i} > 0`. -/
theorem selfLoop_eq9_suffix_count_bound [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d) (m' : V)
    (hir : t - i ≤ ballRadius t)
    (hpop : P.selfLoopPopular t sigmaTilde p (ballRadius t) m' =
      P.selfLoopPopular t sigmaTilde p (t - i) m') :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c (t - i) (ballRadius t) n₀ →
          (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i) ≤
            P.selfLoopSuffixVertexMatch t sigmaTilde p i m' := by
  obtain ⟨τ, hτ0, hτ1, n₀, hbound⟩ :=
    P.selfLoop_eq9_prob_bound t sigmaTilde hp0 hp1 hc hd m' (t - i) (ballRadius t) hir hpop
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hin
  have hprob := hbound hin.hn0 hin.hwin1 hin.hwin2 hin.hwin
  unfold selfLoopSuffixVertexMatch selfLoopReadCount
  have hdpow : (0 : ℝ) ≤ (P.d : ℝ) ^ (t - i) := by
    have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
    positivity
  calc (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i)
      = (P.d : ℝ) ^ (t - i) * (τ * (Fintype.card S : ℝ)⁻¹) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (P.d : ℝ) ^ (t - i) *
          P.selfLoopReadProb t sigmaTilde p (t - i) m'
            (P.selfLoopPopular t sigmaTilde p (t - i) m') :=
        mul_le_mul_of_nonneg_left hprob hdpow

/-- **Uniform-`τ` self-loop Eq-(9) count bounds (both lengths, all vertices).** A single
Lemma-6.4 constant `τ ∈ (0,1)` and threshold `n₀` give, for every vertex, both the prefix
count bound (length `i-1`) and the suffix count bound (length `t-i`):

  `(τ/|Σ|)·d^{i-1} ≤ selfLoopPrefixVertexMatch p i m`  and
  `(τ/|Σ|)·d^{t-i} ≤ selfLoopSuffixVertexMatch p i m'`.

One `τ` suffices because Lemma 6.4's constant (`lemma_6_4_pointwise`) depends only on
`p, c`, not on the length, the vertex, or the symbol, so the prefix and suffix comparisons
share it. Proved from `selfLoopBridge_ratio_uniform`, the uniform argmax
`inv_card_le_selfLoopPopular`, and scaling each probability bound by `d^{…} ≥ 0`. -/
theorem selfLoop_eq9_count_bounds_uniform [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d)
    (hirP : i - 1 ≤ ballRadius t) (hirS : t - i ≤ ballRadius t)
    (hpopP : ∀ m : V, P.selfLoopPopular t sigmaTilde p (ballRadius t) m =
      P.selfLoopPopular t sigmaTilde p (i - 1) m)
    (hpopS : ∀ m' : V, P.selfLoopPopular t sigmaTilde p (ballRadius t) m' =
      P.selfLoopPopular t sigmaTilde p (t - i) m') :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c (i - 1) (ballRadius t) n₀ →
        SelfLoopWindowInputs p c (t - i) (ballRadius t) n₀ →
          (∀ m : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatch t sigmaTilde p i m) ∧
          (∀ m' : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatch t sigmaTilde p i m') := by
  -- One uniform constant `τ, n₀` from `lemma_6_4_pointwise` (independent of length,
  -- vertex and symbol), shared by both the prefix (length `i-1`) and suffix
  -- (length `t-i`) comparisons via `windowed_mixture_ratio`.
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc
  -- A single comparison schema instantiated at either length pair `(n, ballRadius t)`.
  have hbr : ∀ (n : ℕ), n ≤ ballRadius t →
      n₀ < (n : ℝ) - Real.sqrt n →
      (n : ℝ) - Real.sqrt n ≤ ((ballRadius t : ℕ) : ℝ) →
      ((ballRadius t : ℕ) : ℝ) < (n : ℝ) + Real.sqrt n →
      inSelfLoopWindow p c (n : ℝ) (ballRadius t) →
        ∀ (m : V) (a : S),
          τ * P.selfLoopReadProb t sigmaTilde p (ballRadius t) m a
            ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
    intro n hn hn0 hwin1 hwin2 hwin m a
    rw [P.selfLoopReadProb_eq_sum_range t sigmaTilde p hn m a,
      P.selfLoopReadProb_eq_sum_range t sigmaTilde p (le_refl (ballRadius t)) m a]
    refine Binomial.windowed_mixture_ratio (Finset.range (ballRadius t + 1))
      (fun j => Binomial.binomPMF n p j) (fun j => Binomial.binomPMF (ballRadius t) p j)
      (fun j => P.readProb t sigmaTilde j m a)
      (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a) ?_
    intro j hj
    obtain ⟨hjwin, hjm⟩ := hwin j hj
    exact hpt n (ballRadius t) hn0 hwin1 hwin2 j hjwin hjm
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hinP hinS
  have hbrP := hbr (i - 1) hirP hinP.hn0 hinP.hwin1 hinP.hwin2 hinP.hwin
  have hbrS := hbr (t - i) hirS hinS.hn0 hinS.hwin1 hinS.hwin2 hinS.hwin
  refine ⟨?_, ?_⟩
  · -- prefix: τ/|Σ| ≤ prob, scale by d^{i-1}.
    intro m
    have hprob : (τ / (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p (i - 1) m
          (P.selfLoopPopular t sigmaTilde p (i - 1) m) := by
      have hbridge := hbrP m (P.selfLoopPopular t sigmaTilde p (i - 1) m)
      have hargmax : (Fintype.card S : ℝ)⁻¹ ≤
          P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
            (P.selfLoopPopular t sigmaTilde p (i - 1) m) := by
        rw [← hpopP m]; exact P.inv_card_le_selfLoopPopular t sigmaTilde p hd (ballRadius t) m
      rw [div_eq_mul_inv]
      calc τ * (Fintype.card S : ℝ)⁻¹
          ≤ τ * P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
              (P.selfLoopPopular t sigmaTilde p (i - 1) m) :=
            mul_le_mul_of_nonneg_left hargmax (le_of_lt hτ0)
        _ ≤ _ := hbridge
    unfold selfLoopPrefixVertexMatch selfLoopReadCount
    calc (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1)
        = (P.d : ℝ) ^ (i - 1) * (τ / (Fintype.card S : ℝ)) := by ring
      _ ≤ (P.d : ℝ) ^ (i - 1) *
            P.selfLoopReadProb t sigmaTilde p (i - 1) m
              (P.selfLoopPopular t sigmaTilde p (i - 1) m) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
  · -- suffix: τ/|Σ| ≤ prob, scale by d^{t-i}.
    intro m'
    have hprob : (τ / (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p (t - i) m'
          (P.selfLoopPopular t sigmaTilde p (t - i) m') := by
      have hbridge := hbrS m' (P.selfLoopPopular t sigmaTilde p (t - i) m')
      have hargmax : (Fintype.card S : ℝ)⁻¹ ≤
          P.selfLoopReadProb t sigmaTilde p (ballRadius t) m'
            (P.selfLoopPopular t sigmaTilde p (t - i) m') := by
        rw [← hpopS m']; exact P.inv_card_le_selfLoopPopular t sigmaTilde p hd (ballRadius t) m'
      rw [div_eq_mul_inv]
      calc τ * (Fintype.card S : ℝ)⁻¹
          ≤ τ * P.selfLoopReadProb t sigmaTilde p (ballRadius t) m'
              (P.selfLoopPopular t sigmaTilde p (t - i) m') :=
            mul_le_mul_of_nonneg_left hargmax (le_of_lt hτ0)
        _ ≤ _ := hbridge
    unfold selfLoopSuffixVertexMatch selfLoopReadCount
    calc (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ (t - i) * (τ / (Fintype.card S : ℝ)) := by ring
      _ ≤ (P.d : ℝ) ^ (t - i) *
            P.selfLoopReadProb t sigmaTilde p (t - i) m'
              (P.selfLoopPopular t sigmaTilde p (t - i) m') :=
          mul_le_mul_of_nonneg_left hprob (by positivity)

/-- **Uniform-`τ` self-loop Eq-(9) count bounds for the ball-restricted marginals.** The
seated analogue (Dinur Def 6.1) of `selfLoop_eq9_count_bounds_uniform`: the per-vertex
Eq-(9) lower bounds hold for the *ball-restricted* marginals
`selfLoopPrefixVertexMatchSeated`/`selfLoopSuffixVertexMatchSeated`.

The off-ball mass is handled not by the `1/(2|Σ|)` window correction of Dinur's proof
but by equality on the middle window: the hypotheses `hirP : i-1 ≤ ballRadius t`,
`hirS : t-i ≤ ballRadius t` (already required by `selfLoop_eq9_count_bounds_uniform`) put
every prefix/suffix length inside the ball radius, so by `…Seated_eq` the seated marginal
equals the ball-free one and the off-ball mass is zero. Proved by reduction to
`selfLoop_eq9_count_bounds_uniform` via `selfLoop{Prefix,Suffix}VertexMatchSeated_eq`. -/
theorem selfLoop_eq9_count_bounds_seated_uniform [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d)
    (hirP : i - 1 ≤ ballRadius t) (hirS : t - i ≤ ballRadius t)
    (hpopP : ∀ m : V, P.selfLoopPopular t sigmaTilde p (ballRadius t) m =
      P.selfLoopPopular t sigmaTilde p (i - 1) m)
    (hpopS : ∀ m' : V, P.selfLoopPopular t sigmaTilde p (ballRadius t) m' =
      P.selfLoopPopular t sigmaTilde p (t - i) m') :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c (i - 1) (ballRadius t) n₀ →
        SelfLoopWindowInputs p c (t - i) (ballRadius t) n₀ →
          (∀ m : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatchSeated t sigmaTilde p i m) ∧
          (∀ m' : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatchSeated t sigmaTilde p i m') := by
  obtain ⟨τ, hτ0, hτ1, n₀, hb⟩ :=
    P.selfLoop_eq9_count_bounds_uniform t sigmaTilde i hp0 hp1 hc hd hirP hirS hpopP hpopS
  refine ⟨τ, hτ0, hτ1, n₀, fun hP hS => ?_⟩
  obtain ⟨hpf, hsf⟩ := hb hP hS
  refine ⟨fun m => ?_, fun m' => ?_⟩
  · rw [P.selfLoopPrefixVertexMatchSeated_eq t sigmaTilde p i m hirP]; exact hpf m
  · rw [P.selfLoopSuffixVertexMatchSeated_eq t sigmaTilde p i m' hirS]; exact hsf m'

/-! ## Anchor Eq-(9) count bounds, without `hpop`

`selfLoop_eq9_count_bounds_uniform`/`selfLoop_eq9_count_bounds_seated_uniform` above
assume that the argmax does not depend on the radius, `hpopP`/`hpopS`
(`selfLoopPopular (ballRadius t) m = selfLoopPopular (i-1) m`, etc.), which need not hold:
the argmax can move with the radius. The bounds below decode instead to the fixed anchor
`selfLoopPopularOpinion t sigmaTilde p` (`selfLoopPopular` at the fixed radius
`ballRadius t`) rather than the `i`-dependent length-`(i-1)`/length-`(t-i)` argmax. The
symbol-uniform comparison `selfLoopBridge_ratio_uniform` lower-bounds the reading
probability of *every* symbol, so it applies directly to the anchor symbol without any
argmax-stability hypothesis. -/

/-- **Anchor Eq-(9) count bounds (both lengths, all vertices), without `hpop`.** The
analogue of `selfLoop_eq9_count_bounds_uniform` decoding to the fixed anchor
`selfLoopPopularOpinion t sigmaTilde p` (rather than the `i`-dependent `selfLoopPopular`
argmax), so the radius-independence hypotheses `hpopP`/`hpopS` are not needed: the
symbol-uniform comparison `selfLoopBridge_ratio_uniform` lower-bounds `selfLoopReadProb` at
the anchor symbol directly, and `inv_card_le_selfLoopPopularOpinion` gives that the anchor's
reading probability at the fixed radius `ballRadius t` is `≥ 1/|Σ|` by definition. The
remaining hypotheses are `SelfLoopWindowInputs`. -/
theorem selfLoop_eq9_count_bounds_anchor [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d)
    (hirP : i - 1 ≤ ballRadius t) (hirS : t - i ≤ ballRadius t) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c (i - 1) (ballRadius t) n₀ →
        SelfLoopWindowInputs p c (t - i) (ballRadius t) n₀ →
          (∀ m : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatchOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m) ∧
          (∀ m' : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatchOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m') := by
  -- One uniform constant `τ, n₀` from `lemma_6_4_pointwise`, shared by both
  -- the prefix (length `i-1`) and suffix (length `t-i`) comparisons, as in
  -- `selfLoop_eq9_count_bounds_uniform` (the `hbr` schema holds for every symbol, so it
  -- applies unchanged to the anchor symbol).
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc
  have hbr : ∀ (n : ℕ), n ≤ ballRadius t →
      n₀ < (n : ℝ) - Real.sqrt n →
      (n : ℝ) - Real.sqrt n ≤ ((ballRadius t : ℕ) : ℝ) →
      ((ballRadius t : ℕ) : ℝ) < (n : ℝ) + Real.sqrt n →
      inSelfLoopWindow p c (n : ℝ) (ballRadius t) →
        ∀ (m : V) (a : S),
          τ * P.selfLoopReadProb t sigmaTilde p (ballRadius t) m a
            ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
    intro n hn hn0 hwin1 hwin2 hwin m a
    rw [P.selfLoopReadProb_eq_sum_range t sigmaTilde p hn m a,
      P.selfLoopReadProb_eq_sum_range t sigmaTilde p (le_refl (ballRadius t)) m a]
    refine Binomial.windowed_mixture_ratio (Finset.range (ballRadius t + 1))
      (fun j => Binomial.binomPMF n p j) (fun j => Binomial.binomPMF (ballRadius t) p j)
      (fun j => P.readProb t sigmaTilde j m a)
      (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a) ?_
    intro j hj
    obtain ⟨hjwin, hjm⟩ := hwin j hj
    exact hpt n (ballRadius t) hn0 hwin1 hwin2 j hjwin hjm
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hinP hinS
  have hbrP := hbr (i - 1) hirP hinP.hn0 hinP.hwin1 hinP.hwin2 hinP.hwin
  have hbrS := hbr (t - i) hirS hinS.hn0 hinS.hwin1 hinS.hwin2 hinS.hwin
  refine ⟨?_, ?_⟩
  · -- prefix: τ/|Σ| ≤ prob at the fixed anchor symbol, scale by d^{i-1}.
    intro m
    have hprob : (τ / (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p (i - 1) m
          (P.selfLoopPopularOpinion t sigmaTilde p m) := by
      have hbridge := hbrP m (P.selfLoopPopularOpinion t sigmaTilde p m)
      have hargmax : (Fintype.card S : ℝ)⁻¹ ≤
          P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
            (P.selfLoopPopularOpinion t sigmaTilde p m) :=
        P.inv_card_le_selfLoopPopularOpinion t sigmaTilde p hd m
      rw [div_eq_mul_inv]
      calc τ * (Fintype.card S : ℝ)⁻¹
          ≤ τ * P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
              (P.selfLoopPopularOpinion t sigmaTilde p m) :=
            mul_le_mul_of_nonneg_left hargmax (le_of_lt hτ0)
        _ ≤ _ := hbridge
    unfold selfLoopPrefixVertexMatchOn selfLoopReadCount
    calc (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1)
        = (P.d : ℝ) ^ (i - 1) * (τ / (Fintype.card S : ℝ)) := by ring
      _ ≤ (P.d : ℝ) ^ (i - 1) *
            P.selfLoopReadProb t sigmaTilde p (i - 1) m
              (P.selfLoopPopularOpinion t sigmaTilde p m) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
  · -- suffix: τ/|Σ| ≤ prob at the fixed anchor symbol, scale by d^{t-i}.
    intro m'
    have hprob : (τ / (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p (t - i) m'
          (P.selfLoopPopularOpinion t sigmaTilde p m') := by
      have hbridge := hbrS m' (P.selfLoopPopularOpinion t sigmaTilde p m')
      have hargmax : (Fintype.card S : ℝ)⁻¹ ≤
          P.selfLoopReadProb t sigmaTilde p (ballRadius t) m'
            (P.selfLoopPopularOpinion t sigmaTilde p m') :=
        P.inv_card_le_selfLoopPopularOpinion t sigmaTilde p hd m'
      rw [div_eq_mul_inv]
      calc τ * (Fintype.card S : ℝ)⁻¹
          ≤ τ * P.selfLoopReadProb t sigmaTilde p (ballRadius t) m'
              (P.selfLoopPopularOpinion t sigmaTilde p m') :=
            mul_le_mul_of_nonneg_left hargmax (le_of_lt hτ0)
        _ ≤ _ := hbridge
    unfold selfLoopSuffixVertexMatchOn selfLoopReadCount
    calc (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ (t - i) * (τ / (Fintype.card S : ℝ)) := by ring
      _ ≤ (P.d : ℝ) ^ (t - i) *
            P.selfLoopReadProb t sigmaTilde p (t - i) m'
              (P.selfLoopPopularOpinion t sigmaTilde p m') :=
          mul_le_mul_of_nonneg_left hprob (by positivity)

/-- **Anchor Eq-(9) count bounds for the ball-restricted marginals, without `hpop`.** The
seated analogue of `selfLoop_eq9_count_bounds_anchor`, by the same reduction as
`selfLoop_eq9_count_bounds_seated_uniform`: since `hirP`/`hirS` place `i-1`/`t-i` inside
the ball radius, the seated `On`-marginals coincide with the ball-free ones
(`selfLoop{Prefix,Suffix}VertexMatchSeated_eq_On`), so the anchor bounds carry over. -/
theorem selfLoop_eq9_count_bounds_anchor_seated [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : 0 < c) (hd : 0 < P.d)
    (hirP : i - 1 ≤ ballRadius t) (hirS : t - i ≤ ballRadius t) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        SelfLoopWindowInputs p c (i - 1) (ballRadius t) n₀ →
        SelfLoopWindowInputs p c (t - i) (ballRadius t) n₀ →
          (∀ m : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m) ∧
          (∀ m' : V, (τ / (Fintype.card S : ℝ)) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m') := by
  obtain ⟨τ, hτ0, hτ1, n₀, hb⟩ :=
    P.selfLoop_eq9_count_bounds_anchor t sigmaTilde i hp0 hp1 hc hd hirP hirS
  refine ⟨τ, hτ0, hτ1, n₀, fun hP hS => ?_⟩
  obtain ⟨hpf, hsf⟩ := hb hP hS
  refine ⟨fun m => ?_, fun m' => ?_⟩
  · rw [P.selfLoopPrefixVertexMatchSeated_eq_On t sigmaTilde
      (P.selfLoopPopularOpinion t sigmaTilde p) p i m hirP]
    exact hpf m
  · rw [P.selfLoopSuffixVertexMatchSeated_eq_On t sigmaTilde
      (P.selfLoopPopularOpinion t sigmaTilde p) p i m' hirS]
    exact hsf m'

/-! ## The restricted-window self-loop comparison (Chebyshev tail)

The full-support comparison `selfLoopBridge_ratio_uniform` requires
`inSelfLoopWindow p c n m₂`, the concentration condition at every `j ∈ range (m₂+1)`,
which fails at `j = 0` for large `n` (it forces `p·n ≤ c·√n`). The comparison below
works only on the concentration window `J` (where Lemma 6.4's pointwise condition holds by
construction) and controls the complement by Chebyshev (`Binomial.binomPMF_shifted_tail_le`).
The result has a length-independent tail slack `2·p(1−p)/(c−p)²` and assumes only the
size relations `n₀ < n − √n ≤ m₂ < n + √n`, which hold on the middle window for large `t`. -/

/-- **Restricted-window uniform self-loop comparison.** One Lemma-6.4 constant
`τ ∈ (0,1)` and threshold `n₀` work for every vertex `m` and symbol `a`: on the size
relations (`n₀ < n − √n ≤ m₂ < n + √n`, `1 ≤ n ≤ m₂`, `p < c`),

  `τ · (selfLoopReadProb p m₂ m a − 2·p(1−p)/(c−p)²) ≤ selfLoopReadProb p n m a`.

Proved from the restricted-window lower bound (`selfLoopReadProb_restricted_ge`), the
windowed pointwise ratio (`windowed_mixture_ratio` fed by `lemma_6_4_pointwise`, valid on
`J` by construction), the tail split (`selfLoopReadProb_le_restricted_add_tail`), and the
Chebyshev tail bound (`binomPMF_shifted_tail_le`). Unlike the full-support comparison, it
does not assume `inSelfLoopWindow`. -/
theorem selfLoopBridge_ratio_restricted_uniform [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : p < c) (hd : 0 < P.d) (n m₂ : ℕ) (hn : 1 ≤ n)
    (hnm : n ≤ m₂) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m₂ : ℝ) →
        (m₂ : ℝ) < (n : ℝ) + Real.sqrt n →
          ∀ (m : V) (a : S),
            τ * (P.selfLoopReadProb t sigmaTilde p m₂ m a
                  - 2 * p * (1 - p) / (c - p) ^ 2)
              ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
  have hc0 : (0 : ℝ) < c := lt_trans hp0 hc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc0
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0 hwin1 hwin2 m a
  have hge := P.selfLoopReadProb_restricted_ge t sigmaTilde hp0.le hp1.le hd c n m₂ hnm m a
  have hwm : τ * (∑ j ∈ (Finset.range (m₂ + 1)).filter
        (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF m₂ p j * P.readProb t sigmaTilde j m a)
      ≤ ∑ j ∈ (Finset.range (m₂ + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF n p j * P.readProb t sigmaTilde j m a := by
    refine Binomial.windowed_mixture_ratio _
      (fun j => Binomial.binomPMF n p j) (fun j => Binomial.binomPMF m₂ p j)
      (fun j => P.readProb t sigmaTilde j m a)
      (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a) ?_
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact hpt n m₂ hn0 hwin1 hwin2 j hj.2 (Nat.lt_succ_iff.mp hj.1)
  have hadd := P.selfLoopReadProb_le_restricted_add_tail t sigmaTilde hp0.le hp1.le hd c n m₂ m a
  have htail := Binomial.binomPMF_shifted_tail_le hp0.le hp1.le hc hn hnm hwin2
  have hAle : P.selfLoopReadProb t sigmaTilde p m₂ m a - 2 * p * (1 - p) / (c - p) ^ 2
      ≤ ∑ j ∈ (Finset.range (m₂ + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF m₂ p j * P.readProb t sigmaTilde j m a := by
    linarith [hadd, htail]
  have h1 := mul_le_mul_of_nonneg_left hAle hτ0.le
  linarith [h1, hwm, hge]

/-! ## Anchor Eq-(9) count bounds without `SelfLoopWindowInputs`

`selfLoop_eq9_count_bounds_anchor` assumes the support condition `SelfLoopWindowInputs`,
which fails for long walks. `selfLoop_eq9_count_bounds_anchor_v2` replaces it by the
restricted-window comparison plus one explicit constant-choice condition
`hS : 2·p(1−p)/(c−p)² ≤ 1/(2|S|)` (the caller picks `c`), so the only other side conditions
are the size relations on the two lengths. -/

/-- **Anchor Eq-(9) count bounds without `SelfLoopWindowInputs`.** Decoding to the fixed
anchor `selfLoopPopularOpinion`, one Lemma-6.4 constant `τ` gives both per-vertex count
bounds

  `(τ/(2|S|))·d^{i−1} ≤ selfLoopPrefixVertexMatchOn (anchor) p i m`  and its suffix,

under only the size relations and the explicit constant-choice condition `hS`. Proved
from the restricted comparison `selfLoopBridge_ratio_restricted_uniform` (inlined as a
schema `hbr` sharing one `τ`) and `inv_card_le_selfLoopPopularOpinion` (anchor reading
probability `≥ 1/|S|`), with `hS` absorbing the tail slack:
`1/|S| − 2p(1−p)/(c−p)² ≥ 1/(2|S|)`. -/
theorem selfLoop_eq9_count_bounds_anchor_v2 [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : p < c) (hd : 0 < P.d)
    (hS : 2 * p * (1 - p) / (c - p) ^ 2 ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (hiP1 : 1 ≤ i - 1) (hirP : i - 1 ≤ ballRadius t)
    (hwP1 : ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwP2 : (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ))
    (hiS1 : 1 ≤ t - i) (hirS : t - i ≤ ballRadius t)
    (hwS1 : ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwS2 : (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
        n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
          (∀ m : V, (τ / (2 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatchOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m) ∧
          (∀ m' : V, (τ / (2 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatchOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m') := by
  have hc0 : (0 : ℝ) < c := lt_trans hp0 hc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc0
  -- Restricted comparison schema at any length `n ≤ ballRadius t` (one shared `τ, n₀`).
  have hbr : ∀ (n : ℕ), 1 ≤ n → n ≤ ballRadius t →
      n₀ < (n : ℝ) - Real.sqrt n →
      (n : ℝ) - Real.sqrt n ≤ (ballRadius t : ℝ) →
      (ballRadius t : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ (m : V) (a : S),
          τ * (P.selfLoopReadProb t sigmaTilde p (ballRadius t) m a
                - 2 * p * (1 - p) / (c - p) ^ 2)
            ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
    intro n hn hnb hn0 hwin1 hwin2 m a
    have hge := P.selfLoopReadProb_restricted_ge t sigmaTilde hp0.le hp1.le hd c n
      (ballRadius t) hnb m a
    have hwm : τ * (∑ j ∈ (Finset.range (ballRadius t + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF (ballRadius t) p j * P.readProb t sigmaTilde j m a)
        ≤ ∑ j ∈ (Finset.range (ballRadius t + 1)).filter
            (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
            Binomial.binomPMF n p j * P.readProb t sigmaTilde j m a := by
      refine Binomial.windowed_mixture_ratio _
        (fun j => Binomial.binomPMF n p j) (fun j => Binomial.binomPMF (ballRadius t) p j)
        (fun j => P.readProb t sigmaTilde j m a)
        (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a) ?_
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      exact hpt n (ballRadius t) hn0 hwin1 hwin2 j hj.2 (Nat.lt_succ_iff.mp hj.1)
    have hadd := P.selfLoopReadProb_le_restricted_add_tail t sigmaTilde hp0.le hp1.le hd c n
      (ballRadius t) m a
    have htail := Binomial.binomPMF_shifted_tail_le hp0.le hp1.le hc hn hnb hwin2
    have hAle : P.selfLoopReadProb t sigmaTilde p (ballRadius t) m a
          - 2 * p * (1 - p) / (c - p) ^ 2
        ≤ ∑ j ∈ (Finset.range (ballRadius t + 1)).filter
            (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
            Binomial.binomPMF (ballRadius t) p j * P.readProb t sigmaTilde j m a := by
      linarith [hadd, htail]
    have h1 := mul_le_mul_of_nonneg_left hAle hτ0.le
    linarith [h1, hwm, hge]
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0P hn0S
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hSne : (Fintype.card S : ℝ) ≠ 0 := ne_of_gt hcardS
  -- Per-length anchor reading-probability lower bound `τ/(2|S|) ≤ selfLoopReadProb p n …`.
  have hprob : ∀ (n : ℕ), 1 ≤ n → n ≤ ballRadius t →
      n₀ < (n : ℝ) - Real.sqrt n →
      (n : ℝ) - Real.sqrt n ≤ (ballRadius t : ℝ) →
      (ballRadius t : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ m : V, τ / (2 * (Fintype.card S : ℝ)) ≤
          P.selfLoopReadProb t sigmaTilde p n m
            (P.selfLoopPopularOpinion t sigmaTilde p m) := by
    intro n hn hnb hn0 hwin1 hwin2 m
    have hb := hbr n hn hnb hn0 hwin1 hwin2 m (P.selfLoopPopularOpinion t sigmaTilde p m)
    have hanchor : (Fintype.card S : ℝ)⁻¹ ≤
        P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
          (P.selfLoopPopularOpinion t sigmaTilde p m) :=
      P.inv_card_le_selfLoopPopularOpinion t sigmaTilde p hd m
    have heq : (Fintype.card S : ℝ)⁻¹ - 1 / (2 * (Fintype.card S : ℝ))
        = 1 / (2 * (Fintype.card S : ℝ)) := by
      field_simp
      ring
    have hAtb : 1 / (2 * (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
          (P.selfLoopPopularOpinion t sigmaTilde p m) - 2 * p * (1 - p) / (c - p) ^ 2 := by
      linarith [hanchor, hS, heq]
    calc τ / (2 * (Fintype.card S : ℝ))
        = τ * (1 / (2 * (Fintype.card S : ℝ))) := by rw [mul_one_div]
      _ ≤ τ * (P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
            (P.selfLoopPopularOpinion t sigmaTilde p m) - 2 * p * (1 - p) / (c - p) ^ 2) :=
          mul_le_mul_of_nonneg_left hAtb hτ0.le
      _ ≤ _ := hb
  refine ⟨fun m => ?_, fun m' => ?_⟩
  · have hpr := hprob (i - 1) hiP1 hirP hn0P hwP1 hwP2 m
    unfold selfLoopPrefixVertexMatchOn selfLoopReadCount
    calc (τ / (2 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1)
        = (P.d : ℝ) ^ (i - 1) * (τ / (2 * (Fintype.card S : ℝ))) := by ring
      _ ≤ (P.d : ℝ) ^ (i - 1) *
            P.selfLoopReadProb t sigmaTilde p (i - 1) m
              (P.selfLoopPopularOpinion t sigmaTilde p m) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
  · have hsu := hprob (t - i) hiS1 hirS hn0S hwS1 hwS2 m'
    unfold selfLoopSuffixVertexMatchOn selfLoopReadCount
    calc (τ / (2 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ (t - i) * (τ / (2 * (Fintype.card S : ℝ))) := by ring
      _ ≤ (P.d : ℝ) ^ (t - i) *
            P.selfLoopReadProb t sigmaTilde p (t - i) m'
              (P.selfLoopPopularOpinion t sigmaTilde p m') :=
          mul_le_mul_of_nonneg_left hsu (by positivity)

/-- **Anchor Eq-(9) count bounds without `SelfLoopWindowInputs`, ball-restricted
marginals.** The seated analogue of `selfLoop_eq9_count_bounds_anchor_v2`: since
`hirP`/`hirS` place `i-1`/`t-i` inside the ball radius, the seated `On`-marginals coincide
with the ball-free ones (`selfLoop{Prefix,Suffix}VertexMatchSeated_eq_On`), so the bounds
carry over unchanged. -/
theorem selfLoop_eq9_count_bounds_anchor_seated_v2 [Nonempty S] (P : PoweringData V S)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : p < c) (hd : 0 < P.d)
    (hS : 2 * p * (1 - p) / (c - p) ^ 2 ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (hiP1 : 1 ≤ i - 1) (hirP : i - 1 ≤ ballRadius t)
    (hwP1 : ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwP2 : (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ))
    (hiS1 : 1 ≤ t - i) (hirS : t - i ≤ ballRadius t)
    (hwS1 : ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwS2 : (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
        n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
          (∀ m : V, (τ / (2 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m) ∧
          (∀ m' : V, (τ / (2 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m') := by
  obtain ⟨τ, hτ0, hτ1, n₀, hb⟩ :=
    P.selfLoop_eq9_count_bounds_anchor_v2 t sigmaTilde i hp0 hp1 hc hd hS hiP1 hirP hwP1 hwP2
      hiS1 hirS hwS1 hwS2
  refine ⟨τ, hτ0, hτ1, n₀, fun hP hSt => ?_⟩
  obtain ⟨hpf, hsf⟩ := hb hP hSt
  refine ⟨fun m => ?_, fun m' => ?_⟩
  · rw [P.selfLoopPrefixVertexMatchSeated_eq_On t sigmaTilde
      (P.selfLoopPopularOpinion t sigmaTilde p) p i m hirP]
    exact hpf m
  · rw [P.selfLoopSuffixVertexMatchSeated_eq_On t sigmaTilde
      (P.selfLoopPopularOpinion t sigmaTilde p) p i m' hirS]
    exact hsf m'

/-! ## The two-sided restricted comparison and the window-wide anchor Eq-(9) bounds

`selfLoopBridge_ratio_restricted_uniform` (and hence `selfLoop_eq9_count_bounds_anchor_v2`)
lower-bounds the shorter length's reading probability by the longer's, so it requires
`i-1 ≤ ballRadius t`. On the middle window `i-1` can exceed `ballRadius t` (by up to
`√t/2`), so those bounds cover only `O(1)` central indices. The window-wide version compares
the reference length `n` (`i-1` or `t-i`, whose concentration window is used) against
`R := ballRadius t` in both orderings: the pointwise binomial ratio
`τ·binomPMF R ≤ binomPMF n` holds on the whole window (for `j > R` it is
`τ·0 ≤ binomPMF n`), and the off-window tail is controlled by a re-centered Chebyshev bound
valid for either `R ≶ n`. The seated marginal is then reached from the ball-free one by the
Chebyshev move-tail bound `selfLoopReadProbSeated_ge_sub_moveTail`. -/

/-- **Re-centering the move-count tail (both length directions).**  The both-directions
analogue of `Binomial.tail_center_shift`: if `R` is within `√n` of `n`
(`n − √n ≤ R < n + √n`, either side) and `0 ≤ p`, then any `j` at distance `> c√n` from
`p·n` is at distance `> (c−p)√n` from `p·R`. -/
theorem tail_recenter {p c : ℝ} {n R : ℕ} (hp0 : 0 ≤ p)
    (hlo : (n : ℝ) - Real.sqrt n ≤ (R : ℝ)) (hhi : (R : ℝ) < (n : ℝ) + Real.sqrt n)
    {j : ℕ} (hj : c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|) :
    (c - p) * Real.sqrt n < |(j : ℝ) - p * (R : ℝ)| := by
  have hRn : |(R : ℝ) - (n : ℝ)| ≤ Real.sqrt n := by
    rw [abs_le]; constructor <;> linarith
  have hshift : |p * (R : ℝ) - p * (n : ℝ)| ≤ p * Real.sqrt n := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left hRn hp0
  have htri : |(j : ℝ) - p * (n : ℝ)| - |(j : ℝ) - p * (R : ℝ)|
      ≤ |p * (R : ℝ) - p * (n : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub ((j : ℝ) - p * (n : ℝ)) ((j : ℝ) - p * (R : ℝ))
    have he : (j : ℝ) - p * (n : ℝ) - ((j : ℝ) - p * (R : ℝ)) = p * (R : ℝ) - p * (n : ℝ) := by
      ring
    rwa [he] at h
  have hexp : (c - p) * Real.sqrt n = c * Real.sqrt n - p * Real.sqrt n := by ring
  linarith [hj, hshift, htri, hexp]

/-- **Re-centered Chebyshev tail (both length directions).**  The both-directions analogue of
`Binomial.binomPMF_shifted_tail_le`: for `0 ≤ p ≤ 1`, `p < c`, `1 ≤ n` and `R` within `√n` of
`n` (`n − √n ≤ R < n + √n`, either side), the `binomPMF R p ·` mass at distance `> c·√n` from
`p·n` is bounded by the length-independent `2·p(1−p)/(c−p)²`.  Re-centers to `p·R` (triangle
inequality, `|R−n| ≤ √n`) and applies `binomPMF_tail_le` with `D = (c−p)√n`, using `R ≤ 2n`. -/
theorem binomPMF_recenter_tail_le {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : p < c)
    {n R : ℕ} (hn : 1 ≤ n) (hlo : (n : ℝ) - Real.sqrt n ≤ (R : ℝ))
    (hhi : (R : ℝ) < (n : ℝ) + Real.sqrt n) :
    (∑ j ∈ (Finset.range (R + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|), Binomial.binomPMF R p j)
      ≤ 2 * p * (1 - p) / (c - p) ^ 2 := by
  have hcp : (0 : ℝ) < c - p := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hD : 0 < (c - p) * Real.sqrt n := by positivity
  have hsub : (Finset.range (R + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|)
      ⊆ (Finset.range (R + 1)).filter
        (fun j : ℕ => (c - p) * Real.sqrt n < |(j : ℝ) - p * (R : ℝ)|) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, tail_recenter hp0 hlo hhi hj.2⟩
  have hstep : (∑ j ∈ (Finset.range (R + 1)).filter
        (fun j : ℕ => c * Real.sqrt n < |(j : ℝ) - p * (n : ℝ)|), Binomial.binomPMF R p j)
      ≤ ∑ j ∈ (Finset.range (R + 1)).filter
          (fun j : ℕ => (c - p) * Real.sqrt n < |(j : ℝ) - p * (R : ℝ)|),
          Binomial.binomPMF R p j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Binomial.binomPMF_nonneg hp0 hp1 j)
  have hcheb := Binomial.binomPMF_tail_le (n := R) hp0 hp1 hD
  have hsn2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hDsq : ((c - p) * Real.sqrt n) ^ 2 = (c - p) ^ 2 * (n : ℝ) := by rw [mul_pow, hsn2]
  rw [hDsq] at hcheb
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
    nlinarith [Real.sq_sqrt hnpos.le, Real.sqrt_nonneg (n : ℝ),
      (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]
  have hR2 : (R : ℝ) ≤ 2 * (n : ℝ) := by linarith [hhi, hsqrt_le]
  have hfinal : (R : ℝ) * p * (1 - p) / ((c - p) ^ 2 * (n : ℝ))
      ≤ 2 * p * (1 - p) / (c - p) ^ 2 := by
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    have hcpne : (c - p) ≠ 0 := ne_of_gt hcp
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hkey : (R : ℝ) * p * (1 - p) / ((c - p) ^ 2 * (n : ℝ))
        = (R : ℝ) / (n : ℝ) * (p * (1 - p) / (c - p) ^ 2) := by field_simp
    rw [hkey]
    have hRn2 : (R : ℝ) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hnpos]; linarith [hR2]
    have hnn : 0 ≤ p * (1 - p) / (c - p) ^ 2 := by positivity
    calc (R : ℝ) / (n : ℝ) * (p * (1 - p) / (c - p) ^ 2)
        ≤ 2 * (p * (1 - p) / (c - p) ^ 2) := mul_le_mul_of_nonneg_right hRn2 hnn
      _ = 2 * p * (1 - p) / (c - p) ^ 2 := by ring
  linarith [hstep, hcheb, hfinal]

/-- **Two-sided restricted self-loop comparison, given the pointwise ratio.**
For the reference length `n` (whose concentration window `|j − p·n| ≤ c√n` and size relations
`n₀ < n − √n ≤ R < n + √n` are used) and any comparison length `R` within `√n` of `n` (in
particular `R` may be smaller or larger than `n`),

  `τ · (selfLoopReadProb p R m a − 2p(1−p)/(c−p)²) ≤ selfLoopReadProb p n m a`

holds, with `τ` from `lemma_6_4_pointwise` (supplied as `hpt`). Unlike
`selfLoopBridge_ratio_restricted_uniform` (which needs `n ≤ R`), this lower-bounds the
reference length's reading probability for either ordering of the lengths: the pointwise
ratio `τ·binomPMF R ≤ binomPMF n` holds on the whole window (for `j > R` it is
`τ·0 ≤ binomPMF n`), and the tail is controlled by the re-centered Chebyshev bound
`binomPMF_recenter_tail_le`. -/
theorem selfLoopBridge_general_of_pt [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℝ} (hc : p < c) (hd : 0 < P.d) {τ : ℝ} (hτ0 : 0 < τ) (n₀ : ℝ)
    (hpt : ∀ (n m : ℕ), n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) → (m : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ k : ℕ, |(k : ℝ) - p * n| ≤ c * Real.sqrt n → k ≤ m →
          τ * Binomial.binomPMF m p k ≤ Binomial.binomPMF n p k)
    (n R : ℕ) (hn : 1 ≤ n) (hn0 : n₀ < (n : ℝ) - Real.sqrt n)
    (hlo : (n : ℝ) - Real.sqrt n ≤ (R : ℝ)) (hhi : (R : ℝ) < (n : ℝ) + Real.sqrt n)
    (m : V) (a : S) :
    τ * (P.selfLoopReadProb t sigmaTilde p R m a - 2 * p * (1 - p) / (c - p) ^ 2)
      ≤ P.selfLoopReadProb t sigmaTilde p n m a := by
  set M := max n R with hMdef
  have hnM : n ≤ M := le_max_left _ _
  have hRM : R ≤ M := le_max_right _ _
  have hge := P.selfLoopReadProb_restricted_ge t sigmaTilde hp0.le hp1.le hd c n M hnM m a
  have hwm : τ * (∑ j ∈ (Finset.range (M + 1)).filter
        (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF R p j * P.readProb t sigmaTilde j m a)
      ≤ ∑ j ∈ (Finset.range (M + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF n p j * P.readProb t sigmaTilde j m a := by
    refine Binomial.windowed_mixture_ratio _
      (fun j => Binomial.binomPMF n p j) (fun j => Binomial.binomPMF R p j)
      (fun j => P.readProb t sigmaTilde j m a)
      (fun j _ => P.readProb_nonneg t sigmaTilde hd j m a) ?_
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases le_or_gt j R with hjR | hjR
    · exact hpt n R hn0 hlo hhi j hj.2 hjR
    · rw [Binomial.binomPMF_zero_of_lt hjR, mul_zero]
      exact Binomial.binomPMF_nonneg hp0.le hp1.le j
  have hRsum : (∑ j ∈ (Finset.range (R + 1)).filter
        (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF R p j * P.readProb t sigmaTilde j m a)
      = ∑ j ∈ (Finset.range (M + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF R p j * P.readProb t sigmaTilde j m a := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨by omega, hx2⟩
    · intro j hjM hjR
      rw [Finset.mem_filter, Finset.mem_range] at hjM
      have hjr1 : ¬ (j < R + 1) := fun hmem =>
        hjR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem, hjM.2⟩)
      rw [Binomial.binomPMF_zero_of_lt (by omega : R < j), zero_mul]
  have hadd := P.selfLoopReadProb_le_restricted_add_tail t sigmaTilde hp0.le hp1.le hd c n R m a
  have htail := binomPMF_recenter_tail_le hp0.le hp1.le hc hn hlo hhi (R := R)
  have hA_ge : P.selfLoopReadProb t sigmaTilde p R m a - 2 * p * (1 - p) / (c - p) ^ 2
      ≤ ∑ j ∈ (Finset.range (R + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF R p j * P.readProb t sigmaTilde j m a := by
    linarith [hadd, htail]
  have h1 : τ * (P.selfLoopReadProb t sigmaTilde p R m a - 2 * p * (1 - p) / (c - p) ^ 2)
      ≤ τ * (∑ j ∈ (Finset.range (R + 1)).filter
          (fun j : ℕ => |(j : ℝ) - p * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF R p j * P.readProb t sigmaTilde j m a) :=
    mul_le_mul_of_nonneg_left hA_ge hτ0.le
  rw [hRsum] at h1
  linarith [h1, hwm, hge]

/-- **Window-wide anchor Eq-(9) count bounds, without `i−1 ≤ ballRadius t`.** The
version of `selfLoop_eq9_count_bounds_anchor_seated_v2` without the ball-radius bounds
`i−1 ≤ ballRadius t` / `t−i ≤ ballRadius t`, which fail on the upper/lower halves of the
middle window. Instead it takes, after the existential `τ, n₀` binders, the
move-concentration side conditions `hmoveP`/`hmoveS` (the move-count Chebyshev tail is at
most `τ/(4|S|)`) and `hradP`/`hradS` (`p·(i−1) < ballRadius t`, so that tail's denominator
is positive). Proved from the two-sided comparison `selfLoopBridge_general_of_pt`
(ball-free lower bound `τ/(2|S|)`, using `inv_card_le_selfLoopPopularOpinion` and `hS`)
minus the seated-vs-ball-free move tail `selfLoopReadProbSeated_ge_sub_moveTail`, absorbed
by `hmoveP`/`hmoveS`; the constant drops from `τ/(2|S|)` to `τ/(4|S|)`. -/
theorem selfLoop_eq9_count_bounds_anchor_v3 [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (i : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {c : ℝ} (hc : p < c) (hd : 0 < P.d)
    (hS : 2 * p * (1 - p) / (c - p) ^ 2 ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (hiP1 : 1 ≤ i - 1)
    (hwP1 : ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwP2 : (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ))
    (hiS1 : 1 ≤ t - i)
    (hwS1 : ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ))
    (hwS2 : (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
        n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
        ((i - 1 : ℕ) : ℝ) * p * (1 - p)
            / ((ballRadius t : ℝ) - p * ((i - 1 : ℕ) : ℝ)) ^ 2
          ≤ τ / (4 * (Fintype.card S : ℝ)) →
        p * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ) →
        ((t - i : ℕ) : ℝ) * p * (1 - p)
            / ((ballRadius t : ℝ) - p * ((t - i : ℕ) : ℝ)) ^ 2
          ≤ τ / (4 * (Fintype.card S : ℝ)) →
        p * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ) →
          (∀ m : V, (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1) ≤
              P.selfLoopPrefixVertexMatchSeatedOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m) ∧
          (∀ m' : V, (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i) ≤
              P.selfLoopSuffixVertexMatchSeatedOn t sigmaTilde
                (P.selfLoopPopularOpinion t sigmaTilde p) p i m') := by
  have hc0 : (0 : ℝ) < c := lt_trans hp0 hc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc0
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0P hn0S hmoveP hradP hmoveS hradS
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  -- Per-length seated lower bound `τ/(4|S|) ≤ selfLoopReadProbSeated p n m (anchor m)`.
  have hseat : ∀ (n : ℕ), 1 ≤ n →
      n₀ < (n : ℝ) - Real.sqrt n →
      (n : ℝ) - Real.sqrt n ≤ (ballRadius t : ℝ) →
      (ballRadius t : ℝ) < (n : ℝ) + Real.sqrt n →
      (n : ℝ) * p * (1 - p) / ((ballRadius t : ℝ) - p * (n : ℝ)) ^ 2
        ≤ τ / (4 * (Fintype.card S : ℝ)) →
      p * (n : ℝ) < (ballRadius t : ℝ) →
        ∀ m : V, τ / (4 * (Fintype.card S : ℝ)) ≤
          P.selfLoopReadProbSeated t sigmaTilde p n m
            (P.selfLoopPopularOpinion t sigmaTilde p m) := by
    intro n hn hn0 hlo hhi hmove hrad m
    have hbridge := P.selfLoopBridge_general_of_pt t sigmaTilde hp0 hp1 hc hd hτ0 n₀ hpt
      n (ballRadius t) hn hn0 hlo hhi m (P.selfLoopPopularOpinion t sigmaTilde p m)
    have hanchor : (Fintype.card S : ℝ)⁻¹ ≤
        P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
          (P.selfLoopPopularOpinion t sigmaTilde p m) :=
      P.inv_card_le_selfLoopPopularOpinion t sigmaTilde p hd m
    have heq : (Fintype.card S : ℝ)⁻¹ - 1 / (2 * (Fintype.card S : ℝ))
        = 1 / (2 * (Fintype.card S : ℝ)) := by field_simp; ring
    have hAtb : 1 / (2 * (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
          (P.selfLoopPopularOpinion t sigmaTilde p m) - 2 * p * (1 - p) / (c - p) ^ 2 := by
      linarith [hanchor, hS, heq]
    have hballfree : τ / (2 * (Fintype.card S : ℝ)) ≤
        P.selfLoopReadProb t sigmaTilde p n m
          (P.selfLoopPopularOpinion t sigmaTilde p m) := by
      calc τ / (2 * (Fintype.card S : ℝ))
          = τ * (1 / (2 * (Fintype.card S : ℝ))) := by rw [mul_one_div]
        _ ≤ τ * (P.selfLoopReadProb t sigmaTilde p (ballRadius t) m
              (P.selfLoopPopularOpinion t sigmaTilde p m) - 2 * p * (1 - p) / (c - p) ^ 2) :=
            mul_le_mul_of_nonneg_left hAtb hτ0.le
        _ ≤ _ := hbridge
    have hpartA := P.selfLoopReadProbSeated_ge_sub_moveTail t sigmaTilde hp0.le hp1.le hd n m
      (P.selfLoopPopularOpinion t sigmaTilde p m) hrad
    have hsplit : τ / (2 * (Fintype.card S : ℝ)) - τ / (4 * (Fintype.card S : ℝ))
        = τ / (4 * (Fintype.card S : ℝ)) := by field_simp; ring
    linarith [hpartA, hballfree, hmove, hsplit]
  refine ⟨fun m => ?_, fun m' => ?_⟩
  · have hpr := hseat (i - 1) hiP1 hn0P hwP1 hwP2 hmoveP hradP m
    unfold selfLoopPrefixVertexMatchSeatedOn selfLoopReadCountSeated
    calc (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (i - 1)
        = (P.d : ℝ) ^ (i - 1) * (τ / (4 * (Fintype.card S : ℝ))) := by ring
      _ ≤ (P.d : ℝ) ^ (i - 1) *
            P.selfLoopReadProbSeated t sigmaTilde p (i - 1) m
              (P.selfLoopPopularOpinion t sigmaTilde p m) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
  · have hsu := hseat (t - i) hiS1 hn0S hwS1 hwS2 hmoveS hradS m'
    unfold selfLoopSuffixVertexMatchSeatedOn selfLoopReadCountSeated
    calc (τ / (4 * (Fintype.card S : ℝ))) * (P.d : ℝ) ^ (t - i)
        = (P.d : ℝ) ^ (t - i) * (τ / (4 * (Fintype.card S : ℝ))) := by ring
      _ ≤ (P.d : ℝ) ^ (t - i) *
            P.selfLoopReadProbSeated t sigmaTilde p (t - i) m'
              (P.selfLoopPopularOpinion t sigmaTilde p m') :=
          mul_le_mul_of_nonneg_left hsu (by positivity)
