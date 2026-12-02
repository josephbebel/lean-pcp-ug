import PCP.BGHSV05.Theorem26.TerminalSized
import PCP.BGHSV05.Theorem26.BudgetAccounting
import PCP.BGHSV05.Theorem25.Parameters

/-! Theorem 2.6 arithmetic bounds for chain levels, query counts, and randomness. -/

namespace PCP.BGHSV05

noncomputable section

open Filter

/-! ## The displayed randomness allowance -/

/-- **The displayed allowance dominates `log₂log₂ T`.**

`1/ε > 1` because `ε < 1`, and the two `rpow` terms are nonnegative, so the bracket of Theorem
2.6's randomness clause is at least `theorem25LogLog T m`.  This is what lets the level-`0`
verifier's own `O(log log T)` randomness overhead be absorbed into the same constant as the
chain's. -/
theorem theorem25LogLog_le_theorem26Bracket {T : ℕ → ℕ} {ε : ℕ → ℝ} {m : ℕ}
    (hε0 : 0 < ε m) (hε1 : ε m < 1) :
    (theorem25LogLog T m : ℝ) ≤
      Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
        ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
          (theorem25LogLog T m : ℝ) := by
  have h1 : (0 : ℝ) ≤ Real.rpow (theorem25Log T m : ℝ) (2 * ε m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T m : ℝ) (ε m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : (1 : ℝ) ≤ 1 / ε m := by
    rw [le_div_iff₀ hε0]; linarith
  have h4 : (0 : ℝ) ≤ (theorem25LogLog T m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **At a constant `ε ≥ 1/2` the displayed allowance dominates `log₂ T` itself.**

The bracket's leading term is `Λ^{2ε}` at `Λ = theorem25Log T m`, so once `2ε ≥ 1` it is at least
`Λ^1 = Λ`.  Together with `theorem25LogLog_le_theorem26Bracket` this is the precise sense in which
**the level-`0` verifier Theorem 2.6 needs is a function of `ε`**: at the smallest admissible `ε`
the allowance is `Θ((log₂log₂T)²/log₂log₂log₂T)` and the base must be a *short* PCP, whereas at a
constant `ε` an additive overhead of `Θ(log₂T)` already fits — i.e. a *classical* PCP, `O(log n)`
randomness at polynomial proof length, suffices at that end.  It is not the same level-`0` verifier
at both ends of the admissible range.

The hypothesis `1/2 ≤ ε m` is not cosmetic: at `ε m < 1/2` the leading term is `Λ^{2ε} = o(Λ)` and
the remaining terms contribute only `Λ^{ε}·log₂log₂T`, so the conclusion is **false** for all large
`Λ`.  `theorem25Log T m ≥ 1` by construction, so there is no degenerate `Λ = 0` branch to
exclude. -/
theorem theorem25Log_le_theorem26Bracket_of_half {T : ℕ → ℕ} {ε : ℕ → ℝ} {m : ℕ}
    (hε : (1 : ℝ) / 2 ≤ ε m) :
    (theorem25Log T m : ℝ) ≤
      Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
        ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
          (theorem25LogLog T m : ℝ) := by
  have hε0 : (0 : ℝ) < ε m := by linarith
  have hΛ1 : (1 : ℝ) ≤ (theorem25Log T m : ℝ) := by
    have : 1 ≤ theorem25Log T m := by simp [theorem25Log]
    exact_mod_cast this
  have hlead : (theorem25Log T m : ℝ) ≤ Real.rpow (theorem25Log T m : ℝ) (2 * ε m) := by
    have h := Real.rpow_le_rpow_of_exponent_le hΛ1 (show (1 : ℝ) ≤ 2 * ε m by linarith)
    rwa [Real.rpow_one] at h
  have h2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T m : ℝ) (ε m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : (0 : ℝ) ≤ (1 : ℝ) / ε m := by positivity
  have h4 : (0 : ℝ) ≤ (theorem25LogLog T m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **A classical-PCP-strength level-`0` datum clears the allowance at a constant `ε ≥ 1/2`.**

The companion of `basicVerifierRandomness_bracket` at the *other* end of the admissible `ε` range:
where that lemma feeds a short PCP's `O(log₂log₂T)` overhead into the bracket, this one feeds a
classical PCP's `O(log₂T)` overhead in.  Both land on the hypothesis
`exists_theorem26_chainIngredients_of_base` asks for, which is why that hypothesis is
stated at the bracket rather than at either regime. -/
theorem classicalVerifierRandomness_bracket {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : ∀ m, (1 : ℝ) / 2 ≤ ε m) {r₀ : ℕ → ℕ} {cA₀ : ℕ}
    (h : ∀ᶠ m in Filter.atTop,
      ((r₀ m - Nat.log 2 (T m + 1) : ℕ) : ℝ) ≤ (cA₀ : ℝ) * (theorem25Log T m : ℝ)) :
    ∀ᶠ m in Filter.atTop,
      ((r₀ m - Nat.log 2 (T m + 1) : ℕ) : ℝ) ≤
        (cA₀ : ℝ) *
          (Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
              (theorem25LogLog T m : ℝ)) := by
  filter_upwards [h] with m hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (theorem25Log_le_theorem26Bracket_of_half (T := T) (hε m)) (Nat.cast_nonneg _))

/-! ## The chain half -/

/-- Half the chain's per-level soundness budget.

`PCP.BGHSV05.InhabitedRobustInnerFamily` records the ingredient's soundness error as `2·γ` — the
Main Construct's `(1+η)·γ` at `η = 1` and the terminal's own doubling — so the value the chain
ingredient is run at is half the budget `theorem26Gamma s levels` the composition is allowed. -/
def theorem26LevelGamma (s : ℝ) (levels : ℕ) : ℝ := theorem26Gamma s levels / 2

theorem theorem26LevelGamma_spec {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (levels : ℕ) :
    0 < theorem26LevelGamma s levels ∧ theorem26LevelGamma s levels < 1 / 2 ∧
      2 * theorem26LevelGamma s levels = theorem26Gamma s levels := by
  have h := theorem26Gamma_spec hs0 hs1 levels
  refine ⟨by simpa [theorem26LevelGamma] using half_pos h.1, ?_, by
    simp [theorem26LevelGamma]; ring⟩
  have := h.2.1
  simp only [theorem26LevelGamma]
  linarith

/-! ### The landing condition on the level-`0` query count

Without a hypothesis on the level-`0` query count `q₀`, the chain's randomness clause fails (see
the docstring of `exists_theorem26_chainRandomness`). Whether it holds is decided by where the
chain's statement size crosses the Main Construct's own size threshold, and the repair is to pad
`q₀` so that the crossing happens at the bottom of the factor-`mm` window it can land in. The
condition is stated here, ahead of the clause that uses it, because it is a hypothesis on the input
`q₀` and has to be expressible inside that clause's `∀ q₀` block.

The threshold sequence is a parameter, not a formula. `mainConstructBranch_size_ge` says *branch →
the statement is at least `⌈4·mm·i·log₂(1/θ)⌉·mm^i`*, a lower bound for the true threshold, whereas
the randomness sum needs the converse at every level below the crossing (*statement at least the
threshold → the level is served by the Main Construct*, so its record is logarithmic rather than
quadratic); for that the scale has to dominate the threshold. So the clause below quantifies over a
sequence `Θ` and exposes only the two properties needed to discharge the condition by padding:

* `mm · Θ i ≤ Θ (i+1)`: the sequence grows by a factor `mm` per level;
* `i ≤ Θ i`: it is unbounded, so a crossing level exists at every size.

`exists_landing_of_step` needs nothing else, so the chain may instantiate `Θ` at the true threshold
(`chainThresholdScale` below, with `mainConstructSizeHypAt_of_chainThresholdBits` stating that it
dominates the size hypothesis) without the padding step having to know `c`, `c₀`, `γ` or `ρ₀`. -/

/-- **The landing condition on a level-`0` query count, at a threshold sequence `Θ`.**

At the crossing level `n`, the least level whose threshold `⌈log₂q₀⌉` no longer clears, the chain's
statement is a priori anywhere in a window of ratio `mm`, and the terminal is charged its square.
This condition says it lands within a factor `2` of the bottom of that window, which is the half
`theorem26_geometricCore` absorbs.

It is an arithmetic property of a natural number, and `exists_padding_chainLandingAt` says every
`q₀` can be padded into one satisfying it, at every `Θ` with the two properties above. So it is a
hypothesis on the input `q₀`, not a claim about the chain's randomness:
`exists_theorem26_chainIngredients_of_base` discharges it by proof-side repetition. -/
def ChainLandingAt (mm : ℕ) (Θ : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ n : ℕ,
    (∀ j, j < n → Θ j ≤ Nat.clog 2 q) ∧
    Nat.clog 2 q < Θ n ∧
    mm * Nat.clog 2 q ≤ 2 * Θ n

/-- **The per-level records the mixed crossover gives the randomness accounting.**

Exactly the conclusion of
`PCP.BGHSV05.exists_terminalCrossover_inhabitedRobustInnerFamily_addressable_sized_budget` beyond the
family and the addressability invariant: which of the two branches serves a level, and what that
branch charges in coins and in queries.  The branch condition is spelled out rather than replaced by
the maximum of the two bounds, because the Main Construct's per-level cost is logarithmic in the
statement size while the terminal's is quadratic; a maximum would be useless at level `0`.

These records alone do not imply Theorem 2.6's randomness clause; see
`TODO(theorem26-chain-randomness-refuted)` in the docstring of `exists_theorem26_chainRandomness`.
The terminal clause permits the quadratic record at any level whose Main-Construct size hypothesis
fails, and `mainConstructBranch_size_ge` shows that hypothesis fails while the statement is still
`poly(log₂log₂T)`. The clause therefore also assumes the landing condition `ChainLandingAt`. -/
def ChainLevelRecords (c c₀ cIn cQ cR B₀ mm : ℕ) (levels : ℕ → ℕ) (θ ρ₀ γ : ℕ → ℝ)
    (rIn d : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ M i bound : ℕ, 0 < d M i bound) ∧
  (∀ M i bound : ℕ,
    mainConstructBranch c c₀ cIn mm (levels M) i bound (γ M) (θ M) (ρ₀ M) →
      rIn M i bound ≤
          mainConstructLevelRandExponent B₀ c c₀ cIn mm bound (γ M) (θ M ^ i * ρ₀ M) 1 ∧
        d M i bound ^ mm <
          mainConstructLevelQueryCap c c₀ cIn mm bound (γ M) (θ M ^ i * ρ₀ M) ∧
        2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight mm (c₀ * decisionBudget cIn bound)
          ≤ d M i bound) ∧
  (∀ M i bound : ℕ,
    ¬ mainConstructBranch c c₀ cIn mm (levels M) i bound (γ M) (θ M) (ρ₀ M) →
      rIn M i bound ≤ cR * (decisionBudget cIn bound + d M i bound + 1) ^ 2 ∧
        d M i bound ≤ terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M))

/-! ## The four estimates the randomness clause factors into

The estimates `exists_theorem26_chainRandomness` needs are stated here one at a time, each with its
own hypotheses and its own `∀ᶠ` threshold, so that each can be checked separately.

The level count is `theorem26ChainLevels`, but the estimates below are stated in terms of the
property `dq₀/ε ≤ mm^{levels-1}` rather than the formula, so that the additive offset `k` stays
free. -/

/-- `⌈log_b n⌉ ≤ n` at every base `b ≥ 2`. -/
theorem clog_base_le_self {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : Nat.clog b n ≤ n := by
  refine Nat.clog_le_of_le_pow ?_
  have hp := Nat.mul_le_pow (a := 2) (by decide) n
  have hmono : (2 : ℕ) ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
  omega

/-- `b ^ ⌈log_b n⌉ ≤ b · n` for `n ≥ 1`: the least power of `b` above `n` overshoots by less than a
factor `b`.  This is what tames the geometric per-level costs once `mm` is above the `θ`-floor. -/
theorem pow_clog_le_mul {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : b ^ Nat.clog b n ≤ b * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    simpa using Nat.one_le_iff_ne_zero.mpr (by omega : b ≠ 0)
  · have hlt := Nat.pow_pred_clog_lt_self b (x := n) (by omega)
    rw [Nat.pred_eq_sub_one] at hlt
    have hpos : 0 < Nat.clog b n := Nat.clog_pos (by omega) h
    calc b ^ Nat.clog b n = b * b ^ (Nat.clog b n - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ ≤ b * n := Nat.mul_le_mul_left _ hlt.le

/-- **`⌈log₂⌉ is eventually linear, with an explicit constant**: `K·⌈log₂x⌉ ≤ x + K(K+1)(K+2)`.

The fact every fixed-point argument in this file needs and none of the `Nat.clog` API supplies:
`clog_base_le_self` gives only `⌈log₂x⌉ ≤ x`, which is useless when the log is multiplied by a
constant.  The proof is the usual split — below `(K+1)(K+2)` the logarithm is bounded by a constant,
above it `x > 2^{⌈log₂x⌉−1} ≥ (K+2)(⌈log₂x⌉−K−1) ≥ K·⌈log₂x⌉`.

Used with `K` replaced by `t·K` it gives the *fractional* form `t·K·⌈log₂x⌉ ≤ x + C`, which is what
`chainStepSlack_cap` needs: the cap's own logarithm has to be beaten by a fraction of the cap. -/
theorem mul_clog_le_add (K x : ℕ) : K * Nat.clog 2 x ≤ x + K * ((K + 1) * (K + 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 x = m := ⟨_, rfl⟩
  rw [hm]
  by_cases hcase : m ≤ (K + 1) * (K + 2)
  · have h : K * m ≤ K * ((K + 1) * (K + 2)) := Nat.mul_le_mul_left _ hcase
    omega
  · have hlarge : (K + 1) * (K + 2) < m := by omega
    have hK2 : K + 2 ≤ m := by nlinarith
    have hx1 : 1 < x := by
      by_contra hx
      have h0 : Nat.clog 2 x = 0 := Nat.clog_of_right_le_one (by omega) 2
      omega
    have hx : 2 ^ (m - 1) < x := by
      have h := Nat.pow_pred_clog_lt_self 2 (x := x) hx1
      rwa [hm] at h
    obtain ⟨j, hj⟩ : ∃ j, m - 1 = (K + 1) + j := ⟨m - K - 2, by omega⟩
    have h1 : K + 2 ≤ 2 ^ (K + 1) := by
      have := Nat.lt_two_pow_self (n := K + 1)
      omega
    have h2 : j + 1 ≤ 2 ^ j := by
      have := Nat.lt_two_pow_self (n := j)
      omega
    have hsplit : (2 : ℕ) ^ (m - 1) = 2 ^ (K + 1) * 2 ^ j := by rw [← pow_add, ← hj]
    have hprod : (K + 2) * (j + 1) ≤ 2 ^ (m - 1) := by
      rw [hsplit]
      exact Nat.mul_le_mul h1 h2
    have hmj : m = K + 2 + j := by omega
    have hKm : K * m ≤ (K + 2) * (j + 1) := by
      rw [hmj]
      rw [hmj] at hlarge
      nlinarith
    omega

/-- **The chain's level count.**

Enough Main-Construct levels for `mm^{levels-1} ≥ dq₀/ε`, which is what brings the level-`0`
statement size `Θ(Λ^{dq₀})` down to the `Λ^{ε}` at which the terminal's quadratic randomness record
is the displayed bracket's own first term.  The additive offset `k` absorbs the
`O(c·levels·log(1/θ))` packaging term in `log₂` of the size; the chain uses `k = 2`
(`theorem26ChainLevels_pow_ge_mul`). -/
def theorem26ChainLevels (mm dq₀ k : ℕ) (ε : ℕ → ℝ) (M : ℕ) : ℕ :=
  Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ + k

theorem theorem26ChainLevels_pos {mm dq₀ k : ℕ} (hk : 0 < k) (ε : ℕ → ℝ) (M : ℕ) :
    0 < theorem26ChainLevels mm dq₀ k ε M := by
  simp only [theorem26ChainLevels]
  omega

/-- **The level count has the defining property**, at every offset `k ≥ 1`: `mm^{levels-1}` is at
least `dq₀/ε`. -/
theorem theorem26ChainLevels_pow_ge {mm dq₀ k : ℕ} (hmm : 2 ≤ mm) (hk : 1 ≤ k) {ε : ℕ → ℝ}
    {M : ℕ} :
    (dq₀ : ℝ) / ε M ≤ (mm : ℝ) ^ (theorem26ChainLevels mm dq₀ k ε M - 1) := by
  have hceil : (dq₀ : ℝ) / ε M ≤ (⌈(dq₀ : ℝ) / ε M⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : (⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) ≤ mm ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ :=
    Nat.le_pow_clog (by omega) _
  have hle : Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ ≤ theorem26ChainLevels mm dq₀ k ε M - 1 := by
    simp only [theorem26ChainLevels]
    omega
  have hmono : (mm : ℝ) ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ ≤
      (mm : ℝ) ^ (theorem26ChainLevels mm dq₀ k ε M - 1) := by
    refine pow_le_pow_right₀ ?_ hle
    exact_mod_cast Nat.one_le_of_lt hmm
  have hpowR : ((⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) : ℝ) ≤ (mm : ℝ) ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ := by
    exact_mod_cast hpow
  linarith

/-- **The offset is `k = 2`, and this is the extra root level it buys.**

`theorem26ChainLevels_pow_ge` gives `dq₀/ε ≤ mm^{levels-1}`, which drives the terminal's statement
size down to `Λ^{ε}`.  At `k = 2` one gets a whole further root level, `mm·(dq₀/ε) ≤ mm^{levels-1}`,
hence a terminal statement size of `Λ^{ε/mm}`.

**That extra level is not slack, it is forced, and by the terminal's `logFactor⁴`.**  The terminal's
randomness record is quadratic in `decisionBudget cIn bound = cIn·bound·(log₂(bound+1)+1)⁴`, *not* in
`bound` — the quadratic dependence is inherent to the Hadamard construction (its table lives on
`QuadraticIndex (Fin M) → GF(2)`, a group with `M + M²` coordinates, and self-correction needs
offsets uniform on the whole group), so this cannot be bargained down.  At `k = 1` and a *constant*
`ε` — admissible, since `theorem26EpsilonLowerBound` never exceeds `1/2` — the terminal sits at
`bound ≈ Λ^{ε}`, its `logFactor` is `Θ(ε·log₂log₂T)`, and its coins are
`Λ^{2ε}·Θ((log₂log₂T)⁸)`, while the whole displayed bracket at a constant `ε` is `Θ(Λ^{2ε})`: the
`(log₂log₂T)⁸` is not absorbed and `k = 1` **fails**.  At `k = 2` the coins are
`Λ^{2ε/mm}·Θ((ε·log₂log₂T/mm)⁸)` against the same `Θ(Λ^{2ε})`, and
`(log₂log₂T)⁸ ≤ cA·Λ^{2ε(1-1/mm)} = cA·2^{2ε(1-1/mm)·log₂log₂T}` holds for all large `M` at every
`mm ≥ 2`.

**The two ends of the `ε` range are held by different constants.**  At a constant `ε` it is this
offset that does the work, as above.  At the *smallest* admissible `ε` the offset is nearly
irrelevant — there `Λ^{ε/mm} = 2^{log₂log₂log₂T/(2mm)}` is already tiny — and what does the work is
the floor `mm ≥ (1/θ)^{c+2}`: the packaging factor of `mainConstructLevelQueryRoot` adds
`Θ(c·levels·log(1/θ)) = Θ(log₂log₂log₂T)` to `log₂` of the terminal's size, which is the *same*
order as the main term `ε·log₂log₂T/mm`, so the size is `2^{Θ(log₂log₂log₂T)}` and fits the
allowance `Θ((log₂log₂T)²/log₂log₂log₂T)` exactly when that floor holds. -/
theorem theorem26ChainLevels_pow_ge_mul {mm dq₀ : ℕ} (hmm : 2 ≤ mm) {ε : ℕ → ℝ} {M : ℕ} :
    (mm : ℝ) * ((dq₀ : ℝ) / ε M) ≤ (mm : ℝ) ^ (theorem26ChainLevels mm dq₀ 2 ε M - 1) := by
  have hmmR : (0 : ℝ) ≤ (mm : ℝ) := Nat.cast_nonneg _
  have hceil : (dq₀ : ℝ) / ε M ≤ (⌈(dq₀ : ℝ) / ε M⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : (⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) ≤ mm ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ :=
    Nat.le_pow_clog (by omega) _
  have hpowR : ((⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) : ℝ) ≤ (mm : ℝ) ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ := by
    exact_mod_cast hpow
  have hidx : theorem26ChainLevels mm dq₀ 2 ε M - 1 = Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ + 1 := by
    simp only [theorem26ChainLevels]
    omega
  rw [hidx, pow_succ]
  have h : (dq₀ : ℝ) / ε M ≤ (mm : ℝ) ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ := hceil.trans hpowR
  calc (mm : ℝ) * ((dq₀ : ℝ) / ε M)
      ≤ (mm : ℝ) * (mm : ℝ) ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ :=
        mul_le_mul_of_nonneg_left h hmmR
    _ = (mm : ℝ) ^ Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ * (mm : ℝ) := by ring

/-- **`1/ε` is at least exponential in the level count.**

`theorem26ChainLevels_pow_ge_mul` bounds `mm^{levels-1}` from below by `mm·dq₀/ε`, which is what
drives the terminal's statement size down.  The terminal query clause needs the other direction:
the budget `cq/ε` has to pay for `terminalQueryCount cQ (θ^{levels-1}·ρ₀) γ`, which grows like
`(1/θ)^{levels}`, so `1/ε` must be at least exponential in `levels`.

It is, by construction: `levels = ⌈log_mm⌈dq₀/ε⌉⌉ + 2` is the least such level count up to the
offset, so `Nat.pow_pred_clog_lt_self` gives `mm^{levels-3} < ⌈dq₀/ε⌉`.  Together with the floor
`(1/θ)^p ≤ mm` this makes the query clause hold at small `ε`: the budget grows like
`mm^{levels-3}` while the terminal's count grows like `mm^{⌈(levels-1)/p⌉}`, and `p ≥ 2` opens a gap
that widens with `levels`.  So the `mm`-floor carries the query clause as well as the randomness
clause.

The hypothesis `2 ≤ ⌈dq₀/ε⌉` is not a restriction in context: it fails only when `ε ≥ dq₀`, where
`levels = 2` and every quantity in the clause is a constant. -/
theorem theorem26ChainLevels_pow_lt {mm dq₀ : ℕ} (hmm : 2 ≤ mm) {ε : ℕ → ℝ} {M : ℕ}
    (hn : 2 ≤ ⌈(dq₀ : ℝ) / ε M⌉₊) :
    mm ^ (theorem26ChainLevels mm dq₀ 2 ε M - 3) < ⌈(dq₀ : ℝ) / ε M⌉₊ := by
  have h := Nat.pow_pred_clog_lt_self mm
    (x := ⌈(dq₀ : ℝ) / ε M⌉₊) (by omega)
  rw [Nat.pred_eq_sub_one] at h
  have hidx : theorem26ChainLevels mm dq₀ 2 ε M - 3 = Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ - 1 := by
    simp only [theorem26ChainLevels]
    omega
  rw [hidx]
  exact h

/-- **The same, as a lower bound on `1/ε`.**

`mm^{levels-3} < ⌈dq₀/ε⌉ ≤ dq₀·(1/ε) + 1`. -/
theorem theorem26ChainLevels_pow_le_one_div {mm dq₀ : ℕ} (hmm : 2 ≤ mm) (hdq₀ : 0 < dq₀)
    {ε : ℕ → ℝ} {M : ℕ} (hε0 : 0 < ε M) (hn : 2 ≤ ⌈(dq₀ : ℝ) / ε M⌉₊) :
    ((mm : ℝ) ^ (theorem26ChainLevels mm dq₀ 2 ε M - 3) - 1) / (dq₀ : ℝ) ≤ 1 / ε M := by
  have hdq₀R : (0 : ℝ) < (dq₀ : ℝ) := by exact_mod_cast hdq₀
  have hlt : mm ^ (theorem26ChainLevels mm dq₀ 2 ε M - 3) < ⌈(dq₀ : ℝ) / ε M⌉₊ :=
    theorem26ChainLevels_pow_lt hmm hn
  have hltR : ((mm : ℝ)) ^ (theorem26ChainLevels mm dq₀ 2 ε M - 3)
      < ((⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hceil : ((⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) : ℝ) ≤ (dq₀ : ℝ) / ε M + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hdiv : (dq₀ : ℝ) / ε M = (dq₀ : ℝ) * (1 / ε M) := by ring
  rw [div_le_iff₀ hdq₀R]
  linarith [hltR, hceil, hdiv]

/-- **The level count is below `(dq₀+k+1)/ε`.**

`⌈log_mm n⌉ ≤ n` and `⌈dq₀/ε⌉ ≤ dq₀/ε + 1`, and `1 ≤ 1/ε`.  This is the bound the logarithmic
aggregate uses; it is far from tight (`levels` is `Θ(log(1/ε))`), but nothing below needs the
logarithm. -/
theorem theorem26ChainLevels_le {mm dq₀ k : ℕ} (hmm : 2 ≤ mm) {ε : ℕ → ℝ} {M : ℕ}
    (hε0 : 0 < ε M) (hε1 : ε M ≤ 1) :
    ((theorem26ChainLevels mm dq₀ k ε M : ℕ) : ℝ) ≤ ((dq₀ + k + 1 : ℕ) : ℝ) * (1 / ε M) := by
  have hone : (1 : ℝ) ≤ 1 / ε M := by
    rw [le_div_iff₀ hε0]; linarith
  have hclog : Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ ≤ ⌈(dq₀ : ℝ) / ε M⌉₊ := clog_base_le_self hmm _
  have hceil : ((⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) : ℝ) ≤ (dq₀ : ℝ) / ε M + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcast : ((theorem26ChainLevels mm dq₀ k ε M : ℕ) : ℝ) ≤
      ((⌈(dq₀ : ℝ) / ε M⌉₊ : ℕ) : ℝ) + (k : ℝ) := by
    have : theorem26ChainLevels mm dq₀ k ε M ≤ ⌈(dq₀ : ℝ) / ε M⌉₊ + k := by
      simp only [theorem26ChainLevels]; omega
    exact_mod_cast this
  have hdiv : (dq₀ : ℝ) / ε M = (dq₀ : ℝ) * (1 / ε M) := by ring
  have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk1 : (k : ℝ) * 1 ≤ (k : ℝ) * (1 / ε M) := mul_le_mul_of_nonneg_left hone hknn
  push_cast
  linarith [hcast, hceil, hdiv, hk1, hone]

/-- **The displayed allowance dominates `(1/ε)·log₂log₂T`.**

The bracket's second summand is `(1/ε + Λ^ε)·log₂log₂T` and both other terms are nonnegative.  This
is the only lower bound on the allowance the estimates below use. -/
theorem one_div_mul_theorem25LogLog_le_theorem26Bracket {T : ℕ → ℕ} {ε : ℕ → ℝ} {m : ℕ} :
    ((1 : ℝ) / ε m) * (theorem25LogLog T m : ℝ) ≤
      Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
        ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
          (theorem25LogLog T m : ℝ) := by
  have h1 : (0 : ℝ) ≤ Real.rpow (theorem25Log T m : ℝ) (2 * ε m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T m : ℝ) (ε m) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 : (0 : ℝ) ≤ (theorem25LogLog T m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Estimate (iv): the logarithmic aggregate.**

Every level whose randomness is logarithmic in its statement size contributes at most
`K·log₂log₂T` bits (estimate (iii'), `theorem26_levelSize_le` below), and there are at most
`K·(1/ε)` levels (`theorem26ChainLevels_le`), so the whole sum is inside `K²` copies of the
displayed allowance.  No shrinking-rate argument enters here: the crude bound
`log₂N_i ≤ log₂N₀` is enough. -/
theorem theorem26_logAggregate_le {T : ℕ → ℕ} {ε : ℕ → ℝ} {levels K M : ℕ} {f : ℕ → ℕ}
    (hlev : ((levels : ℕ) : ℝ) ≤ (K : ℝ) * (1 / ε M))
    (hf : ∀ i, f i ≤ K * theorem25LogLog T M) :
    ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ) ≤
      ((K * K : ℕ) : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) := by
  have hsum : ∑ i ∈ Finset.range levels, f i ≤ levels * (K * theorem25LogLog T M) := by
    calc ∑ i ∈ Finset.range levels, f i
        ≤ ∑ _i ∈ Finset.range levels, K * theorem25LogLog T M :=
          Finset.sum_le_sum fun i _ => hf i
      _ = levels * (K * theorem25LogLog T M) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsumR : ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ) ≤
      ((levels : ℕ) : ℝ) * ((K : ℝ) * (theorem25LogLog T M : ℝ)) := by
    exact_mod_cast hsum
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hLL : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
  have hstep : ((levels : ℕ) : ℝ) * ((K : ℝ) * (theorem25LogLog T M : ℝ)) ≤
      ((K : ℝ) * (K : ℝ)) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hlev (by positivity : (0:ℝ) ≤ (K : ℝ) * (theorem25LogLog T M : ℝ))
    nlinarith
  have hbr := one_div_mul_theorem25LogLog_le_theorem26Bracket (T := T) (ε := ε) (m := M)
  have hfin := mul_le_mul_of_nonneg_left hbr (by positivity : (0:ℝ) ≤ (K : ℝ) * (K : ℝ))
  rw [Nat.cast_mul]
  linarith

/-- **Estimate (iii'): every level's logarithmic randomness is `O(log₂log₂T)`.**

The Main-Construct branch charges
`⌈log₂(10·mm·blockedRouteDimension …)⌉ + 6·(c·mm·⌈log₂ queryBase⌉ + mm + ⌈log₂(5(3N_i+19))⌉)`
(`PCP.BGHSV05.mainConstructLevelRandBits_le`), all of it logarithmic in the level's statement size.
For a statement size `x ≤ q₀` with `q₀ ≤ cq₀·Λ^{dq₀}`, the instance size is
`N ≤ c₀·decisionBudget cIn x`, so each level's logarithmic part is `O(dq₀·log₂Λ) = O(log₂log₂T)`.

The proof is `Nat.clog`/`Nat.log` bookkeeping over a product and a fourth power.
`exists_levelSize_bound` is the form the chain uses: the chain's later statements need not be below
`q₀`, because the packaging factor may enlarge them, so the class has to be inflated by the
accumulated slack. -/
theorem theorem26_levelSize_le (T : ℕ → ℕ) (c₀ cIn cq₀ dq₀ : ℕ) (q₀ : ℕ → ℕ)
    (hq₀ : ∀ᶠ M in Filter.atTop, q₀ M ≤ cq₀ * theorem25Log T M ^ dq₀) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ M in Filter.atTop, ∀ x ≤ q₀ M,
      Nat.clog 2 (c₀ * decisionBudget cIn x) ≤ K * theorem25LogLog T M := by
  refine ⟨c₀ * cIn + 5 * cq₀ + 5 * dq₀ + 8, by omega, ?_⟩
  filter_upwards [hq₀] with M hM
  intro x hx
  set LL := theorem25LogLog T M with hLLdef
  have hLL1 : 1 ≤ LL := by
    rw [hLLdef, theorem25LogLog]; omega
  -- `Λ ≤ 2^{log₂log₂T}`
  have hΛ : theorem25Log T M ≤ 2 ^ LL := by
    rw [hLLdef, theorem25LogLog]
    exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  set E := cq₀ + dq₀ * LL with hEdef
  -- the level's statement size is below `2^E`
  have hxE : x ≤ 2 ^ E := by
    have hcq : cq₀ ≤ 2 ^ cq₀ := Nat.lt_two_pow_self.le
    have hpow : theorem25Log T M ^ dq₀ ≤ (2 ^ LL) ^ dq₀ := Nat.pow_le_pow_left hΛ dq₀
    have hcalc : cq₀ * theorem25Log T M ^ dq₀ ≤ 2 ^ cq₀ * (2 ^ LL) ^ dq₀ :=
      Nat.mul_le_mul hcq hpow
    have hrw : (2 : ℕ) ^ cq₀ * (2 ^ LL) ^ dq₀ = 2 ^ E := by
      rw [hEdef, pow_add, ← pow_mul, mul_comm LL dq₀]
    omega
  -- hence its `logFactor` is below `E + 2`
  have hlf : logFactor x ≤ E + 2 := by
    have hx1 : x + 1 ≤ 2 ^ (E + 1) := by
      have h2 : (2 : ℕ) ^ E + 1 ≤ 2 ^ (E + 1) := by
        have : (1 : ℕ) ≤ 2 ^ E := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      omega
    have hlog : Nat.log 2 (x + 1) ≤ E + 1 := by
      have := Nat.log_mono_right (b := 2) hx1
      rwa [Nat.log_pow (by norm_num)] at this
    rw [logFactor]
    omega
  -- the whole presented instance is below `2^{c₀·cIn + 5E + 8}`
  have hbound : c₀ * decisionBudget cIn x ≤ 2 ^ (c₀ * cIn + 5 * E + 8) := by
    have hlf4 : logFactor x ^ 4 ≤ (2 ^ (E + 2)) ^ 4 :=
      Nat.pow_le_pow_left (hlf.trans Nat.lt_two_pow_self.le) 4
    have hconst : c₀ * cIn ≤ 2 ^ (c₀ * cIn) := Nat.lt_two_pow_self.le
    have hstep : c₀ * decisionBudget cIn x = (c₀ * cIn) * x * logFactor x ^ 4 := by
      rw [decisionBudget]; ring
    rw [hstep]
    calc (c₀ * cIn) * x * logFactor x ^ 4
        ≤ 2 ^ (c₀ * cIn) * 2 ^ E * (2 ^ (E + 2)) ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul hconst hxE) hlf4
      _ = 2 ^ (c₀ * cIn + 5 * E + 8) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
  refine Nat.clog_le_of_le_pow (hbound.trans (Nat.pow_le_pow_right (by norm_num) ?_))
  -- `c₀·cIn + 5(cq₀ + dq₀·LL) + 8 ≤ (c₀·cIn + 5cq₀ + 5dq₀ + 8)·LL`, since `LL ≥ 1`
  have h1 : c₀ * cIn ≤ c₀ * cIn * LL := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 5 * cq₀ ≤ 5 * cq₀ * LL := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (8 : ℕ) ≤ 8 * LL := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 5 * (cq₀ + dq₀ * LL) = 5 * cq₀ + 5 * dq₀ * LL := by ring
  have h5 : (c₀ * cIn + 5 * cq₀ + 5 * dq₀ + 8) * LL
      = c₀ * cIn * LL + 5 * cq₀ * LL + 5 * dq₀ * LL + 8 * LL := by ring
  rw [hEdef, h5, h4]
  omega

/-- `k³ ≤ 64·2^k`. -/
theorem cube_le_mul_two_pow (k : ℕ) : k ^ 3 ≤ 64 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> norm_num
    · have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        have hn1 : 3 * n + 1 ≤ n ^ 2 := by nlinarith
        have hn2 : 4 * n ^ 2 ≤ n ^ 3 := by nlinarith
        nlinarith [hn1, hn2]
      calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := hstep
        _ ≤ 2 * (64 * 2 ^ n) := by omega
        _ = 64 * 2 ^ (n + 1) := by ring

/-- **`(log₂ n)³ ≤ 64·n`.**

The growth fact the geometric estimate below reduces to, at `n = log₂log₂T`: the level count is
`Θ(log₂ n)` because `Theorem26EpsilonAdmissible` bounds `1/ε` by `2n`, and its cube has to fit an
allowance proportional to `n`. -/
theorem log_cube_le (n : ℕ) : Nat.log 2 n ^ 3 ≤ 64 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc Nat.log 2 n ^ 3 ≤ 64 * 2 ^ Nat.log 2 n := cube_le_mul_two_pow _
      _ ≤ 64 * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- `(a+b)³ ≤ 8(a³+b³)`. -/
theorem add_cube_le (a b : ℕ) : (a + b) ^ 3 ≤ 8 * (a ^ 3 + b ^ 3) := by
  rcases le_total a b with h | h
  · have h1 : (a + b) ^ 3 ≤ (2 * b) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (2 * b) ^ 3 = 8 * b ^ 3 := by ring
    omega
  · have h1 : (a + b) ^ 3 ≤ (2 * a) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
    omega

/-- `(a+b)⁴ ≤ 16(a⁴+b⁴)`. -/
theorem add_pow_four_le (a b : ℕ) : (a + b) ^ 4 ≤ 16 * (a ^ 4 + b ^ 4) := by
  rcases le_total a b with h | h
  · have h1 : (a + b) ^ 4 ≤ (2 * b) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (2 * b) ^ 4 = 16 * b ^ 4 := by ring
    omega
  · have h1 : (a + b) ^ 4 ≤ (2 * a) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (2 * a) ^ 4 = 16 * a ^ 4 := by ring
    omega

/-- `k⁴ ≤ 32·2^k`. -/
theorem pow_four_le_mul_two_pow (k : ℕ) : k ^ 4 ≤ 32 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num
    · have hstep : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
        have hn1 : 4 * n + 6 ≤ n ^ 2 := by nlinarith
        have hn2 : 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 ≤ n ^ 4 := by nlinarith
        nlinarith
      calc (n + 1) ^ 4 ≤ 2 * n ^ 4 := hstep
        _ ≤ 2 * (32 * 2 ^ n) := by omega
        _ = 32 * 2 ^ (n + 1) := by ring

/-- **`(log₂ n)⁴ ≤ 32·n`.**

The exponent-`4` instance of the growth hypothesis of `theorem26_geometricCore`, at
`n = log₂log₂T`. -/
theorem log_pow_four_le (n : ℕ) : Nat.log 2 n ^ 4 ≤ 32 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc Nat.log 2 n ^ 4 ≤ 32 * 2 ^ Nat.log 2 n := pow_four_le_mul_two_pow _
      _ ≤ 32 * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- `(a+b)^e ≤ 2^e·(a^e+b^e)`, at every exponent. -/
theorem add_pow_le (a b e : ℕ) : (a + b) ^ e ≤ 2 ^ e * (a ^ e + b ^ e) := by
  rcases le_total a b with h | h
  · have h1 : (a + b) ^ e ≤ (2 * b) ^ e := Nat.pow_le_pow_left (by omega) e
    have h2 : (2 * b) ^ e = 2 ^ e * b ^ e := by rw [mul_pow]
    have h3 : 2 ^ e * b ^ e ≤ 2 ^ e * (a ^ e + b ^ e) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega
  · have h1 : (a + b) ^ e ≤ (2 * a) ^ e := Nat.pow_le_pow_left (by omega) e
    have h2 : (2 * a) ^ e = 2 ^ e * a ^ e := by rw [mul_pow]
    have h3 : 2 ^ e * a ^ e ≤ 2 ^ e * (a ^ e + b ^ e) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega

/-- `k⁶ ≤ 2048·2^k`. -/
theorem pow_six_le_mul_two_pow (k : ℕ) : k ^ 6 ≤ 2048 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> norm_num
    · have hstep : (n + 1) ^ 6 ≤ 2 * n ^ 6 := by
        have e1 : 15 * n ^ 4 ≤ 2 * n ^ 5 := by
          calc 15 * n ^ 4 ≤ (2 * n) * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * n ^ 5 := by ring
        have e2 : 20 * n ^ 3 ≤ n ^ 5 := by
          calc 20 * n ^ 3 ≤ (n * n) * n ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = n ^ 5 := by ring
        have e3a : 6 * n ≤ 6 * n ^ 2 := by nlinarith
        have e3b : (1 : ℕ) ≤ n ^ 2 := by nlinarith
        have e3c : 22 * n ^ 2 ≤ n ^ 5 := by
          calc 22 * n ^ 2 ≤ (n * n * n) * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = n ^ 5 := by ring
        have e4 : 10 * n ^ 5 ≤ n ^ 6 := by
          calc 10 * n ^ 5 ≤ n * n ^ 5 := Nat.mul_le_mul_right _ h
            _ = n ^ 6 := by ring
        have hexp : (n + 1) ^ 6
            = n ^ 6 + (6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1) := by ring
        omega
      calc (n + 1) ^ 6 ≤ 2 * n ^ 6 := hstep
        _ ≤ 2 * (2048 * 2 ^ n) := by omega
        _ = 2048 * 2 ^ (n + 1) := by ring

/-- **`(log₂ n)⁶ ≤ 2048·n`.**

The growth fact the geometric estimate needs at the exponent the *parameter choice* forces; see
`theorem26_geometricCore` and `theorem26LevelGamma_eq`. -/
theorem log_pow_six_le (n : ℕ) : Nat.log 2 n ^ 6 ≤ 2048 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc Nat.log 2 n ^ 6 ≤ 2048 * 2 ^ Nat.log 2 n := pow_six_le_mul_two_pow _
      _ ≤ 2048 * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- **The chain's per-level soundness budget, in closed form: `s / (2·(levels+2))`.**

This forces the chain's proximity floor `ρ₀` to shrink with the level count.
`exists_theorem26_chainRandomness` must deliver `ρ₀ M / c₀ ≤ theorem26LevelGamma s (levels M) / c`,
which is Theorem 3.1's own side condition `δ₂/c₀ ≤ γ/c` read at `δ₂ = ρ₀`, while the soundness
budget is split over the chain's `levels + 1` verifiers and is therefore `Θ(1/levels)`.  Since
`levels → ∞` (it is `Θ(log₂(1/ε))`), no positive constant `ρ₀` satisfies that clause for all `M`:
`ρ₀` must be `O(1/levels)`.

By contrast `θ` can be constant: `mainConstructRetention c₀ γ = κ·(1-γ)/c₀ ≥ 3κ/(4c₀)` for
`γ ≤ 1/4`, so `θ = min (3κ/(4c₀)) (1/cQ)` clears both clauses 5 and 6 uniformly.

The consequence is quantitative, and is why `theorem26_geometricCore` is stated at a general
exponent.  Lemma 2.11's walk term is `Θ((1/γ³)·(1/δ_i²)·log(1/δ_i))` at `δ_i = θ^i·ρ₀/c₀`, so with
`ρ₀ = Θ(1/levels)` the factor `1/δ_i²` carries `1/ρ₀² = Θ(levels²)` on top of
`1/γ³ = Θ(levels³)`, and the `Σ_i i·(1/θ)^{2i}` weighting adds one more: the sum is
`Θ(levels⁶·log₂(1/θ)·⌈log₂B₀⌉·(1/θ)^{2·levels})`. -/
theorem theorem26LevelGamma_eq (s : ℝ) (levels : ℕ) :
    theorem26LevelGamma s levels = s / (2 * ((levels : ℝ) + 2)) := by
  have h : ((levels : ℝ) + 2) ≠ 0 := by positivity
  rw [theorem26LevelGamma, theorem26Gamma]
  field_simp

/-- **`Theorem26EpsilonAdmissible`'s lower bound on `ε`, in the form the chain accounting uses:
`1/ε ≤ 2·log₂log₂T`.**

The lower bound `ε ≥ theorem26EpsilonLowerBound` in `PCP.BGHSV05.Theorem26EpsilonAdmissible` is
used by Theorem 2.6's randomness accounting.  The chain's level count is `Θ(log(1/ε))`
(`theorem26ChainLevels`), and the two per-level costs that grow with the level count are
`(1/θ)^{p·levels}` with `1/θ` an absolute constant, so `theorem26_geometricCore` rests on a bound
`levels^e ≲ log₂log₂T`, obtained from `log₂ n` growth facts such as `log_cube_le` after this bound.
Without the lower bound, `levels` is unbounded in `1/ε`, the walk cost is no longer controlled by
`log₂log₂T`, and `theorem26_geometricCore` is false.

The bound itself is immediate: `theorem26EpsilonLowerBound = log₂log₂log₂T / (2·log₂log₂T)` and the
numerator is at least `1`. -/
theorem Theorem26EpsilonAdmissible.one_div_le {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) (M : ℕ) :
    (1 : ℝ) / ε M ≤ 2 * (theorem25LogLog T M : ℝ) := by
  obtain ⟨hε0, _, hlb⟩ := hε M
  have hLL1 : 1 ≤ theorem25LogLog T M := by rw [theorem25LogLog]; omega
  have hLLR : (1 : ℝ) ≤ (theorem25LogLog T M : ℝ) := by exact_mod_cast hLL1
  have hLLL1 : 1 ≤ theorem26LogLogLog T M := by rw [theorem26LogLogLog]; omega
  have hLLLR : (1 : ℝ) ≤ (theorem26LogLogLog T M : ℝ) := by exact_mod_cast hLLL1
  have hstep : (1 : ℝ) / (2 * (theorem25LogLog T M : ℝ)) ≤ theorem26EpsilonLowerBound T M := by
    rw [theorem26EpsilonLowerBound]
    gcongr
  have hpos : (0 : ℝ) < 1 / (2 * (theorem25LogLog T M : ℝ)) := by positivity
  have hle : (1 : ℝ) / (2 * (theorem25LogLog T M : ℝ)) ≤ ε M := hstep.trans hlb
  calc (1 : ℝ) / ε M ≤ 1 / (1 / (2 * (theorem25LogLog T M : ℝ))) :=
        one_div_le_one_div_of_le hpos hle
    _ = 2 * (theorem25LogLog T M : ℝ) := one_div_one_div _

/-- **Estimates (i)+(ii): the two geometric per-level costs.**

Both of the costs that grow with the level count have the shape `C·levels^e·(1/θ)^{p·levels}`:

* **Lemma 2.11's walk term, at `p = 2`.**  Summed over the chain it is
  `Σ_{i<levels} presentedLevelWalkLength c₀ γ δ_i · (walkPowerMultiplier … · ⌈log₂B₀⌉)` at
  `δ_i = θ^i·ρ₀/c₀`.  Unfolding: `presentedLevelWalkLength = spielmanWalkScale ·
  (⌈2/(γ(1-γ/3)²δ)⌉ + ⌈18/(γ³(1-γ/3)⁴δ²)⌉ + 1) = Θ(1/(γ³δ²))`, and
  `walkPowerMultiplier = 1 + ⌈log₂⌈2/((1-γ/3)²δ)⌉⌉ = Θ(log₂(1/δ))`.  At the chain's parameters
  `1/γ = Θ(levels)`, `1/ρ₀ = Θ(levels)` (`theorem26LevelGamma_eq`) and `1/δ_i = Θ(levels·(1/θ)^i)`,
  and the geometric sum is dominated by the top level, which gives the exponent `e = 6`.  The
  exponent `e` and its growth constant `Ce` are inputs, supplied at the call site by
  `log_cube_le`, `log_pow_four_le` or `log_pow_six_le`; `add_pow_le` is the generic
  `(a+b)^e ≤ 2^e(a^e+b^e)` the split needs.
* **The terminal's quadratic record at the statement size**, which
  `PCP.BGHSV05.pow_two_le_mainConstructLevelQueryRoot` bounds below by `(1/θ)^{c·i}` and which is
  therefore squared to `p = 2c`.

Above the floor `(1/θ)^p ≤ mm` the geometric factor collapses:
`(1/θ)^{p·levels} = ((1/θ)^p)^{levels} ≤ mm^{levels} ≤ mm^{k+1}·⌈dq₀/ε⌉ ≤ mm^{k+1}·(dq₀+1)/ε` by
`pow_clog_le_mul`, so what is left is `levels^e ≲ log₂log₂T`.  And
`Theorem26EpsilonAdmissible.one_div_le` gives `1/ε ≤ 2·log₂log₂T`, hence
`levels = O(log₂log₂log₂T)`, so the residual is `(log₂n)^e ≤ Ce·n` at `n = log₂log₂T`, which is the
hypothesis `hCe`.

The admissibility lower bound on `ε` is what makes the reduction work: without it `levels` is
unbounded in `1/ε` and the walk term is not controlled by `log₂log₂T` at all.  See
`Theorem26EpsilonAdmissible.one_div_le`.

The hypothesis `0 < dq₀` is needed: at `dq₀ = 0` the ceiling `⌈dq₀/ε⌉` is `0`, `pow_clog_le_mul`
does not apply, and the level count degenerates to the constant `k`.  Neither `0 < p` nor `θ ≤ 1`
is needed. -/
theorem theorem26_geometricCore (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (mm dq₀ k p C e Ce : ℕ) (hmm : 2 ≤ mm) (hdq₀ : 0 < dq₀)
    (hCe : ∀ n : ℕ, Nat.log 2 n ^ e ≤ Ce * n)
    (θ : ℝ) (hθ0 : 0 < θ) (hfloor : (1 / θ) ^ p ≤ (mm : ℝ)) :
    ∃ cA : ℕ, 0 < cA ∧ ∀ᶠ M in Filter.atTop,
      (C : ℝ) * ((theorem26ChainLevels mm dq₀ k ε M : ℕ) : ℝ) ^ e *
          (1 / θ) ^ (p * theorem26ChainLevels mm dq₀ k ε M) ≤
        (cA : ℝ) * ((1 : ℝ) / ε M) * (theorem25LogLog T M : ℝ) := by
  classical
  set K₁ : ℕ := 2 ^ e * (Ce * (2 * dq₀ + 1) + (1 + k) ^ e) with hK₁
  refine ⟨C * K₁ * mm ^ (k + 1) * (dq₀ + 1) + 1, Nat.succ_pos _, ?_⟩
  refine Filter.Eventually.of_forall fun M => ?_
  obtain ⟨hε0, hε1, -⟩ := hε M
  have hinv := hε.one_div_le M
  set LL := theorem25LogLog T M with hLLdef
  have hLL1 : 1 ≤ LL := by rw [hLLdef, theorem25LogLog]; omega
  have hLLR : (1 : ℝ) ≤ (LL : ℝ) := by exact_mod_cast hLL1
  have hone : (1 : ℝ) ≤ 1 / ε M := by rw [le_div_iff₀ hε0]; linarith
  have hdq₀R : (1 : ℝ) ≤ (dq₀ : ℝ) := by exact_mod_cast hdq₀
  set n := ⌈(dq₀ : ℝ) / ε M⌉₊ with hndef
  have hdivR : (dq₀ : ℝ) / ε M = (dq₀ : ℝ) * (1 / ε M) := by ring
  have hn1 : 0 < n := Nat.ceil_pos.mpr (by positivity)
  set L := theorem26ChainLevels mm dq₀ k ε M with hLdef
  -- step 1: the floor `(1/θ)^p ≤ mm` collapses the geometric factor
  have hgeo : (1 / θ) ^ (p * L) ≤ ((mm ^ L : ℕ) : ℝ) := by
    rw [pow_mul]
    have hnn : (0 : ℝ) ≤ (1 / θ) ^ p := by positivity
    have h := pow_le_pow_left₀ hnn hfloor L
    simpa using h
  -- step 2: `mm^{levels} ≤ mm^{k+1}·⌈dq₀/ε⌉`
  have hmmL : mm ^ L ≤ mm ^ (k + 1) * n := by
    have hsplit : mm ^ L = mm ^ k * mm ^ Nat.clog mm n := by
      rw [hLdef, theorem26ChainLevels, pow_add]; ring
    calc mm ^ L = mm ^ k * mm ^ Nat.clog mm n := hsplit
      _ ≤ mm ^ k * (mm * n) := Nat.mul_le_mul_left _ (pow_clog_le_mul hmm hn1)
      _ = mm ^ (k + 1) * n := by ring
  -- step 3: `⌈dq₀/ε⌉ ≤ (dq₀+1)·(1/ε)`
  have hnR : ((n : ℕ) : ℝ) ≤ ((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M) := by
    have hceil : ((n : ℕ) : ℝ) ≤ (dq₀ : ℝ) / ε M + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    rw [hdivR] at hceil
    push_cast
    nlinarith
  -- step 4: `levels^e`, via the growth hypothesis `hCe` after `1/ε ≤ 2·log₂log₂T`
  have hLle : L ≤ Nat.log 2 n + (1 + k) := by
    have h1 : Nat.clog mm n ≤ Nat.clog 2 n := Nat.clog_anti_left (by norm_num) hmm
    have h2 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have h3 : L = Nat.clog mm n + k := by rw [hLdef, theorem26ChainLevels, ← hndef]
    omega
  have hnLL : n ≤ 2 * dq₀ * LL + 1 := by
    rw [hndef]
    refine Nat.ceil_le.mpr ?_
    rw [hdivR]
    push_cast
    nlinarith
  have hcubeN : L ^ e ≤ K₁ * LL := by
    have h1 : L ^ e ≤ 2 ^ e * (Nat.log 2 n ^ e + (1 + k) ^ e) :=
      le_trans (Nat.pow_le_pow_left hLle e) (add_pow_le _ _ e)
    have h2 : Nat.log 2 n ≤ Nat.log 2 (2 * dq₀ * LL + 1) := Nat.log_mono_right hnLL
    have h3 : Nat.log 2 n ^ e ≤ Ce * (2 * dq₀ * LL + 1) :=
      le_trans (Nat.pow_le_pow_left h2 e) (hCe _)
    have h5 : Ce * (2 * dq₀ * LL + 1) ≤ Ce * (2 * dq₀ + 1) * LL := by nlinarith
    have h4 : (1 + k) ^ e ≤ (1 + k) ^ e * LL := Nat.le_mul_of_pos_right _ (by omega)
    calc L ^ e ≤ 2 ^ e * (Nat.log 2 n ^ e + (1 + k) ^ e) := h1
      _ ≤ 2 ^ e * (Ce * (2 * dq₀ + 1) * LL + (1 + k) ^ e * LL) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (h3.trans h5) h4)
      _ = K₁ * LL := by rw [hK₁]; ring
  have hcubeR : ((L : ℕ) : ℝ) ^ e ≤ ((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ) := by exact_mod_cast hcubeN
  have hgeo' : (1 / θ) ^ (p * L) ≤ ((mm ^ (k + 1) : ℕ) : ℝ) * ((n : ℕ) : ℝ) := by
    refine hgeo.trans ?_
    have h : ((mm ^ L : ℕ) : ℝ) ≤ ((mm ^ (k + 1) * n : ℕ) : ℝ) := by exact_mod_cast hmmL
    simpa using h
  have hC : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hstep1 : (C : ℝ) * ((L : ℕ) : ℝ) ^ e * (1 / θ) ^ (p * L) ≤
      (C : ℝ) * (((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ)) *
        (((mm ^ (k + 1) : ℕ) : ℝ) * ((n : ℕ) : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcubeR hC) hgeo' (by positivity) (by positivity)
  have hstep2 : ((mm ^ (k + 1) : ℕ) : ℝ) * ((n : ℕ) : ℝ) ≤
      ((mm ^ (k + 1) : ℕ) : ℝ) * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M)) :=
    mul_le_mul_of_nonneg_left hnR (by positivity)
  have hstep3 : (C : ℝ) * (((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ)) *
        (((mm ^ (k + 1) : ℕ) : ℝ) * ((n : ℕ) : ℝ)) ≤
      (C : ℝ) * (((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ)) *
        (((mm ^ (k + 1) : ℕ) : ℝ) * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M))) :=
    mul_le_mul_of_nonneg_left hstep2 (by positivity)
  have hid : (C : ℝ) * (((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ)) *
        (((mm ^ (k + 1) : ℕ) : ℝ) * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M)))
      = ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) : ℕ) : ℝ) * (1 / ε M) * ((LL : ℕ) : ℝ) := by
    push_cast; ring
  have hcA : ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) : ℕ) : ℝ) ≤
      ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ _
  have hlast : ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) : ℕ) : ℝ) * (1 / ε M) * ((LL : ℕ) : ℝ) ≤
      ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) + 1 : ℕ) : ℝ) * (1 / ε M) * ((LL : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hcA (by positivity : (0 : ℝ) ≤ 1 / ε M)
    exact mul_le_mul_of_nonneg_right h (by positivity)
  calc (C : ℝ) * ((L : ℕ) : ℝ) ^ e * (1 / θ) ^ (p * L)
      ≤ (C : ℝ) * (((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ)) *
          (((mm ^ (k + 1) : ℕ) : ℝ) * ((n : ℕ) : ℝ)) := hstep1
    _ ≤ (C : ℝ) * (((K₁ : ℕ) : ℝ) * ((LL : ℕ) : ℝ)) *
          (((mm ^ (k + 1) : ℕ) : ℝ) * (((dq₀ + 1 : ℕ) : ℝ) * (1 / ε M))) := hstep3
    _ = ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) : ℕ) : ℝ) * (1 / ε M) * ((LL : ℕ) : ℝ) := hid
    _ ≤ ((C * K₁ * mm ^ (k + 1) * (dq₀ + 1) + 1 : ℕ) : ℝ) * (1 / ε M) * ((LL : ℕ) : ℝ) := hlast

/-- `(log₂ n)² ≤ 64·n`. -/
theorem log_sq_le (n : ℕ) : Nat.log 2 n ^ 2 ≤ 64 * n := by
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h | h
  · simp [h]
  · calc Nat.log 2 n ^ 2 ≤ Nat.log 2 n ^ 3 := Nat.pow_le_pow_right h (by norm_num)
      _ ≤ 64 * n := log_cube_le n

/-- **The level count is `O(log₂log₂log₂T)`.**

`levels = ⌈log_mm⌈dq₀/ε⌉⌉ + k ≤ ⌈log₂⌈dq₀/ε⌉⌉ + k`, and `Theorem26EpsilonAdmissible.one_div_le`
caps `1/ε` at `2·log₂log₂T`.  This is the bound the per-level costs that grow *with the level index*
are summed against; `theorem26ChainLevels_le` (the crude `(dq₀+k+1)/ε`) is too weak for those. -/
theorem theorem26ChainLevels_le_clog {mm dq₀ k : ℕ} (hmm : 2 ≤ mm) {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) (M : ℕ) :
    theorem26ChainLevels mm dq₀ k ε M ≤
      Nat.clog 2 (2 * dq₀ * theorem25LogLog T M + 1) + k := by
  have hinv := hε.one_div_le M
  have hn : ⌈(dq₀ : ℝ) / ε M⌉₊ ≤ 2 * dq₀ * theorem25LogLog T M + 1 := by
    refine Nat.ceil_le.mpr ?_
    have hdivR : (dq₀ : ℝ) / ε M = (dq₀ : ℝ) * (1 / ε M) := by ring
    rw [hdivR]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) dq₀, hinv]
  have h1 : Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ ≤ Nat.clog 2 ⌈(dq₀ : ℝ) / ε M⌉₊ :=
    Nat.clog_anti_left (by norm_num) hmm
  have h2 : Nat.clog 2 ⌈(dq₀ : ℝ) / ε M⌉₊ ≤ Nat.clog 2 (2 * dq₀ * theorem25LogLog T M + 1) :=
    Nat.clog_mono_right 2 hn
  rw [theorem26ChainLevels]
  omega

/-- **Estimate (iv), for per-level costs that grow with the level index.**

`theorem26_logAggregate_le`'s hypothesis `f i ≤ K·log₂log₂T` is too strong for the sum the
accounting has.  Expanding a Main-Construct level with `PCP.BGHSV05.mainConstructLevelRandBits_le`,
the logarithmic part contains `6·c·mm·⌈log₂ (generalMainConstructQueryBase mm N γ δ_i)⌉` at
`generalMainConstructQueryBase mm N γ δ = mm + log₂N + ⌈1/γ⌉ + ⌈1/δ⌉ + 2`; the `⌈1/δ_i⌉` at
`δ_i = θ^i·ρ₀/c₀` is `Θ((1/θ)^i)`, so that summand is `Θ(c·mm·i·log₂(1/θ))`: it grows with the
level index, as `walkPowerMultiplier` does in the geometric estimate.  The uniform hypothesis
cannot be discharged from the records.

This version takes `f i ≤ K·(log₂log₂T + i)` instead, and needs one extra input:
`levels² ≤ K·log₂log₂T`, supplied by `theorem26ChainLevels_le_clog` together with `log_sq_le`.
`theorem26_logAggregate_le` is the `i`-free case. -/
theorem theorem26_logAggregate_le_of_index {T : ℕ → ℕ} {ε : ℕ → ℝ} {levels K M : ℕ} {f : ℕ → ℕ}
    (hone : (1 : ℝ) ≤ 1 / ε M)
    (hlev : ((levels : ℕ) : ℝ) ≤ (K : ℝ) * (1 / ε M))
    (hlev2 : levels * levels ≤ K * theorem25LogLog T M)
    (hf : ∀ i, f i ≤ K * (theorem25LogLog T M + i)) :
    ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ) ≤
      ((2 * (K * K) : ℕ) : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) := by
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hLL : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
  have hsum : ∑ i ∈ Finset.range levels, f i
      ≤ levels * (K * theorem25LogLog T M) + K * (levels * levels) := by
    calc ∑ i ∈ Finset.range levels, f i
        ≤ ∑ _i ∈ Finset.range levels, K * (theorem25LogLog T M + levels) :=
          Finset.sum_le_sum fun i hi =>
            le_trans (hf i)
              (Nat.mul_le_mul_left K (Nat.add_le_add_left (le_of_lt (Finset.mem_range.mp hi)) _))
      _ = levels * (K * (theorem25LogLog T M + levels)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = levels * (K * theorem25LogLog T M) + K * (levels * levels) := by ring
  have hsumR : ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ) ≤
      ((levels : ℕ) : ℝ) * ((K : ℝ) * (theorem25LogLog T M : ℝ)) +
        (K : ℝ) * ((levels * levels : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hLLeps : (theorem25LogLog T M : ℝ) ≤ (1 / ε M) * (theorem25LogLog T M : ℝ) :=
    le_mul_of_one_le_left hLL hone
  -- the `log₂log₂T` part: `levels·K·log₂log₂T ≤ K²·(1/ε)·log₂log₂T`
  have h1 : ((levels : ℕ) : ℝ) * ((K : ℝ) * (theorem25LogLog T M : ℝ)) ≤
      ((K : ℝ) * (K : ℝ)) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hlev
      (by positivity : (0 : ℝ) ≤ (K : ℝ) * (theorem25LogLog T M : ℝ))
    nlinarith
  -- the index part: `K·levels² ≤ K²·log₂log₂T ≤ K²·(1/ε)·log₂log₂T`
  have hlev2R : ((levels * levels : ℕ) : ℝ) ≤ (K : ℝ) * (theorem25LogLog T M : ℝ) := by
    exact_mod_cast hlev2
  have h2 : (K : ℝ) * ((levels * levels : ℕ) : ℝ) ≤
      ((K : ℝ) * (K : ℝ)) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by
    have hA : (K : ℝ) * ((levels * levels : ℕ) : ℝ)
        ≤ (K : ℝ) * ((K : ℝ) * (theorem25LogLog T M : ℝ)) :=
      mul_le_mul_of_nonneg_left hlev2R hKnn
    have hB : (K : ℝ) * ((K : ℝ) * (theorem25LogLog T M : ℝ))
        ≤ ((K : ℝ) * (K : ℝ)) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hLLeps (by positivity : (0 : ℝ) ≤ (K : ℝ) * (K : ℝ))
      nlinarith
    linarith
  have hbr := one_div_mul_theorem25LogLog_le_theorem26Bracket (T := T) (ε := ε) (m := M)
  have hfin := mul_le_mul_of_nonneg_left hbr
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) * ((K : ℝ) * (K : ℝ)))
  have hcast : ((2 * (K * K) : ℕ) : ℝ) = 2 * ((K : ℝ) * (K : ℝ)) := by push_cast; ring
  rw [hcast]
  linarith

/-- **The logarithmic aggregate with a per-level constant that grows with the level count.**

`theorem26_logAggregate_le_of_index` quantifies its `K` outside, and its conclusion carries `2·K²`,
so it is usable only when `K` does not move with `M`.  The chain's `K` does move:
`mainConstructRecord_le_of_size`'s constant contains the witnesses `Gw`, `Rw` for `⌈1/γ_M⌉` and
`c₀/ρ₀_M`, and those grow with `levels M`.  This is the same estimate with `K ≤ K₀·(levels+1)`
allowed, which is the shape the chain presents.

The numbers at both ends of the admissible range: with `K_M ≈ 12·c·mm·levels` the family sums to
`≈ 12c·mm·(levels²·LL + levels³)`; at `ε = LLL/(2LL)` that is `≈ 12c·mm·LLL²·LL/log₂²mm` against an
allowance of `Θ(LL²/LLL)`, a ratio of `LLL³/LL → 0`; at a constant `ε` it is `O(LL)` against
`(1/ε)·LL`.  Both fit, and the two ends are held by the same bracket term here, unlike the terminal
family, where they are not.

The three facts that absorb it are `levels ≤ K₀/ε`, `levels² ≤ K₀/ε` and `1/ε ≤ 2·LL`; the first two
are the `log_sq_le` family read at `u = ⌈dq₀/ε⌉`, the third is
`Theorem26EpsilonAdmissible.one_div_le`. -/
theorem theorem26_logAggregate_le_of_growing {T : ℕ → ℕ} {ε : ℕ → ℝ} {levels K K₀ M : ℕ}
    {f : ℕ → ℕ} (hK₀ : 0 < K₀) (hε0 : 0 < ε M)
    (hεLL : (1 : ℝ) / ε M ≤ 2 * (theorem25LogLog T M : ℝ))
    (hK : K ≤ K₀ * (levels + 1))
    (hlev : ((levels : ℕ) : ℝ) ≤ (K₀ : ℝ) * (1 / ε M))
    (hlev2 : ((levels * levels : ℕ) : ℝ) ≤ (K₀ : ℝ) * (1 / ε M))
    (hf : ∀ i, f i ≤ K * (theorem25LogLog T M + i)) :
    ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ) ≤
      ((6 * (K₀ * K₀ * K₀) : ℕ) : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) := by
  have hrp1 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrp2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (ε M) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLL : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
  have hεR : (0 : ℝ) < 1 / ε M := by positivity
  have hCnn : (0 : ℝ) ≤ ((6 * (K₀ * K₀ * K₀) : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the bracket dominates its own second term
  have hbracket : ((1 : ℝ) / ε M) * (theorem25LogLog T M : ℝ)
      ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ) := by
    nlinarith [hrp1, hrp2, hLL]
  have hbrnn : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
      ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
        (theorem25LogLog T M : ℝ) := le_trans (by positivity) hbracket
  rcases Nat.eq_zero_or_pos levels with rfl | hlev0
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact mul_nonneg hCnn hbrnn
  -- the `ℕ` bound: every summand is below its value at the last level
  have hnat : ∑ i ∈ Finset.range levels, f i
      ≤ K * (levels * theorem25LogLog T M + levels * levels) := by
    have hterm : ∀ i ∈ Finset.range levels,
        f i ≤ K * (theorem25LogLog T M + levels) := by
      intro i hi
      exact le_trans (hf i)
        (Nat.mul_le_mul_left _ (by have := Finset.mem_range.mp hi; omega))
    calc ∑ i ∈ Finset.range levels, f i
        ≤ (Finset.range levels).card • (K * (theorem25LogLog T M + levels)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = levels * (K * (theorem25LogLog T M + levels)) := by
          rw [Finset.card_range, smul_eq_mul]
      _ = K * (levels * theorem25LogLog T M + levels * levels) := by ring
  have hlevR : (0 : ℝ) ≤ (levels : ℝ) := Nat.cast_nonneg _
  have hK₀R : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _
  have hlev2R : (levels : ℝ) * (levels : ℝ) ≤ (K₀ : ℝ) * (1 / ε M) := by
    have h := hlev2
    push_cast at h
    exact h
  have hlevR' : (levels : ℝ) ≤ (K₀ : ℝ) * (1 / ε M) := hlev
  -- `K ≤ 2·K₀·levels`
  have hKR : (K : ℝ) ≤ 2 * (K₀ : ℝ) * (levels : ℝ) := by
    have h : K ≤ 2 * (K₀ * levels) := by
      have hstep : K₀ * (levels + 1) ≤ 2 * (K₀ * levels) := by nlinarith
      omega
    calc (K : ℝ) ≤ ((2 * (K₀ * levels) : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * (K₀ : ℝ) * (levels : ℝ) := by push_cast; ring
  -- the two families
  have hfam1 : (levels : ℝ) * (levels : ℝ) * (theorem25LogLog T M : ℝ)
      ≤ (K₀ : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ) :=
    mul_le_mul_of_nonneg_right hlev2R hLL
  have hfam2 : (levels : ℝ) * (levels : ℝ) * (levels : ℝ)
      ≤ (K₀ : ℝ) * (K₀ : ℝ) * (2 * (theorem25LogLog T M : ℝ)) * (1 / ε M) := by
    have h1 : (levels : ℝ) * (levels : ℝ) * (levels : ℝ)
        ≤ ((K₀ : ℝ) * (1 / ε M)) * ((K₀ : ℝ) * (1 / ε M)) :=
      mul_le_mul hlev2R hlevR' hlevR (by positivity)
    have h3 : (K₀ : ℝ) * (K₀ : ℝ) * (1 / ε M) * (1 / ε M)
        ≤ (K₀ : ℝ) * (K₀ : ℝ) * (1 / ε M) * (2 * (theorem25LogLog T M : ℝ)) :=
      mul_le_mul_of_nonneg_left hεLL (by positivity)
    nlinarith [h1, h3]
  -- assemble the `ℝ` bound
  have hsum : ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ)
      ≤ 2 * (K₀ : ℝ) * ((levels : ℝ) * (levels : ℝ) * (theorem25LogLog T M : ℝ)
          + (levels : ℝ) * (levels : ℝ) * (levels : ℝ)) := by
    have h1 : ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ)
        ≤ (K : ℝ) * ((levels : ℝ) * (theorem25LogLog T M : ℝ)
            + (levels : ℝ) * (levels : ℝ)) := by
      have h := hnat
      have hcast : ((K * (levels * theorem25LogLog T M + levels * levels) : ℕ) : ℝ)
          = (K : ℝ) * ((levels : ℝ) * (theorem25LogLog T M : ℝ)
              + (levels : ℝ) * (levels : ℝ)) := by push_cast; ring
      calc ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ)
          ≤ ((K * (levels * theorem25LogLog T M + levels * levels) : ℕ) : ℝ) := by
            exact_mod_cast h
        _ = _ := hcast
    have h2 : (K : ℝ) * ((levels : ℝ) * (theorem25LogLog T M : ℝ)
          + (levels : ℝ) * (levels : ℝ))
        ≤ (2 * (K₀ : ℝ) * (levels : ℝ)) * ((levels : ℝ) * (theorem25LogLog T M : ℝ)
            + (levels : ℝ) * (levels : ℝ)) :=
      mul_le_mul_of_nonneg_right hKR (by positivity)
    have h3 : (2 * (K₀ : ℝ) * (levels : ℝ)) * ((levels : ℝ) * (theorem25LogLog T M : ℝ)
          + (levels : ℝ) * (levels : ℝ))
        = 2 * (K₀ : ℝ) * ((levels : ℝ) * (levels : ℝ) * (theorem25LogLog T M : ℝ)
            + (levels : ℝ) * (levels : ℝ) * (levels : ℝ)) := by ring
    linarith
  have hfinal : 2 * (K₀ : ℝ) * ((levels : ℝ) * (levels : ℝ) * (theorem25LogLog T M : ℝ)
        + (levels : ℝ) * (levels : ℝ) * (levels : ℝ))
      ≤ ((6 * (K₀ * K₀ * K₀) : ℕ) : ℝ) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by
    have hK₀1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    push_cast
    nlinarith [hfam1, hfam2, hK₀R, hLL, hεR.le, hK₀1]
  calc ((∑ i ∈ Finset.range levels, f i : ℕ) : ℝ)
      ≤ 2 * (K₀ : ℝ) * ((levels : ℝ) * (levels : ℝ) * (theorem25LogLog T M : ℝ)
          + (levels : ℝ) * (levels : ℝ) * (levels : ℝ)) := hsum
    _ ≤ ((6 * (K₀ * K₀ * K₀) : ℕ) : ℝ) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := hfinal
    _ ≤ ((6 * (K₀ * K₀ * K₀) : ℕ) : ℝ) *
          (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
            ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
              (theorem25LogLog T M : ℝ)) := mul_le_mul_of_nonneg_left hbracket hCnn

/-! ### The terminal query clause

The clause `terminalQueryCount cQ (θ^{levels-1}·ρ₀) γ ≤ cq/ε`, as a two-case combination of the
five inputs above.  The split is on the level count and is forced: at a **constant** `ε` the
level count is constant and every quantity in the clause is a constant, so the clause holds because
`cq` is existentially quantified; at **small** `ε` the level count grows and the clause holds because
`1/ε` grows faster (`theorem26ChainLevels_pow_le_one_div`).  There is no single threshold covering
both, because `levels M` does not tend to infinity when `ε` is constant. -/

/-- **The bounded case: a constant bound on the terminal's query count suffices.**

`ε ≤ 1`, so `cq/ε ≥ cq`.  This is the half that covers a constant `ε`, where the level count and
hence `δ` and `γ` are all constant. -/
theorem terminalQueryCount_le_div_of_le {cQ cq : ℕ} {δ γ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbound : terminalQueryCount cQ δ γ ≤ cq) :
    ((terminalQueryCount cQ δ γ : ℕ) : ℝ) ≤ (cq : ℝ) / ε := by
  have hone : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hb : ((terminalQueryCount cQ δ γ : ℕ) : ℝ) ≤ (cq : ℝ) := by exact_mod_cast hbound
  have hcq : (0 : ℝ) ≤ (cq : ℝ) := Nat.cast_nonneg _
  calc ((terminalQueryCount cQ δ γ : ℕ) : ℝ) ≤ (cq : ℝ) := hb
    _ ≤ (cq : ℝ) * (1 / ε) := le_mul_of_one_le_right hcq hone
    _ = (cq : ℝ) / ε := by ring

/-- **The growing case: the combination.**

The dense inequality the terminal query clause reduces to, with its five inputs as hypotheses:

* `hA` — the proximity ceiling `⌈1/δ⌉ ≤ 2^{Aw}` at `δ = θ^{levels-1}·ρ₀`;
* `hΛ` — the repetition factor `terminalSoundnessFactor γ ≤ 2^{Gw}`;
* `hlow` — `1/ε` is at least exponential in the level count
  (`theorem26ChainLevels_pow_le_one_div`);
* `hgap` — **the growth step**: `2·dq₀·cQ·2^{Aw}·2^{Gw} ≤ cq·mm^{levels-3}`.  This is where the
  `mm`-floor is spent: `Aw` is `Θ(levels·log₂(1/θ))` and `Gw` is `Θ(log₂ levels)`, so the left side
  is `mm^{Θ(levels·log₂(1/θ)/log₂mm)}·poly(levels)` and the floor `(1/θ)^p ≤ mm` with `p ≥ 2` is what
  keeps that exponent below `levels-3`;
* `hL : 4 ≤ levels` — so that `mm^{levels-3} ≥ 2` and the `−1` in `hlow` costs at most a factor `2`.

`cq` is existentially quantified in `exists_theorem26_chainRandomness`, so the factor `2` in `hgap`
is free slack rather than a constraint.

`0 < ε` is **not** among the hypotheses, and that is not an oversight: `hlow` already carries
everything the conclusion needs about `ε`, and the final `cq·(1/ε) = cq/ε` is a ring identity that
holds formally.  The bounded case `terminalQueryCount_le_div_of_le` does need `0 < ε ≤ 1`. -/
theorem terminalQueryCount_le_div_of_gap {cQ cq dq₀ mm L Aw Gw : ℕ} {δ γ ε : ℝ}
    (hdq₀ : 0 < dq₀) (hmm : 2 ≤ mm) (hL : 4 ≤ L)
    (hA : ⌈(1 : ℝ) / δ⌉₊ ≤ 2 ^ Aw)
    (hΛ : terminalSoundnessFactor γ ≤ 2 ^ Gw)
    (hlow : ((mm : ℝ) ^ (L - 3) - 1) / (dq₀ : ℝ) ≤ 1 / ε)
    (hgap : 2 * dq₀ * (cQ * 2 ^ Aw * 2 ^ Gw) ≤ cq * mm ^ (L - 3)) :
    ((terminalQueryCount cQ δ γ : ℕ) : ℝ) ≤ (cq : ℝ) / ε := by
  have hdq₀R : (0 : ℝ) < (dq₀ : ℝ) := by exact_mod_cast hdq₀
  -- the terminal's query count, in the two ceilings
  have hP : terminalQueryCount cQ δ γ ≤ cQ * 2 ^ Aw * 2 ^ Gw := by
    rw [terminalQueryCount]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hΛ
  have hPR : ((terminalQueryCount cQ δ γ : ℕ) : ℝ)
      ≤ (cQ : ℝ) * (2 : ℝ) ^ Aw * (2 : ℝ) ^ Gw := by exact_mod_cast hP
  -- `mm^{L-3} ≥ 2`, so the `−1` costs at most a factor `2`
  have hpow2 : 2 ≤ mm ^ (L - 3) := by
    calc 2 ≤ mm := hmm
      _ = mm ^ 1 := (pow_one mm).symm
      _ ≤ mm ^ (L - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2R : (2 : ℝ) ≤ (mm : ℝ) ^ (L - 3) := by exact_mod_cast hpow2
  have hlow2 : (mm : ℝ) ^ (L - 3) / (2 * (dq₀ : ℝ)) ≤ 1 / ε := by
    refine le_trans ?_ hlow
    rw [div_le_div_iff₀ (by positivity) hdq₀R]
    nlinarith
  have hgapR : 2 * (dq₀ : ℝ) * ((cQ : ℝ) * (2 : ℝ) ^ Aw * (2 : ℝ) ^ Gw)
      ≤ (cq : ℝ) * (mm : ℝ) ^ (L - 3) := by exact_mod_cast hgap
  have hstep : (cQ : ℝ) * (2 : ℝ) ^ Aw * (2 : ℝ) ^ Gw
      ≤ ((cq : ℝ) * (mm : ℝ) ^ (L - 3)) / (2 * (dq₀ : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc ((terminalQueryCount cQ δ γ : ℕ) : ℝ)
      ≤ (cQ : ℝ) * (2 : ℝ) ^ Aw * (2 : ℝ) ^ Gw := hPR
    _ ≤ ((cq : ℝ) * (mm : ℝ) ^ (L - 3)) / (2 * (dq₀ : ℝ)) := hstep
    _ = (cq : ℝ) * ((mm : ℝ) ^ (L - 3) / (2 * (dq₀ : ℝ))) := by ring
    _ ≤ (cq : ℝ) * (1 / ε) := mul_le_mul_of_nonneg_left hlow2 (Nat.cast_nonneg _)
    _ = (cq : ℝ) / ε := by ring

/-! ### Discharging the three inputs

`hA`, `hΛ` and `hgap` of `terminalQueryCount_le_div_of_gap`, each reduced to a bound the parameter
choice supplies.  `hgap` is where the `mm`-floor is spent explicitly: it comes down to the exponent
inequality `Aw + Gw ≤ w·(levels−3)` at `2^w ≤ mm`. -/

/-- **`hA`: the proximity ceiling.**

`1/(θ^L·ρ) = (1/θ)^L·(1/ρ)`, so the two `2`-power bounds compose additively in the exponent.  Read
at `L = levels − 1`, `Lw = ⌈log₂(1/θ)⌉` and `Rw` a bound for `1/ρ₀`. -/
theorem ceil_one_div_pow_mul_le {θ ρ : ℝ} {Lw Rw L : ℕ} (hθ0 : 0 < θ) (hρ0 : 0 < ρ)
    (hθ : (1 : ℝ) / θ ≤ 2 ^ Lw) (hρ : (1 : ℝ) / ρ ≤ 2 ^ Rw) :
    ⌈(1 : ℝ) / (θ ^ L * ρ)⌉₊ ≤ 2 ^ (Lw * L + Rw) := by
  refine Nat.ceil_le.mpr ?_
  have hsplit : (1 : ℝ) / (θ ^ L * ρ) = ((1 : ℝ) / θ) ^ L * (1 / ρ) := by
    rw [div_pow, one_pow]
    field_simp
  have hA : ((1 : ℝ) / θ) ^ L ≤ ((2 : ℝ) ^ Lw) ^ L := pow_le_pow_left₀ (by positivity) hθ L
  push_cast
  rw [hsplit]
  calc ((1 : ℝ) / θ) ^ L * (1 / ρ)
      ≤ ((2 : ℝ) ^ Lw) ^ L * (1 / ρ) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ ((2 : ℝ) ^ Lw) ^ L * (2 : ℝ) ^ Rw := mul_le_mul_of_nonneg_left hρ (by positivity)
    _ = (2 : ℝ) ^ (Lw * L + Rw) := by rw [← pow_mul, ← pow_add]

/-- **`hΛ`: the repetition factor.**

`terminalSoundnessFactor γ = ⌈log₂(⌈1/γ⌉+1)⌉ + 1`, so a `2`-power bound on `⌈1/γ⌉+1` bounds it by
`t+1`, and `t+1 ≤ 2^{t+1}`. -/
theorem terminalSoundnessFactor_le_two_pow {γ : ℝ} {t : ℕ}
    (h : ⌈(1 : ℝ) / γ⌉₊ + 1 ≤ 2 ^ t) : terminalSoundnessFactor γ ≤ 2 ^ (t + 1) := by
  rw [terminalSoundnessFactor]
  have h1 : Nat.clog 2 (⌈(1 : ℝ) / γ⌉₊ + 1) ≤ t := Nat.clog_le_of_le_pow h
  have h2 : t + 1 < 2 ^ (t + 1) := Nat.lt_two_pow_self
  omega

/-- **`hgap`: the growth step, reduced to an exponent inequality.**

`2·dq₀·cQ·2^{Aw}·2^{Gw} = (2·dq₀·cQ)·2^{Aw+Gw} ≤ cq·(2^w)^{levels−3} ≤ cq·mm^{levels−3}`.

This is where the `mm`-floor is spent.  It is one of the floor's four uses: the randomness clause
(`theorem26_geometricCore`), the statement-size estimate (`pow_two_le_mainConstructLevelQueryRoot`),
this one, and the walk summation (`sum_presentedLevelWalkLength_le`, which needs `2^{2Lw} ≤ mm` so
that `theorem26_geometricCore` applies at `θ' = 2^{−2Lw}`, `p = 1`).  The floor enters only as
`2^w ≤ mm`, and what has to be checked at the instantiated parameters is the exponent inequality
`Aw + Gw ≤ w·(levels−3)`.  With `Aw = Lw·(levels−1) + Rw` and `Gw = t+1`, that is
`Lw·(levels−1) + Rw + t + 1 ≤ w·(levels−3)`, which holds once `w ≥ 2·Lw` and `levels` is past a
threshold determined by `Rw`, `t` and `Lw`.  Levels below that threshold are the bounded case
`terminalQueryCount_le_div_of_le`. -/
theorem terminalQuery_gap_of_exponent {cQ cq dq₀ mm Aw Gw w L : ℕ}
    (hmm : 2 ^ w ≤ mm) (hcq : 2 * dq₀ * cQ ≤ cq) (hexp : Aw + Gw ≤ w * (L - 3)) :
    2 * dq₀ * (cQ * 2 ^ Aw * 2 ^ Gw) ≤ cq * mm ^ (L - 3) := by
  have h1 : (2 : ℕ) ^ Aw * 2 ^ Gw = 2 ^ (Aw + Gw) := (pow_add 2 Aw Gw).symm
  have h2 : (2 : ℕ) ^ (Aw + Gw) ≤ 2 ^ (w * (L - 3)) := Nat.pow_le_pow_right (by norm_num) hexp
  have h3 : (2 : ℕ) ^ (w * (L - 3)) = (2 ^ w) ^ (L - 3) := by rw [pow_mul]
  have h4 : ((2 : ℕ) ^ w) ^ (L - 3) ≤ mm ^ (L - 3) := Nat.pow_le_pow_left hmm _
  calc 2 * dq₀ * (cQ * 2 ^ Aw * 2 ^ Gw) = (2 * dq₀ * cQ) * (2 ^ Aw * 2 ^ Gw) := by ring
    _ ≤ cq * (2 ^ Aw * 2 ^ Gw) := Nat.mul_le_mul_right _ hcq
    _ ≤ cq * mm ^ (L - 3) := Nat.mul_le_mul_left _ (by omega)

/-- `L + 2 ≤ 2^{L+2}`, in `ℝ`. -/
theorem add_two_le_two_pow (L : ℕ) : ((L : ℝ) + 2) ≤ (2 : ℝ) ^ (L + 2) := by
  have h : ((L + 2 : ℕ) : ℝ) ≤ ((2 ^ (L + 2) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L + 2)).le
  push_cast at h
  linarith

/-- **`hρw` at the instantiated `ρ₀`.**

`ρ₀ = min (1/4) (c₀·γ_L/c)` with `γ_L = s/(2(L+2))`, so `1/ρ₀ = max (4) (2c(L+2)/(c₀s))`, and both
arms are below `2^{R₀+L+2}`: the first because `2^{L+2} ≥ 4`, the second because the constant
`2c/(c₀s)` is below `2^{R₀}` and the linear factor `L+2` is below `2^{L+2}`.

**The linear factor is where `ρ₀`'s shrinking is paid for** — a constant `ρ₀` would have given a
constant `Rw`, and it is `theorem26LevelGamma_eq` that makes it linear in `L` instead. -/
theorem one_div_rho_le_two_pow {c c₀ R₀ L : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hc : 0 < c) (hc₀ : 0 < c₀)
    (hR : 2 * (c : ℝ) / ((c₀ : ℝ) * s) ≤ (2 : ℝ) ^ R₀) :
    (1 : ℝ) / min (1 / 4) ((c₀ : ℝ) * theorem26LevelGamma s L / (c : ℝ))
      ≤ (2 : ℝ) ^ (R₀ + L + 2) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hLR : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ (R₀ + L + 2) := by positivity
  have hR₀pos : (0 : ℝ) < (2 : ℝ) ^ R₀ := by positivity
  -- the two arms, from below
  have h4 : (1 : ℝ) / (2 : ℝ) ^ (R₀ + L + 2) ≤ 1 / 4 := by
    have h : (4 : ℝ) ≤ (2 : ℝ) ^ (R₀ + L + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (R₀ + L + 2) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) h
  have hγ : (1 : ℝ) / (2 : ℝ) ^ (R₀ + L + 2)
      ≤ (c₀ : ℝ) * theorem26LevelGamma s L / (c : ℝ) := by
    rw [theorem26LevelGamma_eq]
    have hden : (0 : ℝ) < 2 * ((L : ℝ) + 2) := by linarith
    have hkey : 2 * (c : ℝ) * ((L : ℝ) + 2) ≤ (c₀ : ℝ) * s * (2 : ℝ) ^ (R₀ + L + 2) := by
      have h1 : 2 * (c : ℝ) ≤ (2 : ℝ) ^ R₀ * ((c₀ : ℝ) * s) := by
        rw [div_le_iff₀ (by positivity)] at hR
        linarith
      have h2 : ((L : ℝ) + 2) ≤ (2 : ℝ) ^ (L + 2) := add_two_le_two_pow L
      have hsplit : (2 : ℝ) ^ (R₀ + L + 2) = (2 : ℝ) ^ R₀ * (2 : ℝ) ^ (L + 2) := by
        rw [show R₀ + L + 2 = R₀ + (L + 2) from by omega, pow_add]
      rw [hsplit]
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) R₀, pow_pos (by norm_num : (0:ℝ) < 2) (L + 2)]
    rw [div_le_div_iff₀ hXpos hcR]
    have hexp : (c₀ : ℝ) * (s / (2 * ((L : ℝ) + 2))) * (2 : ℝ) ^ (R₀ + L + 2)
        = ((c₀ : ℝ) * s * (2 : ℝ) ^ (R₀ + L + 2)) / (2 * ((L : ℝ) + 2)) := by
      field_simp
    rw [hexp, le_div_iff₀ hden]
    nlinarith
  have hmin : (1 : ℝ) / (2 : ℝ) ^ (R₀ + L + 2)
      ≤ min (1 / 4) ((c₀ : ℝ) * theorem26LevelGamma s L / (c : ℝ)) := le_min h4 hγ
  calc (1 : ℝ) / min (1 / 4) ((c₀ : ℝ) * theorem26LevelGamma s L / (c : ℝ))
      ≤ 1 / ((1 : ℝ) / (2 : ℝ) ^ (R₀ + L + 2)) :=
        one_div_le_one_div_of_le (by positivity) hmin
    _ = (2 : ℝ) ^ (R₀ + L + 2) := one_div_one_div _

/-- **`hγw` at the instantiated `γ`.**

`1/γ_L = 2(L+2)/s ≤ 2^{G₀}·2^{L+2}`, and `⌈·⌉+1` costs one more doubling. -/
theorem ceil_one_div_gamma_le_two_pow {G₀ L : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hG : 2 / s ≤ (2 : ℝ) ^ G₀) :
    ⌈(1 : ℝ) / theorem26LevelGamma s L⌉₊ + 1 ≤ 2 ^ (G₀ + L + 3) := by
  have hLR : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hinv : (1 : ℝ) / theorem26LevelGamma s L ≤ (2 : ℝ) ^ (G₀ + L + 2) := by
    rw [theorem26LevelGamma_eq]
    have hden : (0 : ℝ) < 2 * ((L : ℝ) + 2) := by linarith
    have heq : (1 : ℝ) / (s / (2 * ((L : ℝ) + 2))) = (2 / s) * ((L : ℝ) + 2) := by
      field_simp
    rw [heq]
    have h2 : ((L : ℝ) + 2) ≤ (2 : ℝ) ^ (L + 2) := add_two_le_two_pow L
    have hsplit : (2 : ℝ) ^ (G₀ + L + 2) = (2 : ℝ) ^ G₀ * (2 : ℝ) ^ (L + 2) := by
      rw [show G₀ + L + 2 = G₀ + (L + 2) from by omega, pow_add]
    rw [hsplit]
    have hGpos : (0 : ℝ) < (2 : ℝ) ^ G₀ := by positivity
    have h2s : (0 : ℝ) < 2 / s := by positivity
    nlinarith
  have hceil : ⌈(1 : ℝ) / theorem26LevelGamma s L⌉₊ ≤ 2 ^ (G₀ + L + 2) := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact hinv
  have hgrow : (2 : ℕ) ^ (G₀ + L + 2) + 1 ≤ 2 ^ (G₀ + L + 3) := by
    have h : (2 : ℕ) ^ (G₀ + L + 3) = 2 * 2 ^ (G₀ + L + 2) := by ring
    have h1 : (1 : ℕ) ≤ 2 ^ (G₀ + L + 2) := Nat.one_le_two_pow
    omega
  omega

/-- **The terminal query clause, pointwise, at the instantiated shapes.**

`terminalQueryCount_le_div_of_gap` with all three of its inputs supplied, at the exponents the
parameter choice produces: `1/ρ₀ ≤ 2^{R₀+L+2}` and `⌈1/γ⌉+1 ≤ 2^{G₀+L+3}` are what
`exists_theorem26_chainParameters`' closed forms give once `L+2 ≤ 2^{L+2}` is used on the linear
factor, and `1/θ ≤ 2^{Lw}` is a constant.

The floor is spent at `w = 2·Lw + 4`, and the threshold is `L ≥ 5·Lw + R₀ + G₀ + 18`.  Both come out
of the exponent inequality and nothing else:

    Lw(L−1) + (R₀+L+2) + (G₀+L+4)  ≤  (2Lw+4)(L−3)

splits as `Lw(L−1) ≤ 2Lw(L−3)` — true from `L ≥ 5` — and `R₀+G₀+2L+6 ≤ 4(L−3)` — true from
`2L ≥ R₀+G₀+18`.  The `5·Lw` in the threshold is slack, not a requirement: it is there so the second
half has room, and `cq` absorbs the rest. -/
theorem terminalQueryCount_le_div_of_params {cQ cq dq₀ mm L Lw R₀ G₀ w : ℕ} {θ ρ γ ε : ℝ}
    (hθ0 : 0 < θ) (hρ0 : 0 < ρ) (hdq₀ : 0 < dq₀)
    (hθw : (1 : ℝ) / θ ≤ 2 ^ Lw)
    (hρw : (1 : ℝ) / ρ ≤ 2 ^ (R₀ + L + 2))
    (hγw : ⌈(1 : ℝ) / γ⌉₊ + 1 ≤ 2 ^ (G₀ + L + 3))
    (hmm : 2 ^ w ≤ mm) (hw : 2 * Lw + 4 ≤ w) (hcq : 2 * dq₀ * cQ ≤ cq)
    (hL : 5 * Lw + R₀ + G₀ + 18 ≤ L)
    (hlow : ((mm : ℝ) ^ (L - 3) - 1) / (dq₀ : ℝ) ≤ 1 / ε) :
    ((terminalQueryCount cQ (θ ^ (L - 1) * ρ) γ : ℕ) : ℝ) ≤ (cq : ℝ) / ε := by
  have hmm2 : 2 ≤ mm := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using le_trans this hmm
  have hA : ⌈(1 : ℝ) / (θ ^ (L - 1) * ρ)⌉₊ ≤ 2 ^ (Lw * (L - 1) + (R₀ + L + 2)) :=
    ceil_one_div_pow_mul_le hθ0 hρ0 hθw hρw
  have hΛ : terminalSoundnessFactor γ ≤ 2 ^ (G₀ + L + 3 + 1) :=
    terminalSoundnessFactor_le_two_pow hγw
  -- the exponent inequality: this is where the floor is spent
  have hstep1 : Lw * (L - 1) ≤ 2 * Lw * (L - 3) := by
    have h : L - 1 ≤ 2 * (L - 3) := by omega
    calc Lw * (L - 1) ≤ Lw * (2 * (L - 3)) := Nat.mul_le_mul_left _ h
      _ = 2 * Lw * (L - 3) := by ring
  have hstep2 : R₀ + L + 2 + (G₀ + L + 3 + 1) ≤ 4 * (L - 3) := by omega
  have hexp : Lw * (L - 1) + (R₀ + L + 2) + (G₀ + L + 3 + 1) ≤ w * (L - 3) := by
    have hexpand : (2 * Lw + 4) * (L - 3) = 2 * Lw * (L - 3) + 4 * (L - 3) := by ring
    have hmono : (2 * Lw + 4) * (L - 3) ≤ w * (L - 3) := Nat.mul_le_mul_right _ hw
    omega
  have hgap : 2 * dq₀ * (cQ * 2 ^ (Lw * (L - 1) + (R₀ + L + 2)) * 2 ^ (G₀ + L + 3 + 1))
      ≤ cq * mm ^ (L - 3) := terminalQuery_gap_of_exponent hmm hcq hexp
  exact terminalQueryCount_le_div_of_gap hdq₀ hmm2 (by omega) hA hΛ hlow hgap

/-- **The `mm`-floor's exponent.**

`mm` is chosen as `2^{chainDegreeExponent c Lw}`, and every use of the floor asks for a `2`-power
below `mm`.  There are seven, and they all constrain it from the same direction, so the exponent is
taken generously rather than tightly:

* `terminalQueryCount_le_div_of_params`: `2·Lw + 4`, the terminal query clause;
* the levels after the crossing, whose sizes grow at `2^{Lw}` per level: `2·Lw`;
* the crossing level's record, the square of a statement of `Θ(n·Lw)` bits: `16·Lw`;
* the walk family (`walkTerm_le_geometric` + `geometricFamily_le`): `2·Lw + 5`;
* the descending cap's damped tail `2·Smax/mm` (`chainSlackSeq_le_of_capBound`): this is where the
  level-`0` slack `Θ(log₂log₂log₂T)` is divided down, and it needs `mm` above a multiple of `c`;
* the collapse `2^{K·levels} ≤ mm^{levels}` that turns the last level's record into the `1/ε`
  `exists_terminalLast_le_bracket` uses: `K = 2(c+2)(Lw+2) + 18·Lw + 40`, the coefficient of
  `levels` in that record's exponent, and again `c`-dependent;
* `exists_geomMean_absorb`: `8 ≤ mm`, i.e. exponent `3`.

The last two uses make the exponent depend on `c`.  Raising the exponent is free, since
`exists_terminalQueryCount_le_div` picks `mm = 2^w` and only needs `2·Lw+4 ≤ w` of its own; the
lemmas below record which use each part covers: `chainDegreeExponent_ge` (the crossing level and the
query clause), `chainDegreeExponent_ge_walk` (the walk family), `chainDegreeExponent_ge_collapse`
(the `levels`-collapse, `c`-dependent) and `sixtyFour_mul_le_of_floor` (the damped tail, also
`c`-dependent). -/
def chainDegreeExponent (c Lw : ℕ) : ℕ := 128 * (c + 2) * (Lw + 2) + 64

/-- **Everything below `64(Lw+2)+64` is below the floor's exponent**, which is how each use's
demand on the floor is discharged. -/
theorem le_chainDegreeExponent {n c Lw : ℕ} (h : n ≤ 64 * (Lw + 2) + 64) :
    n ≤ chainDegreeExponent c Lw := by
  have h2 : 64 * (Lw + 2) ≤ 128 * (c + 2) * (Lw + 2) := by
    have hone : 64 * (Lw + 2) = 64 * 1 * (Lw + 2) := by ring
    rw [hone]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [chainDegreeExponent]
  omega

/-- The floor covers the `2^{K·levels} ≤ mm^{levels}` collapse at the last terminal level, whose `K`
is `2·κ₂ + 2·Lw + 2` with `κ₂ = 32(c+2)(Lw+2)` the level-linear constant of
`exists_terminalSlack_le`.  This is the `c`-dependent part of the floor. -/
theorem chainDegreeExponent_ge_collapse (c Lw : ℕ) :
    64 * (c + 2) * (Lw + 2) + 2 * Lw + 8 ≤ chainDegreeExponent c Lw := by
  simp only [chainDegreeExponent]
  obtain ⟨x, hx⟩ : ∃ x, (c + 2) * (Lw + 2) = x := ⟨_, rfl⟩
  have h1 : 64 * (c + 2) * (Lw + 2) = 64 * x := by rw [mul_assoc, hx]
  have h2 : 128 * (c + 2) * (Lw + 2) = 128 * x := by rw [mul_assoc, hx]
  have h3 : 2 * (Lw + 2) ≤ x := by rw [← hx]; exact Nat.mul_le_mul_right _ (by omega)
  rw [h1, h2]
  omega

/-- The floor covers the crossing level's `16·Lw`, hence also the query clause's `2·Lw + 4`. -/
theorem chainDegreeExponent_ge (c Lw : ℕ) : 16 * Lw + 4 ≤ chainDegreeExponent c Lw :=
  le_chainDegreeExponent (by omega)

/-- The floor covers the walk family's base `2^{2·Lw+5}`. -/
theorem chainDegreeExponent_ge_walk (c Lw : ℕ) : 2 * Lw + 5 ≤ chainDegreeExponent c Lw :=
  le_chainDegreeExponent (by omega)

/-- The floor is at least `64`, which is what `exists_geomMean_absorb`'s `8 ≤ mm` needs. -/
theorem chainDegreeExponent_ge_const (c Lw : ℕ) : 64 ≤ chainDegreeExponent c Lw := by
  simp only [chainDegreeExponent]
  omega

/-- **The terminal query clause, closed, at the instantiated parameters.**

`∃ mm cq`, with `mm = 2^{chainDegreeExponent c Lw}` (the `mm`-floor, chosen so
`terminalQuery_gap_of_exponent`'s `2^w ≤ mm` is `le_rfl`), such that the clause holds at every
`M`, not merely eventually.

**Why `chainDegreeExponent` and not `2·Lw+4`.**  `2·Lw+4` is what this clause needs, and
`terminalQueryCount_le_div_of_params` is stated at `2·Lw+4 ≤ w`.  Every larger demand comes from the
randomness sum, and they are listed on `chainDegreeExponent`; the two that make the exponent
`c`-dependent are the descending cap's damped tail and the `2^{K·levels} ≤ mm^{levels}` collapse.
Since this lemma picks `mm`, raising the exponent costs nothing here.

The two cases are those of `terminalQueryCount_le_div_of_gap` and
`terminalQueryCount_le_div_of_le`, split at `L₀ = 5·Lw + R₀ + G₀ + 18`:

* `L ≥ L₀`: the growth step applies, and `2 ≤ ⌈dq₀/ε⌉` (needed by
  `theorem26ChainLevels_pow_le_one_div`) is free, because `L ≥ 18` forces
  `⌈log_mm⌈dq₀/ε⌉⌉ > 0` and `Nat.clog` vanishes at arguments `≤ 1`;
* `L < L₀`: the same two bounds read at `L₀` instead of `L` give a constant bound on the
  terminal's query count, and `cq` is taken above it.  No monotonicity of `terminalQueryCount`
  itself is needed: the `2`-power bounds are monotone in the exponent, which is enough.

`cq` is loose: the sum of the two cases' requirements plus one.

The conclusion is `∀ M`, not `∀ᶠ M`: neither case needs a threshold in `M`.
`exists_theorem26_chainRandomness` asks only for the eventual form, so this is stronger than
needed. -/
theorem exists_terminalQueryCount_le_div {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) {s θ : ℝ} (hs0 : 0 < s) (hθ0 : 0 < θ)
    {c c₀ cQ Lw R₀ G₀ : ℕ} (hc : 0 < c) (hc₀ : 0 < c₀)
    (hθw : (1 : ℝ) / θ ≤ 2 ^ Lw)
    (hR : 2 * (c : ℝ) / ((c₀ : ℝ) * s) ≤ (2 : ℝ) ^ R₀)
    (hG : 2 / s ≤ (2 : ℝ) ^ G₀) :
    ∃ mm : ℕ, 2 ≤ mm ∧ 2 ^ chainDegreeExponent c Lw ≤ mm ∧
      ∀ dq₀ : ℕ, 0 < dq₀ → ∃ cq : ℕ, 0 < cq ∧
        ∀ M, ((terminalQueryCount cQ
              (θ ^ (theorem26ChainLevels mm dq₀ 2 ε M - 1) *
                min (1 / 4) ((c₀ : ℝ) *
                  theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ)))
              (theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M)) : ℕ) : ℝ)
            ≤ (cq : ℝ) / ε M := by
  classical
  -- the floor's exponent is kept opaque: unfolding `chainDegreeExponent` inside the `let`-chain
  -- `mm := 2^w`, `L := theorem26ChainLevels mm …` overflows `positivity`'s recursion budget
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = chainDegreeExponent c Lw := ⟨_, rfl⟩
  have hw16 : 16 * Lw + 4 ≤ w := by rw [hwdef]; exact chainDegreeExponent_ge c Lw
  set L₀ := 5 * Lw + R₀ + G₀ + 18 with hL₀def
  set mm := 2 ^ w with hmmdef
  have hmm2 : 2 ≤ mm := by
    rw [hmmdef]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨mm, hmm2, le_of_eq (by rw [hmmdef, hwdef]), ?_⟩
  intro dq₀ hdq₀
  refine ⟨cQ * 2 ^ (Lw * L₀ + (R₀ + L₀ + 2)) * 2 ^ (G₀ + L₀ + 3 + 1) + 2 * dq₀ * cQ + 1,
    by omega, ?_⟩
  intro M
  obtain ⟨hε0, hε1, -⟩ := hε M
  set L := theorem26ChainLevels mm dq₀ 2 ε M with hLdef
  set γ := theorem26LevelGamma s L with hγdef
  set ρ := min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) with hρdef
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hγ0 : 0 < γ := by rw [hγdef, theorem26LevelGamma_eq]; positivity
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρw : (1 : ℝ) / ρ ≤ (2 : ℝ) ^ (R₀ + L + 2) := one_div_rho_le_two_pow hs0 hc hc₀ hR
  have hγw : ⌈(1 : ℝ) / γ⌉₊ + 1 ≤ 2 ^ (G₀ + L + 3) := ceil_one_div_gamma_le_two_pow hs0 hG
  rcases Nat.lt_or_ge L L₀ with hcase | hcase
  · -- the bounded case: a constant bound, read at `L₀`
    refine terminalQueryCount_le_div_of_le hε0 (le_of_lt hε1) ?_
    have hA : ⌈(1 : ℝ) / (θ ^ (L - 1) * ρ)⌉₊ ≤ 2 ^ (Lw * (L - 1) + (R₀ + L + 2)) :=
      ceil_one_div_pow_mul_le hθ0 hρ0 hθw hρw
    have hΛ : terminalSoundnessFactor γ ≤ 2 ^ (G₀ + L + 3 + 1) :=
      terminalSoundnessFactor_le_two_pow hγw
    have hmono1 : (2 : ℕ) ^ (Lw * (L - 1) + (R₀ + L + 2))
        ≤ 2 ^ (Lw * L₀ + (R₀ + L₀ + 2)) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h : Lw * (L - 1) ≤ Lw * L₀ := Nat.mul_le_mul_left _ (by omega)
      omega
    have hmono2 : (2 : ℕ) ^ (G₀ + L + 3 + 1) ≤ 2 ^ (G₀ + L₀ + 3 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc terminalQueryCount cQ (θ ^ (L - 1) * ρ) γ
        ≤ cQ * 2 ^ (Lw * (L - 1) + (R₀ + L + 2)) * 2 ^ (G₀ + L + 3 + 1) := by
          rw [terminalQueryCount]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hΛ
      _ ≤ cQ * 2 ^ (Lw * L₀ + (R₀ + L₀ + 2)) * 2 ^ (G₀ + L₀ + 3 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hmono1) hmono2
      _ ≤ cQ * 2 ^ (Lw * L₀ + (R₀ + L₀ + 2)) * 2 ^ (G₀ + L₀ + 3 + 1) + 2 * dq₀ * cQ + 1 := by
          omega
  · -- the growing case: the growth step applies
    have hn : 2 ≤ ⌈(dq₀ : ℝ) / ε M⌉₊ := by
      rcases Nat.lt_or_ge ⌈(dq₀ : ℝ) / ε M⌉₊ 2 with h | h
      · exfalso
        have hz : Nat.clog mm ⌈(dq₀ : ℝ) / ε M⌉₊ = 0 :=
          Nat.clog_of_right_le_one (by omega) mm
        rw [hLdef, theorem26ChainLevels] at hcase
        omega
      · exact h
    have hlow := theorem26ChainLevels_pow_le_one_div hmm2 hdq₀ hε0 hn
    exact terminalQueryCount_le_div_of_params (Lw := Lw) (R₀ := R₀) (G₀ := G₀) (w := w)
      hθ0 hρ0 hdq₀ hθw hρw hγw (le_of_eq hmmdef.symm) (by omega) (by omega) hcase hlow

/-! ### The parameter choice

The scalar half of `exists_theorem26_chainRandomness`, instantiated and proved, before the estimates
that use it.  This is the part where an infeasible conjunction of parameter constraints would show
up. -/

/-! ### The dependency order of the parameter choice

The final assembly fixes `θ`, `Lw`, `mm`, `levels`, `γ`, `ρ₀`, `Gw`, `Rw`, `Dw`, `K₁` and `cA`, and
this is the one place a circular dependence could enter: a witness chosen for one estimate feeding a
quantity another witness depends on.  The order is

    c₀, cQ, κ → θ → Lw → (with R₀, G₀, dq₀) mm → levels → γ → ρ₀ → Gw, Rw → Dw,
    (mm, cq₀, dq₀, c₀, cIn) → K₁,   all → cA

with no cycle, but only because `θ` does not depend on `mm`, and that is not visible from
`exists_theorem26_chainParameters`, which takes `mm` as an argument and produces `θ` inside its
existential.  Read off that statement alone the order is circular: `mm` comes from
`exists_terminalQueryCount_le_div`, which needs `1/θ ≤ 2^{Lw}`.

`exists_chainRetention` below breaks it by hoisting `θ` and its `Lw` out: `θ = min(3κ/(4c₀), 1/cQ)`
mentions neither `mm` nor `levels`, and its retention clause holds at every `γ ≤ 1/4` rather than at
the chain's own `γ_M`, which is what makes it available before `mm` is chosen.  It is the same `θ`
as in `exists_theorem26_chainParameters`, stated where the assembly needs it.

Which thresholds are eventual: `exists_terminalQueryCount_le_div` and
`theorem26_logAggregate_le_of_growing` hold at every `M`.  The eventual ones are the polylog class
hypothesis, the two `theorem26_geometricCore` applications, and `theorem26_levelSize_le`, whose `∀ᶠ`
is inherited from the class rather than intrinsic.  So the intersection at the end is over four
events. -/

/-- **The chain's retention, before the degree is chosen.**

`exists_theorem26_chainParameters`' `θ`, hoisted out of the `mm`-dependence together with a witness
`Lw` for `1/θ ≤ 2^{Lw}`.  Its retention clause is stated at every `γ ≤ 1/4` — the chain's own
`γ_M = s/(2(levels+2))` is one of those, and quantifying rather than instantiating is exactly what
lets `Lw`, hence `mm`, be fixed before `levels` exists. -/
theorem exists_chainRetention (c₀ cQ : ℕ) (hc₀ : 0 < c₀) (hcQ : 0 < cQ) :
    ∃ (θ : ℝ) (Lw : ℕ), 0 < θ ∧ θ ≤ 1 ∧ θ ≤ 1 / (cQ : ℝ) ∧ (1 : ℝ) / θ ≤ 2 ^ Lw ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 4 → θ ≤ mainConstructRetention c₀ γ := by
  have hκ0 : 0 < PCP.BGHSV04.spielmanRobustFactorLowerBound := PCP.BGHSV04.spielmanRobustFactorLowerBound_pos
  have hκ1 : PCP.BGHSV04.spielmanRobustFactorLowerBound ≤ 1 :=
    PCP.BGHSV04.spielmanRobustFactorLowerBound_le_one
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hc₀1 : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
  have hcQ1 : (1 : ℝ) ≤ (cQ : ℝ) := by exact_mod_cast hcQ
  set θ : ℝ := min (3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / (4 * (c₀ : ℝ))) (1 / (cQ : ℝ))
    with hθdef
  have hθ0 : 0 < θ := lt_min (div_pos (by linarith) (by linarith)) (by positivity)
  have hθ1 : θ ≤ 1 := le_trans (min_le_right _ _) (by rw [div_le_one (by linarith)]; linarith)
  refine ⟨θ, Nat.clog 2 ⌈(1 : ℝ) / θ⌉₊, hθ0, hθ1, min_le_right _ _, ?_, ?_⟩
  · -- `1/θ ≤ ⌈1/θ⌉ ≤ 2^{⌈log₂⌈1/θ⌉⌉}`
    have hceil : (1 : ℝ) / θ ≤ (⌈(1 : ℝ) / θ⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : (⌈(1 : ℝ) / θ⌉₊ : ℕ) ≤ 2 ^ Nat.clog 2 ⌈(1 : ℝ) / θ⌉₊ :=
      Nat.le_pow_clog (by norm_num) _
    have hpowR : ((⌈(1 : ℝ) / θ⌉₊ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈(1 : ℝ) / θ⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hpow
    have hcast : ((2 ^ Nat.clog 2 ⌈(1 : ℝ) / θ⌉₊ : ℕ) : ℝ)
        = (2 : ℝ) ^ Nat.clog 2 ⌈(1 : ℝ) / θ⌉₊ := by push_cast; ring
    rw [← hcast]
    linarith
  · intro γ hγ0 hγ4
    refine le_trans (min_le_left _ _) ?_
    rw [mainConstructRetention]
    have hnum : 3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / 4
        ≤ PCP.BGHSV04.spielmanRobustFactorLowerBound * (1 - γ) := by nlinarith
    calc 3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / (4 * (c₀ : ℝ))
        = (3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / 4) / (c₀ : ℝ) := by ring
      _ ≤ (PCP.BGHSV04.spielmanRobustFactorLowerBound * (1 - γ)) / (c₀ : ℝ) := by gcongr

/-- **Any positive real has a power-of-two majorant**, which is how every `2^{…}` witness in the
parameter choice is produced. -/
theorem exists_pow_two_ge (x : ℝ) : ∃ n : ℕ, x ≤ 2 ^ n := by
  refine ⟨Nat.clog 2 ⌈x⌉₊, ?_⟩
  have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : (⌈x⌉₊ : ℕ) ≤ 2 ^ Nat.clog 2 ⌈x⌉₊ := Nat.le_pow_clog (by norm_num) _
  have hpowR : ((⌈x⌉₊ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hpow
  have hcast : ((2 ^ Nat.clog 2 ⌈x⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ Nat.clog 2 ⌈x⌉₊ := by push_cast; ring
  rw [← hcast]
  linarith

/-- **The chain's per-level soundness budget is at most `1/4`**, at every level count — the fact the
retention clause is quantified over. -/
theorem theorem26LevelGamma_le_quarter {s : ℝ} (hs1 : s ≤ 1) (L : ℕ) :
    theorem26LevelGamma s L ≤ 1 / 4 := by
  rw [theorem26LevelGamma_eq]
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **The chain's proximity floor, at the explicit formula.**

The `ρ₀` half of `exists_theorem26_chainParameters`, stated at the term `min (1/4) (c₀·γ_M/c)` rather
than behind an existential, because `exists_terminalQueryCount_le_div`'s conclusion is stated at that
same term: an existential here would return a `ρ₀` the terminal clause could not be matched
against.  The bound exposed is `≤ 1/4`, which is what lets the chain ask the level-`0` verifier for
robustness `2·ρ₀`.

It holds at every positive `γ`, not only at the chain's `γ_M`, so nothing about `s` enters. -/
theorem theorem26Proximity_spec {c c₀ : ℕ} (hc : 0 < c) (hc₀ : 0 < c₀) (γ : ℝ) (hγ0 : 0 < γ) :
    0 < min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) ∧
      min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) ≤ 1 / 4 ∧
      min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) / (c₀ : ℝ) < 1 / 2 ∧
      min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) / (c₀ : ℝ) ≤ γ / (c : ℝ) := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hc₀1 : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hpos : 0 < min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) :=
    lt_min (by norm_num) (div_pos (mul_pos hc₀R hγ0) hcR)
  refine ⟨hpos, min_le_left _ _, ?_, ?_⟩
  · have h1 : min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) ≤ 1 / 4 := min_le_left _ _
    rw [div_lt_iff₀ hc₀R]
    nlinarith [hpos.le]
  · have h1 : min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) ≤ (c₀ : ℝ) * γ / (c : ℝ) :=
      min_le_right _ _
    rw [div_le_div_iff₀ hc₀R hcR]
    calc min (1 / 4 : ℝ) ((c₀ : ℝ) * γ / (c : ℝ)) * (c : ℝ)
        ≤ ((c₀ : ℝ) * γ / (c : ℝ)) * (c : ℝ) := by gcongr
      _ = γ * (c₀ : ℝ) := by field_simp

/-- **The chain's parameter choice, and the seven scalar clauses it clears.**

`θ = min (3κ/(4c₀)) (1/cQ)` is a **constant**; `ρ₀ M = min (1/4) (c₀·γ_M/c)` is **not**, and cannot
be — see `theorem26LevelGamma_eq`.

The `1/4` in `ρ₀` is doing real work: `ρ₀ ≤ 1` alone would not give `ρ₀/c₀ < 1/2` at `c₀ = 1`, and
`c₀·γ_M/c` alone would not give `ρ₀ ≤ 1` when `c₀·s > 4c`.  The `3/4` in `θ` likewise: the retention
is `κ(1-γ_M)/c₀` and `γ_M ≤ s/4 ≤ 1/4`, so `1 - γ_M ≥ 3/4` uniformly in `M`, which is what makes a
constant `θ` possible at all. -/
theorem exists_theorem26_chainParameters
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (c c₀ cQ mm dq₀ : ℕ)
    (hc : 0 < c) (hc₀ : 0 < c₀) (hcQ : 0 < cQ) (ε : ℕ → ℝ) :
    ∃ θ ρ₀ : ℕ → ℝ,
      (∀ M, 0 < theorem26ChainLevels mm dq₀ 2 ε M) ∧
      (∀ M, 0 < θ M ∧ θ M ≤ 1) ∧
      (∀ M, 0 < ρ₀ M ∧ ρ₀ M ≤ 1 / 4) ∧
      (∀ M, θ M ≤ mainConstructRetention c₀
        (theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M))) ∧
      (∀ M, θ M ≤ 1 / (cQ : ℝ)) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) < 1 / 2) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) ≤
        theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ)) := by
  have hκ0 : 0 < PCP.BGHSV04.spielmanRobustFactorLowerBound := PCP.BGHSV04.spielmanRobustFactorLowerBound_pos
  have hκ1 : PCP.BGHSV04.spielmanRobustFactorLowerBound ≤ 1 :=
    PCP.BGHSV04.spielmanRobustFactorLowerBound_le_one
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hc₀1 : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hcQ1 : (1 : ℝ) ≤ (cQ : ℝ) := by exact_mod_cast hcQ
  -- the per-level soundness budget, at every level count
  have hγ0 : ∀ L : ℕ, 0 < theorem26LevelGamma s L := fun L =>
    (theorem26LevelGamma_spec hs0 hs1 L).1
  have hγ4 : ∀ L : ℕ, theorem26LevelGamma s L ≤ 1 / 4 := by
    intro L
    rw [theorem26LevelGamma_eq]
    have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨fun _ => min (3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / (4 * (c₀ : ℝ))) (1 / (cQ : ℝ)),
    fun M => min (1 / 4)
      ((c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ)),
    fun M => theorem26ChainLevels_pos (by omega) ε M, fun M => ⟨?_, ?_⟩, fun M => ⟨?_, ?_⟩,
    fun M => ?_, fun M => min_le_right _ _, fun M => ?_, fun M => ?_⟩
  · exact lt_min (div_pos (by linarith) (by linarith)) (by positivity)
  · exact le_trans (min_le_right _ _) (by rw [div_le_one (by linarith)]; linarith)
  · exact lt_min (by norm_num)
      (div_pos (mul_pos hc₀R (hγ0 _)) hcR)
  · exact le_trans (min_le_left _ _) (by norm_num)
  · -- `θ ≤ mainConstructRetention c₀ γ_M`, since `γ_M ≤ 1/4`
    refine le_trans (min_le_left _ _) ?_
    rw [mainConstructRetention]
    have h4 := hγ4 (theorem26ChainLevels mm dq₀ 2 ε M)
    have hnum : 3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / 4 ≤
        PCP.BGHSV04.spielmanRobustFactorLowerBound *
          (1 - theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M)) := by nlinarith
    calc 3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / (4 * (c₀ : ℝ))
        = (3 * PCP.BGHSV04.spielmanRobustFactorLowerBound / 4) / (c₀ : ℝ) := by ring
      _ ≤ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
            (1 - theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M))) / (c₀ : ℝ) := by
          gcongr
  · -- `ρ₀/c₀ < 1/2`, from `ρ₀ ≤ 1/4` and `c₀ ≥ 1`
    have h1 : min (1 / 4 : ℝ)
        ((c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ))
        ≤ 1 / 4 := min_le_left _ _
    have h2 : (0 : ℝ) ≤ min (1 / 4 : ℝ)
        ((c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ)) :=
      le_of_lt (lt_min (by norm_num) (div_pos (mul_pos hc₀R (hγ0 _)) hcR))
    rw [div_lt_iff₀ hc₀R]
    nlinarith
  · -- `ρ₀/c₀ ≤ γ_M/c`, by construction
    have h1 : min (1 / 4 : ℝ)
        ((c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ))
        ≤ (c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ) :=
      min_le_right _ _
    rw [div_le_div_iff₀ hc₀R hcR]
    calc min (1 / 4 : ℝ)
          ((c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ)) *
            (c : ℝ)
        ≤ ((c₀ : ℝ) * theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) / (c : ℝ)) *
            (c : ℝ) := by gcongr
      _ = theorem26LevelGamma s (theorem26ChainLevels mm dq₀ 2 ε M) * (c₀ : ℝ) := by
          field_simp

/-! ## The two inductions along the chain

`exists_theorem26_chainRandomness` needs to know how big the chain's statement sizes get: the
logarithmic per-level costs are read at `chainQuery … i` (`theorem26_levelSize_le`'s hypothesis
`x ≤ q₀ M`), and the terminal's quadratic cost is read at `chainQuery … (levels-1)`.  Neither is
automatic from `ChainLevelRecords`, because `mainConstructLevelQueryRoot` **exceeds** its argument at
small arguments.

Both come from a single per-level step and a single induction, stated here.  The step is
unconditional; the induction takes the step as a hypothesis in exactly the disjunctive form the two
branches of the crossover deliver, so a mismatch shows up as a failure to discharge one disjunct
rather than as a broken induction. -/

/-- **One Main-Construct level's effect on `⌈log₂⌉` of the statement size: the upper bound.**

`mainConstructLevelQueryRoot = 2·Cst·queryRootPow mm X` at the level's instance size
`X = 5·(3N+19)`, and `⌈log₂ (queryRootPow mm X)⌉ = ⌈log₂X⌉/mm + 1` exactly
(`PCP.BGHSV05.clog_queryRootPow`), so one level divides `⌈log₂⌉` of the instance size by `mm` and
adds `⌈log₂(2·Cst)⌉ + 1`.

This is the companion of `PCP.BGHSV05.clog_div_le_clog_mainConstructLevelQueryRoot`, which is the
lower bound (the chain cannot shrink faster than an `mm`-th root, the fact `queryBudget_sq_ge` is
built on).  The accounting needs both directions. -/
theorem clog_mainConstructLevelQueryRoot_le (c c₀ cIn M bound : ℕ) (γ δ₂ : ℝ) :
    Nat.clog 2 (mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂) ≤
      Nat.clog 2 (5 * (3 * (c₀ * decisionBudget cIn bound) + 19)) / M +
        (Nat.clog 2 (2 * PCP.BGHSV04.generalMainConstructFixedQueryConstant c M
            (c₀ * decisionBudget cIn bound) γ (δ₂ / (c₀ : ℝ))) + 1) := by
  set N := c₀ * decisionBudget cIn bound with hN
  set X := 5 * (3 * N + 19) with hX
  set Cst := PCP.BGHSV04.generalMainConstructFixedQueryConstant c M N γ (δ₂ / (c₀ : ℝ)) with hCst
  have h1 : Nat.clog 2 (mainConstructLevelQueryRoot c c₀ cIn M bound γ δ₂)
      ≤ Nat.clog 2 (2 * Cst) + Nat.clog 2 (queryRootPow M X) := by
    rw [mainConstructLevelQueryRoot, ← hN, ← hX, ← hCst]
    exact clog_mul_le_add _ _
  have h3 : Nat.clog 2 (queryRootPow M X) = Nat.clog 2 X / M + 1 := clog_queryRootPow M X
  omega

/-- **The chain's statement size, along the whole chain.**

The induction the accounting needs, in the disjunctive form the crossover delivers: at each level
either the Main-Construct branch divides `⌈log₂⌉` by `mm` and adds `S`
(`clog_mainConstructLevelQueryRoot_le`), or the terminal branch caps it at `S` outright
(`terminalQueryCount` does not mention the statement size).  Then

  `⌈log₂ (chainQuery d q₀ j)⌉ ≤ ⌈log₂ q₀⌉ / mm^j + 2(S+1)`

for **every** `j`, with no case analysis on whether the chain has already fallen back — a fallback
only makes the bound better, and the `+2(S+1)` absorbs it.

**No monotonicity of the branch condition is used.**
`PCP.BGHSV05.not_mainConstructLevelSizeHyp_mono` would not supply it, since it is monotone in the
*level index at a fixed statement size*: once the size hypothesis fails at level `i` for a given
`bound`, it fails at every later level for **that same `bound`**. Along the chain the statement size
changes at every level — level `i+1` is run at `d i bound`, not at `bound` — so it gives "once
fallen back, always fallen back" only for a frozen statement, which is not the chain's situation.
The induction above avoids this: the invariant is re-established in each branch separately, and the
terminal branch's cap `S` is *stronger* than the invariant. -/
theorem clog_chainQuery_le {d : ℕ → ℕ → ℕ} {q₀ mm S N : ℕ} (hmm : 2 ≤ mm)
    (hstep : ∀ i x : ℕ, i < N →
      Nat.clog 2 (d i x) ≤ Nat.clog 2 x / mm + S ∨ Nat.clog 2 (d i x) ≤ S) :
    ∀ j : ℕ, j ≤ N → Nat.clog 2 (chainQuery d q₀ j) ≤ Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hjN
      have ih := ih (by omega)
      rw [chainQuery_succ]
      rcases hstep j (chainQuery d q₀ j) (by omega) with h | h
      · have hdiv : Nat.clog 2 (chainQuery d q₀ j) / mm
            ≤ (Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1)) / mm := Nat.div_le_div_right ih
        have hpow : Nat.clog 2 q₀ / mm ^ j / mm = Nat.clog 2 q₀ / mm ^ (j + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        have hhalf : 2 * (S + 1) / mm ≤ S + 1 := by
          calc 2 * (S + 1) / mm ≤ 2 * (S + 1) / 2 := Nat.div_le_div_left hmm (by norm_num)
            _ = S + 1 := by omega
        have hsplit : (Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1)) / mm
            ≤ Nat.clog 2 q₀ / mm ^ (j + 1) + (S + 1) + 1 := by
          refine le_trans (Nat.add_div_le_div_add_div_add_one _ _ _) ?_
          rw [hpow]
          exact Nat.add_le_add_right (Nat.add_le_add_left hhalf _) 1
        calc Nat.clog 2 (d j (chainQuery d q₀ j))
            ≤ Nat.clog 2 (chainQuery d q₀ j) / mm + S := h
          _ ≤ (Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1)) / mm + S := Nat.add_le_add_right hdiv S
          _ ≤ Nat.clog 2 q₀ / mm ^ (j + 1) + (S + 1) + 1 + S := Nat.add_le_add_right hsplit S
          _ = Nat.clog 2 q₀ / mm ^ (j + 1) + ((S + 1) + 1 + S) := by ring
          _ ≤ Nat.clog 2 q₀ / mm ^ (j + 1) + 2 * (S + 1) := Nat.add_le_add_left (by omega) _
      · exact le_trans h (le_trans (by omega : S ≤ 2 * (S + 1)) (Nat.le_add_left _ _))

/-- **The same induction with the step assumed only below an a-priori cap.**

`clog_chainQuery_le`'s step has to hold at *every* `x`, and the step the records give does
not: reading `clog_mainConstructLevelQueryRoot_le` at the level's instance size
`5·(3·(c₀·decisionBudget cIn x)+19)` costs `4·⌈log₂ logFactor x⌉` on top of `⌈log₂ x⌉`, which grows
(doubly logarithmically) with `x`, so no single `S` serves all `x`.

This version takes the step only for `x` below a cap `L` and re-establishes the cap as it goes: the
invariant `⌈log₂ x_j⌉ ≤ ⌈log₂ q₀⌉/mm^j + 2(S+1) ≤ L` is exactly what licenses the next step.  The
caller supplies `L` with `⌈log₂ q₀⌉ + 2(S+1) ≤ L`, which is a one-step fixed point because `S`
depends on `L` only through `⌈log₂ L⌉`. -/
theorem clog_chainQuery_le_of_cap {d : ℕ → ℕ → ℕ} {q₀ mm S L N : ℕ} (hmm : 2 ≤ mm)
    (hcap : Nat.clog 2 q₀ + 2 * (S + 1) ≤ L)
    (hstep : ∀ i x : ℕ, i < N → Nat.clog 2 x ≤ L →
      Nat.clog 2 (d i x) ≤ Nat.clog 2 x / mm + S ∨ Nat.clog 2 (d i x) ≤ S) :
    ∀ j : ℕ, j ≤ N → Nat.clog 2 (chainQuery d q₀ j) ≤ Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hjN
      have ih := ih (by omega)
      have hbelow : Nat.clog 2 (chainQuery d q₀ j) ≤ L := by
        have hdivj : Nat.clog 2 q₀ / mm ^ j ≤ Nat.clog 2 q₀ := Nat.div_le_self _ _
        exact le_trans ih (le_trans (Nat.add_le_add_right hdivj _) hcap)
      rw [chainQuery_succ]
      rcases hstep j (chainQuery d q₀ j) (by omega) hbelow with h | h
      · have hdiv : Nat.clog 2 (chainQuery d q₀ j) / mm
            ≤ (Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1)) / mm := Nat.div_le_div_right ih
        have hpow : Nat.clog 2 q₀ / mm ^ j / mm = Nat.clog 2 q₀ / mm ^ (j + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        have hhalf : 2 * (S + 1) / mm ≤ S + 1 := by
          calc 2 * (S + 1) / mm ≤ 2 * (S + 1) / 2 := Nat.div_le_div_left hmm (by norm_num)
            _ = S + 1 := by omega
        have hsplit : (Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1)) / mm
            ≤ Nat.clog 2 q₀ / mm ^ (j + 1) + (S + 1) + 1 := by
          refine le_trans (Nat.add_div_le_div_add_div_add_one _ _ _) ?_
          rw [hpow]
          exact Nat.add_le_add_right (Nat.add_le_add_left hhalf _) 1
        calc Nat.clog 2 (d j (chainQuery d q₀ j))
            ≤ Nat.clog 2 (chainQuery d q₀ j) / mm + S := h
          _ ≤ (Nat.clog 2 q₀ / mm ^ j + 2 * (S + 1)) / mm + S := Nat.add_le_add_right hdiv S
          _ ≤ Nat.clog 2 q₀ / mm ^ (j + 1) + (S + 1) + 1 + S := Nat.add_le_add_right hsplit S
          _ = Nat.clog 2 q₀ / mm ^ (j + 1) + ((S + 1) + 1 + S) := by ring
          _ ≤ Nat.clog 2 q₀ / mm ^ (j + 1) + 2 * (S + 1) := Nat.add_le_add_left (by omega) _
      · exact le_trans h (le_trans (by omega : S ≤ 2 * (S + 1)) (Nat.le_add_left _ _))

/-- **The crude corollary: the chain never grows past its start by more than `2(S+1)` bits.**

`⌈log₂ q₀⌉ / mm^j ≤ ⌈log₂ q₀⌉`.  This is all the *logarithmic* per-level costs need — no
shrinking-rate argument, which is the simplification the crossover's shape buys. -/
theorem clog_chainQuery_le_clog {d : ℕ → ℕ → ℕ} {q₀ mm S N : ℕ} (hmm : 2 ≤ mm)
    (hstep : ∀ i x : ℕ, i < N →
      Nat.clog 2 (d i x) ≤ Nat.clog 2 x / mm + S ∨ Nat.clog 2 (d i x) ≤ S) (j : ℕ) (hj : j ≤ N) :
    Nat.clog 2 (chainQuery d q₀ j) ≤ Nat.clog 2 q₀ + 2 * (S + 1) := by
  have h := clog_chainQuery_le (d := d) (q₀ := q₀) (N := N) hmm hstep j hj
  have hdiv : Nat.clog 2 q₀ / mm ^ j ≤ Nat.clog 2 q₀ := Nat.div_le_self _ _
  exact le_trans h (Nat.add_le_add_right hdiv _)

/-! ### Discharging the step from the crossover's records

The first of the two assembly steps: `clog_chainQuery_le_of_cap`'s hypothesis, in the disjunctive
form it wants, from `ChainLevelRecords`.  The slack is explicit, and it depends on the cap `L`,
which is why no uniform slack exists (see `clog_chainQuery_le_of_cap`). -/

/-- The level's instance size costs `8` bits over its presented size. -/
theorem clog_levelRadicand_le (N : ℕ) : Nat.clog 2 (5 * (3 * N + 19)) ≤ Nat.clog 2 N + 8 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · have hmul : 5 * (3 * N + 19) ≤ 256 * N := by omega
    have h256 : Nat.clog 2 256 = 8 := by
      have : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [this, Nat.clog_pow 2 8 (by norm_num)]
    calc Nat.clog 2 (5 * (3 * N + 19)) ≤ Nat.clog 2 (256 * N) := Nat.clog_mono_right 2 hmul
      _ ≤ Nat.clog 2 256 + Nat.clog 2 N := clog_mul_le_add _ _
      _ = Nat.clog 2 N + 8 := by omega

/-- **The gap between a level's statement size and its presented instance size**, at statement sizes
with `⌈log₂x⌉ ≤ L`.  It is `⌈log₂(c₀·cIn)⌉ + 4·⌈log₂ logFactor x⌉ + O(1)` and therefore grows with
`L` — which is why `clog_chainQuery_le_of_cap` has to take its step below a cap. -/
def chainStepGap (c₀ cIn L : ℕ) : ℕ :=
  Nat.clog 2 c₀ + Nat.clog 2 cIn + 4 * Nat.clog 2 (L + 2) + 8

/-- At statement sizes with `⌈log₂ x⌉ ≤ L`, the presented instance `c₀ · decisionBudget cIn x`
has `⌈log₂⌉` at most `⌈log₂ x⌉ + chainStepGap c₀ cIn L`. -/
theorem clog_presentedInstance_le {c₀ cIn x L : ℕ} (hx : Nat.clog 2 x ≤ L) :
    Nat.clog 2 (c₀ * decisionBudget cIn x) ≤ Nat.clog 2 x + chainStepGap c₀ cIn L := by
  have hxpow : x ≤ 2 ^ L := le_trans (Nat.le_pow_clog (by norm_num) x)
    (Nat.pow_le_pow_right (by norm_num) hx)
  have hlf : logFactor x ≤ L + 2 := by
    have h1 : x + 1 ≤ 2 ^ (L + 1) := by
      have : (2 : ℕ) ^ L + 1 ≤ 2 ^ (L + 1) := by
        have : (1 : ℕ) ≤ 2 ^ L := Nat.one_le_two_pow
        rw [pow_succ]; omega
      omega
    have h2 : Nat.log 2 (x + 1) ≤ L + 1 := by
      have := Nat.log_mono_right (b := 2) h1
      rwa [Nat.log_pow (by norm_num)] at this
    rw [logFactor]; omega
  have hlf4 : Nat.clog 2 (logFactor x ^ 4) ≤ 4 * Nat.clog 2 (L + 2) :=
    le_trans (clog_pow_le _ _) (Nat.mul_le_mul_left 4 (Nat.clog_mono_right 2 hlf))
  calc Nat.clog 2 (c₀ * decisionBudget cIn x)
      ≤ Nat.clog 2 c₀ + Nat.clog 2 (decisionBudget cIn x) := clog_mul_le_add _ _
    _ ≤ Nat.clog 2 c₀ + (Nat.clog 2 (cIn * x) + Nat.clog 2 (logFactor x ^ 4)) := by
        exact Nat.add_le_add_left (by rw [decisionBudget]; exact clog_mul_le_add _ _) _
    _ ≤ Nat.clog 2 c₀ + ((Nat.clog 2 cIn + Nat.clog 2 x) + 4 * Nat.clog 2 (L + 2)) :=
        Nat.add_le_add_left (Nat.add_le_add (clog_mul_le_add _ _) hlf4) _
    _ ≤ Nat.clog 2 x + chainStepGap c₀ cIn L := by rw [chainStepGap]; omega

/-- **The per-level slack the crossover's records charge**, at statement sizes below the cap `L`,
proximity ceilings below `2^Dw` and soundness data below `2^Gw`. -/
def chainStepSlack (c c₀ cIn cQ mm L Dw Gw : ℕ) : ℕ :=
  chainStepGap c₀ cIn L +
    c * Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2) + 11 +
    Nat.clog 2 cQ + Dw + Gw

/-- **The step, discharged from `ChainLevelRecords`.**

On the Main-Construct branch: `lt_mainConstructLevelQueryRoot_of_pow_lt` turns the query cap into
`d i x < root`, `clog_mainConstructLevelQueryRoot_le` divides `⌈log₂⌉ of the *instance* size by
`mm`, and `clog_presentedInstance_le` pays the gap back to the *statement* size.  On the terminal
branch `terminalQueryCount` does not mention the statement size at all, so the bound is absolute.

The two `2^Dw` / `2^Gw` hypotheses are the only place the real parameters enter, and they are
exactly the two ceilings Theorem 3.1's packaging factor and `terminalQueryCount` contain. -/
theorem chainLevelRecords_clog_step {c c₀ cIn cQ cR B₀ mm : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hmm : 2 ≤ mm)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M L Dw Gw : ℕ}
    (hGw : ⌈(1 : ℝ) / γ M⌉₊ ≤ 2 ^ Gw)
    (hΛ : terminalSoundnessFactor (γ M) ≤ 2 ^ Gw) (i x : ℕ)
    (hDw : ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M / (c₀ : ℝ))⌉₊ ≤ 2 ^ Dw)
    (hDw' : ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ Dw) (hx : Nat.clog 2 x ≤ L) :
    Nat.clog 2 (d M i x) ≤ Nat.clog 2 x / mm + chainStepSlack c c₀ cIn cQ mm L Dw Gw ∨
      Nat.clog 2 (d M i x) ≤ chainStepSlack c c₀ cIn cQ mm L Dw Gw := by
  classical
  obtain ⟨-, hMC, hterm⟩ := hrec
  by_cases hbranch : mainConstructBranch c c₀ cIn mm (levels M) i x (γ M) (θ M) (ρ₀ M)
  · left
    obtain ⟨-, hq, -⟩ := hMC M i x hbranch
    have hroot : d M i x < mainConstructLevelQueryRoot c c₀ cIn mm x (γ M) (θ M ^ i * ρ₀ M) :=
      lt_mainConstructLevelQueryRoot_of_pow_lt (by omega) hq
    have hclog : Nat.clog 2 (d M i x)
        ≤ Nat.clog 2 (mainConstructLevelQueryRoot c c₀ cIn mm x (γ M) (θ M ^ i * ρ₀ M)) :=
      Nat.clog_mono_right 2 hroot.le
    -- the instance size, in bits
    have hinst : Nat.clog 2 (5 * (3 * (c₀ * decisionBudget cIn x) + 19))
        ≤ Nat.clog 2 x + (chainStepGap c₀ cIn L + 8) := by
      refine le_trans (clog_levelRadicand_le _) ?_
      have h := clog_presentedInstance_le (c₀ := c₀) (cIn := cIn) (x := x) (L := L) hx
      omega
    have hdivstep : Nat.clog 2 (5 * (3 * (c₀ * decisionBudget cIn x) + 19)) / mm
        ≤ Nat.clog 2 x / mm + (chainStepGap c₀ cIn L + 8) + 1 := by
      refine le_trans (Nat.div_le_div_right hinst) ?_
      refine le_trans (Nat.add_div_le_div_add_div_add_one _ _ _) ?_
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.div_le_self _ _) _) 1
    -- the packaging factor, in bits
    have hbase : PCP.BGHSV04.generalMainConstructQueryBase mm (c₀ * decisionBudget cIn x) (γ M)
          ((θ M ^ i * ρ₀ M) / (c₀ : ℝ))
        ≤ mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2 := by
      have hlogN : Nat.log 2 (c₀ * decisionBudget cIn x) ≤ L + chainStepGap c₀ cIn L :=
        le_trans (Nat.log_le_clog 2 _) (le_trans (clog_presentedInstance_le hx) (by omega))
      have h1 := hGw
      have h2 := hDw
      rw [PCP.BGHSV04.generalMainConstructQueryBase]
      omega
    have hCst : Nat.clog 2 (2 * PCP.BGHSV04.generalMainConstructFixedQueryConstant c mm
          (c₀ * decisionBudget cIn x) (γ M) ((θ M ^ i * ρ₀ M) / (c₀ : ℝ)))
        ≤ 1 + c * Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2) := by
      have h2 : Nat.clog 2 2 ≤ 1 := Nat.clog_le_of_le_pow (by norm_num)
      have h3 : Nat.clog 2 (PCP.BGHSV04.generalMainConstructFixedQueryConstant c mm
            (c₀ * decisionBudget cIn x) (γ M) ((θ M ^ i * ρ₀ M) / (c₀ : ℝ)))
          ≤ c * Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2) := by
        rw [PCP.BGHSV04.generalMainConstructFixedQueryConstant]
        exact le_trans (clog_pow_le _ _) (Nat.mul_le_mul_left c (Nat.clog_mono_right 2 hbase))
      have h4 := clog_mul_le_add 2 (PCP.BGHSV04.generalMainConstructFixedQueryConstant c mm
            (c₀ * decisionBudget cIn x) (γ M) ((θ M ^ i * ρ₀ M) / (c₀ : ℝ)))
      omega
    have hstep := clog_mainConstructLevelQueryRoot_le c c₀ cIn mm x (γ M) (θ M ^ i * ρ₀ M)
    rw [chainStepSlack]
    omega
  · right
    obtain ⟨-, hq⟩ := hterm M i x hbranch
    have hclog : Nat.clog 2 (d M i x)
        ≤ Nat.clog 2 (terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M)) := Nat.clog_mono_right 2 hq
    have hexp : Nat.clog 2 (terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M))
        ≤ Nat.clog 2 cQ + Dw + Gw := by
      rw [terminalQueryCount]
      have hA : Nat.clog 2 ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ Dw := by
        refine le_trans (Nat.clog_mono_right 2 hDw') ?_
        rw [Nat.clog_pow 2 Dw (by norm_num)]
      have hB : Nat.clog 2 (terminalSoundnessFactor (γ M)) ≤ Gw := by
        refine le_trans (Nat.clog_mono_right 2 hΛ) ?_
        rw [Nat.clog_pow 2 Gw (by norm_num)]
      calc Nat.clog 2 (cQ * ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ * terminalSoundnessFactor (γ M))
          ≤ Nat.clog 2 (cQ * ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊) +
              Nat.clog 2 (terminalSoundnessFactor (γ M)) := clog_mul_le_add _ _
        _ ≤ (Nat.clog 2 cQ + Nat.clog 2 ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊) +
              Nat.clog 2 (terminalSoundnessFactor (γ M)) :=
            Nat.add_le_add_right (clog_mul_le_add _ _) _
        _ ≤ Nat.clog 2 cQ + Dw + Gw := by omega
    rw [chainStepSlack]
    omega

/-- **The chain shrinks no faster than an `mm`-th root: the lower half of the step.**

`clog_chainQuery_le_of_records` is the upper half: a level's query count is below the `mm`-th root of
its instance.  This is the other side, and the randomness sum needs it even with the landing
hypothesis in place: without it the records permit the statement size to collapse early, and a
level below the crossing may then be terminal while its statement is still just under its own
threshold, paying the square of it.

It is proved from the ingredient.  The Main Construct's query count is
`(generalWindowTiledCarrier mm N fieldExp + w)·width` and the carrier carries the block side
`2^{blockHeight mm N}` as a summand, so
`PCP.BGHSV05.two_pow_blockHeight_le_generalBaseTiledPackagedQueryCount` reads the lower bound off the
same formula the upper bound is read off; `PCP.BGHSV05.Theorem26.TerminalSized` records it in
the branch record, and `blockHeight mm N ≥ ⌈log₂N⌉/mm ≥ ⌈log₂x⌉/mm` turns it into the root
statement. -/
theorem clog_div_le_clog_d_of_records {c c₀ cIn cQ cR B₀ mm : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M i x : ℕ}
    (hbranch : mainConstructBranch c c₀ cIn mm (levels M) i x (γ M) (θ M) (ρ₀ M)) :
    Nat.clog 2 x / mm ≤ Nat.clog 2 (d M i x) := by
  obtain ⟨-, hMC, -⟩ := hrec
  obtain ⟨-, -, hroot⟩ := hMC M i x hbranch
  have h1 : PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight mm (c₀ * decisionBudget cIn x)
      ≤ Nat.clog 2 (d M i x) := by
    have h := Nat.clog_mono_right 2 hroot
    rwa [Nat.clog_pow 2 _ (by norm_num)] at h
  have hxN : x ≤ c₀ * decisionBudget cIn x :=
    le_trans (le_decisionBudget_self hcIn) (Nat.le_mul_of_pos_left _ hc₀)
  have hclog : Nat.clog 2 x
      ≤ PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension (c₀ * decisionBudget cIn x) := by
    refine le_trans (Nat.clog_mono_right 2 hxN) ?_
    exact Nat.clog_mono_right 2 (by omega)
  have h2 : Nat.clog 2 x / mm
      ≤ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight mm (c₀ * decisionBudget cIn x) := by
    simp only [PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight]
    exact Nat.div_le_div_right (by omega)
  omega

/-- **The chain's statement size, from the crossover's records alone.**

`chainLevelRecords_clog_step` fed to `clog_chainQuery_le_of_cap`: the first of the two assembly
steps.  The cap hypothesis `⌈log₂q₀⌉ + 2·(slack+1) ≤ L` is a one-step fixed point: the slack depends
on `L` only through `⌈log₂(L+2)⌉` and `⌈log₂(mm + L + …)⌉`, so any `L` above roughly
`2·⌈log₂q₀⌉ + O(c·⌈log₂ L⌉ + Dw + Gw)` works.

Read at `j = levels - 1` together with `theorem26ChainLevels_pow_ge_mul` this is the last level's
size; read with `Nat.div_le_self` it is `clog_chainQuery_le_clog`, which is what all the logarithmic
per-level costs need.

The hypothesis `⌈1/(θ^i·ρ₀)⌉ ≤ 2^{Dw}` is assumed only for `i < N`, with the conclusion at `j ≤ N`:
for all `i` it would be unsatisfiable at `θ < 1`, which the parameter choice forces (`θ ≤ 3/4`).
At `N = levels` it is satisfiable with `Dw = Lw·levels + Rw`.  The chain uses
`clog_chainQuery_le_of_records_capSeq`, which needs no cap hypothesis at all. -/
theorem clog_chainQuery_le_of_records {c c₀ cIn cQ cR B₀ mm : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hmm : 2 ≤ mm)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M L Dw Gw N q₀ : ℕ}
    (hDw : ∀ i : ℕ, i < N → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M / (c₀ : ℝ))⌉₊ ≤ 2 ^ Dw)
    (hDw' : ∀ i : ℕ, i < N → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ Dw)
    (hGw : ⌈(1 : ℝ) / γ M⌉₊ ≤ 2 ^ Gw)
    (hΛ : terminalSoundnessFactor (γ M) ≤ 2 ^ Gw)
    (hcap : Nat.clog 2 q₀ + 2 * (chainStepSlack c c₀ cIn cQ mm L Dw Gw + 1) ≤ L) (j : ℕ)
    (hj : j ≤ N) :
    Nat.clog 2 (chainQuery (d M) q₀ j) ≤
      Nat.clog 2 q₀ / mm ^ j + 2 * (chainStepSlack c c₀ cIn cQ mm L Dw Gw + 1) :=
  clog_chainQuery_le_of_cap hmm hcap
    (fun i x hiN hxL =>
      chainLevelRecords_clog_step hmm hrec hGw hΛ i x (hDw i hiN) (hDw' i hiN) hxL) j hj

/-- **The cap the chain-size induction runs under.**

`clog_chainQuery_le_of_records` needs a cap `L` above `⌈log₂q₀⌉ + 2(slack(L)+1)`, and its slack
depends on `L` through two logarithms — so the cap is a fixed point, not a choice.  This is the pad:
`L = 2·⌈log₂q₀⌉ + chainCapPad …` clears it.

**The pad may not be exponential in `⌈log₂q₀⌉`, which is what makes this delicate.**  The slack
enters the size bound additively at *every* level, so it has to stay `O(⌈log₂log₂log₂T⌉)`; a cap of
`2^{⌈log₂q₀⌉}` would satisfy the fixed point trivially and destroy the estimate.  The pad below is
linear in the parameters and adds only `O(⌈log₂ L⌉)` to the slack. -/
def chainCapPad (c c₀ cIn cQ mm Dw Gw : ℕ) : ℕ :=
  4 * (Nat.clog 2 c₀ + Nat.clog 2 cIn + 19 + Nat.clog 2 cQ + Dw + Gw) +
    (mm + 2 ^ Gw + 2 ^ Dw + 10 + Nat.clog 2 c₀ + Nat.clog 2 cIn) +
    10 * (8 + 2 * c) * ((10 * (8 + 2 * c) + 1) * (10 * (8 + 2 * c) + 2)) + 28

/-- **The fixed point is cleared at `L = 2A + chainCapPad …`.**

`mul_clog_le_add` at `10·(8+2c)` is what beats the two logarithms: it turns `(8+2c)·⌈log₂Y⌉` into
`(Y + D)/10`, and `Y = W + 5L + 8`, so a tenth of `Y` is half of `L` up to parameters — which the
factor `2` in front of `A` absorbs. -/
theorem chainStepSlack_cap (c c₀ cIn cQ mm Dw Gw A : ℕ) :
    A + 2 * (chainStepSlack c c₀ cIn cQ mm (2 * A + chainCapPad c c₀ cIn cQ mm Dw Gw) Dw Gw + 1)
      ≤ 2 * A + chainCapPad c c₀ cIn cQ mm Dw Gw := by
  obtain ⟨L, hL⟩ : ∃ L, 2 * A + chainCapPad c c₀ cIn cQ mm Dw Gw = L := ⟨_, rfl⟩
  rw [hL]
  obtain ⟨Y, hY⟩ : ∃ Y,
      mm + 2 ^ Gw + 2 ^ Dw + 10 + Nat.clog 2 c₀ + Nat.clog 2 cIn + 5 * L + 8 = Y := ⟨_, rfl⟩
  -- `omega` loses the nonnegativity of `2^Gw` and `2^Dw` through the `ℕ → ℤ` cast, so the two
  -- positivity facts have to be in context explicitly
  have hG2 : 1 ≤ 2 ^ Gw := Nat.one_le_pow Gw 2 (by norm_num)
  have hD2 : 1 ≤ 2 ^ Dw := Nat.one_le_pow Dw 2 (by norm_num)
  have hclogL : Nat.clog 2 (L + 2) ≤ L + 2 := clog_base_le_self (by norm_num) _
  have hLY : L + 2 ≤ Y := by omega
  have hinner : mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2 ≤ Y := by
    rw [← hY]
    simp only [chainStepGap]
    omega
  have hzL : Nat.clog 2 (L + 2) ≤ Nat.clog 2 Y := Nat.clog_mono_right 2 hLY
  have hzin : Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2)
      ≤ Nat.clog 2 Y := Nat.clog_mono_right 2 hinner
  -- the slack, in terms of the single logarithm `⌈log₂Y⌉`
  have hslack : chainStepSlack c c₀ cIn cQ mm L Dw Gw
      ≤ (Nat.clog 2 c₀ + Nat.clog 2 cIn + 19 + Nat.clog 2 cQ + Dw + Gw) +
          4 * Nat.clog 2 Y + c * Nat.clog 2 Y := by
    have hmul : c * Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2)
        ≤ c * Nat.clog 2 Y := Nat.mul_le_mul_left _ hzin
    have hgap2 : chainStepGap c₀ cIn L
        ≤ Nat.clog 2 c₀ + Nat.clog 2 cIn + 4 * Nat.clog 2 Y + 8 := by
      simp only [chainStepGap]
      omega
    simp only [chainStepSlack]
    omega
  -- the fractional logarithm bound: a tenth of `Y` beats `(8+2c)·⌈log₂Y⌉`
  have hbig : 10 * (8 * Nat.clog 2 Y + 2 * (c * Nat.clog 2 Y))
      ≤ Y + 10 * (8 + 2 * c) * ((10 * (8 + 2 * c) + 1) * (10 * (8 + 2 * c) + 2)) := by
    have h := mul_clog_le_add (10 * (8 + 2 * c)) Y
    calc 10 * (8 * Nat.clog 2 Y + 2 * (c * Nat.clog 2 Y))
        = 10 * (8 + 2 * c) * Nat.clog 2 Y := by ring
      _ ≤ Y + 10 * (8 + 2 * c) * ((10 * (8 + 2 * c) + 1) * (10 * (8 + 2 * c) + 2)) := h
  -- this is the inequality the pad `chainCapPad` is defined to satisfy
  have hpad : 10 * A +
        20 * (Nat.clog 2 c₀ + Nat.clog 2 cIn + 19 + Nat.clog 2 cQ + Dw + Gw) +
        (mm + 2 ^ Gw + 2 ^ Dw + 10 + Nat.clog 2 c₀ + Nat.clog 2 cIn) +
        10 * (8 + 2 * c) * ((10 * (8 + 2 * c) + 1) * (10 * (8 + 2 * c) + 2)) + 28 ≤ 5 * L := by
    rw [← hL]
    simp only [chainCapPad]
    omega
  omega

/-! ### The two inductions the landing condition is spent through

`clog_chainQuery_le_of_records` bounds the chain's sizes from above.  These two bound them from
below and turn that into a statement about *which branch* serves a level — which is what the
randomness sum needs, since the two branches' records differ by a square. -/

/-- **A statement whose `⌈log₂⌉ clears `t` has a presented instance above `2^t`.**

`decisionBudget cIn x = cIn·x·logFactor x⁴ ≥ 16·x` at every `x ≥ 1`, and `t ≤ ⌈log₂x⌉` gives
`2^{t−1} < x`, so the factor `16` covers the missing power of two with room to spare. -/
theorem two_pow_le_decisionBudget {cIn x t : ℕ} (hcIn : 0 < cIn) (hx : 0 < x)
    (ht : t ≤ Nat.clog 2 x) : 2 ^ t ≤ decisionBudget cIn x := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [pow_zero]
    exact decisionBudget_pos hcIn hx
  have hlt : 2 ^ (t - 1) < x :=
    (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (y := t - 1) (x := x)).mp (by omega)
  have hlf : 2 ≤ logFactor x := by
    have h : 1 ≤ Nat.log 2 (x + 1) := Nat.log_pos (by norm_num) (by omega)
    simp only [logFactor]
    omega
  have hpow : (16 : ℕ) ≤ logFactor x ^ 4 := by
    have h := Nat.pow_le_pow_left hlf 4
    norm_num at h
    omega
  have h2 : (2 : ℕ) * 2 ^ (t - 1) = 2 ^ t := by
    rw [← pow_succ']
    congr 1
    omega
  calc 2 ^ t = 2 * 2 ^ (t - 1) := h2.symm
    _ ≤ 16 * x := by omega
    _ = x * 16 := by ring
    _ ≤ cIn * x * logFactor x ^ 4 := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hcIn) hpow
    _ = decisionBudget cIn x := rfl

/-- **The per-level slack, unfolded against the witnesses.**

`chainStepSlack` is `4·⌈log₂(L+2)⌉ + (c+1)·(Dw+Gw) + O(⌈log₂mm⌉ + constants)`: a part that shrinks
with the cap and a part that does not.  The estimates in this file are computed from this shape.

The bound is generous (`c+2` times a single bracket): what the estimates need is the shape
(`⌈log₂⌉` of the cap, plus the two witnesses, plus parameters) and not the constants, which reach
the conclusion only through the existential `cA`. -/
theorem chainStepSlack_le (c c₀ cIn cQ mm L Dw Gw : ℕ) :
    chainStepSlack c c₀ cIn cQ mm L Dw Gw
      ≤ (c + 2) * (4 * Nat.clog 2 (L + 2) + Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn
          + Nat.clog 2 cQ + Gw + Dw + 20) := by
  set B := 4 * Nat.clog 2 (L + 2) + Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn
      + Nat.clog 2 cQ + Gw + Dw + 20 with hB
  -- the gap `chainStepGap` is below `B`
  have hgapdef : chainStepGap c₀ cIn L
      = Nat.clog 2 c₀ + Nat.clog 2 cIn + 4 * Nat.clog 2 (L + 2) + 8 := rfl
  have hgapB : chainStepGap c₀ cIn L ≤ B := by rw [hgapdef, hB]; omega
  -- `⌈log₂⌉` of the gap, crudely
  have hcloggap : Nat.clog 2 (chainStepGap c₀ cIn L)
      ≤ Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 (L + 2) + 8 := by
    have h4 : Nat.clog 2 (4 * Nat.clog 2 (L + 2)) ≤ 2 + Nat.clog 2 (Nat.clog 2 (L + 2)) := by
      have := clog_mul_le_add 4 (Nat.clog 2 (L + 2))
      have h4' : Nat.clog 2 4 = 2 := by norm_num
      omega
    have hll : Nat.clog 2 (Nat.clog 2 (L + 2)) ≤ Nat.clog 2 (L + 2) :=
      clog_base_le_self (by norm_num) _
    have hc₀ : Nat.clog 2 (Nat.clog 2 c₀) ≤ Nat.clog 2 c₀ := clog_base_le_self (by norm_num) _
    have hcIn : Nat.clog 2 (Nat.clog 2 cIn) ≤ Nat.clog 2 cIn := clog_base_le_self (by norm_num) _
    have h8 : Nat.clog 2 8 = 3 := by norm_num
    have hs1 := clog_add_le_succ (Nat.clog 2 c₀ + Nat.clog 2 cIn + 4 * Nat.clog 2 (L + 2)) 8
    have hs2 := clog_add_le_succ (Nat.clog 2 c₀ + Nat.clog 2 cIn) (4 * Nat.clog 2 (L + 2))
    have hs3 := clog_add_le_succ (Nat.clog 2 c₀) (Nat.clog 2 cIn)
    rw [hgapdef]
    omega
  -- `⌈log₂⌉` of the packaging base's argument
  have hinner : Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2) ≤ B := by
    have hp1 : Nat.clog 2 (2 ^ Gw) = Gw := Nat.clog_pow 2 Gw (by norm_num)
    have hp2 : Nat.clog 2 (2 ^ Dw) = Dw := Nat.clog_pow 2 Dw (by norm_num)
    have h2 : Nat.clog 2 2 = 1 := by norm_num
    have hL : Nat.clog 2 L ≤ Nat.clog 2 (L + 2) := Nat.clog_mono_right 2 (by omega)
    have hs1 := clog_add_le_succ (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw) 2
    have hs2 := clog_add_le_succ (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw) (2 ^ Dw)
    have hs3 := clog_add_le_succ (mm + L + chainStepGap c₀ cIn L) (2 ^ Gw)
    have hs4 := clog_add_le_succ (mm + L) (chainStepGap c₀ cIn L)
    have hs5 := clog_add_le_succ mm L
    rw [hB]
    omega
  -- and the whole slack
  have hmul : c * Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2) ≤ c * B :=
    Nat.mul_le_mul_left _ hinner
  have hrest : 11 + Nat.clog 2 cQ + Dw + Gw ≤ B := by rw [hB]; omega
  have hexpand : (c + 2) * B = c * B + B + B := by ring
  rw [chainStepSlack]
  omega

/-- **The gap is monotone in the cap.** -/
theorem chainStepGap_mono (c₀ cIn : ℕ) {L L' : ℕ} (h : L ≤ L') :
    chainStepGap c₀ cIn L ≤ chainStepGap c₀ cIn L' := by
  simp only [chainStepGap]
  have := Nat.clog_mono_right 2 (show L + 2 ≤ L' + 2 by omega)
  omega

/-- **The per-level slack is monotone in the cap**, which is what lets the descending-cap induction
read every level's slack at the cap the chain has reached rather than at the level-`0` one. -/
theorem chainStepSlack_mono (c c₀ cIn cQ mm Dw Gw : ℕ) {L L' : ℕ} (h : L ≤ L') :
    chainStepSlack c c₀ cIn cQ mm L Dw Gw ≤ chainStepSlack c c₀ cIn cQ mm L' Dw Gw := by
  simp only [chainStepSlack]
  have hg := chainStepGap_mono c₀ cIn h
  have hin : Nat.clog 2 (mm + L + chainStepGap c₀ cIn L + 2 ^ Gw + 2 ^ Dw + 2)
      ≤ Nat.clog 2 (mm + L' + chainStepGap c₀ cIn L' + 2 ^ Gw + 2 ^ Dw + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have := Nat.mul_le_mul_left c hin
  omega


/-! ### The decreasing-cap induction

`clog_chainQuery_le_of_cap` carries one slack for the whole chain, and that costs a power of
`log₂log₂T`; see the `TODO(theorem26-chain-randomness-sum)` section below.  The remedy is
to let the cap descend with the chain: the invariant is `⌈log₂x_j⌉ ≤ ⌈log₂q₀⌉/mm^j + T j`, the cap at
level `j` is that same bound, and `T` is the accumulated slack

    T 0 = 0,   T (j+1) = T j / mm + chainStepSlack … (⌈log₂q₀⌉/mm^j + T j) … + 1.

No fixed point is needed.  The uniform cap had to satisfy `⌈log₂q₀⌉ + 2(S(L)+1) ≤ L` with `S`
depending on `L` through two logarithms (`chainStepSlack_cap` is that fixed point).  Here `L j` is
defined from `T j` and `T` is defined by structural recursion, so there is no circularity.

**The numbers, at both ends of the admissible `ε` range.**
Write `A = ⌈log₂q₀⌉ ≈ dq₀·LL`.  `chainStepSlack` has two parts: a shrinking one,
`4·⌈log₂(L j + 2)⌉`, which the uniform cap freezes at its level-`0` value `≈ 4·LLL`; and a
non-shrinking one, `c·⌈log₂(2^{Dw} + …)⌉ + Dw + Gw ≈ (c+1)·(Lw+1)·levels`, since
`Dw = Lw·levels + Rw + 1` and `Gw`, `Rw` are `Θ(levels)`
(`ceil_one_div_gamma_le_two_pow`, `one_div_rho_le_two_pow`).  Accumulating with ratio `1/mm`:

    T (levels−1) ≈ 2·(c+1)·(Lw+1)·levels + 8·⌈log₂ LLL⌉,

the level-`0` value of the shrinking part contributing `4·LLL/mm^{levels−1} → 0`.

* **At `ε = theorem26EpsilonLowerBound = LLL/(2·LL)`**, `levels ≈ LLL/log₂mm + 2` and the allowance is
  `Θ(LL²/LLL)`.  The last level's statement is
  `A/mm^{levels−1} + T(levels−1) ≈ LLL/(2mm) + 2(c+1)(Lw+1)·LLL/log₂mm + 8·⌈log₂LLL⌉`, so the
  terminal's square is `LL^{4(c+1)(Lw+1)/log₂mm}·2^{O(log LLL)}`.  That is inside `LL²/LLL` as soon
  as `log₂mm ≥ 4·(c+1)·(Lw+1)`.  The crossing level's record adds `LL^{16·(Lw+2)/log₂mm}`, which
  wants `log₂mm ≥ 32·(Lw+2)`, and the walk term wants only `log₂mm ≥ 2·Lw+5`.
* **At a constant `ε`**, `levels = O(1)` and the chain barely descends: `A/mm^{levels−1} = Θ(LL)` and
  `T(levels−1) ≈ 8·LLL + O(1)`.  The terminal's square is then `Λ^{2ε/mm}·LL^{16}`, against an
  allowance whose first term is `Λ^{2ε}`, exponential in `LL`.  Both fit, with room; this is the
  end the offset `k = 2` is chosen for.

So the two ends are held by different bracket terms (`(1/ε)·LL` at the bottom, `Λ^{2ε}` at the top),
the same split as for the offset and the `mm`-floor.  The floor the scheme needs is
`log₂mm ≥ 4(c+1)(Lw+1) + 32(Lw+2) + 64`, and `exists_terminalQueryCount_le_div` supplies it: it
picks `mm = 2^w` and needs only `2·Lw+4 ≤ w` of its own.  `chainDegreeExponent` is that exponent,
taken generously at `128(c+2)(Lw+2) + 64`, with `chainDegreeExponent_ge_collapse` and
`sixtyFour_mul_le_of_floor` the clauses this computation asks for. -/

/-- **The accumulated slack `T j` of the decreasing-cap induction**: `T 0 = 0` and
`T (j+1) = T j / mm + chainStepSlack … (A / mm^j + T j) … + 1`, the per-level slack read at the
level-`j` cap `A / mm^j + T j`, where `A` stands for `⌈log₂ q₀⌉`. -/
def chainSlackSeq (c c₀ cIn cQ mm Dw Gw A : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      chainSlackSeq c c₀ cIn cQ mm Dw Gw A j / mm +
        chainStepSlack c c₀ cIn cQ mm
          (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1

/-- **The chain's statement sizes, under a cap that descends with them.**

The same induction as `clog_chainQuery_le_of_cap`, with the cap and the slack read at each level
instead of once for the whole chain.  The level-`j` cap is exactly the invariant's own bound, so the
step's hypothesis is available at every level with no fixed point to clear.

It needs no hypothesis on `mm`, unlike `clog_chainQuery_le_of_cap`, which needs `2 ≤ mm` to know
`2·(S+1)/mm ≤ S+1`, i.e. to re-absorb a uniform slack after dividing.  Here the slack recursion
divides as it goes, so nothing has to be re-absorbed. -/
theorem clog_chainQuery_le_of_capSeq {d : ℕ → ℕ → ℕ} {c c₀ cIn cQ mm Dw Gw q₀ N : ℕ}
    (hstep : ∀ i x : ℕ, i < N →
      Nat.clog 2 x ≤ Nat.clog 2 q₀ / mm ^ i +
          chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) i →
      Nat.clog 2 (d i x) ≤ Nat.clog 2 x / mm +
            chainStepSlack c c₀ cIn cQ mm
              (Nat.clog 2 q₀ / mm ^ i +
                chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) i) Dw Gw ∨
          Nat.clog 2 (d i x) ≤
            chainStepSlack c c₀ cIn cQ mm
              (Nat.clog 2 q₀ / mm ^ i +
                chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) i) Dw Gw) :
    ∀ j : ℕ, j ≤ N →
      Nat.clog 2 (chainQuery d q₀ j) ≤
        Nat.clog 2 q₀ / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [chainSlackSeq]
  | succ j ih =>
      intro hjN
      have ihj := ih (by omega)
      rw [chainQuery_succ]
      have hTsucc : chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) (j + 1)
          = chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j / mm +
            chainStepSlack c c₀ cIn cQ mm
              (Nat.clog 2 q₀ / mm ^ j +
                chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j) Dw Gw + 1 := rfl
      rcases hstep j (chainQuery d q₀ j) (by omega) ihj with h | h
      · have hdiv : Nat.clog 2 (chainQuery d q₀ j) / mm
            ≤ (Nat.clog 2 q₀ / mm ^ j +
                chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j) / mm :=
          Nat.div_le_div_right ihj
        have hsplit : (Nat.clog 2 q₀ / mm ^ j +
              chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j) / mm
            ≤ Nat.clog 2 q₀ / mm ^ (j + 1) +
                chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j / mm + 1 := by
          refine le_trans (Nat.add_div_le_div_add_div_add_one _ _ _) ?_
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        omega
      · -- the size-independent branch: the level's own slack is already below the accumulated one
        rw [hTsucc]
        refine le_trans h ?_
        refine le_trans
          (Nat.le_add_left _ (chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j / mm)) ?_
        exact le_trans (Nat.le_succ _) (Nat.le_add_left _ _)

/-- **The accumulated slack is the *last* level's, plus a geometric tail.**

This is the gain of the descending cap, as an inequality: `T (j+1)` is `S j + 1` — the slack at the
level the chain has reached — plus `2·Smax/mm`, the damped contribution of every earlier
level, plus `2(j+1)` for the roundings.  The uniform-cap induction gives `2·(Smax + 1)` instead, with
`Smax` the level-`0` slack `≈ 4·LLL`; here `Smax` is divided by `mm`, which the `mm`-floor makes a
large constant.

`Smax` is any bound on all the per-level slacks — the level-`0` one dominates, and it is exactly the
quantity that must *not* reach the last level undamped. -/
theorem chainSlackSeq_le {c c₀ cIn cQ mm Dw Gw A Smax : ℕ} (hmm : 2 ≤ mm)
    (hS : ∀ i : ℕ,
      chainStepSlack c c₀ cIn cQ mm
          (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i) Dw Gw + 1 ≤ Smax) :
    ∀ j : ℕ, chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1)
      ≤ (chainStepSlack c c₀ cIn cQ mm
            (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1)
        + 2 * Smax / mm + 2 * (j + 1) := by
  intro j
  induction j with
  | zero =>
      have h0 : chainSlackSeq c c₀ cIn cQ mm Dw Gw A 0 = 0 := rfl
      have h : chainSlackSeq c c₀ cIn cQ mm Dw Gw A (0 + 1)
          = chainStepSlack c c₀ cIn cQ mm
              (A / mm ^ 0 + chainSlackSeq c c₀ cIn cQ mm Dw Gw A 0) Dw Gw + 1 := by
        rw [h0]
        simp [chainSlackSeq]
      rw [h]
      exact le_trans (Nat.le_add_right _ (2 * Smax / mm)) (Nat.le_add_right _ (2 * (0 + 1)))
  | succ j ih =>
      have hTsucc : chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1 + 1)
          = chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1) / mm +
            chainStepSlack c c₀ cIn cQ mm
              (A / mm ^ (j + 1) + chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1)) Dw Gw + 1 := rfl
      -- divide the inductive bound by `mm`, three summands at a time
      have hdiv : chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1) / mm
          ≤ Smax / mm + (2 * Smax / mm) / mm + (2 * (j + 1)) / mm + 2 := by
        have h1 : chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1) / mm
            ≤ ((chainStepSlack c c₀ cIn cQ mm
                  (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1)
                + 2 * Smax / mm + 2 * (j + 1)) / mm := Nat.div_le_div_right ih
        have h2 : ((chainStepSlack c c₀ cIn cQ mm
                  (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1)
                + 2 * Smax / mm + 2 * (j + 1)) / mm
            ≤ (chainStepSlack c c₀ cIn cQ mm
                  (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1) / mm
                + (2 * Smax / mm) / mm + (2 * (j + 1)) / mm + 2 := by
          refine le_trans (Nat.add_div_le_div_add_div_add_one _ _ _) ?_
          have h3 : ((chainStepSlack c c₀ cIn cQ mm
                (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1)
              + 2 * Smax / mm) / mm
              ≤ (chainStepSlack c c₀ cIn cQ mm
                    (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1) / mm
                  + (2 * Smax / mm) / mm + 1 := Nat.add_div_le_div_add_div_add_one _ _ _
          omega
        have h4 : (chainStepSlack c c₀ cIn cQ mm
              (A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j) Dw Gw + 1) / mm
            ≤ Smax / mm := Nat.div_le_div_right (hS j)
        omega
      -- the damped tail is still a tail: `Smax/mm + 2Smax/mm² ≤ 2Smax/mm`
      have htail : Smax / mm + (2 * Smax / mm) / mm ≤ 2 * Smax / mm := by
        have hmm2 : 2 * mm ≤ mm * mm := by nlinarith
        have h1 : (2 * Smax / mm) / mm = 2 * Smax / (mm * mm) := Nat.div_div_eq_div_mul _ _ _
        have h2 : 2 * Smax / (mm * mm) ≤ 2 * Smax / (2 * mm) :=
          Nat.div_le_div_left hmm2 (by omega)
        have h3 : 2 * Smax / (2 * mm) = Smax / mm := Nat.mul_div_mul_left _ _ (by omega)
        have h4 : Smax / mm + Smax / mm = 2 * (Smax / mm) := by ring
        have h5 : 2 * (Smax / mm) ≤ 2 * Smax / mm := Nat.mul_div_le_mul_div_assoc _ _ _
        omega
      have hj : (2 * (j + 1)) / mm ≤ j + 1 := by
        refine le_trans (Nat.div_le_div_left hmm (by omega)) ?_
        omega
      omega

/-- The explicit uniform bound `W` on the accumulated slack `chainSlackSeq`, proved in
`chainSlackSeq_le_bound`: linear in `⌈log₂(A+2)⌉`, `Gw` and `Dw` with
coefficients `O(c)`, plus a term depending only on `c`, `mm`, `c₀`, `cIn` and `cQ`. -/
def chainSlackBound (c c₀ cIn cQ mm Dw Gw A : ℕ) : ℕ :=
  16 * (c + 2) * ((16 * (c + 2) + 1) * (16 * (c + 2) + 2)) +
    4 * (4 * (c + 2) * Nat.clog 2 (A + 2) + 4 * (c + 2) +
      (c + 2) * (Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ + Gw + Dw + 20)
      + 1) + 4

/-- **A uniform bound on the accumulated slack.**

`chainSlackSeq_le` says `T (j+1)` is the *last* level's slack plus a damped tail; this says the whole
sequence stays below one explicit `W`, which is what the estimates downstream need in order to bound
the chain's sizes without carrying the recursion.

**This is a fixed point again, but a benign one**: `W` occurs on the right only inside a logarithm —
the cap at level `i` is at most `A + W`, so the slack at that cap is
`(c+2)·(4·⌈log₂(A+W+2)⌉ + C₀)` — and `mul_clog_le_add` at `16(c+2)` turns `4(c+2)·⌈log₂W⌉` into a
quarter of `W` plus a constant.  Contrast `chainStepSlack_cap`, the *uniform*-cap fixed point, where
`W` occurred linearly and the pad had to be linear in `⌈log₂q₀⌉`.

Numerically `W = O(⌈log₂⌈log₂q₀⌉⌉ + Dw + Gw)` — a fourth logarithm plus the two witnesses — which is
the `O(LLL)` the descending-cap check needs.

**But `O(LLL)` is exactly what must *not* reach a terminal level**, because the terminal record is a
square: a slack of `K·LLL` bits costs `(log₂log₂T)^{2K}` against an allowance of
`Θ((log₂log₂T)²/LLL)` at the bottom of the `ε` range.  This bound is therefore for the *logarithms*
inside the induction only; the terminal estimate uses `chainSlackSeq_le_of_capBound`, where the
level-`0` term appears divided by `mm`. -/
theorem chainSlackSeq_le_bound {c c₀ cIn cQ mm Dw Gw A : ℕ} (hmm : 2 ≤ mm) :
    ∀ i : ℕ, chainSlackSeq c c₀ cIn cQ mm Dw Gw A i ≤ chainSlackBound c c₀ cIn cQ mm Dw Gw A := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, Nat.clog 2 mm + Nat.clog 2 c₀ + Nat.clog 2 cIn + Nat.clog 2 cQ
      + Gw + Dw + 20 = C₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, 16 * (c + 2) * ((16 * (c + 2) + 1) * (16 * (c + 2) + 2)) = D := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, 4 * (c + 2) * Nat.clog 2 (A + 2) + 4 * (c + 2) + (c + 2) * C₀ + 1 = R :=
    ⟨_, rfl⟩
  have hWdef : chainSlackBound c c₀ cIn cQ mm Dw Gw A = D + 4 * R + 4 := by
    simp only [chainSlackBound, ← hC₀, ← hD, ← hR]
  obtain ⟨W, hW⟩ : ∃ W, chainSlackBound c c₀ cIn cQ mm Dw Gw A = W := ⟨_, rfl⟩
  have hWval : W = D + 4 * R + 4 := by rw [← hW, hWdef]
  rw [hW]
  intro i
  induction i with
  | zero => simp [chainSlackSeq]
  | succ i ih =>
      have hTsucc : chainSlackSeq c c₀ cIn cQ mm Dw Gw A (i + 1)
          = chainSlackSeq c c₀ cIn cQ mm Dw Gw A i / mm +
            chainStepSlack c c₀ cIn cQ mm
              (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i) Dw Gw + 1 := rfl
      -- the cap at level `i` is below `A + W`
      have hcap : A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i ≤ A + W := by
        have := Nat.div_le_self A (mm ^ i)
        omega
      -- so the slack there is below its value at that cap
      have hS : chainStepSlack c c₀ cIn cQ mm
            (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i) Dw Gw
          ≤ (c + 2) * (4 * Nat.clog 2 (A + W + 2) + C₀) := by
        refine le_trans (chainStepSlack_le c c₀ cIn cQ mm _ Dw Gw) ?_
        have hmono : Nat.clog 2 (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i + 2)
            ≤ Nat.clog 2 (A + W + 2) := Nat.clog_mono_right 2 (by omega)
        rw [← hC₀]
        have h4 : 4 * Nat.clog 2 (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i + 2)
            ≤ 4 * Nat.clog 2 (A + W + 2) := Nat.mul_le_mul_left _ hmono
        exact Nat.mul_le_mul_left _ (by omega)
      -- the logarithm of the cap splits
      have hsplit : Nat.clog 2 (A + W + 2) ≤ Nat.clog 2 (A + 2) + Nat.clog 2 W + 1 := by
        have h := clog_add_le_succ (A + 2) W
        have heq : A + 2 + W = A + W + 2 := by ring
        rw [heq] at h
        omega
      -- and a quarter of `W` beats it
      have hlog : 16 * ((c + 2) * Nat.clog 2 W) ≤ W + D := by
        have h := mul_clog_le_add (16 * (c + 2)) W
        rw [hD] at h
        calc 16 * ((c + 2) * Nat.clog 2 W) = 16 * (c + 2) * Nat.clog 2 W := by ring
          _ ≤ W + D := h
      have hquarter : 4 * ((c + 2) * Nat.clog 2 W) ≤ (W + D) / 4 :=
        (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      -- the divided tail
      have hdiv : chainSlackSeq c c₀ cIn cQ mm Dw Gw A i / mm ≤ W / 2 := by
        refine le_trans (Nat.div_le_div_right ih) ?_
        exact Nat.div_le_div_left hmm (by norm_num)
      have hexpand : (c + 2) * (4 * (Nat.clog 2 (A + 2) + Nat.clog 2 W + 1) + C₀)
          = 4 * (c + 2) * Nat.clog 2 (A + 2) + 4 * ((c + 2) * Nat.clog 2 W)
            + 4 * (c + 2) + (c + 2) * C₀ := by ring
      have hSfinal : chainStepSlack c c₀ cIn cQ mm
            (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i) Dw Gw
          ≤ 4 * (c + 2) * Nat.clog 2 (A + 2) + (W + D) / 4 + 4 * (c + 2) + (c + 2) * C₀ := by
        refine le_trans hS ?_
        have hmono2 : (c + 2) * (4 * Nat.clog 2 (A + W + 2) + C₀)
            ≤ (c + 2) * (4 * (Nat.clog 2 (A + 2) + Nat.clog 2 W + 1) + C₀) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      omega

/-- **The accumulated slack at a level whose cap has already come down.**

`chainSlackSeq_le` with the uniform `chainSlackBound` used only *inside* the two logarithms: the
level-`j` term is read at the cap `Y + W` the chain has reached, and every earlier level —
including level `0`, whose cap `⌈log₂q₀⌉` has `⌈log₂⌉` of order `log₂log₂log₂T` — enters divided by
`mm`.

**This is the form the terminal levels need, and the uniform `chainSlackSeq_le_bound` is not.**  The
terminal record is the *square* of `2` to the statement size, so a slack of `K·log₂log₂log₂T`
reaching a terminal level costs `(log₂log₂T)^{2K}`, against an allowance of
`Θ((log₂log₂T)²/log₂log₂log₂T)` at the bottom of the `ε` range; only the damped form has the
constant `K/mm`. -/
theorem chainSlackSeq_le_of_capBound {c c₀ cIn cQ mm Dw Gw A Y : ℕ} (hmm : 2 ≤ mm)
    {j : ℕ} (hj : A / mm ^ j ≤ Y) :
    chainSlackSeq c c₀ cIn cQ mm Dw Gw A (j + 1)
      ≤ (chainStepSlack c c₀ cIn cQ mm (Y + chainSlackBound c c₀ cIn cQ mm Dw Gw A) Dw Gw + 1)
        + 2 * (chainStepSlack c c₀ cIn cQ mm
              (A + chainSlackBound c c₀ cIn cQ mm Dw Gw A) Dw Gw + 1) / mm
        + 2 * (j + 1) := by
  set W := chainSlackBound c c₀ cIn cQ mm Dw Gw A with hWdef
  have hTW : ∀ i, chainSlackSeq c c₀ cIn cQ mm Dw Gw A i ≤ W := chainSlackSeq_le_bound hmm
  have hS : ∀ i : ℕ, chainStepSlack c c₀ cIn cQ mm
      (A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i) Dw Gw + 1
      ≤ chainStepSlack c c₀ cIn cQ mm (A + W) Dw Gw + 1 := by
    intro i
    have hdiv := Nat.div_le_self A (mm ^ i)
    have hTi := hTW i
    have hmono := chainStepSlack_mono c c₀ cIn cQ mm Dw Gw
      (show A / mm ^ i + chainSlackSeq c c₀ cIn cQ mm Dw Gw A i ≤ A + W by omega)
    omega
  have hmain := chainSlackSeq_le (Smax := chainStepSlack c c₀ cIn cQ mm (A + W) Dw Gw + 1)
    hmm hS j
  have hTj := hTW j
  have hlead := chainStepSlack_mono c c₀ cIn cQ mm Dw Gw
    (show A / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw A j ≤ Y + W by omega)
  omega


/-- **The chain's statement sizes from the records, under the descending cap.**

`chainLevelRecords_clog_step` fed to `clog_chainQuery_le_of_capSeq`.  Compare
`clog_chainQuery_le_of_records`, which needs a `hcap` hypothesis — a cap `L` above
`⌈log₂q₀⌉ + 2(slack(L)+1)`, i.e. a fixed point — and pays for the uniform slack with a power of
`log₂log₂T`.  **Here there is no cap hypothesis at all**: the cap at level `j` *is* the invariant's
bound, so it is available for free, and the slack that reaches the last level is the *last* level's,
not the first's. -/
theorem clog_chainQuery_le_of_records_capSeq {c c₀ cIn cQ cR B₀ mm : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hmm : 2 ≤ mm)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M Dw Gw N q₀ : ℕ}
    (hDw : ∀ i : ℕ, i < N → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M / (c₀ : ℝ))⌉₊ ≤ 2 ^ Dw)
    (hDw' : ∀ i : ℕ, i < N → ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ Dw)
    (hGw : ⌈(1 : ℝ) / γ M⌉₊ ≤ 2 ^ Gw)
    (hΛ : terminalSoundnessFactor (γ M) ≤ 2 ^ Gw) (j : ℕ) (hj : j ≤ N) :
    Nat.clog 2 (chainQuery (d M) q₀ j)
      ≤ Nat.clog 2 q₀ / mm ^ j + chainSlackSeq c c₀ cIn cQ mm Dw Gw (Nat.clog 2 q₀) j :=
  clog_chainQuery_le_of_capSeq
    (fun i x hiN hx =>
      chainLevelRecords_clog_step hmm hrec hGw hΛ i x (hDw i hiN) (hDw' i hiN) hx) j hj

/-- **The chain shrinks no faster than an `mm`-th root, along a run of Main-Construct levels.**

`clog_div_le_clog_d_of_records` iterated.  **No slack is lost**, unlike the upper-bound induction
`clog_chainQuery_le_of_cap`, where the packaging factor forced a cap and a per-level `+2(S+1)`:
natural-number division composes exactly, `⌈log₂q₀⌉/mm^j/mm = ⌈log₂q₀⌉/mm^{j+1}`
(`Nat.div_div_eq_div_mul`).  That asymmetry is why this direction is the easy one. -/
theorem clog_div_pow_le_clog_chainQuery {c c₀ cIn cQ cR B₀ mm : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M q₀ : ℕ} :
    ∀ j : ℕ,
      (∀ i, i < j → mainConstructBranch c c₀ cIn mm (levels M) i (chainQuery (d M) q₀ i)
        (γ M) (θ M) (ρ₀ M)) →
      Nat.clog 2 q₀ / mm ^ j ≤ Nat.clog 2 (chainQuery (d M) q₀ j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hbr
      have h1 := ih fun i hi => hbr i (by omega)
      have h2 := clog_div_le_clog_d_of_records hc₀ hcIn hrec (hbr j (by omega))
      calc Nat.clog 2 q₀ / mm ^ (j + 1) = Nat.clog 2 q₀ / mm ^ j / mm := by
            rw [pow_succ, Nat.div_div_eq_div_mul]
        _ ≤ Nat.clog 2 (chainQuery (d M) q₀ j) / mm := Nat.div_le_div_right h1
        _ ≤ Nat.clog 2 (d M j (chainQuery (d M) q₀ j)) := h2
        _ = Nat.clog 2 (chainQuery (d M) q₀ (j + 1)) := by rw [chainQuery_succ]

/-! ### Item 1 of the sum: the per-level logarithmic part

The Main-Construct summand of `PCP.BGHSV05.mainConstructLevelRandBits_le` that is logarithmic in the
statement size.  Its middle term grows with the level index, so it is unfolded from
`PCP.BGHSV04.generalMainConstructQueryBase`'s definition. -/

/-- **The blocked route dimension is the instance size in bits, plus `m`.**

`blockedRouteDimension m n = m·⌈(uniformRouteDimension n + m − 1)/m⌉` and
`uniformRouteDimension n = ⌈log₂(5(3n+19))⌉` — the *same* radicand `clog_levelRadicand_le` already
bounds, so this costs nothing new: rounding a length up to a multiple of `m` adds at most `m`. -/
theorem blockedRouteDimension_le (m n : ℕ) :
    PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension m n ≤ Nat.clog 2 n + m + 8 := by
  have h : m * ((PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension n + (m - 1)) / m)
      ≤ PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension n + (m - 1) := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have h2 : PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension n ≤ Nat.clog 2 n + 8 := by
    rw [PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension]
    exact clog_levelRadicand_le n
  rw [PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension,
    PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight]
  omega

/-- **The packaging base, in bits: `⌈log₂(queryBase_i)⌉ ≤ K·(log₂log₂T + i)`.**

`generalMainConstructQueryBase m n γ δ = m + log₂n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2`, and the index dependence
lives entirely in `⌈1/δ⌉` at `δ = θ^i·ρ₀/c₀`, which is `Θ((1/θ)^i)`.  That is why the bound is
`K·(LL + i)` and not `K·LL`, and why `theorem26_logAggregate_le_of_index` takes that shape.

The proof bounds all five summands by a common `2^E` at
`E = ⌈log₂m⌉ + K₁·LL + Gw + Lw·i + Rw + 1`, so their sum is below `2^{E+3}` and `⌈log₂⌉` of it below
`E+3`; the `+3` is the five-term sum rounded to the next power of two.  `LL ≥ 1` is what turns the
additive constants into multiples of `LL`. -/
theorem clog_generalMainConstructQueryBase_le {m cIn c₀ K₁ Gw Lw Rw LL i x : ℕ} {γ θ ρ₀ : ℝ}
    (hθ0 : 0 < θ) (hρ₀0 : 0 < ρ₀) (hc₀ : 0 < c₀) (hLL : 1 ≤ LL)
    (hN : Nat.clog 2 (c₀ * decisionBudget cIn x) ≤ K₁ * LL)
    (hγ : ⌈(1 : ℝ) / γ⌉₊ ≤ 2 ^ Gw)
    (hθw : (1 : ℝ) / θ ≤ 2 ^ Lw)
    (hρw : (1 : ℝ) / (ρ₀ / (c₀ : ℝ)) ≤ 2 ^ Rw) :
    Nat.clog 2 (PCP.BGHSV04.generalMainConstructQueryBase m (c₀ * decisionBudget cIn x) γ
        (θ ^ i * ρ₀ / (c₀ : ℝ)))
      ≤ (K₁ + Nat.clog 2 m + Gw + Rw + Lw + 4) * (LL + i) := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  set N := c₀ * decisionBudget cIn x with hNdef
  set E := Nat.clog 2 m + K₁ * LL + Gw + Lw * i + Rw + 1 with hEdef
  have h2E : ∀ k : ℕ, k ≤ E → (2 : ℕ) ^ k ≤ 2 ^ E := fun k hk =>
    Nat.pow_le_pow_right (by norm_num) hk
  -- the index-carrying summand
  have hδeq : θ ^ i * ρ₀ / (c₀ : ℝ) = θ ^ i * (ρ₀ / (c₀ : ℝ)) := by ring
  have hδ : ⌈(1 : ℝ) / (θ ^ i * (ρ₀ / (c₀ : ℝ)))⌉₊ ≤ 2 ^ (Lw * i + Rw) :=
    ceil_one_div_pow_mul_le hθ0 (by positivity) hθw hρw
  have hδE : ⌈(1 : ℝ) / (θ ^ i * ρ₀ / (c₀ : ℝ))⌉₊ ≤ 2 ^ E := by
    rw [hδeq]
    exact le_trans hδ (h2E _ (by omega))
  -- the four size-only summands
  have hm : m ≤ 2 ^ E := le_trans (Nat.le_pow_clog (by norm_num) m) (h2E _ (by omega))
  have hlogN : Nat.log 2 N ≤ 2 ^ E := by
    have h1 : Nat.log 2 N ≤ Nat.clog 2 N := Nat.log_le_clog 2 N
    have h2 : E < 2 ^ E := Nat.lt_two_pow_self
    omega
  have hγE : ⌈(1 : ℝ) / γ⌉₊ ≤ 2 ^ E := le_trans hγ (h2E _ (by omega))
  have h2le : (2 : ℕ) ≤ 2 ^ E := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := h2E 1 (by omega)
  -- five terms below `2^E` sum to below `2^{E+3}`
  have hsum : PCP.BGHSV04.generalMainConstructQueryBase m N γ (θ ^ i * ρ₀ / (c₀ : ℝ)) ≤ 2 ^ (E + 3) := by
    rw [PCP.BGHSV04.generalMainConstructQueryBase]
    have hgrow : (2 : ℕ) ^ (E + 3) = 8 * 2 ^ E := by ring
    omega
  refine le_trans (Nat.clog_le_of_le_pow hsum) ?_
  have e1 : Nat.clog 2 m ≤ Nat.clog 2 m * LL := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : Gw ≤ Gw * LL := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : Rw ≤ Rw * LL := Nat.le_mul_of_pos_right _ (by omega)
  have e4 : (4 : ℕ) ≤ 4 * LL := Nat.le_mul_of_pos_right _ (by omega)
  have hexpand : (K₁ + Nat.clog 2 m + Gw + Rw + Lw + 4) * (LL + i)
      = K₁ * LL + Nat.clog 2 m * LL + Gw * LL + Rw * LL + Lw * LL + 4 * LL
        + K₁ * i + Nat.clog 2 m * i + Gw * i + Rw * i + Lw * i + 4 * i := by ring
  rw [hEdef]
  omega

/-- **Item 1 of the sum: the per-level logarithmic part is `≤ K·(log₂log₂T + i)`.**

Everything in `PCP.BGHSV05.mainConstructLevelRandExponent_le` and
`PCP.BGHSV05.mainConstructLevelRandBits_le` except Lemma 2.11's walk term, bounded in exactly the
shape `theorem26_logAggregate_le_of_index` takes.  Its three pieces:

* `⌈log₂(10·m·blockedRouteDimension m N)⌉` — `blockedRouteDimension_le` reduces it to
  `⌈log₂N⌉ + m + 8`, then `⌈log₂⌉` of that is below itself (`clog_base_le_self`);
* `⌈log₂ queryBase_i⌉` — `clog_generalMainConstructQueryBase_le`, **the only term that grows with the
  level index**, and the reason the aggregate is `K·(LL+i)` rather than `K·LL`;
* `⌈log₂(5(3N+19))⌉` and the exponent's own `⌈log₂N⌉+1` — `clog_levelRadicand_le` and the
  hypothesis `hN`, which `theorem26_levelSize_le` supplies.

`LL ≥ 1` is what lets the additive constants be charged to `LL`. -/
theorem mainConstructLevelRandBits_logPart_le {c c₀ cIn m K₁ K₂ LL i x : ℕ} {γ θ ρ₀ : ℝ}
    (hLL : 1 ≤ LL)
    (hN : Nat.clog 2 (c₀ * decisionBudget cIn x) ≤ K₁ * LL)
    (hbase : Nat.clog 2 (PCP.BGHSV04.generalMainConstructQueryBase m (c₀ * decisionBudget cIn x) γ
        (θ ^ i * ρ₀ / (c₀ : ℝ))) ≤ K₂ * (LL + i)) :
    Nat.clog 2 (10 * m * PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension m
          (c₀ * decisionBudget cIn x)) +
        6 * (c * m * Nat.clog 2 (PCP.BGHSV04.generalMainConstructQueryBase m
              (c₀ * decisionBudget cIn x) γ (θ ^ i * ρ₀ / (c₀ : ℝ))) + m +
            Nat.clog 2 (5 * (3 * (c₀ * decisionBudget cIn x) + 19))) +
        Nat.clog 2 (c₀ * decisionBudget cIn x) + 1
      ≤ (6 * (c * m * K₂) + 8 * K₁ + (Nat.clog 2 (10 * m) + 7 * m + 57)) * (LL + i) := by
  set N := c₀ * decisionBudget cIn x with hNdef
  -- the route-dimension term
  have hB : PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension m N ≤ Nat.clog 2 N + m + 8 :=
    blockedRouteDimension_le m N
  have ht1 : Nat.clog 2 (10 * m * PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension m N)
      ≤ Nat.clog 2 (10 * m) + (Nat.clog 2 N + m + 8) := by
    refine le_trans (clog_mul_le_add _ _) (Nat.add_le_add_left ?_ _)
    exact le_trans (clog_base_le_self (le_refl 2) _) hB
  -- the instance-size term
  have ht3 : Nat.clog 2 (5 * (3 * N + 19)) ≤ Nat.clog 2 N + 8 := clog_levelRadicand_le N
  -- the index term, distributed
  have hdist : c * m * (K₂ * (LL + i)) = c * m * K₂ * LL + c * m * K₂ * i := by ring
  have ht2 : c * m * Nat.clog 2 (PCP.BGHSV04.generalMainConstructQueryBase m N γ
        (θ ^ i * ρ₀ / (c₀ : ℝ))) ≤ c * m * K₂ * LL + c * m * K₂ * i := by
    have h := Nat.mul_le_mul_left (c * m) hbase
    omega
  -- the constants are charged to `LL`
  have hconst : Nat.clog 2 (10 * m) + 7 * m + 57
      ≤ (Nat.clog 2 (10 * m) + 7 * m + 57) * LL :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hexpand : (6 * (c * m * K₂) + 8 * K₁ + (Nat.clog 2 (10 * m) + 7 * m + 57)) * (LL + i)
      = 6 * (c * m * K₂ * LL) + 6 * (c * m * K₂ * i) + 8 * (K₁ * LL) + 8 * (K₁ * i)
        + (Nat.clog 2 (10 * m) + 7 * m + 57) * LL
        + (Nat.clog 2 (10 * m) + 7 * m + 57) * i := by ring
  omega

/-! ### Item 2 of the sum: the walk summand

Lemma 2.11's non-logarithmic term, unfolded from the definitions
`PCP.BGHSV05.presentedLevelWalkLength` and `PCP.BGHSV04.walkPowerMultiplier`. -/

/-- **The walk summand at level `i`, from the definitions.**

Writing `u = (1−γ/3)²·(θ^i·ρ₀/c₀)` for the level's density gap, the definitions unfold to

* `goldreichWalkLengthBound (1−u) γ (γu/3) = ⌈2/(γ·u)⌉ + ⌈2/(γ·(γu/3)²)⌉ + 1
   = ⌈2/(γu)⌉ + ⌈18/(γ³u²)⌉ + 1`;
* `walkPowerMultiplier (1−u) = 1 + ⌈log₂⌈2/u⌉⌉`.

The second factor is logarithmic, not exponential (`walkPowerMultiplier` takes a `Nat.clog`), so
it contributes `Lw·i` additively rather than `2^{Lw·i}` multiplicatively.

All of the level-index dependence enters through `1/u ≤ 2^{Lw·i+Rw+1}`, and `γ ≤ 1/4` is used only
to bound `1/(1−γ/3)² < 2`.

The powers of `levels` do not appear in this statement.  They are carried by `Gw` and `Rw`, which
are `Θ(log levels)` because `1/γ` and `c₀/ρ₀` are `Θ(levels)` (`theorem26LevelGamma_eq` and
`one_div_rho_le_two_pow`): `2^{3Gw}` is the `levels³` and `2^{2Rw}` is the `levels²`.  The
exponent is settled at the summation step, `sum_presentedLevelWalkLength_le` below. -/
theorem presentedLevelWalkLength_mul_le {c₀ B₀ Gw Lw Rw i : ℕ} {γ θ ρ₀ : ℝ}
    (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hθ0 : 0 < θ) (hρ₀0 : 0 < ρ₀) (hc₀ : 0 < c₀)
    (hγw : (1 : ℝ) / γ ≤ 2 ^ Gw) (hθw : (1 : ℝ) / θ ≤ 2 ^ Lw)
    (hρw : (c₀ : ℝ) / ρ₀ ≤ 2 ^ Rw) :
    presentedLevelWalkLength c₀ γ (θ ^ i * ρ₀) *
        (PCP.BGHSV04.walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * (θ ^ i * ρ₀ / (c₀ : ℝ))) *
          Nat.clog 2 B₀)
      ≤ spielmanWalkScale * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) *
          ((Lw * i + Rw + 3) * Nat.clog 2 B₀) := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hfac : (11 : ℝ) / 12 ≤ 1 - γ / 3 := by linarith
  have hfac0 : (0 : ℝ) < 1 - γ / 3 := by linarith
  have hfacsq : (3 : ℝ) / 4 ≤ (1 - γ / 3) ^ 2 := by nlinarith
  set u := (1 - γ / 3) ^ 2 * (θ ^ i * ρ₀ / (c₀ : ℝ)) with hudef
  have hu0 : 0 < u := by rw [hudef]; positivity
  -- the level-index dependence, all of it
  have hpow : ((1 : ℝ) / θ) ^ i ≤ (2 : ℝ) ^ (Lw * i) := by
    calc ((1 : ℝ) / θ) ^ i ≤ ((2 : ℝ) ^ Lw) ^ i := pow_le_pow_left₀ (by positivity) hθw i
      _ = (2 : ℝ) ^ (Lw * i) := by rw [← pow_mul]
  have hinvu : (1 : ℝ) / u ≤ 2 ^ (Lw * i + Rw + 1) := by
    have hsplit : (1 : ℝ) / u = (1 / (1 - γ / 3) ^ 2) * (((1 : ℝ) / θ) ^ i * ((c₀ : ℝ) / ρ₀)) := by
      rw [hudef, div_pow, one_pow]
      field_simp
    have h1 : (1 : ℝ) / (1 - γ / 3) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hprod : ((1 : ℝ) / θ) ^ i * ((c₀ : ℝ) / ρ₀) ≤ (2 : ℝ) ^ (Lw * i) * 2 ^ Rw :=
      mul_le_mul hpow hρw (by positivity) (by positivity)
    have hexp : (2 : ℝ) ^ (Lw * i + Rw + 1) = 2 * ((2 : ℝ) ^ (Lw * i) * 2 ^ Rw) := by
      rw [pow_add, pow_add]; ring
    rw [hsplit, hexp]
    exact mul_le_mul h1 hprod (by positivity) (by norm_num)
  -- the two Goldreich ceilings
  have hone : ⌈2 / (γ * u)⌉₊ ≤ 2 ^ (Gw + (Lw * i + Rw + 1) + 1) := by
    refine Nat.ceil_le.mpr ?_
    have heq : (2 : ℝ) / (γ * u) = 2 * ((1 / γ) * (1 / u)) := by field_simp
    have hb : (1 / γ) * (1 / u) ≤ (2 : ℝ) ^ Gw * 2 ^ (Lw * i + Rw + 1) :=
      mul_le_mul hγw hinvu (by positivity) (by positivity)
    push_cast
    rw [heq, pow_add, pow_add]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) Gw,
      pow_pos (by norm_num : (0:ℝ) < 2) (Lw * i + Rw + 1)]
  have htwo : ⌈2 / (γ * (γ * u / 3) ^ 2)⌉₊ ≤ 2 ^ (3 * Gw + 2 * (Lw * i + Rw + 1) + 5) := by
    refine Nat.ceil_le.mpr ?_
    have heq : (2 : ℝ) / (γ * (γ * u / 3) ^ 2) = 18 * ((1 / γ) ^ 3 * (1 / u) ^ 2) := by
      field_simp
      ring
    have hg3 : ((1 : ℝ) / γ) ^ 3 ≤ ((2 : ℝ) ^ Gw) ^ 3 := pow_le_pow_left₀ (by positivity) hγw 3
    have hu2 : ((1 : ℝ) / u) ^ 2 ≤ ((2 : ℝ) ^ (Lw * i + Rw + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinvu 2
    have hb : ((1 : ℝ) / γ) ^ 3 * ((1 : ℝ) / u) ^ 2
        ≤ ((2 : ℝ) ^ Gw) ^ 3 * ((2 : ℝ) ^ (Lw * i + Rw + 1)) ^ 2 :=
      mul_le_mul hg3 hu2 (by positivity) (by positivity)
    have hrw : ((2 : ℝ) ^ Gw) ^ 3 * ((2 : ℝ) ^ (Lw * i + Rw + 1)) ^ 2
        = (2 : ℝ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1)) := by positivity
    push_cast
    rw [heq]
    calc 18 * (((1 : ℝ) / γ) ^ 3 * ((1 : ℝ) / u) ^ 2)
        ≤ 18 * (((2 : ℝ) ^ Gw) ^ 3 * ((2 : ℝ) ^ (Lw * i + Rw + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = 18 * (2 : ℝ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1)) := by rw [hrw]
      _ ≤ (2 : ℝ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1) + 5) := by
          have hsplit : (2 : ℝ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1) + 5)
              = (2 : ℝ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1)) * 32 := by
            rw [pow_add]; norm_num
          rw [hsplit]
          nlinarith
  -- the multiplier is logarithmic
  have hmul : PCP.BGHSV04.walkPowerMultiplier (1 - u) ≤ Lw * i + Rw + 3 := by
    have hceil : ⌈2 / (1 - (1 - u))⌉₊ ≤ 2 ^ (Lw * i + Rw + 2) := by
      have hsub : (1 : ℝ) - (1 - u) = u := by ring
      rw [hsub]
      refine Nat.ceil_le.mpr ?_
      have heq : (2 : ℝ) / u = 2 * (1 / u) := by field_simp
      have hstep : (2 : ℝ) ^ (Lw * i + Rw + 2) = 2 * (2 : ℝ) ^ (Lw * i + Rw + 1) := by
        rw [pow_succ]; ring
      push_cast
      rw [heq, hstep]
      linarith
    rw [PCP.BGHSV04.walkPowerMultiplier]
    have := Nat.clog_le_of_le_pow hceil
    omega
  -- the walk length
  have hgold : PCP.BGHSV04.goldreichWalkLengthBound (1 - u) γ (γ * u / 3)
      ≤ 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) := by
    have hsub : (1 : ℝ) - (1 - u) = u := by ring
    rw [PCP.BGHSV04.goldreichWalkLengthBound, hsub]
    have hE1 : (2 : ℕ) ^ (Gw + (Lw * i + Rw + 1) + 1)
        ≤ 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 7) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hE2 : (2 : ℕ) ^ (3 * Gw + 2 * (Lw * i + Rw + 1) + 5)
        ≤ 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 7) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hE3 : (1 : ℕ) ≤ 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 7) := Nat.one_le_two_pow
    have hgrow : (2 : ℕ) ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9)
        = 4 * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 7) := by ring
    omega
  rw [presentedLevelWalkLength]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hgold) (Nat.mul_le_mul_right _ hmul)

/-- **The walk summand, summed over the chain.**

The crude bound: every term is below the level-`levels` term, so the sum is below `levels` times it.

This is where the `levels^e` exponent is settled, and the crude bound gives `e = 7`:
`2^{3Gw}` contributes `levels³` and `2^{2Rw}` contributes `levels²` (both because `1/γ` and `c₀/ρ₀`
are `Θ(levels)`), the multiplier factor `Lw·levels+Rw+3` contributes one more, and the term count
contributes the last.  The sharp bound is `6` (`Σ_i x^i·i` is dominated by its top term, so the
multiplier factor and the count are not independent), but `theorem26_geometricCore` takes the
exponent as a parameter, so `7` costs nothing beyond a call-site argument.

The remaining `2^{2Lw·levels} = (2^{2Lw})^{levels}` feeds `theorem26_geometricCore` at
`θ' = 2^{−2Lw}` and `p = 1`, whose floor hypothesis `(1/θ')^p ≤ mm` is `2^{2Lw} ≤ mm`, which holds
from `w = 2Lw+4`. -/
theorem sum_presentedLevelWalkLength_le {S B₀ Gw Lw Rw levels : ℕ} {g : ℕ → ℕ}
    (hg : ∀ i, i < levels →
      g i ≤ S * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) *
        ((Lw * i + Rw + 3) * Nat.clog 2 B₀)) :
    ∑ i ∈ Finset.range levels, g i
      ≤ levels * (S * 2 ^ (3 * Gw + 2 * (Lw * levels) + 2 * Rw + 9) *
          ((Lw * levels + Rw + 3) * Nat.clog 2 B₀)) := by
  have hmono : ∀ i ∈ Finset.range levels,
      g i ≤ S * 2 ^ (3 * Gw + 2 * (Lw * levels) + 2 * Rw + 9) *
        ((Lw * levels + Rw + 3) * Nat.clog 2 B₀) := by
    intro i hi
    have hile : i ≤ levels := le_of_lt (Finset.mem_range.mp hi)
    have hLwi : Lw * i ≤ Lw * levels := Nat.mul_le_mul_left _ hile
    have hpow : (2 : ℕ) ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9)
        ≤ 2 ^ (3 * Gw + 2 * (Lw * levels) + 2 * Rw + 9) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    refine le_trans (hg i (Finset.mem_range.mp hi)) ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow)
      (Nat.mul_le_mul_right _ (by omega))
  calc ∑ i ∈ Finset.range levels, g i
      ≤ (Finset.range levels).card •
          (S * 2 ^ (3 * Gw + 2 * (Lw * levels) + 2 * Rw + 9) *
            ((Lw * levels + Rw + 3) * Nat.clog 2 B₀)) :=
        Finset.sum_le_card_nsmul _ _ _ hmono
    _ = levels * (S * 2 ^ (3 * Gw + 2 * (Lw * levels) + 2 * Rw + 9) *
          ((Lw * levels + Rw + 3) * Nat.clog 2 B₀)) := by
        rw [Finset.card_range, smul_eq_mul]

/-- **The split, as a sum inequality.**

Each level is served by one branch or the other, so bounding the summand by the *sum* of the two
branch majorants is valid at every level, and the sum then splits.  Taking the sum rather than the
maximum is what keeps the two families separable — they are absorbed by different estimates and at
different geometric rates, so a maximum would have to be resolved level by level. -/
theorem sum_le_add_of_branch {levels : ℕ} {f P Q : ℕ → ℕ} {B : ℕ → Prop} [DecidablePred B]
    (hMC : ∀ i, i < levels → B i → f i ≤ P i)
    (hterm : ∀ i, i < levels → ¬ B i → f i ≤ Q i) :
    ∑ i ∈ Finset.range levels, f i
      ≤ (∑ i ∈ Finset.range levels, P i) + ∑ i ∈ Finset.range levels, Q i := by
  classical
  have hpt : ∀ i ∈ Finset.range levels, f i ≤ P i + Q i := by
    intro i hi
    have hil := Finset.mem_range.mp hi
    by_cases hb : B i
    · exact le_trans (hMC i hil hb) (Nat.le_add_right _ _)
    · exact le_trans (hterm i hil hb) (Nat.le_add_left _ _)
  calc ∑ i ∈ Finset.range levels, f i ≤ ∑ i ∈ Finset.range levels, (P i + Q i) :=
        Finset.sum_le_sum hpt
    _ = (∑ i ∈ Finset.range levels, P i) + ∑ i ∈ Finset.range levels, Q i :=
        Finset.sum_add_distrib

/-- **The terminal levels' records, summed.**

The same shape as `sum_presentedLevelWalkLength_le`: every summand is below its value at the last
level, so the sum is `levels` times that.  The geometric factor is `2^{2·Lw·i}` here — the terminal's
own query count grows at `2^{Lw}` per level and its record is the square — against the walk term's
`2^{2·Lw·i}`; both are absorbed by `theorem26_geometricCore`, but at different bases, which is why
they are summed separately. -/
theorem sum_terminalRecord_le {cR E Lw levels : ℕ} {g : ℕ → ℕ}
    (hg : ∀ i, i < levels → g i ≤ cR * 2 ^ (2 * (E + Lw * i) + 4)) :
    ∑ i ∈ Finset.range levels, g i ≤ levels * (cR * 2 ^ (2 * (E + Lw * levels) + 4)) := by
  have hmono : ∀ i ∈ Finset.range levels, g i ≤ cR * 2 ^ (2 * (E + Lw * levels) + 4) := by
    intro i hi
    have hile : i ≤ levels := le_of_lt (Finset.mem_range.mp hi)
    have hLwi : Lw * i ≤ Lw * levels := Nat.mul_le_mul_left _ hile
    refine le_trans (hg i (Finset.mem_range.mp hi)) ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc ∑ i ∈ Finset.range levels, g i
      ≤ (Finset.range levels).card • (cR * 2 ^ (2 * (E + Lw * levels) + 4)) :=
        Finset.sum_le_card_nsmul _ _ _ hmono
    _ = levels * (cR * 2 ^ (2 * (E + Lw * levels) + 4)) := by
        rw [Finset.card_range, smul_eq_mul]

/-- **The three families, against the displayed bracket.**

The last real-arithmetic step: the logarithmic aggregate already lands on the bracket, the two
geometric families land on `(1/ε)·log₂log₂T`, and that is one of the bracket's own summands.  The
constants add. -/
theorem three_families_le_bracket {T : ℕ → ℕ} {ε : ℕ → ℝ} {M : ℕ} {x y z : ℝ} {c₁ c₂ c₃ : ℕ}
    (hε0 : 0 < ε M)
    (hx : x ≤ (c₁ : ℝ) *
      (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
        ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
          (theorem25LogLog T M : ℝ)))
    (hy : y ≤ (c₂ : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ))
    (hz : z ≤ (c₃ : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ)) :
    x + y + z ≤ ((c₁ + c₂ + c₃ : ℕ) : ℝ) *
      (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
        ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
          (theorem25LogLog T M : ℝ)) := by
  have hrp1 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrp2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (ε M) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLL : (0 : ℝ) ≤ (theorem25LogLog T M : ℝ) := Nat.cast_nonneg _
  have hεR : (0 : ℝ) < 1 / ε M := by positivity
  have hbracket : (1 / ε M) * (theorem25LogLog T M : ℝ)
      ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ) := by nlinarith [hrp1, hrp2, hLL]
  have hc₂ : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg _
  have hc₃ : (0 : ℝ) ≤ (c₃ : ℝ) := Nat.cast_nonneg _
  have hy' : y ≤ (c₂ : ℝ) *
      (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
        ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
          (theorem25LogLog T M : ℝ)) := by
    refine le_trans hy ?_
    have := mul_le_mul_of_nonneg_left hbracket hc₂
    calc (c₂ : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ)
        = (c₂ : ℝ) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by ring
      _ ≤ _ := this
  have hz' : z ≤ (c₃ : ℝ) *
      (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
        ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
          (theorem25LogLog T M : ℝ)) := by
    refine le_trans hz ?_
    have := mul_le_mul_of_nonneg_left hbracket hc₃
    calc (c₃ : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ)
        = (c₃ : ℝ) * ((1 / ε M) * (theorem25LogLog T M : ℝ)) := by ring
      _ ≤ _ := this
  have hsum : (c₁ : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) +
      (c₂ : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) +
      (c₃ : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ))
      = ((c₁ + c₂ + c₃ : ℕ) : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) := by push_cast; ring
  linarith

/-- **A geometric family in the level count, absorbed into the displayed allowance.**

`theorem26_geometricCore` at `p = 1`, `e = 2`, `θ = 2^{−B}` and `Ce = 64` (`log_sq_le`), with the
`ℕ`-to-`ℝ` cast done once here.  The walk family has the shape `C·levels²·2^{B·levels}` after
`walkTerm_le_geometric`, and so does the crossing regime of the terminal family after
`terminalTerm_le_geometric`; they differ only in `B`, and the `mm`-floor has to cover the larger.
Both ends of the `ε` range are handled by `theorem26_geometricCore` itself: at a constant `ε` the
level count is constant, so its left-hand side is a constant while `(1/ε)·log₂log₂T` grows.

The last terminal level does not have this shape.  `terminalTerm_le_geometric`'s `E₀` would have to
absorb that level's own statement `⌈log₂q₀⌉/mm^{levels−1}`, which by
`theorem26ChainLevels_pow_ge_mul` is `Θ(ε·log₂log₂T/mm)`; this is unbounded at a constant `ε`,
where the level count is constant, so no `E₀ + Eslope·levels` with constant `E₀`, `Eslope` bounds
it.  The resulting `Λ^{2ε/mm}` is not `O((1/ε)·log₂log₂T)` either: at `ε = 1` it is `Λ^{2/mm}`,
polynomial in `Λ`.  So the last terminal level needs a different target, the bracket's
`Λ^ε·log₂log₂T`; that estimate is `exists_terminalLast_le_bracket` below, and
`terminalLevel_ge_crossing_or_last` and `clog_div_pow_le_crossFloor` are the split into the two
regimes. -/
theorem geometricFamily_le {T : ℕ → ℕ} {ε : ℕ → ℝ} (hε : Theorem26EpsilonAdmissible T ε)
    {mm dq₀ B C : ℕ} (hmm : 2 ≤ mm) (hdq₀ : 0 < dq₀) (hfloor : (2 : ℝ) ^ B ≤ (mm : ℝ))
    {g : ℕ → ℕ}
    (hg : ∀ M, g M ≤
      C * (theorem26ChainLevels mm dq₀ 2 ε M * theorem26ChainLevels mm dq₀ 2 ε M) *
        2 ^ (B * theorem26ChainLevels mm dq₀ 2 ε M)) :
    ∃ cA : ℕ, 0 < cA ∧ ∀ᶠ M in Filter.atTop,
      ((g M : ℕ) : ℝ) ≤ (cA : ℝ) * (1 / ε M) * (theorem25LogLog T M : ℝ) := by
  obtain ⟨cA, hcA, hbound⟩ :=
    theorem26_geometricCore T ε hε mm dq₀ 2 1 C 2 64 hmm hdq₀ (fun n => log_sq_le n)
      ((1 : ℝ) / (2 : ℝ) ^ B) (by positivity)
      (by rw [pow_one, one_div_one_div]; exact hfloor)
  refine ⟨cA, hcA, ?_⟩
  filter_upwards [hbound] with M hM
  refine le_trans ?_ hM
  have hcast : ((C * (theorem26ChainLevels mm dq₀ 2 ε M * theorem26ChainLevels mm dq₀ 2 ε M) *
        2 ^ (B * theorem26ChainLevels mm dq₀ 2 ε M) : ℕ) : ℝ)
      = (C : ℝ) * ((theorem26ChainLevels mm dq₀ 2 ε M : ℕ) : ℝ) ^ 2 *
          ((1 : ℝ) / ((1 : ℝ) / (2 : ℝ) ^ B)) ^ (1 * theorem26ChainLevels mm dq₀ 2 ε M) := by
    rw [one_div_one_div, one_mul]
    push_cast
    rw [← pow_mul]
    ring
  calc ((g M : ℕ) : ℝ)
      ≤ ((C * (theorem26ChainLevels mm dq₀ 2 ε M * theorem26ChainLevels mm dq₀ 2 ε M) *
            2 ^ (B * theorem26ChainLevels mm dq₀ 2 ε M) : ℕ) : ℝ) := by
        exact_mod_cast hg M
    _ = _ := hcast

/-! ### The fourth family: the last terminal level, against `Λ^ε·log₂log₂T`

`geometricFamily_le` lands on `(1/ε)·log₂log₂T`, and the last terminal level cannot:
`terminalLevel_ge_crossing_or_last` leaves one terminal level below the crossing, the last one, and
its statement is `Θ(ε·log₂log₂T/mm)` bits (`theorem26ChainLevels_pow_ge_mul`), so its record is
`Λ^{2ε/mm}`, polynomial in `Λ` at a constant `ε`, against a logarithmic target.

The term of the displayed bracket that does take it is `Λ^ε·log₂log₂T`, and the estimate below is
what puts it there.  Nothing here is eventual: the constants are explicit or existential and the
inequality holds at every `M`, which matters because `Theorem26EpsilonAdmissible` says nothing about
`T` growing; `log₂log₂T` may be bounded, and then a threshold argument would prove nothing. -/

/-- **Polynomial beats exponential, with an explicit constant**: `t^J ≤ (J!/(ln2)^J)·2^t`.

The exponential series read at `y = t·ln2` — `Real.sum_le_exp_of_nonneg` — keeping only the `J`-th
term.  This is the one analytic input of the whole absorption. -/
theorem exists_pow_le_two_rpow (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ^ J ≤ C * (2 : ℝ) ^ t := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(J.factorial : ℝ) / (Real.log 2) ^ J, by positivity, ?_⟩
  intro t ht
  set y := Real.log 2 * t with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hJ : (0 : ℝ) < (J.factorial : ℝ) := by positivity
  have hser : y ^ J / (J.factorial : ℝ) ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy0 (J + 1)
    have hmem : y ^ J / (J.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (J + 1), y ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => y ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.self_mem_range_succ J)
    linarith
  have h1 : y ^ J ≤ (J.factorial : ℝ) * Real.exp y := by
    rw [div_le_iff₀ hJ] at hser; linarith
  have hyJ : y ^ J = (Real.log 2) ^ J * t ^ J := by rw [hy]; ring
  have hexp : (2 : ℝ) ^ t = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num), hy]
  rw [hexp, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log 2) ^ J)]
  nlinarith [h1, hyJ]

/-- **A power of the logarithm is linear**, uniformly in the argument: `(log₂s + 1)^J ≤ C·s`. -/
theorem exists_logb_pow_le (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → (Real.logb 2 s + 1) ^ J ≤ C * s := by
  obtain ⟨C, hC, hCle⟩ := exists_pow_le_two_rpow J
  refine ⟨2 * C, by positivity, ?_⟩
  intro s hs
  have hs0 : (0 : ℝ) < s := by linarith
  have ht : 0 ≤ Real.logb 2 s + 1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hs
    linarith
  have h := hCle _ ht
  have hpow : (2 : ℝ) ^ (Real.logb 2 s + 1) = 2 * s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hs0,
      Real.rpow_one]
    ring
  rw [hpow] at h
  linarith

/-- **The three factors of the last level's record, by weighted arithmetic–geometric mean.**

The record is `Λ^{2ε/mm}·u·X` with `u² ≤ Cu·(LL+1)` (the level-`0` slack, damped by `mm`:
`chainSlackSeq_le_of_capBound`) and `X ≤ Cx·(ε·LL + LLL + 2)^K` (the polylogarithmic factors:
`⌈log₂⌉` of the last cap, of the accumulated slack, and the witnesses).  Weighting the three by
`1/4, 1/2, 1/4`,

    Λ^{2ε/mm}·u·X = (Y^{8/mm})^{1/4}·(u²)^{1/2}·(X⁴)^{1/4} ≤ ¼Y^{8/mm} + ½u² + ¼X⁴,   Y = Λ^ε,

and each of the three is `O(Y + LL)`: the first because `8/mm ≤ 1` and `Y ≥ 1`, the second by
hypothesis, the third because `ε·LL ≤ log₂Y + 1` and `LLL ≤ log₂LL + 2`, so `X⁴` is a fixed power of
`log₂(Y+LL) + 1` and `exists_logb_pow_le` makes that linear.

This needs only `8 ≤ mm`; the `c`-dependent part of the `mm`-floor is used at the call site, in the
collapse of `2^{K·levels}` into `mm^{levels}`. -/
theorem exists_geomMean_absorb (mm K Cu Cx : ℕ) (hmm : 8 ≤ mm) :
    ∃ C : ℝ, 0 < C ∧ ∀ Lam LL LLL e u X : ℝ, 1 ≤ Lam → 1 ≤ LL → 1 ≤ LLL → 0 < e → e ≤ 1 →
      LL ≤ Real.logb 2 Lam + 1 → LLL ≤ Real.logb 2 LL + 2 →
      0 ≤ u → u ^ 2 ≤ (Cu : ℝ) * (LL + 1) → 0 ≤ X →
      X ≤ (Cx : ℝ) * (e * LL + LLL + 2) ^ K →
      Lam ^ (2 * e / mm) * u * X ≤ C * (Lam ^ e + LL) := by
  obtain ⟨CJ, hCJ, hCJle⟩ := exists_logb_pow_le (4 * K)
  refine ⟨1 / 4 + (Cu : ℝ) + 1 / 4 * ((Cx : ℝ) ^ 4 * 5 ^ (4 * K) * CJ) + 1, by positivity, ?_⟩
  intro Lam LL LLL e u X hLam hLL hLLL he0 he1 hLLb hLLLb hu0 hu hX0 hX
  have hmmR : (8 : ℝ) ≤ (mm : ℝ) := by exact_mod_cast hmm
  have hmm0 : (0 : ℝ) < (mm : ℝ) := by linarith
  have hLam0 : (0 : ℝ) < Lam := by linarith
  set Y := Lam ^ e with hY
  have hY1 : (1 : ℝ) ≤ Y := Real.one_le_rpow hLam he0.le
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hfac : Lam ^ (2 * e / mm) = Y ^ ((2 : ℝ) / mm) := by
    rw [hY, ← Real.rpow_mul hLam0.le]
    congr 1
    field_simp
  set a := Y ^ ((8 : ℝ) / mm) with ha
  have ha0 : (0 : ℝ) ≤ a := Real.rpow_nonneg hY0 _
  have haY : a ≤ Y := by
    rw [ha]
    calc Y ^ ((8 : ℝ) / (mm : ℝ)) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by rw [div_le_one hmm0]; linarith)
      _ = Y := Real.rpow_one Y
  have haq : a ^ ((1 : ℝ) / 4) = Y ^ ((2 : ℝ) / (mm : ℝ)) := by
    rw [ha, ← Real.rpow_mul hY0]
    congr 1
    field_simp
    ring
  set b := u ^ 2 with hb
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hbq : b ^ ((1 : ℝ) / 2) = u := by
    rw [hb, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]
    norm_num
  set cc := X ^ 4 with hc
  have hc0 : (0 : ℝ) ≤ cc := by positivity
  have hcq : cc ^ ((1 : ℝ) / 4) = X := by
    rw [hc, ← Real.rpow_natCast X 4, ← Real.rpow_mul hX0]
    norm_num
  have hamgm := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 4) (w₂ := 1 / 2) (w₃ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) ha0 hb0 hc0 (by norm_num)
  rw [haq, hbq, hcq] at hamgm
  set s := Y + LL with hs
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hlogs0 : (0 : ℝ) ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) hs1
  have hlogY : Real.logb 2 Y = e * Real.logb 2 Lam := by
    rw [hY, Real.logb, Real.logb, Real.log_rpow hLam0]; ring
  have hlogYs : Real.logb 2 Y ≤ Real.logb 2 s :=
    (Real.logb_le_logb (b := 2) (by norm_num) (by linarith) hs0).mpr (by rw [hs]; linarith)
  have hlogLLs : Real.logb 2 LL ≤ Real.logb 2 s :=
    (Real.logb_le_logb (b := 2) (by norm_num) (by linarith) hs0).mpr (by rw [hs]; linarith)
  have heLL : e * LL ≤ Real.logb 2 Y + 1 := by
    have h1 : e * LL ≤ e * (Real.logb 2 Lam + 1) := mul_le_mul_of_nonneg_left hLLb he0.le
    rw [hlogY]
    nlinarith [h1, he1, he0]
  have hbase : e * LL + LLL + 2 ≤ 5 * (Real.logb 2 s + 1) := by
    linarith [heLL, hLLLb, hlogYs, hlogLLs, hlogs0]
  have hbase0 : (0 : ℝ) ≤ e * LL + LLL + 2 := by positivity
  have hccle : cc ≤ (Cx : ℝ) ^ 4 * 5 ^ (4 * K) * CJ * s := by
    have h1 : cc ≤ ((Cx : ℝ) * (e * LL + LLL + 2) ^ K) ^ 4 := by
      rw [hc]; exact pow_le_pow_left₀ hX0 hX 4
    have h2 : ((Cx : ℝ) * (e * LL + LLL + 2) ^ K) ^ 4
        = (Cx : ℝ) ^ 4 * ((e * LL + LLL + 2) ^ (4 * K)) := by
      rw [mul_pow, ← pow_mul]
      ring_nf
    have h3 : (e * LL + LLL + 2) ^ (4 * K) ≤ (5 * (Real.logb 2 s + 1)) ^ (4 * K) :=
      pow_le_pow_left₀ hbase0 hbase _
    have h4 : (5 * (Real.logb 2 s + 1)) ^ (4 * K)
        = 5 ^ (4 * K) * (Real.logb 2 s + 1) ^ (4 * K) := by rw [mul_pow]
    have h5 : (Real.logb 2 s + 1) ^ (4 * K) ≤ CJ * s := hCJle s hs1
    have hCx0 : (0 : ℝ) ≤ (Cx : ℝ) ^ 4 := by positivity
    calc cc ≤ (Cx : ℝ) ^ 4 * ((e * LL + LLL + 2) ^ (4 * K)) := by rw [← h2]; exact h1
      _ ≤ (Cx : ℝ) ^ 4 * (5 ^ (4 * K) * (Real.logb 2 s + 1) ^ (4 * K)) := by
          rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hCx0
      _ ≤ (Cx : ℝ) ^ 4 * (5 ^ (4 * K) * (CJ * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) hCx0
      _ = (Cx : ℝ) ^ 4 * 5 ^ (4 * K) * CJ * s := by ring
  have hble : b ≤ 2 * (Cu : ℝ) * LL := by
    nlinarith [hu, hLL, Nat.cast_nonneg (α := ℝ) Cu]
  rw [hfac]
  have hLL0 : (0 : ℝ) ≤ LL := by linarith
  calc Y ^ ((2 : ℝ) / (mm : ℝ)) * u * X ≤ 1 / 4 * a + 1 / 2 * b + 1 / 4 * cc := hamgm
    _ ≤ 1 / 4 * Y + 1 / 2 * (2 * (Cu : ℝ) * LL)
          + 1 / 4 * ((Cx : ℝ) ^ 4 * 5 ^ (4 * K) * CJ * s) := by linarith
    _ ≤ (1 / 4 + (Cu : ℝ) + 1 / 4 * ((Cx : ℝ) ^ 4 * 5 ^ (4 * K) * CJ) + 1) * (Y + LL) := by
        rw [hs]
        nlinarith [hY0, hLL0, hCJ, Nat.cast_nonneg (α := ℝ) Cu,
          (by positivity : (0 : ℝ) ≤ (Cx : ℝ) ^ 4 * 5 ^ (4 * K) * CJ)]

/-- **The last terminal level's record, inside the displayed allowance.**

`exists_geomMean_absorb` at the chain's own logarithms, followed by `1/ε ≤ 2·log₂log₂T`
(`Theorem26EpsilonAdmissible.one_div_le`), which turns `(Λ^ε + LL)·(1/ε)` into
`2·(1/ε + Λ^ε)·LL` — the bracket's second summand, but through its `Λ^ε` half rather than its
`1/ε` half.  This is the estimate `geometricFamily_le` could not supply.

The two casting facts it needs are that the file's regularized logarithms are logarithms up to rounding:
`log₂log₂T ≤ log₂(log₂T) + 1` and `log₂log₂log₂T ≤ log₂(log₂log₂T) + 2`, both from
`Real.natLog_le_logb`. -/
theorem exists_terminalLast_le_bracket {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) (mm K Cu Cx C : ℕ) (hmm : 8 ≤ mm) :
    ∃ cA : ℕ, 0 < cA ∧ ∀ (M : ℕ) (g u X : ℝ),
      0 ≤ u → u ^ 2 ≤ (Cu : ℝ) * ((theorem25LogLog T M : ℝ) + 1) →
      0 ≤ X → X ≤ (Cx : ℝ) * (ε M * (theorem25LogLog T M : ℝ)
            + (theorem26LogLogLog T M : ℝ) + 2) ^ K →
      g ≤ (C : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M / mm) * u * X) * (1 / ε M) →
      g ≤ (cA : ℝ) *
        (Real.rpow (theorem25Log T M : ℝ) (2 * ε M) +
          ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
            (theorem25LogLog T M : ℝ)) := by
  obtain ⟨C₀, hC₀, hC₀le⟩ := exists_geomMean_absorb mm K Cu Cx hmm
  refine ⟨⌈2 * (C : ℝ) * C₀⌉₊ + 1, by omega, ?_⟩
  intro M g u X hu0 hu hX0 hX hg
  obtain ⟨he0, he1, -⟩ := hε M
  have hLam1 : (1 : ℝ) ≤ (theorem25Log T M : ℝ) := by
    have : 1 ≤ theorem25Log T M := by rw [theorem25Log]; omega
    exact_mod_cast this
  have hLL1 : (1 : ℝ) ≤ (theorem25LogLog T M : ℝ) := by
    have : 1 ≤ theorem25LogLog T M := by rw [theorem25LogLog]; omega
    exact_mod_cast this
  have hLLL1 : (1 : ℝ) ≤ (theorem26LogLogLog T M : ℝ) := by
    have : 1 ≤ theorem26LogLogLog T M := by rw [theorem26LogLogLog]; omega
    exact_mod_cast this
  have hLLb : (theorem25LogLog T M : ℝ) ≤ Real.logb 2 (theorem25Log T M : ℝ) + 1 := by
    have h := Real.natLog_le_logb (theorem25Log T M) 2
    rw [theorem25LogLog]
    push_cast
    push_cast at h
    linarith
  have hLLLb : (theorem26LogLogLog T M : ℝ)
      ≤ Real.logb 2 (theorem25LogLog T M : ℝ) + 2 := by
    have h := Real.natLog_le_logb (theorem25LogLog T M + 1) 2
    have h2 : Real.logb 2 ((theorem25LogLog T M : ℝ) + 1)
        ≤ Real.logb 2 (2 * (theorem25LogLog T M : ℝ)) :=
      (Real.logb_le_logb (b := 2) (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
    have h3 : Real.logb 2 (2 * (theorem25LogLog T M : ℝ))
        = 1 + Real.logb 2 (theorem25LogLog T M : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by linarith),
        Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    rw [theorem26LogLogLog]
    push_cast
    push_cast at h
    linarith
  have habs := hC₀le (theorem25Log T M : ℝ) (theorem25LogLog T M : ℝ)
    (theorem26LogLogLog T M : ℝ) (ε M) u X hLam1 hLL1 hLLL1 he0 he1.le
    hLLb hLLLb hu0 hu hX0 hX
  have hεinv0 : (0 : ℝ) ≤ 1 / ε M := by positivity
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hrp : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (ε M) :=
    Real.rpow_nonneg (by linarith) _
  have hrp2 : (0 : ℝ) ≤ Real.rpow (theorem25Log T M : ℝ) (2 * ε M) :=
    Real.rpow_nonneg (by linarith) _
  have hstep : g ≤ ((C : ℝ) * C₀) * ((Real.rpow (theorem25Log T M : ℝ) (ε M)
      + (theorem25LogLog T M : ℝ)) * (1 / ε M)) := by
    refine le_trans hg ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hCnn) hεinv0
    calc (C : ℝ) * (Real.rpow (theorem25Log T M : ℝ) (2 * ε M / mm) * u * X) * (1 / ε M)
        ≤ (C : ℝ) * (C₀ * (Real.rpow (theorem25Log T M : ℝ) (ε M)
            + (theorem25LogLog T M : ℝ))) * (1 / ε M) := h
      _ = ((C : ℝ) * C₀) * ((Real.rpow (theorem25Log T M : ℝ) (ε M)
            + (theorem25LogLog T M : ℝ)) * (1 / ε M)) := by ring
  have hmul := mul_le_mul_of_nonneg_left (hε.one_div_le M) hrp
  have hinner : (Real.rpow (theorem25Log T M : ℝ) (ε M) + (theorem25LogLog T M : ℝ)) * (1 / ε M)
      ≤ 2 * (((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M))
          * (theorem25LogLog T M : ℝ)) := by
    nlinarith [hmul, hεinv0, hLL1]
  have hstep3 : g ≤ ((C : ℝ) * C₀) * (2 * (((1 : ℝ) / ε M
      + Real.rpow (theorem25Log T M : ℝ) (ε M)) * (theorem25LogLog T M : ℝ))) :=
    le_trans hstep (mul_le_mul_of_nonneg_left hinner (by positivity))
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / ε M + Real.rpow (theorem25Log T M : ℝ) (ε M)) *
      (theorem25LogLog T M : ℝ) := by positivity
  have hceil : 2 * (C : ℝ) * C₀ ≤ ((⌈2 * (C : ℝ) * C₀⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (2 * (C : ℝ) * C₀)
    push_cast
    linarith
  have hlast := mul_le_mul_of_nonneg_right hceil hnn
  have hcAnn : (0 : ℝ) ≤ ((⌈2 * (C : ℝ) * C₀⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hstep3, hlast, hrp2, hcAnn]


/-- **The terminal sum, in `theorem26_geometricCore`'s shape.**

`chainRand_le_split`'s last summand, given the level-independent part `E₀` and the slope `Eslope` of
its exponent.

This covers the levels at or after the crossing (`clog_div_pow_le_chainCrossBits`), where
`E = chainCrossBits n + T levels + chainStepGap + ⌈log₂cQ⌉ + Rw + Gw` with
`Eslope = 8·Lw + 16 + 2(c+1)(Lw+1)`, and the statement is `O(levels)` bits.  It does not cover the
one terminal level that can sit below the crossing, namely `levels M − 1`
(`terminalLevel_ge_crossing_or_last`): its statement is `⌈log₂q₀⌉/mm^{levels−1}`, which is
`Θ(ε·log₂log₂T/mm)` bits and therefore not of the form `E₀ + Eslope·levels` at any constant `E₀`; at
a constant `ε` the level count is constant while that quantity grows like `log₂log₂T`.

So this lemma is used with `E₀` the crossing regime's constant, and the last level's own record is a
separate summand, absorbed by `Λ^ε·log₂log₂T` (`exists_terminalLast_le_bracket`) rather than by
`(1/ε)·log₂log₂T`; `clog_div_pow_le_crossFloor` is the split, and it keeps the two summands rather
than taking a maximum for that reason.

`e = 2` again: the prefactor is `levels`, and `levels ≤ levels²`. -/
theorem terminalTerm_le_geometric {cR E E₀ Eslope Lw levels : ℕ} (hlev : 1 ≤ levels)
    (hE : E ≤ E₀ + Eslope * levels) :
    levels * (cR * 2 ^ (2 * (E + Lw * levels) + 4))
      ≤ (cR * 2 ^ (2 * E₀ + 4)) * (levels * levels) * 2 ^ ((2 * Eslope + 2 * Lw) * levels) := by
  have hexp : 2 * (E + Lw * levels) + 4
      ≤ (2 * E₀ + 4) + (2 * Eslope + 2 * Lw) * levels := by
    have h : 2 * (E + Lw * levels) + 4
        ≤ 2 * ((E₀ + Eslope * levels) + Lw * levels) + 4 := by omega
    have hring : 2 * ((E₀ + Eslope * levels) + Lw * levels) + 4
        = (2 * E₀ + 4) + (2 * Eslope + 2 * Lw) * levels := by ring
    omega
  have hpow : (2 : ℕ) ^ (2 * (E + Lw * levels) + 4)
      ≤ 2 ^ (2 * E₀ + 4) * 2 ^ ((2 * Eslope + 2 * Lw) * levels) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  have hsq : levels ≤ levels * levels := Nat.le_mul_of_pos_left _ (by omega)
  calc levels * (cR * 2 ^ (2 * (E + Lw * levels) + 4))
      ≤ levels * (cR * (2 ^ (2 * E₀ + 4) * 2 ^ ((2 * Eslope + 2 * Lw) * levels))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    _ ≤ (levels * levels) * (cR * (2 ^ (2 * E₀ + 4) * 2 ^ ((2 * Eslope + 2 * Lw) * levels))) :=
        Nat.mul_le_mul_right _ hsq
    _ = (cR * 2 ^ (2 * E₀ + 4)) * (levels * levels) * 2 ^ ((2 * Eslope + 2 * Lw) * levels) := by
        ring

/-- **The walk sum, in `theorem26_geometricCore`'s shape.**

`chainRand_le_split`'s middle summand at the crude witnesses `Gw = G₀+levels+3`,
`Rw = R₀+levels+2`.  The exponent collects as `(3G₀+2R₀+22) + (2·Lw+5)·levels`, so the `2`-power is a
constant times `(2^{2·Lw+5})^{levels}`, and the remaining factor
`(Lw·levels + Rw + 3) ≤ (Lw+R₀+6)·levels` contributes the second power of `levels`.

`e = 2` and `p = 1`, so the floor this asks of `mm` is `2^{2·Lw+5}` — the smallest of the three the
`mm`-floor carries. -/
theorem walkTerm_le_geometric {S B₀ Lw G₀ R₀ levels : ℕ} (hlev : 1 ≤ levels) :
    levels * (S * 2 ^ (3 * (G₀ + levels + 3) + 2 * (Lw * levels) + 2 * (R₀ + levels + 2) + 9) *
        ((Lw * levels + (R₀ + levels + 2) + 3) * Nat.clog 2 B₀))
      ≤ (S * 2 ^ (3 * G₀ + 2 * R₀ + 22) * ((Lw + R₀ + 6) * Nat.clog 2 B₀)) *
          (levels * levels) * 2 ^ ((2 * Lw + 5) * levels) := by
  have hexp : 3 * (G₀ + levels + 3) + 2 * (Lw * levels) + 2 * (R₀ + levels + 2) + 9
      = (3 * G₀ + 2 * R₀ + 22) + (2 * Lw + 5) * levels := by ring
  have hfac : Lw * levels + (R₀ + levels + 2) + 3 ≤ (Lw + R₀ + 6) * levels := by
    have h1 : R₀ + 5 ≤ (R₀ + 5) * levels := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (Lw + R₀ + 6) * levels = Lw * levels + levels + (R₀ + 5) * levels := by ring
    omega
  rw [hexp, pow_add]
  calc levels * (S * (2 ^ (3 * G₀ + 2 * R₀ + 22) * 2 ^ ((2 * Lw + 5) * levels)) *
        ((Lw * levels + (R₀ + levels + 2) + 3) * Nat.clog 2 B₀))
      ≤ levels * (S * (2 ^ (3 * G₀ + 2 * R₀ + 22) * 2 ^ ((2 * Lw + 5) * levels)) *
          (((Lw + R₀ + 6) * levels) * Nat.clog 2 B₀)) := by
        exact Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfac))
    _ = (S * 2 ^ (3 * G₀ + 2 * R₀ + 22) * ((Lw + R₀ + 6) * Nat.clog 2 B₀)) *
          (levels * levels) * 2 ^ ((2 * Lw + 5) * levels) := by ring

/-! ### Item 3 of the sum: the terminal levels' record

The levels the crossover serves with the constant-query terminal charge
`cR·(decisionBudget cIn x + d + 1)²` rather than the Main Construct's logarithmic-plus-walk.  Both
summands inside the square are already bounded by `2`-powers — the statement size by the chain-size
induction, the query count by `terminalQueryCount`'s own bound — so the square costs `2E+4`. -/

/-- **Item 3: the terminal level's randomness record, in bits.**

`(A + B + 1)² ≤ (2^{E+2})²` when `A, B ≤ 2^E`: three terms below `2^E` sum to below `2^{E+2}`, and
squaring doubles the exponent.  `cR` rides through untouched — it is the loose constant the Hadamard
terminal carries, and it reaches the conclusion only through the existential `cA`. -/
theorem terminalRandRecord_le {cR cIn cQ E x i : ℕ} {θ ρ₀ γ : ℝ}
    (hN : decisionBudget cIn x ≤ 2 ^ E)
    (hq : terminalQueryCount cQ (θ ^ i * ρ₀) γ ≤ 2 ^ E) :
    cR * (decisionBudget cIn x + terminalQueryCount cQ (θ ^ i * ρ₀) γ + 1) ^ 2
      ≤ cR * 2 ^ (2 * E + 4) := by
  have h1 : (1 : ℕ) ≤ 2 ^ E := Nat.one_le_two_pow
  have hsum : decisionBudget cIn x + terminalQueryCount cQ (θ ^ i * ρ₀) γ + 1 ≤ 2 ^ (E + 2) := by
    have hgrow : (2 : ℕ) ^ (E + 2) = 4 * 2 ^ E := by ring
    omega
  have hsq : (decisionBudget cIn x + terminalQueryCount cQ (θ ^ i * ρ₀) γ + 1) ^ 2
      ≤ (2 ^ (E + 2)) ^ 2 := Nat.pow_le_pow_left hsum 2
  have heq : ((2 : ℕ) ^ (E + 2)) ^ 2 = 2 ^ (2 * E + 4) := by
    rw [← pow_mul]
    congr 1
    ring
  exact Nat.mul_le_mul_left _ (by omega)

/-- **A Main-Construct level's record, from a bound on its statement.**

The level's randomness exponent is the three summands of `mainConstructLevelRandBits` plus the
oracle-addressing arm (`mainConstructLevelRandExponent_le`), and this bounds the first two
(logarithmic in the statement size) by `K·(LL+i)` and leaves the third, Lemma 2.11's walk, in the
geometric shape `sum_presentedLevelWalkLength_le` sums.

The `LL + i` rather than `LL` is the growth in the level index: the packaging base carries
`⌈1/δ_i⌉ = (1/θ)^i·⌈1/ρ₀⌉`, so its logarithm grows linearly in `i`.
`theorem26_logAggregate_le_of_index` is the aggregate that absorbs that shape. -/
theorem mainConstructRecord_le_of_size {c c₀ cIn cQ cR B₀ mm K₁ Gw Lw Rw LL : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ}
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M x i : ℕ}
    (hbranch : mainConstructBranch c c₀ cIn mm (levels M) i x (γ M) (θ M) (ρ₀ M))
    (hc₀ : 0 < c₀) (hLL : 1 ≤ LL)
    (hγ0 : 0 < γ M) (hγ4 : γ M ≤ 1 / 4) (hθ0 : 0 < θ M) (hρ₀0 : 0 < ρ₀ M)
    (hγw : ⌈(1 : ℝ) / γ M⌉₊ ≤ 2 ^ Gw)
    (hθw : (1 : ℝ) / θ M ≤ 2 ^ Lw) (hρw : (c₀ : ℝ) / ρ₀ M ≤ 2 ^ Rw)
    (hN : Nat.clog 2 (c₀ * decisionBudget cIn x) ≤ K₁ * LL) :
    rIn M i x ≤
      (6 * (c * mm * (K₁ + Nat.clog 2 mm + Gw + Rw + Lw + 4)) + 8 * K₁ +
          (Nat.clog 2 (10 * mm) + 7 * mm + 57)) * (LL + i) +
        spielmanWalkScale * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) *
          ((Lw * i + Rw + 3) * Nat.clog 2 B₀) := by
  obtain ⟨-, hMC, -⟩ := hrec
  obtain ⟨hr, -, -⟩ := hMC M i x hbranch
  -- the two real-valued forms of the `γ` and `ρ₀` witnesses
  have hγreal : (1 : ℝ) / γ M ≤ 2 ^ Gw := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast hγw
  have hρreal : (1 : ℝ) / (ρ₀ M / (c₀ : ℝ)) ≤ 2 ^ Rw := by
    rw [one_div_div]
    exact hρw
  -- the packaging base, and the logarithmic part
  have hbase := clog_generalMainConstructQueryBase_le (m := mm) (cIn := cIn) (c₀ := c₀)
    (K₁ := K₁) (Gw := Gw) (Lw := Lw) (Rw := Rw) (LL := LL) (i := i) (x := x)
    (γ := γ M) (θ := θ M) (ρ₀ := ρ₀ M) hθ0 hρ₀0 hc₀ hLL hN hγw hθw hρreal
  have hlog := mainConstructLevelRandBits_logPart_le (c := c) (c₀ := c₀) (cIn := cIn) (m := mm)
    (K₁ := K₁) (K₂ := K₁ + Nat.clog 2 mm + Gw + Rw + Lw + 4) (LL := LL) (i := i) (x := x)
    (γ := γ M) (θ := θ M) (ρ₀ := ρ₀ M) hLL hN hbase
  -- the walk
  have hwalk := presentedLevelWalkLength_mul_le (c₀ := c₀) (B₀ := B₀) (Gw := Gw) (Lw := Lw)
    (Rw := Rw) (i := i) (γ := γ M) (θ := θ M) (ρ₀ := ρ₀ M) hγ0 hγ4 hθ0 hρ₀0 hc₀ hγreal hθw hρw
  -- and the exponent's own two summands
  have hexp := mainConstructLevelRandExponent_le B₀ c c₀ cIn mm x (γ M) (θ M ^ i * ρ₀ M)
  have hbits := mainConstructLevelRandBits_le B₀ c c₀ cIn mm x (γ M) (θ M ^ i * ρ₀ M)
  omega

/-- **A terminal level's record, from a bound on its statement.**

The three inputs `terminalRandRecord_le` needs, assembled from the records: the statement size in
bits (`S`, which at and after the crossing is `chainCrossBits` plus the cap induction's slack), the
presented instance's `chainStepGap` over it, and the terminal's own query count — `cQ·⌈1/δ_i⌉·Λ`,
whose three factors are `2^{⌈log₂cQ⌉}`, `2^{Lw·i+Rw}` and `2^{Gw}`.

The exponent has exactly the shape `sum_terminalRecord_le` sums: a level-independent part and
`Lw·i`. -/
theorem terminalRecord_le_of_size {c c₀ cIn cQ cR B₀ mm Lw Gw Rw : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ}
    (hc₀ : 0 < c₀)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M S L x i : ℕ}
    (hbranch : ¬ mainConstructBranch c c₀ cIn mm (levels M) i x (γ M) (θ M) (ρ₀ M))
    (hS : Nat.clog 2 x ≤ S) (hL : Nat.clog 2 x ≤ L)
    (hδ : ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ ≤ 2 ^ (Lw * i + Rw))
    (hΛ : terminalSoundnessFactor (γ M) ≤ 2 ^ Gw) :
    rIn M i x ≤ cR * 2 ^ (2 * ((S + chainStepGap c₀ cIn L + Nat.clog 2 cQ + Rw + Gw) + Lw * i) + 4)
      := by
  obtain ⟨-, -, hterm⟩ := hrec
  obtain ⟨hr, hd⟩ := hterm M i x hbranch
  set E := (S + chainStepGap c₀ cIn L + Nat.clog 2 cQ + Rw + Gw) + Lw * i with hE
  -- the presented instance
  have hN : decisionBudget cIn x ≤ 2 ^ E := by
    have h1 : decisionBudget cIn x ≤ 2 ^ Nat.clog 2 (decisionBudget cIn x) :=
      Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.clog 2 (decisionBudget cIn x) ≤ Nat.clog 2 x + chainStepGap c₀ cIn L := by
      refine le_trans (Nat.clog_mono_right 2 ?_) (clog_presentedInstance_le (c₀ := c₀) hL)
      exact Nat.le_mul_of_pos_left _ hc₀
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the terminal's own query count
  have hQ : terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M) ≤ 2 ^ E := by
    have hcQ : cQ ≤ 2 ^ Nat.clog 2 cQ := Nat.le_pow_clog (by norm_num) _
    calc terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M)
        = cQ * ⌈(1 : ℝ) / (θ M ^ i * ρ₀ M)⌉₊ * terminalSoundnessFactor (γ M) := rfl
      _ ≤ 2 ^ Nat.clog 2 cQ * 2 ^ (Lw * i + Rw) * 2 ^ Gw :=
          Nat.mul_le_mul (Nat.mul_le_mul hcQ hδ) hΛ
      _ = 2 ^ (Nat.clog 2 cQ + (Lw * i + Rw) + Gw) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- and the square
  have hsq : cR * (decisionBudget cIn x + terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M) + 1) ^ 2
      ≤ cR * 2 ^ (2 * E + 4) := terminalRandRecord_le hN hQ
  have hmono : cR * (decisionBudget cIn x + d M i x + 1) ^ 2
      ≤ cR * (decisionBudget cIn x + terminalQueryCount cQ (θ M ^ i * ρ₀ M) (γ M) + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  exact le_trans hr (le_trans hmono hsq)

/-- **The chain's added randomness, split.**

`chainRand_eq_add_sum` at `r₀ = 0`, then `sum_le_add_of_branch` at the two per-level majorants, then
the two geometric sums.  Everything here is `ℕ`: the three summands are exactly the three families
the estimates absorb — `theorem26_logAggregate_le_of_index` on the first, `theorem26_geometricCore`
on the second and third, at their two different bases. -/
theorem chainRand_le_split {cR B₀ : ℕ} {levels : ℕ → ℕ}
    {rIn d : ℕ → ℕ → ℕ → ℕ} {B : ℕ → Prop} [DecidablePred B]
    {M q₀ K E S Lw Gw Rw LL : ℕ}
    (hMC : ∀ i, i < levels M → B i →
      rIn M i (chainQuery (d M) q₀ i) ≤ K * (LL + i) +
        S * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) * ((Lw * i + Rw + 3) * Nat.clog 2 B₀))
    (hterm : ∀ i, i < levels M → ¬ B i →
      rIn M i (chainQuery (d M) q₀ i) ≤ cR * 2 ^ (2 * (E + Lw * i) + 4)) :
    chainRand (rIn M) (d M) q₀ 0 (levels M)
      ≤ (∑ i ∈ Finset.range (levels M), K * (LL + i))
        + levels M * (S * 2 ^ (3 * Gw + 2 * (Lw * levels M) + 2 * Rw + 9) *
            ((Lw * levels M + Rw + 3) * Nat.clog 2 B₀))
        + levels M * (cR * 2 ^ (2 * (E + Lw * levels M) + 4)) := by
  classical
  rw [chainRand_eq_add_sum]
  have hsplit := sum_le_add_of_branch (levels := levels M)
    (f := fun i => rIn M i (chainQuery (d M) q₀ i))
    (P := fun i => K * (LL + i) +
      S * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) * ((Lw * i + Rw + 3) * Nat.clog 2 B₀))
    (Q := fun i => cR * 2 ^ (2 * (E + Lw * i) + 4)) (B := B) hMC hterm
  have hP : ∑ i ∈ Finset.range (levels M),
      (K * (LL + i) +
        S * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) * ((Lw * i + Rw + 3) * Nat.clog 2 B₀))
      = (∑ i ∈ Finset.range (levels M), K * (LL + i)) +
        ∑ i ∈ Finset.range (levels M),
          S * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) * ((Lw * i + Rw + 3) * Nat.clog 2 B₀) :=
    Finset.sum_add_distrib
  have hwalk := sum_presentedLevelWalkLength_le (S := S) (B₀ := B₀) (Gw := Gw) (Lw := Lw)
    (Rw := Rw) (levels := levels M)
    (g := fun i => S * 2 ^ (3 * Gw + 2 * (Lw * i) + 2 * Rw + 9) *
      ((Lw * i + Rw + 3) * Nat.clog 2 B₀)) (fun i _ => le_rfl)
  have hterm' := sum_terminalRecord_le (cR := cR) (E := E) (Lw := Lw) (levels := levels M)
    (g := fun i => cR * 2 ^ (2 * (E + Lw * i) + 4)) (fun i _ => le_rfl)
  omega

/-! ### Why the records alone do not suffice

Items 1–3 and the parameter choice do not by themselves give the randomness clause, and the reason
is not a missing estimate.  `ChainLevelRecords` permits the constant-query terminal to be reached at
a level whose statement is still far too large for its quadratic randomness record, and the Main
Construct's own size hypothesis forces that to happen.

The three lemmas below carry the argument.  The paragraph
`TODO(theorem26-chain-randomness-refuted)` in the docstring of `exists_theorem26_chainRandomness`
gives the counterexample they combine into, and the landing condition `ChainLandingAt` that excludes
it. -/

/-- **The Main Construct only serves statements of size at least `(1/(γ·δ₂/c₀))^{4m}`.**

`mainConstructSizeHypAt` is `N^{1/m} ≥ m^{c·m}/(γ·(δ₂/c₀))^4`.  Raising both sides to the `m`-th
power and dropping the factor `m^{c·m} ≥ 1` gives the displayed bound.

The outer `^m` matters.  `PCP.BGHSV05.not_mainConstructLevelSizeHyp_of_small` records the same fact
with that exponent dropped (`N < 1/(γδ/c₀)^4` suffices to falsify the hypothesis), and in that form
the threshold looks like a mild parameter-only constant.  With the `^m` restored it is
`(1/δ₂)^{4m}`, which along a chain with `δ_i = θ^i·ρ₀` grows by a factor `(1/θ)^{4m}` at every
level, while the statement size only shrinks by an `m`-th root. -/
theorem pow_le_of_mainConstructSizeHypAt {c c₀ cIn m bound : ℕ} {γ δ₂ : ℝ}
    (hm : 0 < m) (hD : 0 < γ * (δ₂ / (c₀ : ℝ)))
    (hhyp : mainConstructSizeHypAt c c₀ cIn m bound γ δ₂) :
    ((1 : ℝ) / (γ * (δ₂ / (c₀ : ℝ)))) ^ (4 * m)
      ≤ ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) := by
  set N : ℝ := ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) with hNdef
  set D : ℝ := γ * (δ₂ / (c₀ : ℝ)) with hDdef
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- `m^{c·m} ≥ 1`, so the threshold is at least `1/D^4`
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ (((c * m : ℕ) : ℝ)) :=
    Real.one_le_rpow hm1 (Nat.cast_nonneg _)
  have hA : (1 : ℝ) / D ^ 4 ≤ N ^ (1 / (m : ℝ)) := by
    refine le_trans ?_ hhyp
    gcongr
    exact hone
  -- raise to the `m`-th power; the left side becomes `(1/D)^{4m}`
  have hpow : ((1 : ℝ) / D ^ 4) ^ m ≤ (N ^ (1 / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity) hA m
  have hcollapse : (N ^ (1 / (m : ℝ))) ^ m = N := by
    rw [← Real.rpow_natCast (N ^ (1 / (m : ℝ))) m, ← Real.rpow_mul hN0,
      one_div_mul_cancel (ne_of_gt hmR), Real.rpow_one]
  have hlhs : ((1 : ℝ) / D) ^ (4 * m) = ((1 : ℝ) / D ^ 4) ^ m := by
    rw [div_pow, div_pow, one_pow, one_pow, pow_mul]
  rw [hlhs]
  rw [hcollapse] at hpow
  exact hpow

/-- **The exact threshold, in the other direction: a statement above `(m^{c·m}/(γ·δ₂/c₀)^4)^m` is
one the Main Construct does serve.**

The converse of `pow_le_of_mainConstructSizeHypAt`, and together with it a characterization:
`mainConstructSizeHypAt` holds iff `N ≥ P` where `P = (m^{c·m}/(γ·(δ₂/c₀))^4)^m`.  Both
directions are one application of `x ↦ x^{1/m}`, and they are proved separately because the first
drops the factor `m^{c·m}` and the second must not.

This is the direction the landing argument needs.  `mainConstructBranch_size_ge` is built from the
first direction, so it gives a lower bound for `log₂ P` (it drops `m^{c·m}` and the index-free
`1/(γ·ρ₀/c₀)^{4m}`).  To conclude "level `j` is served by the Main Construct, so its record is
logarithmic rather than quadratic", which is what the randomness sum needs at every level below the
crossing, the scale has to dominate `log₂ P`.  See the
`TODO(theorem26-chain-randomness-sum)` section below. -/
theorem mainConstructSizeHypAt_of_le {c c₀ cIn m bound : ℕ} {γ δ₂ : ℝ}
    (hm : 0 < m) (hD : 0 < γ * (δ₂ / (c₀ : ℝ)))
    (hN : (Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4) ^ m
        ≤ ((c₀ * decisionBudget cIn bound : ℕ) : ℝ)) :
    mainConstructSizeHypAt c c₀ cIn m bound γ δ₂ := by
  set N : ℝ := ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) with hNdef
  set D : ℝ := γ * (δ₂ / (c₀ : ℝ)) with hDdef
  set Q : ℝ := Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / D ^ 4 with hQdef
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQ0 : 0 ≤ Q := by
    refine div_nonneg (Real.rpow_nonneg (by linarith) _) ?_
    positivity
  have hQm : (0 : ℝ) ≤ Q ^ m := pow_nonneg hQ0 m
  -- take `m`-th roots
  have hmono : (Q ^ m) ^ (1 / (m : ℝ)) ≤ N ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow hQm hN (by positivity)
  have hcollapse : (Q ^ m) ^ (1 / (m : ℝ)) = Q := by
    rw [← Real.rpow_natCast Q m, ← Real.rpow_mul hQ0, mul_one_div,
      div_self (ne_of_gt hmR), Real.rpow_one]
  rw [hcollapse] at hmono
  exact hmono

/-- **The Main Construct's level-`i` threshold, in bits.**

`mainConstructSizeHypAt` at the chain's level-`i` proximity `θ^i·ρ₀` holds exactly when the presented
instance is at least `P_i = (mm^{c·mm}/(γ·θ^i·ρ₀/c₀)^4)^mm` (`pow_le_of_mainConstructSizeHypAt` and
`mainConstructSizeHypAt_of_le`).  Given witnesses `1/θ ≤ 2^Lw`, `1/γ ≤ 2^Gw`, `c₀/ρ₀ ≤ 2^Rw` — the
same exponents the parameter choice already produces — this is an integer upper bound for
`log₂ P_i`, with no logarithm to evaluate. -/
def chainThresholdBits (c mm Lw Gw Rw i : ℕ) : ℕ :=
  mm * (c * mm * Nat.clog 2 mm + 4 * (Gw + Rw + Lw * i))

/-- **The threshold dominates the size hypothesis.**

Above `2^{chainThresholdBits …}` the Main Construct's size hypothesis holds — the direction the
randomness sum needs and the direction `mainConstructBranch_size_ge` does *not* give. -/
theorem mainConstructSizeHypAt_of_chainThresholdBits {c c₀ cIn mm Lw Gw Rw i bound : ℕ}
    {γ θ ρ₀ : ℝ} (hmm : 0 < mm) (hθ0 : 0 < θ) (hγ0 : 0 < γ) (hρ₀0 : 0 < ρ₀) (hc₀ : 0 < c₀)
    (hθw : (1 : ℝ) / θ ≤ 2 ^ Lw) (hγw : (1 : ℝ) / γ ≤ 2 ^ Gw)
    (hρw : (c₀ : ℝ) / ρ₀ ≤ 2 ^ Rw)
    (hsize : ((2 : ℕ) ^ chainThresholdBits c mm Lw Gw Rw i : ℕ)
      ≤ ((c₀ * decisionBudget cIn bound : ℕ) : ℝ)) :
    mainConstructSizeHypAt c c₀ cIn mm bound γ (θ ^ i * ρ₀) := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hD0 : 0 < γ * (θ ^ i * ρ₀ / (c₀ : ℝ)) := by positivity
  refine mainConstructSizeHypAt_of_le hmm hD0 (le_trans ?_ hsize)
  -- `P_i ≤ 2^{τ_i}`, one factor at a time
  have hmmR : (0 : ℝ) < (mm : ℝ) := by exact_mod_cast hmm
  have hmpow : Real.rpow (mm : ℝ) ((c * mm : ℕ) : ℝ) = (mm : ℝ) ^ (c * mm) :=
    Real.rpow_natCast (mm : ℝ) (c * mm)
  have hmclog : (mm : ℝ) ≤ ((2 ^ Nat.clog 2 mm : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) mm
  have hmbound : (mm : ℝ) ^ (c * mm) ≤ ((2 ^ (Nat.clog 2 mm * (c * mm)) : ℕ) : ℝ) := by
    have h := pow_le_pow_left₀ (le_of_lt hmmR) hmclog (c * mm)
    calc (mm : ℝ) ^ (c * mm) ≤ (((2 ^ Nat.clog 2 mm : ℕ) : ℝ)) ^ (c * mm) := h
      _ = ((2 ^ (Nat.clog 2 mm * (c * mm)) : ℕ) : ℝ) := by
          push_cast
          rw [← pow_mul]
  have hinv : (1 : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ)))
      ≤ ((2 ^ (Gw + Rw + Lw * i) : ℕ) : ℝ) := by
    have hθi : (1 : ℝ) / θ ^ i ≤ ((2 ^ (Lw * i) : ℕ) : ℝ) := by
      have h := pow_le_pow_left₀ (by positivity) hθw i
      have hrw : ((1 : ℝ) / θ) ^ i = 1 / θ ^ i := by rw [div_pow, one_pow]
      have h2 : ((2 : ℝ) ^ Lw) ^ i = ((2 ^ (Lw * i) : ℕ) : ℝ) := by
        push_cast
        rw [← pow_mul]
      rw [hrw, h2] at h
      exact h
    have hfac : (1 : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ)))
        = (1 / γ) * ((c₀ : ℝ) / ρ₀) * (1 / θ ^ i) := by
      field_simp
    rw [hfac]
    have h1 : (0 : ℝ) ≤ 1 / γ := by positivity
    have h2 : (0 : ℝ) ≤ (c₀ : ℝ) / ρ₀ := by positivity
    have h3 : (0 : ℝ) ≤ 1 / θ ^ i := by positivity
    have hcast : ((2 ^ (Gw + Rw + Lw * i) : ℕ) : ℝ)
        = ((2 : ℝ) ^ Gw) * ((2 : ℝ) ^ Rw) * ((2 ^ (Lw * i) : ℕ) : ℝ) := by
      push_cast
      rw [pow_add, pow_add]
    rw [hcast]
    have hb1 : (0 : ℝ) ≤ (2 : ℝ) ^ Gw := by positivity
    have hb2 : (0 : ℝ) ≤ (2 : ℝ) ^ Rw := by positivity
    have hstep1 : (1 / γ) * ((c₀ : ℝ) / ρ₀) ≤ ((2 : ℝ) ^ Gw) * ((2 : ℝ) ^ Rw) :=
      mul_le_mul hγw hρw h2 hb1
    exact mul_le_mul hstep1 hθi h3 (by positivity)
  have hquot : Real.rpow (mm : ℝ) ((c * mm : ℕ) : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ))) ^ 4
      ≤ ((2 ^ (Nat.clog 2 mm * (c * mm) + 4 * (Gw + Rw + Lw * i)) : ℕ) : ℝ) := by
    have hdiv : Real.rpow (mm : ℝ) ((c * mm : ℕ) : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ))) ^ 4
        = (mm : ℝ) ^ (c * mm) * ((1 : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ)))) ^ 4 := by
      rw [hmpow, div_pow, one_pow]
      ring
    rw [hdiv]
    have hp4 : ((1 : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ)))) ^ 4
        ≤ ((2 ^ (4 * (Gw + Rw + Lw * i)) : ℕ) : ℝ) := by
      have h := pow_le_pow_left₀ (by positivity) hinv 4
      have hcast : (((2 ^ (Gw + Rw + Lw * i) : ℕ) : ℝ)) ^ 4
          = ((2 ^ (4 * (Gw + Rw + Lw * i)) : ℕ) : ℝ) := by
        push_cast
        rw [← pow_mul, Nat.mul_comm]
      rw [hcast] at h
      exact h
    have hcast2 : ((2 ^ (Nat.clog 2 mm * (c * mm) + 4 * (Gw + Rw + Lw * i)) : ℕ) : ℝ)
        = ((2 ^ (Nat.clog 2 mm * (c * mm)) : ℕ) : ℝ) * ((2 ^ (4 * (Gw + Rw + Lw * i)) : ℕ) : ℝ) := by
      push_cast
      rw [pow_add]
    rw [hcast2]
    refine mul_le_mul hmbound hp4 (pow_nonneg (one_div_nonneg.mpr hD0.le) 4) (Nat.cast_nonneg _)
  -- raise to the `mm`-th power
  have hpow := pow_le_pow_left₀
    (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hD0.le 4)) hquot mm
  refine le_trans hpow (le_of_eq ?_)
  push_cast
  rw [← pow_mul]
  congr 1
  simp only [chainThresholdBits]
  ring

/-- **The threshold transported back to level `0`** — the sequence the chain instantiates the
landing condition at. -/
def chainThresholdScale (c mm Lw Gw Rw i : ℕ) : ℕ := chainThresholdBits c mm Lw Gw Rw i * mm ^ i

/-- **The scale grows by a factor `mm` per level**, the first of the two properties the padding
uses.  The threshold's own growth rate, `(1/θ)^{4·mm}` per level, does not enter. -/
theorem chainThresholdScale_step (c mm Lw Gw Rw i : ℕ) :
    mm * chainThresholdScale c mm Lw Gw Rw i ≤ chainThresholdScale c mm Lw Gw Rw (i + 1) := by
  have hbits : chainThresholdBits c mm Lw Gw Rw i ≤ chainThresholdBits c mm Lw Gw Rw (i + 1) := by
    simp only [chainThresholdBits]
    have hLw : Lw * i ≤ Lw * (i + 1) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [chainThresholdScale]
  calc mm * (chainThresholdBits c mm Lw Gw Rw i * mm ^ i)
      = chainThresholdBits c mm Lw Gw Rw i * mm ^ (i + 1) := by rw [pow_succ]; ring
    _ ≤ chainThresholdBits c mm Lw Gw Rw (i + 1) * mm ^ (i + 1) :=
        Nat.mul_le_mul_right _ hbits

/-- **The scale is unbounded**, the second property: `i ≤ Θ i` already forces it. -/
theorem le_chainThresholdScale {c mm Lw Gw Rw : ℕ} (hmm : 2 ≤ mm) (hc : 0 < c) (i : ℕ) :
    i ≤ chainThresholdScale c mm Lw Gw Rw i := by
  have hclog : 1 ≤ Nat.clog 2 mm := Nat.clog_pos (by norm_num) (by omega)
  have hbits : 1 ≤ chainThresholdBits c mm Lw Gw Rw i := by
    simp only [chainThresholdBits]
    have h : 1 ≤ c * mm * Nat.clog 2 mm := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hinner : 1 ≤ c * mm * Nat.clog 2 mm + 4 * (Gw + Rw + Lw * i) := by omega
    calc 1 = 1 * 1 := (Nat.one_mul 1).symm
      _ ≤ mm * (c * mm * Nat.clog 2 mm + 4 * (Gw + Rw + Lw * i)) :=
          Nat.mul_le_mul (by omega) hinner
  have hpow : i < mm ^ i := by
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    have hle : (2 : ℕ) ^ i ≤ mm ^ i := Nat.pow_le_pow_left hmm i
    omega
  simp only [chainThresholdScale]
  calc i ≤ mm ^ i := le_of_lt hpow
    _ = 1 * mm ^ i := (Nat.one_mul _).symm
    _ ≤ chainThresholdBits c mm Lw Gw Rw i * mm ^ i := Nat.mul_le_mul_right _ hbits

/-- **No terminal level below the crossing.**

The joint strong induction: if every level below `j` is served by the Main Construct then the
statement at `j` is at least `⌈log₂q₀⌉/mm^j` bits, and for `j` below the crossing the landing
condition's first conjunct puts that above the level's own threshold, so
`mainConstructSizeHypAt_of_chainThresholdBits` makes level `j` a Main-Construct level too.

This is the whole use of the landing hypothesis's first conjunct, and the reason the threshold
sequence has to dominate the size hypothesis rather than be dominated by it.

`j + 1 < levels M` is the remaining conjunct of `mainConstructBranch` and is not derivable: the
last level is always the terminal's, by design.  Its statement is the one the level count drives
down to `Λ^{ε/mm}`. -/
theorem mainConstructBranch_of_chainLandingAt {c c₀ cIn cQ cR B₀ mm Lw Gw Rw : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hmm : 0 < mm) (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M q₀ n : ℕ}
    (hθ0 : 0 < θ M) (hγ0 : 0 < γ M) (hρ₀0 : 0 < ρ₀ M)
    (hθw : (1 : ℝ) / θ M ≤ 2 ^ Lw) (hγw : (1 : ℝ) / γ M ≤ 2 ^ Gw)
    (hρw : (c₀ : ℝ) / ρ₀ M ≤ 2 ^ Rw)
    (hland : ∀ j, j < n → chainThresholdScale c mm Lw Gw Rw j ≤ Nat.clog 2 q₀) (hq₀ : 0 < q₀) :
    ∀ j, j < n → j + 1 < levels M →
      mainConstructBranch c c₀ cIn mm (levels M) j (chainQuery (d M) q₀ j) (γ M) (θ M) (ρ₀ M) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hlev
    have hbr : ∀ i, i < j → mainConstructBranch c c₀ cIn mm (levels M) i
        (chainQuery (d M) q₀ i) (γ M) (θ M) (ρ₀ M) :=
      fun i hi => ih i hi (by omega) (by omega)
    have hlow := clog_div_pow_le_clog_chainQuery hc₀ hcIn hrec j hbr
    -- the landing's first conjunct, divided back down to level `j`
    have hτ : chainThresholdBits c mm Lw Gw Rw j ≤ Nat.clog 2 q₀ / mm ^ j := by
      have h := hland j hj
      rw [chainThresholdScale] at h
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos hmm)).mpr h
    have hbits : chainThresholdBits c mm Lw Gw Rw j
        ≤ Nat.clog 2 (chainQuery (d M) q₀ j) := le_trans hτ hlow
    -- positivity of the chain's statement sizes is the records' first clause
    have hqpos : 0 < chainQuery (d M) q₀ j := by
      obtain ⟨hdpos, -, -⟩ := hrec
      cases j with
      | zero => simpa using hq₀
      | succ j => simpa using hdpos M j (chainQuery (d M) q₀ j)
    have hsize : ((2 : ℕ) ^ chainThresholdBits c mm Lw Gw Rw j : ℕ)
        ≤ ((c₀ * decisionBudget cIn (chainQuery (d M) q₀ j) : ℕ) : ℝ) := by
      have hnat : (2 : ℕ) ^ chainThresholdBits c mm Lw Gw Rw j
          ≤ c₀ * decisionBudget cIn (chainQuery (d M) q₀ j) :=
        le_trans (two_pow_le_decisionBudget hcIn hqpos hbits) (Nat.le_mul_of_pos_left _ hc₀)
      exact_mod_cast hnat
    exact ⟨hqpos, hlev,
      mainConstructSizeHypAt_of_chainThresholdBits hmm hθ0 hγ0 hρ₀0 hc₀ hθw hγw hρw hsize⟩

/-- **The crossing statement, in bits.**

`2·chainThresholdBits/mm`, written out: the `mm` the threshold carries cancels exactly, which is the
arithmetic the whole padding exists to produce.  Linear in the level index with slope `8·Lw`, so the
terminal's square is `2^{16·Lw·n}` and `theorem26_geometricCore` absorbs it above `2^{16·Lw} ≤ mm`. -/
def chainCrossBits (c mm Lw Gw Rw n : ℕ) : ℕ :=
  2 * (c * mm * Nat.clog 2 mm + 4 * (Gw + Rw + Lw * n))

theorem two_mul_chainThresholdBits (c mm Lw Gw Rw n : ℕ) :
    2 * chainThresholdBits c mm Lw Gw Rw n = mm * chainCrossBits c mm Lw Gw Rw n := by
  simp only [chainThresholdBits, chainCrossBits]
  ring

/-- **At and after the crossing, the chain's statement sits at the bottom of its window.**

The landing condition's *third* conjunct, `mm·⌈log₂q₀⌉ ≤ 2·Θ n`, transported to level `i ≥ n`.  The
outer `mm` of `chainThresholdScale n = chainThresholdBits n · mm^n` cancels against the `mm` on the
left, which is the whole point of the padding: the crossing statement is `2·chainThresholdBits n/mm`
bits rather than `chainThresholdBits n` bits, and `chainThresholdBits` carries a factor `mm` of its
own.  Without the cancellation the terminal's *square* would be `2^{Θ(mm·Lw·n)}`, which
`not_geometricCollapse_of_retention` rules out at every degree; with it the exponent is `Θ(Lw·n)` and
`theorem26_geometricCore` absorbs it above the floor `2^{16·Lw} ≤ mm`.

Stated with the `mm` on the left rather than as a division so that no `Nat`-division rounding is
carried into the sum. -/
theorem mul_clog_div_pow_le_of_chainLandingAt {c mm Lw Gw Rw : ℕ} (hmm : 2 ≤ mm) {q n i : ℕ}
    (hi : n ≤ i) (hkey : mm * Nat.clog 2 q ≤ 2 * chainThresholdScale c mm Lw Gw Rw n) :
    mm * (Nat.clog 2 q / mm ^ i) ≤ 2 * chainThresholdBits c mm Lw Gw Rw n := by
  have hmpos : 0 < mm ^ n := Nat.pow_pos (by omega)
  have h1 : Nat.clog 2 q / mm ^ i ≤ Nat.clog 2 q / mm ^ n :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hi) hmpos
  have h4 : 2 * chainThresholdScale c mm Lw Gw Rw n / mm ^ n
      = 2 * chainThresholdBits c mm Lw Gw Rw n := by
    simp only [chainThresholdScale]
    rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hmpos]
  calc mm * (Nat.clog 2 q / mm ^ i) ≤ mm * (Nat.clog 2 q / mm ^ n) := Nat.mul_le_mul_left _ h1
    _ ≤ mm * Nat.clog 2 q / mm ^ n := Nat.mul_div_le_mul_div_assoc _ _ _
    _ ≤ 2 * chainThresholdScale c mm Lw Gw Rw n / mm ^ n := Nat.div_le_div_right hkey
    _ = 2 * chainThresholdBits c mm Lw Gw Rw n := h4

/-- **The crossing statement is `chainCrossBits` bits**, at and after the crossing level. -/
theorem clog_div_pow_le_chainCrossBits {c mm Lw Gw Rw : ℕ} (hmm : 2 ≤ mm) {q n i : ℕ} (hi : n ≤ i)
    (hkey : mm * Nat.clog 2 q ≤ 2 * chainThresholdScale c mm Lw Gw Rw n) :
    Nat.clog 2 q / mm ^ i ≤ chainCrossBits c mm Lw Gw Rw n := by
  have h := mul_clog_div_pow_le_of_chainLandingAt hmm hi hkey
  rw [two_mul_chainThresholdBits] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- **Every terminal level is at or after the crossing, unless it is the last level.**

The contrapositive of `mainConstructBranch_of_chainLandingAt`, and the case distinction the whole
terminal estimate turns on.  Below the crossing the Main Construct serves every level whose
successor is still inside the chain, so a terminal level `i < n` can only be `levels M − 1`.

The two regimes are held by different terms of the displayed bracket: at `i ≥ n` the statement is at
the crossing floor `chainCrossBits`, which is `O(levels)` bits and lands on `(1/ε)·log₂log₂T`; at
`i = levels M − 1` it is `⌈log₂q₀⌉/mm^{levels−1}`, which is `Θ(ε·log₂log₂T/mm)` bits and lands on
`Λ^{2ε}`. -/
theorem terminalLevel_ge_crossing_or_last {c c₀ cIn cQ cR B₀ mm Lw Gw Rw : ℕ} {levels : ℕ → ℕ}
    {θ ρ₀ γ : ℕ → ℝ} {rIn d : ℕ → ℕ → ℕ → ℕ} (hmm : 0 < mm) (hc₀ : 0 < c₀) (hcIn : 0 < cIn)
    (hrec : ChainLevelRecords c c₀ cIn cQ cR B₀ mm levels θ ρ₀ γ rIn d) {M q₀ n : ℕ}
    (hθ0 : 0 < θ M) (hγ0 : 0 < γ M) (hρ₀0 : 0 < ρ₀ M)
    (hθw : (1 : ℝ) / θ M ≤ 2 ^ Lw) (hγw : (1 : ℝ) / γ M ≤ 2 ^ Gw)
    (hρw : (c₀ : ℝ) / ρ₀ M ≤ 2 ^ Rw)
    (hland : ∀ j, j < n → chainThresholdScale c mm Lw Gw Rw j ≤ Nat.clog 2 q₀) (hq₀ : 0 < q₀)
    {i : ℕ} (hi : i < levels M)
    (hterm : ¬ mainConstructBranch c c₀ cIn mm (levels M) i (chainQuery (d M) q₀ i)
      (γ M) (θ M) (ρ₀ M)) :
    n ≤ i ∨ i + 1 = levels M := by
  by_contra hcon
  rw [not_or, not_le] at hcon
  obtain ⟨hlt, hne⟩ := hcon
  exact hterm (mainConstructBranch_of_chainLandingAt hmm hc₀ hcIn hrec hθ0 hγ0 hρ₀0 hθw hγw hρw
    hland hq₀ i hlt (by omega))

/-- **The crossing floor, in the one shape both regimes satisfy.**

`chainCrossBits n + ⌈log₂q₀⌉/mm^{levels−1}` bounds the statement at *every* terminal level, by
`clog_div_pow_le_chainCrossBits` in the first regime and trivially in the second.  Keeping the two
summands rather than a maximum is what lets the final estimate absorb them separately — the first
geometrically in the level count, the second into `Λ^ε·log₂log₂T`.

The crossing index is clamped at `levels − 1`, and that is not cosmetic: in the second regime `n` may
be far beyond the chain's end — the landing index is fixed by `q₀`, not by the level count — and
`chainCrossBits` is increasing in it, so an unclamped `n` would be an unbounded summand.  The clamp
is sound because the first regime carries `n ≤ i < levels`. -/
theorem clog_div_pow_le_crossFloor {c mm Lw Gw Rw levels : ℕ} (hmm : 2 ≤ mm) {q n i : ℕ}
    (hi : (n ≤ i ∧ i < levels) ∨ i + 1 = levels)
    (hkey : mm * Nat.clog 2 q ≤ 2 * chainThresholdScale c mm Lw Gw Rw n) :
    Nat.clog 2 q / mm ^ i
      ≤ chainCrossBits c mm Lw Gw Rw (min n (levels - 1)) + Nat.clog 2 q / mm ^ (levels - 1) := by
  rcases hi with ⟨h, hlt⟩ | h
  · have hmin : min n (levels - 1) = n := by omega
    rw [hmin]
    exact le_trans (clog_div_pow_le_chainCrossBits hmm h hkey) (Nat.le_add_right _ _)
  · have hieq : i = levels - 1 := by omega
    rw [hieq]
    exact Nat.le_add_left _ _


/-- **The threshold along the chain: level `i` needs a statement of size `(1/θ)^{4·mm·i}`.**

`pow_le_of_mainConstructSizeHypAt` read at the chain's own proximity `δ_i = θ^i·ρ₀`, with `γ ≤ 1`
and `ρ₀/c₀ ≤ 1` used only to drop the two index-free factors.  Both are true at the parameter choice
of `exists_theorem26_chainParameters`.

So a level served by the Main Construct is a level whose statement is **exponentially large in its
own index**, and the first level at which the Main Construct gives up carries a statement of that
size divided by at most an `mm`-th root. -/
theorem mainConstructBranch_size_ge {c c₀ cIn mm levels i bound : ℕ} {γ θ ρ₀ : ℝ}
    (hmm : 0 < mm) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hθ0 : 0 < θ) (hρ₀0 : 0 < ρ₀) (hc₀ : 0 < c₀)
    (hρ1 : ρ₀ / (c₀ : ℝ) ≤ 1)
    (hb : mainConstructBranch c c₀ cIn mm levels i bound γ θ ρ₀) :
    ((1 : ℝ) / θ) ^ (4 * mm * i) ≤ ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) := by
  obtain ⟨-, -, hhyp⟩ := hb
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hθi : (0 : ℝ) < θ ^ i := by positivity
  have hDeq : γ * (θ ^ i * ρ₀ / (c₀ : ℝ)) = γ * (ρ₀ / (c₀ : ℝ)) * θ ^ i := by ring
  have hD0 : 0 < γ * (θ ^ i * ρ₀ / (c₀ : ℝ)) := by rw [hDeq]; positivity
  -- the level's proximity is below `θ^i`
  have hDle : γ * (θ ^ i * ρ₀ / (c₀ : ℝ)) ≤ θ ^ i := by
    rw [hDeq]
    have hfac : γ * (ρ₀ / (c₀ : ℝ)) ≤ 1 := by nlinarith [div_pos hρ₀0 hc₀R]
    nlinarith
  have hinv : ((1 : ℝ) / θ) ^ i ≤ 1 / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ))) := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le hD0 hDle
  have hstep : ((1 : ℝ) / θ) ^ (4 * mm * i)
      ≤ ((1 : ℝ) / (γ * (θ ^ i * ρ₀ / (c₀ : ℝ)))) ^ (4 * mm) := by
    have hrw : ((1 : ℝ) / θ) ^ (4 * mm * i) = (((1 : ℝ) / θ) ^ i) ^ (4 * mm) := by
      rw [← pow_mul, mul_comm i (4 * mm)]
    rw [hrw]
    exact pow_le_pow_left₀ (by positivity) hinv _
  exact hstep.trans (pow_le_of_mainConstructSizeHypAt hmm hD0 hhyp)

/-- **The geometric collapse that threshold would need is unsatisfiable.**

`theorem26_geometricCore` absorbs a per-level factor `(1/θ)^{p}` only above the floor
`(1/θ)^p ≤ mm`.  `mainConstructBranch_size_ge` makes the relevant `p` at least `4·mm` (and the
terminal's record squares it, so in effect `8·mm`), and at `p ≥ 4·mm` the floor is false for every
`mm ≥ 1` and every retention `θ ≤ 3/4`: `(4/3)^4 = 256/81 > 3`, so `(1/θ)^{4mm} ≥ 3^{mm} > mm`.

`θ ≤ 3/4` is not an extra assumption: `exists_theorem26_chainParameters` picks
`θ = min (3κ/(4c₀)) (1/cQ)` with `κ = PCP.BGHSV04.spielmanRobustFactorLowerBound ≤ 1` and
`c₀ ≥ 1`, so `θ ≤ 3/4` outright.  The estimate would only survive a retention that could be taken
arbitrarily close to `1`, i.e. `κ = 1` and `c₀ = 1` and `cQ = 1`, and `κ = min 1 (distance/4)` is
`1` only for a code of relative distance `4`.

No hypothesis on `mm` is needed: the floor fails at every degree, not merely above the
`mm ≥ 2^{2Lw+4}` the other clauses force.  Raising `mm` to buy the collapse raises the exponent
`4·mm` just as fast. -/
theorem not_geometricCollapse_of_retention {θ : ℝ} {mm p : ℕ} (hθ0 : 0 < θ) (hθ : θ ≤ 3 / 4)
    (hp : 4 * mm ≤ p) : ¬ (((1 : ℝ) / θ) ^ p ≤ (mm : ℝ)) := by
  intro h
  have h43 : (4 : ℝ) / 3 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  have hone : (1 : ℝ) ≤ 1 / θ := by linarith
  have hmono : ((1 : ℝ) / θ) ^ (4 * mm) ≤ ((1 : ℝ) / θ) ^ p := pow_le_pow_right₀ hone hp
  have h1 : ((4 : ℝ) / 3) ^ (4 * mm) ≤ ((1 : ℝ) / θ) ^ (4 * mm) :=
    pow_le_pow_left₀ (by norm_num) h43 _
  have h2 : (3 : ℝ) ^ mm ≤ ((4 : ℝ) / 3) ^ (4 * mm) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) mm
  have h3 : (mm : ℝ) < 3 ^ mm := by
    have hlt : mm < 3 ^ mm := by
      have h2m : mm < 2 ^ mm := Nat.lt_two_pow_self
      have hle : (2 : ℕ) ^ mm ≤ 3 ^ mm := Nat.pow_le_pow_left (by norm_num) mm
      omega
    have := (Nat.cast_lt (α := ℝ)).mpr hlt
    push_cast at this
    exact this
  linarith

/-- **An identity branch preserves the statement, and therefore does not preserve the shrinking.**

`chainQuery` is the recursion `chainQuery d q₀ (i+1) = d i (chainQuery d q₀ i)`, so a branch that
leaves the level's statement untouched (`d i x = x`, which is what composing with a verifier that
reads everything means) freezes `chainQuery` from that level on.

Consequently a third crossover branch for "the Main Construct's size hypothesis has failed but this
is not the last level", composing with a trivial inner verifier so that the level costs no coins,
does not repair the randomness clause: by this lemma the size at level `levels-1` is then the size
at the first fallback `i₀`, the crossing size `≈ ⌈log₂q₀⌉/mm^{i₀}`, which is exactly the quantity
the counterexample makes too large.  Such a branch relocates the charge without reducing it. -/
theorem chainQuery_eq_of_identityRange {d : ℕ → ℕ → ℕ} {q₀ i : ℕ} (t : ℕ)
    (hid : ∀ k, i ≤ k → k < i + t → d k (chainQuery d q₀ k) = chainQuery d q₀ k) :
    chainQuery d q₀ (i + t) = chainQuery d q₀ i := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ih' := ih fun k hk1 hk2 => hid k hk1 (by omega)
      have hstep : i + (t + 1) = i + t + 1 := by omega
      rw [hstep, chainQuery_succ, hid (i + t) (by omega) (by omega), ih']

/-- **The terminal's query count is at least linear in `1/δ`, which budgets any padding.**

`terminalQueryCount cQ δ γ = cQ·⌈1/δ⌉·terminalSoundnessFactor γ`, and `terminalSoundnessFactor ≥ 1`,
so a proximity floor below `1/P` already costs `cQ·P` queries.

So any padding of the level-`0` verifier that loses a factor `P` in `ρ₀` multiplies the terminal's
query count by at least `P`; that count must stay inside `cq/ε`, and `1/ε ≤ 2·log₂log₂T`
(`Theorem26EpsilonAdmissible.one_div_le`), so the whole robustness budget for a padding is
`O(log₂log₂T)`.  Padding by reading extra positions and ignoring them costs `q₀^{f−1}`, polynomial
in `log₂T`, and exceeds it; proof-side repetition with a consistency check costs `2`, and does not.

No hypothesis on `P` is needed: at `P = 0` the hypothesis `δ ≤ 1/P` reads `δ ≤ 0` and contradicts
`0 < δ`. -/
theorem le_terminalQueryCount {cQ P : ℕ} {δ γ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (P : ℝ)) :
    cQ * P ≤ terminalQueryCount cQ δ γ := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exfalso
    rw [Nat.cast_zero, div_zero] at hδ
    linarith
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPle : (P : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    rw [le_div_iff₀ hPR] at hδ
    linarith
  have hceil : P ≤ ⌈(1 : ℝ) / δ⌉₊ := by
    have h := Nat.ceil_le_ceil hPle
    rwa [Nat.ceil_natCast] at h
  have hΛ : 1 ≤ terminalSoundnessFactor γ := terminalSoundnessFactor_pos γ
  calc cQ * P ≤ cQ * ⌈(1 : ℝ) / δ⌉₊ := Nat.mul_le_mul_left _ hceil
    _ ≤ cQ * ⌈(1 : ℝ) / δ⌉₊ * terminalSoundnessFactor γ := Nat.le_mul_of_pos_right _ hΛ
    _ = terminalQueryCount cQ δ γ := rfl

/-! ### The landing argument

Two scope questions settle the shape of the padding before any of the arithmetic.

**Is `f` constructed or merely chosen?**  Merely chosen.  The padding factor enters through the
level-`0` query count `q₀`, which is existentially quantified all the way up (through
`exists_theorem26_basicVerifierData` and `exists_theorem26_chainIngredients_of_base`), and the whole
file is `noncomputable`.  So `f` need only exist for each `M`, independently: the argument is a
least-element principle, not a construction, and nothing has to compute `i₀`.

**Is `f` uniform in `M`?**  No, and it cannot be: the landing position is decided by
`⌈log₂ q₀ M⌉` against a multiplicative grid, and `T` is arbitrary, so no single `f` serves all `M`.
But its range is bounded by `mm`, and that is all the accounting sees: `q₀ M ^ f M ≤ q₀ M ^ mm`,
so the padded query count stays inside the same polylog class with exponent `mm·dq₀`, which
`theorem26_levelSize_le` absorbs (it takes `cq₀` and `dq₀` as parameters and has no eventual
threshold).  A varying `f` with bounded range costs a constant, not a class.

The level count does not become `M`-dependent, because no cutoff at the crossing `i₀` is needed: at
level `i₀` the terminal branch drops the statement size to `terminalQueryCount`, which is
size-independent, so every level after `i₀` runs at a parameter-only size and its record is
`(1/θ)^{Θ(i)}`, geometric at `p = 2` and absorbed by `theorem26_geometricCore`.  So `levels` stays
`theorem26ChainLevels mm (mm·dq₀) 2 ε` and `q₀` is the only thing the padding changes. -/

/-- **The landing argument, at an arbitrary threshold sequence.**

Write `A = ⌈log₂ q₀⌉`.  In log-space the chain's sizes are `f·A / mm^i` and the Main Construct's
threshold is some `τ_i`, so the crossing level is the least `i` with `f·A / mm^i < τ_i`,
equivalently `f·A < Θ i` for `Θ i = τ_i · mm^i`.  The terminal is then charged the square of the
landing value `f·A / mm^{i₀}`, which a priori lies anywhere in a window of ratio `mm`.  This says
some padding factor `f ∈ [1, mm)` puts the landing within a factor `2` of the bottom of that window,
the half `theorem26_geometricCore` absorbs.

The transport needs only `mm · Θ i ≤ Θ (i+1)`, i.e. that `τ` is non-decreasing; the threshold's
growth rate (`(1/θ)^{4·mm}` per level) never enters.  `hstep` is used in exactly two places, and
both only need `Θ` to grow by a factor `mm`: once to place the crossing of the chosen `f` at `n₁+1`
rather than later, and once in the final estimate.  So the transport is a change of index, not an
analysis.

The proof is a two-case least-element argument.  Either `f = 1` already lands low, or it does not; and
if it does not, then `Θ n₁ < mm·A/2`, so the least `f` with `f·A ≥ Θ n₁` is below `mm`, sits one level
later, and overshoots by less than a factor `2` because the step from `f-1` to `f` adds only
`A < Θ n₁`.

Only `2 ≤ mm` is needed, not the `mm ≥ 2^{2Lw+4}` the other clauses force: the landing is available
at every degree, so it puts no demand on the `mm`-floor. -/
theorem exists_landing_of_step {mm A : ℕ} {Θ : ℕ → ℕ} (hmm : 2 ≤ mm) (hA : 0 < A)
    (hstep : ∀ i, mm * Θ i ≤ Θ (i + 1)) (hunb : ∃ n, A < Θ n) :
    ∃ f n : ℕ, 1 ≤ f ∧ f < mm ∧
      (∀ j, j < n → Θ j ≤ f * A) ∧
      f * A < Θ n ∧
      mm * (f * A) ≤ 2 * Θ n := by
  classical
  have hn1spec : A < Θ (Nat.find hunb) := Nat.find_spec hunb
  have hn1min : ∀ j, j < Nat.find hunb → Θ j ≤ A := by
    intro j hj
    have := Nat.find_min hunb hj
    omega
  set n1 := Nat.find hunb with hn1def
  by_cases hcase : mm * (1 * A) ≤ 2 * Θ n1
  · exact ⟨1, n1, le_refl 1, by omega, fun j hj => by have := hn1min j hj; omega, by omega, hcase⟩
  -- `f = 1` lands high, so the threshold sits below `mm·A/2` and a later `f` crosses it
  have hgap : 2 * Θ n1 < mm * A := by
    rw [one_mul] at hcase
    omega
  have hex2 : ∃ f, Θ n1 ≤ f * A := ⟨Θ n1, Nat.le_mul_of_pos_right _ hA⟩
  have hfsspec : Θ n1 ≤ Nat.find hex2 * A := Nat.find_spec hex2
  have hfsmin : ∀ g, g < Nat.find hex2 → ¬ Θ n1 ≤ g * A := fun g hg => Nat.find_min hex2 hg
  set fs := Nat.find hex2 with hfsdef
  have hfs1 : 1 ≤ fs := by
    rcases Nat.eq_zero_or_pos fs with h | h
    · exfalso
      rw [h, zero_mul] at hfsspec
      omega
    · exact h
  obtain ⟨fs', hfs'⟩ : ∃ fs', fs = fs' + 1 := ⟨fs - 1, by omega⟩
  have hprev : ¬ Θ n1 ≤ fs' * A := hfsmin fs' (by omega)
  have hsplit : fs * A = fs' * A + A := by rw [hfs', Nat.succ_mul]
  -- the overshoot is less than a factor `2`, because one step adds only `A`
  have hkey : fs * A < 2 * Θ n1 := by omega
  have hfsmm : fs < mm := by
    by_contra h
    have : mm * A ≤ fs * A := Nat.mul_le_mul_right A (by omega)
    omega
  have hstep1 := hstep n1
  refine ⟨fs, n1 + 1, hfs1, hfsmm, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j n1 with hj' | hj'
    · have h1 := hn1min j hj'
      have h2 : A ≤ fs * A := Nat.le_mul_of_pos_left A (by omega)
      omega
    · have hje : j = n1 := by omega
      rw [hje]
      exact hfsspec
  · have h2 : 2 * Θ n1 ≤ mm * Θ n1 := Nat.mul_le_mul_right _ hmm
    omega
  · calc mm * (fs * A) ≤ mm * (2 * Θ n1) := Nat.mul_le_mul_left _ (le_of_lt hkey)
      _ = 2 * (mm * Θ n1) := by ring
      _ ≤ 2 * Θ (n1 + 1) := Nat.mul_le_mul_left _ hstep1

/-- **The landing argument at a constant threshold.**

`exists_landing_of_step` at `Θ i = T · mm^i`, where `mm · Θ i = Θ (i+1)` holds with equality.  This
is the readable special case; the chain uses the general one, whose `τ_i` is increasing. -/
theorem exists_landing {mm A T : ℕ} (hmm : 2 ≤ mm) (hA : 0 < A) (hT : 0 < T) :
    ∃ f n : ℕ, 1 ≤ f ∧ f < mm ∧
      (∀ j, j < n → T * mm ^ j ≤ f * A) ∧
      f * A < T * mm ^ n ∧
      mm * (f * A) ≤ 2 * (T * mm ^ n) := by
  refine exists_landing_of_step (Θ := fun i => T * mm ^ i) hmm hA (fun i => ?_) ?_
  · have : T * mm ^ (i + 1) = mm * (T * mm ^ i) := by rw [pow_succ]; ring
    omega
  · refine ⟨A, ?_⟩
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : (2 : ℕ) ^ A ≤ mm ^ A := Nat.pow_le_pow_left hmm A
    have h3 : mm ^ A ≤ T * mm ^ A := Nat.le_mul_of_pos_left _ hT
    omega

/-- **Multiplying by a power of two shifts `⌈log₂⌉ by exactly that exponent.**

This is what makes the padding *exact* rather than approximate, and the exactness is what the
landing needs: `exists_landing_of_step` delivers a target `f·A` for `⌈log₂⌉ of the padded query
count, and the padded count has to hit it, not merely bracket it.  Multiplying by `2^j` is available
because proof-side repetition multiplies the query count by an arbitrary `k ≥ 1`. -/
theorem clog_two_pow_mul {j n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (2 ^ j * n) = j + Nat.clog 2 n := by
  refine le_antisymm ?_ ?_
  · refine Nat.clog_le_of_le_pow ?_
    have h : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    calc 2 ^ j * n ≤ 2 ^ j * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_left _ h
      _ = 2 ^ (j + Nat.clog 2 n) := by rw [pow_add]
  · rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
        Nat.pow_pred_clog_lt_self 2 (x := n) h
      have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
      have hkey : 2 ^ (j + Nat.clog 2 n - 1) < 2 ^ j * n := by
        have hsplit : (2 : ℕ) ^ (j + Nat.clog 2 n - 1) = 2 ^ j * 2 ^ (Nat.clog 2 n - 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit]
        exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by norm_num : (0 : ℕ) < 2))
      have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)
        (y := j + Nat.clog 2 n - 1) (x := 2 ^ j * n)).mpr hkey
      omega

/-- **Every positive level-`0` query count has a padded multiple that lands low.**

The padding step, as a statement about natural numbers alone: at every threshold sequence `Θ` that
grows by a factor `mm` per level and is unbounded, there is a `k ≥ 2` with

* `3 ≤ k·q`: enough room for the repeated verifier's decision circuit to fit its budget; see
  `repetition_decisionPresented`, whose `22` gates per code check need a `logFactor` of at least `3`;
* `k·q ≤ 2^{3·mm}·q^{mm}`: the padded count stays inside the `mm`-th power of the original polylog
  class, which is the class `exists_theorem26_chainRandomness`'s `∀ q₀` block asks for; and
* `ChainLandingAt mm Θ (k·q)`: the padded count crosses the threshold at the bottom of its
  factor-`mm` window.

The two hypotheses on `Θ` are exactly what the accounting exposes, which is what lets the chain pad
without knowing the threshold's formula.

**Proof.**  `exists_landing_of_step` at `A = ⌈log₂q⌉ + 2` gives a factor `f ∈ [1, mm)` whose
multiple `f·A` lands low; `k = 2^{f·A − ⌈log₂q⌉}` realizes it, `clog_two_pow_mul` says exactly so,
and `pow_clog_le_mul` (`2^{⌈log₂q⌉} ≤ 2q`) turns the exponent back into the size bound.

The `+2` in `A` does two jobs.  The first is `exists_landing_of_step`'s `0 < A`, which `+1` already
supplies.  The second is `4 ≤ k`: at `+1` the degenerate case `q = 1`, `f = 1` gives `k = 2` and a
padded count of `2`, whose `logFactor` is `2` and whose decision budget is then too tight for the
`22` gates per code check that `PCP.BGHSV05.repPresentation` charges.  Raising `A` by one costs a
factor `2` in the class constant and removes the case.

`k` is a multiplicative padding, which is the only lever that moves the landing: additive padding
of `⌈log₂q₀⌉` moves the level-`i` size by `a/mm^i` and is useless (see the section on branch
re-assignments).  And `k` varies with the statement size, which costs nothing: its effect on the
accounting is bounded by the class above, uniformly. -/
theorem exists_padding_chainLandingAt {mm : ℕ} (hmm : 2 ≤ mm) {Θ : ℕ → ℕ}
    (hstep : ∀ i, mm * Θ i ≤ Θ (i + 1)) (hunb : ∀ i, i ≤ Θ i) {q : ℕ} (hq : 0 < q) :
    ∃ k : ℕ, 2 ≤ k ∧ 3 ≤ k * q ∧ k * q ≤ 2 ^ (3 * mm) * q ^ mm ∧ ChainLandingAt mm Θ (k * q) := by
  classical
  obtain ⟨f, n, hf1, hfmm, hbelow, hlt, hkey⟩ :=
    exists_landing_of_step (Θ := Θ) (A := Nat.clog 2 q + 2) hmm (by omega) hstep
      ⟨Nat.clog 2 q + 3, lt_of_lt_of_le (by omega) (hunb (Nat.clog 2 q + 3))⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  set c := Nat.clog 2 q with hc
  have hclog : Nat.clog 2 (2 ^ (g * c + 2 * g + 2) * q) = (g + 1) * (c + 2) := by
    rw [clog_two_pow_mul hq, ← hc]
    ring
  have hk4 : 4 ≤ (2 : ℕ) ^ (g * c + 2 * g + 2) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (g * c + 2 * g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨2 ^ (g * c + 2 * g + 2), by omega, ?_, ?_, ?_⟩
  · calc 3 ≤ 4 * 1 := by norm_num
      _ ≤ 2 ^ (g * c + 2 * g + 2) * q := Nat.mul_le_mul hk4 hq
  · have h2c : (2 : ℕ) ^ c ≤ 2 * q := pow_clog_le_mul (by norm_num) hq
    have hg : (2 : ℕ) ^ (g * c) ≤ 2 ^ g * q ^ g := by
      calc (2 : ℕ) ^ (g * c) = (2 ^ c) ^ g := by rw [← pow_mul, mul_comm]
        _ ≤ (2 * q) ^ g := Nat.pow_le_pow_left h2c g
        _ = 2 ^ g * q ^ g := by rw [mul_pow]
    have hsplit : (2 : ℕ) ^ (g * c + 2 * g + 2) * q = 2 ^ (g * c) * (2 ^ (2 * g + 2) * q) := by
      ring
    have hstep2 : (2 : ℕ) ^ (g * c) * (2 ^ (2 * g + 2) * q)
        ≤ (2 ^ g * q ^ g) * (2 ^ (2 * g + 2) * q) := Nat.mul_le_mul_right _ hg
    have hcollect : (2 ^ g * q ^ g) * ((2 : ℕ) ^ (2 * g + 2) * q)
        = 2 ^ (3 * g + 2) * q ^ (g + 1) := by ring
    have hpow2 : (2 : ℕ) ^ (3 * g + 2) ≤ 2 ^ (3 * mm) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpowq : q ^ (g + 1) ≤ q ^ mm := Nat.pow_le_pow_right hq (by omega)
    calc (2 : ℕ) ^ (g * c + 2 * g + 2) * q = 2 ^ (g * c) * (2 ^ (2 * g + 2) * q) := hsplit
      _ ≤ (2 ^ g * q ^ g) * (2 ^ (2 * g + 2) * q) := hstep2
      _ = 2 ^ (3 * g + 2) * q ^ (g + 1) := hcollect
      _ ≤ 2 ^ (3 * mm) * q ^ mm := Nat.mul_le_mul hpow2 hpowq
  · refine ⟨n, ?_, ?_, ?_⟩
    · intro j hj
      rw [hclog]
      exact hbelow j hj
    · rw [hclog]
      exact hlt
    · rw [hclog]
      exact hkey

/-- **The chain's parameter choice.**

Every scalar clause of `exists_theorem26_chainRandomness` except the randomness sum, at parameters
chosen in the dependency order described above: `θ` and its `Lw` from `exists_chainRetention`
(before `mm` exists), then `mm` from `exists_terminalQueryCount_le_div` (before the padded exponent
`mm·dq₀` exists), then `levels`, `γ`, `ρ₀`, and the threshold sequence `Θ`.

The level count is taken at the padded exponent `mm·dq₀`, which is the class the `∀ q₀` block
asks for; that is why `exists_terminalQueryCount_le_div` is stated with `mm` bound before `dq₀`.

`Θ` is `chainThresholdScale` at witnesses for `⌈1/γ_M⌉` and `c₀/ρ₀_M`; the two properties exposed
(the factor-`mm` step and unboundedness) hold for any witnesses, which keeps this statement
independent of how sharp they are. -/
theorem exists_theorem26_chainParameterChoice
    (T : ℕ → ℕ) (ε : ℕ → ℝ) (hε : Theorem26EpsilonAdmissible T ε)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (dq₀ : ℕ)
    (c c₀ cQ : ℕ) (hc : 0 < c) (hc₀ : 0 < c₀) (hcQ : 0 < cQ) :
    ∃ (θ ρ₀ : ℕ → ℝ) (levels : ℕ → ℕ) (Θ : ℕ → ℕ → ℕ) (Gw Rw : ℕ → ℕ) (mm cq Lw : ℕ),
      0 < cq ∧ 2 ≤ mm ∧ 2 ^ chainDegreeExponent c Lw ≤ mm ∧
      (∀ M, (1 : ℝ) / θ M ≤ 2 ^ Lw) ∧
      levels = theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε ∧
      Θ = (fun M i => chainThresholdScale c mm Lw (Gw M) (Rw M) i) ∧
      (∀ M, ((⌈(1 : ℝ) / theorem26LevelGamma s (levels M)⌉₊ : ℕ) : ℝ) ≤ 2 ^ Gw M) ∧
      (∀ M, (c₀ : ℝ) / ρ₀ M ≤ 2 ^ Rw M) ∧
      (∃ G₀ R₀ : ℕ, (∀ M, Gw M ≤ G₀ + levels M) ∧ ∀ M, Rw M ≤ R₀ + levels M) ∧
      (∀ M i, mm * Θ M i ≤ Θ M (i + 1)) ∧
      (∀ M i, i ≤ Θ M i) ∧
      (∀ M, 0 < levels M) ∧
      (∀ M, 0 < θ M ∧ θ M ≤ 1) ∧
      (∀ M, 0 < ρ₀ M ∧ ρ₀ M ≤ 1 / 4) ∧
      (∀ M, θ M ≤ mainConstructRetention c₀ (theorem26LevelGamma s (levels M))) ∧
      (∀ M, θ M ≤ 1 / (cQ : ℝ)) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) < 1 / 2) ∧
      (∀ M, ρ₀ M / (c₀ : ℝ) ≤ theorem26LevelGamma s (levels M) / (c : ℝ)) ∧
      (∀ M, ((terminalQueryCount cQ (θ M ^ (levels M - 1) * ρ₀ M)
            (theorem26LevelGamma s (levels M)) : ℕ) : ℝ) ≤ (cq : ℝ) / ε M) := by
  classical
  -- `θ` and its witness, before the degree
  obtain ⟨θ₀, Lw, hθ0, hθ1, hθcQ, hθw, hret⟩ := exists_chainRetention c₀ cQ hc₀ hcQ
  obtain ⟨R₀, hR⟩ := exists_pow_two_ge (2 * (c : ℝ) / ((c₀ : ℝ) * s))
  obtain ⟨G₀, hG⟩ := exists_pow_two_ge (2 / s)
  -- the degree, before the padded exponent
  obtain ⟨mm, hmm2, hfloor, hcqf⟩ :=
    exists_terminalQueryCount_le_div hε hs0 hθ0 hc hc₀ hθw hR hG
  obtain ⟨cq, hcq0, hterm⟩ := hcqf (mm * dq₀ + 1) (by omega)
  -- the level count, at the padded exponent (`+1` keeps it positive at `dq₀ = 0`)
  set levels : ℕ → ℕ := theorem26ChainLevels mm (mm * dq₀ + 1) 2 ε with hlevdef
  set γ : ℕ → ℝ := fun M => theorem26LevelGamma s (levels M) with hγdef
  have hγ0 : ∀ M, 0 < γ M := fun M => (theorem26LevelGamma_spec hs0 hs1 (levels M)).1
  set ρ₀ : ℕ → ℝ := fun M => min (1 / 4 : ℝ) ((c₀ : ℝ) * γ M / (c : ℝ)) with hρdef
  have hρspec : ∀ M, 0 < ρ₀ M ∧ ρ₀ M ≤ 1 / 4 ∧ ρ₀ M / (c₀ : ℝ) < 1 / 2 ∧
      ρ₀ M / (c₀ : ℝ) ≤ γ M / (c : ℝ) := fun M => theorem26Proximity_spec hc hc₀ (γ M) (hγ0 M)
  -- The threshold sequence, at explicit witnesses.  `Gw` and `Rw` are defined by `set`, not chosen:
  -- `exists_pow_two_ge` gives only the one-sided `⌈1/γ_M⌉ ≤ 2^{Gw M}`, and a statement quantified
  -- over such a one-sided witness also covers `Gw M = 2^M`, under which `chainStepSlack` is
  -- unbounded and the randomness sum fails.  These are the values `walkTerm_le_geometric` and
  -- `terminalTerm_le_geometric` are computed at, and the two-sided bound is exported as the `hGRle`
  -- conjunct below.
  set Gw : ℕ → ℕ := fun M => G₀ + levels M + 3 with hGwdef
  set Rw : ℕ → ℕ := fun M => Nat.clog 2 c₀ + R₀ + levels M + 2 with hRwdef
  have hGw : ∀ M, ((⌈(1 : ℝ) / γ M⌉₊ : ℕ) : ℝ) ≤ 2 ^ Gw M := by
    intro M
    have h := ceil_one_div_gamma_le_two_pow (G₀ := G₀) (L := levels M) hs0 hG
    have hR : ((⌈(1 : ℝ) / theorem26LevelGamma s (levels M)⌉₊ : ℕ) : ℝ)
        ≤ ((2 ^ (G₀ + levels M + 3) : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈(1 : ℝ) /
          theorem26LevelGamma s (levels M)⌉₊ ≤ 2 ^ (G₀ + levels M + 3))
    have hcast : ((2 ^ (G₀ + levels M + 3) : ℕ) : ℝ) = (2 : ℝ) ^ (G₀ + levels M + 3) := by
      push_cast; ring
    rw [hGwdef, hγdef]
    rw [hcast] at hR
    exact hR
  have hRw : ∀ M, (c₀ : ℝ) / ρ₀ M ≤ 2 ^ Rw M := by
    intro M
    have h := one_div_rho_le_two_pow (c := c) (c₀ := c₀) (R₀ := R₀) (L := levels M) hs0 hc hc₀ hR
    have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
    have hc₀pow : (c₀ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 c₀ := by
      have hp : (c₀ : ℕ) ≤ 2 ^ Nat.clog 2 c₀ := Nat.le_pow_clog (by norm_num) _
      have hpR : ((c₀ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 c₀ : ℕ) : ℝ) := by exact_mod_cast hp
      have hcast : ((2 ^ Nat.clog 2 c₀ : ℕ) : ℝ) = (2 : ℝ) ^ Nat.clog 2 c₀ := by push_cast; ring
      rw [hcast] at hpR
      exact hpR
    have hρpos : 0 < ρ₀ M := (hρspec M).1
    have hsplit : (c₀ : ℝ) / ρ₀ M = (c₀ : ℝ) * ((1 : ℝ) / ρ₀ M) := by field_simp
    have hprod : (c₀ : ℝ) * ((1 : ℝ) / ρ₀ M)
        ≤ (2 : ℝ) ^ Nat.clog 2 c₀ * (2 : ℝ) ^ (R₀ + levels M + 2) := by
      refine mul_le_mul hc₀pow ?_ (by positivity) (by positivity)
      rw [hρdef, hγdef]
      exact h
    have hpow : (2 : ℝ) ^ Nat.clog 2 c₀ * (2 : ℝ) ^ (R₀ + levels M + 2)
        = (2 : ℝ) ^ (Nat.clog 2 c₀ + R₀ + levels M + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hRwdef, hsplit]
    rw [hpow] at hprod
    exact hprod
  refine ⟨fun _ => θ₀, ρ₀, levels, fun M i => chainThresholdScale c mm Lw (Gw M) (Rw M) i,
    Gw, Rw, mm, cq, Lw, hcq0, hmm2, hfloor, fun _ => hθw, rfl, rfl, hGw, hRw,
    ⟨G₀ + 3, Nat.clog 2 c₀ + R₀ + 2, fun M => by simp only [hGwdef]; omega,
      fun M => by simp only [hRwdef]; omega⟩,
    fun M i => chainThresholdScale_step c mm Lw (Gw M) (Rw M) i,
    fun M i => le_chainThresholdScale hmm2 hc i,
    fun M => theorem26ChainLevels_pos (by omega) ε M,
    fun _ => ⟨hθ0, hθ1⟩, fun M => ⟨(hρspec M).1, by have := (hρspec M).2.1; linarith⟩,
    fun M => hret (γ M) (hγ0 M).le (theorem26LevelGamma_le_quarter hs1 (levels M)),
    fun _ => hθcQ, fun M => (hρspec M).2.2.1, fun M => (hρspec M).2.2.2, ?_⟩
  intro M
  exact hterm M

/-! ### TODO(theorem26-chain-randomness-sum): the arithmetic of the randomness sum

The ingredients, in dependency order:

* the per-level majorants `mainConstructRecord_le_of_size`, `terminalRecord_le_of_size`;
* the split and the two geometric sums `chainRand_le_split`, `sum_le_add_of_branch`,
  `sum_presentedLevelWalkLength_le`, `sum_terminalRecord_le`;
* the size control under the descending cap: `chainSlackSeq`, `clog_chainQuery_le_of_capSeq`,
  `clog_chainQuery_le_of_records_capSeq`, `chainSlackSeq_le`; the lower induction
  `clog_div_pow_le_clog_chainQuery`; `mainConstructBranch_of_chainLandingAt`; and the crossing
  statement `clog_div_pow_le_chainCrossBits`.

**The logarithmic aggregate needs a growing constant.**  `theorem26_logAggregate_le_of_index`
bounds `∑_{i<levels} f i` when `f i ≤ K·(LL+i)` for a fixed `K`, and its conclusion carries
`2·K²`.  The chain's `K` is not fixed: by `mainConstructRecord_le_of_size` it is
`6·(c·mm·(K₁+⌈log₂mm⌉+Gw+Rw+Lw+4)) + 8·K₁ + (⌈log₂(10mm)⌉+7·mm+57)`, and `Gw`, `Rw` are the
witnesses for `⌈1/γ_M⌉` and `c₀/ρ₀_M`, both of which move with `levels M`, hence with `M`.  So that
conclusion's `2·K²` is `M`-dependent and cannot feed the fixed `cA` the clause promises.  The
numbers show the estimate still holds:

* with the crude witnesses `Gw ≈ G₀+levels+3`, `Rw ≈ R₀+levels+2`
  (`ceil_one_div_gamma_le_two_pow`, `one_div_rho_le_two_pow`) the per-level constant is
  `K_M ≈ 12·c·mm·levels`, so the family sums to `≈ 12·c·mm·(levels²·LL + levels³)`;
* at `ε = LLL/(2·LL)`: `levels ≈ LLL/log₂mm`, so the sum is `≈ 12c·mm·LLL²·LL/log₂²mm` against an
  allowance of `Θ(LL²/LLL)`, a ratio of `LLL³/LL → 0`;
* at a constant `ε`: `levels = O(1)`, so `K_M = O(1)` and the sum is `O(LL)` against `(1/ε)·LL`.

So the aggregate used is the same estimate with the constant allowed to grow with the level count:
from `f i ≤ K·(LL+i)` and `K ≤ K₀·(levels+1)`,

    ∑_{i<levels} f i ≤ K₀·(levels+1)·(levels·LL + levels²),

and the three facts that absorb it are `levels ≤ K₀/ε` (`theorem26ChainLevels_le`),
`levels² ≤ K₀/ε` and `levels³ ≤ K₀·LL/ε`.  All three are pointwise, not eventual, and they are
the `log_sq_le` / `log_cube_le` family read at `u = ⌈dq₀/ε⌉`: `levels = ⌈log_mm u⌉ + 2`, and
`(log₂u)² ≤ 64·u`, `(log₂u)³ ≤ 64·u` are exactly those lemmas.  This is
`theorem26_logAggregate_le_of_growing`.

**The two `theorem26_geometricCore` applications** differ only in their base:

* the walk family.  `chainRand_le_split`'s middle summand is
  `levels·(S·2^{3Gw+2·Lw·levels+2Rw+9}·((Lw·levels+Rw+3)·⌈log₂B₀⌉))`.  With the crude witnesses
  `Gw = G₀+levels+3`, `Rw = R₀+levels+2` the `2`-power is `C₁·(2^{2·Lw+5})^{levels}` and the rest is
  `≤ C₂·levels²`, so the shape is `C·levels²·(1/θ')^{1·levels}` at `1/θ' = 2^{2·Lw+5}`, `e = 2`,
  `p = 1`, `Ce = 64` (`log_sq_le`).  Floor: `2^{2·Lw+5} ≤ mm`;
* the terminal family at and after the crossing.  The third summand is
  `levels·(cR·2^{2·(E+Lw·levels)+4})` with
  `E = chainCrossBits n + T levels + chainStepGap + ⌈log₂cQ⌉ + Rw + Gw`.  Collecting the parts linear
  in `levels` (`8·Lw·levels` from `chainCrossBits`, `16·levels` from its `8(Gw+Rw)`, and
  `(c+1)(Lw+1)·levels` from `chainSlackSeq_le`), the base is `2^{16·Lw+32+2(c+1)(Lw+1)}` and the
  prefactor is `C·levels`, so `e = 2` serves here too (`levels ≤ levels²` at `levels ≥ 1`).  Floor:
  `2^{16·Lw+32+2(c+1)(Lw+1)} ≤ mm`, which the descending-cap section's
  `log₂mm ≥ 4(c+1)(Lw+1) + 32(Lw+2) + 64` covers.  The last terminal level is handled separately,
  by `exists_terminalLast_le_bracket`.

`theorem26_geometricCore` handles both ends of the `ε` range by itself (at a constant `ε` its left
side is a constant and its right side grows), so these two need no separate check.

The shapes above are stated at the crude witnesses, so that the top-level parameter choice, where
`Gw`, `Rw`, `Dw` and `K₁` are fixed, can be made without revisiting them. -/

/-! ### Re-assigning branches does not help

This section records a closure statement about every modification of the chain that only changes
which branch serves which level.  `chainQuery_eq_of_identityRange` is one corollary.

A level's branch can do exactly one of three things to the statement size:

* **Main Construct**: divides `⌈log₂⌉` by `mm` (`clog_mainConstructLevelQueryRoot_le`), but only
  where its size hypothesis holds, and `mainConstructBranch_size_ge` says that is only where the size
  is at least `(1/θ)^{4·mm·i}`;
* **constant-query terminal**: drops the size to the parameter-only `terminalQueryCount`, but
  charges `cR·(decisionBudget cIn x + d + 1)²`, the square of its input;
* **identity**: free, and by `chainQuery_eq_of_identityRange` changes nothing.

So the size is non-increasing, and the first level at which it goes below the Main Construct's
threshold must be a terminal level, whose charge is the square of the crossing size.  That charge
is invariant under every re-assignment of branches, because it is fixed by where the Main
Construct stops, and the Main Construct stops where its own size hypothesis fails.  Moving the
terminal later (identity branch), earlier, or splitting it across levels all pay the same square.
A modification changes the charge only if it changes where the Main Construct's size hypothesis
fails (i.e. `γ`, `δ_i`, `mm`, or `c₀`), or the level-`0` statement size `q₀` the recursion starts
from.

What the crossing size is, and hence the only lever that exists: writing
`y_i = ⌈log₂(size at level i)⌉`, the Main Construct held at `i₀-1` and failed at `i₀`, so

    4·log₂(1/θ)·(i₀-1)  ≲  y_{i₀}  ≲  4·mm·log₂(1/θ)·i₀,

an interval a factor `mm` wide.  Squared, the bottom is `(1/θ)^{8·i₀}`, which
`theorem26_geometricCore` absorbs at `p = 8` as soon as `mm ≥ (1/θ)^8`.  The top is
`(1/θ)^{8·mm·i₀}`, which `not_geometricCollapse_of_retention` rules out.  And the position inside the
interval is `⌈log₂q₀⌉/mm^{i₀}`, decided by `log₂log₂T` alone.

So the landing has to be controlled, and the only lever on it is `q₀`.  Additive padding of
`⌈log₂q₀⌉` (multiplying the statement size by a constant) moves `y_{i₀}` by `a/mm^{i₀}` and is
useless.  Multiplicative padding, `q₀ ↦ q₀^f`, moves `y_{i₀}` by the factor `f`, and `f` sweeping
`[1, mm)` sweeps the whole interval, so some `f = f(M)` lands `y_{i₀}` at the bottom.  That is cheap
in the accounting: it raises the level-`0` polylog exponent from `dq₀` to `mm·dq₀`, which
`theorem26_levelSize_le` absorbs and which costs `theorem26ChainLevels` one extra level.

**Padding costs robustness, and there is a hard budget on how much.**  By `le_terminalQueryCount`,
`terminalQueryCount cQ δ γ = cQ·⌈1/δ⌉·terminalSoundnessFactor γ` is linear in `1/δ`, so a padding
that divides the proximity floor by `P` multiplies the terminal's query count by at least `P`.  That
count has to stay inside `cq/ε`, and `1/ε ≤ 2·log₂log₂T` (`Theorem26EpsilonAdmissible.one_div_le`),
so a padding of the level-`0` verifier may lose at most `O(log₂log₂T)` in `ρ₀`.  The two natural
ways to pad behave differently:

* **Reading extra oracle positions and ignoring them** is far over budget.  Robust soundness is a
  statement about the fraction of the local view that must change.  Padding a `q`-query verifier to
  `q^f` queries leaves the number of positions that must change at `ρ·q` while the view length
  becomes `q^f`, so `ρ₀ ↦ ρ₀·q^{1−f}`, a loss of `q₀^{f−1} = Λ^{Ω(1)}`, polynomial in `Λ = log₂T`
  against a budget of `O(log₂ Λ)`.
* **Repetition-coding the proof and reading all copies with a consistency check** loses a factor
  `2`, inside the budget.  The padded verifier's accepting set is the repetition code of the
  original's, so both the number of positions that must change and the view length scale by `k` and
  the relative distance is preserved exactly on views whose blocks are constant.  On a general
  view, plurality-decode each block: if the decoded word is `ρ`-far then for every accepting `a` and
  every coordinate where `a` differs from the plurality, that block is at least half-far, giving
  `≥ ρ/2` overall.  This is `PCP.BGHSV04.ProofRepetition.distanceToCode_repCode_le`, for an
  arbitrary accepting set.  The constant `2` does not depend on the alphabet: `c(a) ≤ c(σ)` and
  `c(a) + c(σ) ≤ k` already give `2·c(a) ≤ k` (`PCP.BGHSV04.ProofRepetition.blockCount_two_mul_le`).

The statement-side repetition `PCP.BGHSV05.exists_repetition_budgetVerifier` carries `ρ` through
unchanged (`PCP.BGHSV05.dvd_decisionBudget`: repetition onto a length that is a multiple of the
word length is exactly distance-preserving), but it leaves `queryCount` fixed, so it is not the
padding needed here.  The proof-side repetition (`PCP.BGHSV04.Transform.ProofRepetition`)
multiplies the query count, and is a generic transformation of any robust PCPP, so it composes with
whatever verifier `exists_theorem26_basicVerifierData` delivers.

The landing argument itself is `exists_landing_of_step` above, with `exists_landing` the readable
constant-threshold case: `f` is chosen, not constructed (it enters through the existentially
quantified `q₀`); `f` varies with `M` but with range bounded by `mm`, so neither the polylog class
nor the level count becomes `M`-dependent; and the transport needs only that the threshold is
non-decreasing. -/

end

end PCP.BGHSV05
