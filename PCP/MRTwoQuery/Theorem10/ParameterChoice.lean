import PCP.MRTwoQuery.Theorem10.HighRegime

/-!
# Choosing `δ` and `η` for a target error `ε` (Corollary 16 of Moshkovitz–Raz)

`PCP.MRTwoQuery.Theorem10.HighRegime` composes a low-error PCP family
`T7 : Theorem7LowErrorPCPFamily η` and an LDRC (locally decode/reject code) error schedule `δ`
with a Theorem 14 construction `T14 : Theorem14BipartiteLDRCConstruction`, giving the error
schedule `theorem10hrEps`. This file chooses `δ` and `η` as explicit functions of a target error
`ε` and `T14` alone, not of `T7`, so that `η` can be fixed before `theorem7_main η` is applied:

* `theorem10hrChoiceDelta T14 ε n := ε n / (2 * T14.soundnessConstant + 1)`. With `δ`
  comparable to `ε` (rather than Theorem 14's polylog floor, which for a constant `ε` would make
  the composed size polylogarithmic in `n` instead of polynomial in `1/ε`), the soundness term
  satisfies `T14.soundnessConstant * δ n ≤ ε n / 2` for every `n`.
* `theorem10hrChoiceEta T14 ε n := ε n / (2 * envelope n + 1)`, with `envelope` the list-size
  bound `theorem10hrListMaxEnvelope` at this `δ`, so that the list-size term satisfies
  `envelope n * η n ≤ ε n / 2` for every `n`.

For a target `ε` with `c / (log n)^β ≤ ε n` eventually, where `0 < β < T14.α`, the file proves:

1. `theorem10hrChoiceDelta_soundnessTerm_le_half`: the soundness-term bound above.
2. `theorem10hrChoiceDelta_admissible`: `δ n` is eventually at least Theorem 14's polylog error
   floor at the composed LDRC size.
3. `theorem10hrChoiceKLDRC_le_tupleScale_eventual`: the composed LDRC arity
   `queryCount n * answerBits n` is `O(log log n)`, hence eventually below Theorem 14's arity
   threshold `Θ((log n)^α)`, by `isLittleO_log_rpow_atTop`.

Together these give `theorem10hrChoiceCompositionHypotheses`, an instance of
`Theorem10HighRegimeCompositionHypotheses`, and `theorem10hrChoice_eps_le_of_polylog_floor`:
`theorem10hrEps n ≤ ε n` for all `n` beyond the composition threshold.
-/

namespace PCP.MRTwoQuery
section

open DHK Section15QueryAlignment Filter

noncomputable section

/-!
## Monotonicity of `logInputSize`, `theorem14TupleScale` and `theorem14ErrorLowerBound`
-/

/-- `PCP.logInputSize` is monotone in its `ℕ` argument. -/
theorem theorem10hrChoiceLogInputSize_mono {n N : ℕ} (h : n ≤ N) :
    PCP.logInputSize n ≤ PCP.logInputSize N := by
  unfold PCP.logInputSize
  have h1 : (((Nat.max n 2 : ℕ) : ℝ)) ≤ (((Nat.max N 2 : ℕ) : ℝ)) := by
    exact_mod_cast max_le_max h le_rfl
  have h2 : (0 : ℝ) < (((Nat.max n 2 : ℕ) : ℝ)) := by
    have : (0 : ℕ) < Nat.max n 2 := lt_of_lt_of_le (by norm_num) (le_max_right n 2)
    exact_mod_cast this
  exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))).mpr (Real.log_le_log h2 h1)

/-- `theorem14TupleScale` is positive. -/
theorem theorem10hrChoiceTupleScale_pos (α : ℝ) (n : ℕ) : 0 < theorem14TupleScale α n := by
  unfold theorem14TupleScale
  apply Real.rpow_pos_of_pos
  unfold PCP.logInputSize
  have h1 : (0 : ℝ) < Real.log (((Nat.max n 2 : ℕ) : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right n 2
    linarith
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos h1 h2

/-- `theorem14TupleScale` is monotone in its `ℕ` argument, for nonnegative exponent `α`. -/
theorem theorem10hrChoiceTupleScale_mono {α : ℝ} (hα : 0 ≤ α) {n N : ℕ} (h : n ≤ N) :
    theorem14TupleScale α n ≤ theorem14TupleScale α N := by
  unfold theorem14TupleScale
  have hlog : (0 : ℝ) ≤ PCP.logInputSize n := by
    unfold PCP.logInputSize
    have h1 : (0 : ℝ) ≤ Real.log (((Nat.max n 2 : ℕ) : ℝ)) :=
      Real.log_nonneg (by
        have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right n 2
        linarith)
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg h1 h2.le
  exact Real.rpow_le_rpow hlog (theorem10hrChoiceLogInputSize_mono h) hα

/-- `theorem14ErrorLowerBound` is antitone in its `ℕ` argument, for nonnegative exponent `α`. -/
theorem theorem10hrChoiceErrorLowerBound_anti {α : ℝ} (hα : 0 ≤ α) {n N : ℕ} (h : n ≤ N) :
    theorem14ErrorLowerBound α N ≤ theorem14ErrorLowerBound α n := by
  unfold theorem14ErrorLowerBound
  exact one_div_le_one_div_of_le (theorem10hrChoiceTupleScale_pos α n)
    (theorem10hrChoiceTupleScale_mono hα h)

end

/-!
## A multiple of Theorem 14's error floor is eventually below a weaker polylog floor

For every real `A` and every `β < T14.α`, `A * theorem14ErrorLowerBound T14.α n ≤ c / (log n)^β`
eventually. With `A := 1` this gives the admissibility of `δ` below.
-/

variable (T14 : Theorem14BipartiteLDRCConstruction)

noncomputable section

/-- `(Real.log n) ^ (T14.α - β)` tends to `+∞` along `n : ℕ` whenever `β < T14.α`. -/
theorem theorem10hrChoiceLogPow_tendsto_atTop {β : ℝ} (hβ_small : β < T14.α) :
    Tendsto (fun n : ℕ => Real.log n ^ (T14.α - β)) atTop atTop :=
  (tendsto_rpow_atTop (by linarith)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Eventually, `Real.log n` clears any fixed threshold `K` when raised to the positive power
`T14.α - β`. -/
theorem theorem10hrChoiceLogPow_eventually_ge {β : ℝ} (hβ_small : β < T14.α) (K : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ Real.log n ^ (T14.α - β) :=
  Filter.eventually_atTop.mp
    ((theorem10hrChoiceLogPow_tendsto_atTop T14 hβ_small).eventually_ge_atTop K)

/-- `theorem14ErrorLowerBound T14.α n`, rewritten with the natural (base-`e`) logarithm at input
size `n ≥ 2`, where `logInputSize` reduces to `Real.log n / Real.log 2`. -/
theorem theorem10hrChoiceErrorLowerBound_eq {n : ℕ} (hn2 : 2 ≤ n) :
    theorem14ErrorLowerBound T14.α n = Real.log 2 ^ T14.α / Real.log n ^ T14.α := by
  have hlogn_pos : (0 : ℝ) < Real.log n := by
    apply Real.log_pos; exact_mod_cast hn2
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogInput_eq : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  have hpow_eq : theorem14TupleScale T14.α n = Real.log n ^ T14.α / Real.log 2 ^ T14.α := by
    unfold theorem14TupleScale
    rw [hlogInput_eq]
    exact Real.div_rpow hlogn_pos.le hlog2_pos.le T14.α
  unfold theorem14ErrorLowerBound
  rw [hpow_eq, one_div_div]

/-- For every real `A`: if `Real.log n ^ (T14.α - β) ≥ A * Real.log 2 ^ T14.α / c`, then
`A * theorem14ErrorLowerBound T14.α n ≤ c / Real.log n ^ β` (for `n ≥ 2` and `c > 0`). -/
theorem theorem10hrChoiceSoundnessNumeric {n : ℕ} (hn2 : 2 ≤ n) {β c A : ℝ} (hc_pos : 0 < c)
    (hK : A * Real.log 2 ^ T14.α / c ≤ Real.log n ^ (T14.α - β)) :
    A * theorem14ErrorLowerBound T14.α n ≤ c / Real.log n ^ β := by
  have hlogn_pos : (0 : ℝ) < Real.log n := by
    apply Real.log_pos; exact_mod_cast hn2
  have hpowα_pos : (0 : ℝ) < Real.log n ^ T14.α := Real.rpow_pos_of_pos hlogn_pos T14.α
  have hpowβ_pos : (0 : ℝ) < Real.log n ^ β := Real.rpow_pos_of_pos hlogn_pos β
  have hsplit : Real.log n ^ T14.α = Real.log n ^ β * Real.log n ^ (T14.α - β) := by
    rw [← Real.rpow_add hlogn_pos]; congr 1; ring
  have hfin : A * Real.log 2 ^ T14.α ≤ Real.log n ^ (T14.α - β) * c :=
    (div_le_iff₀ hc_pos).mp hK
  rw [theorem10hrChoiceErrorLowerBound_eq T14 hn2, ← mul_div_assoc,
    div_le_div_iff₀ hpowα_pos hpowβ_pos, hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hfin hpowβ_pos.le]

/-- The multiplied floor term `A * theorem14ErrorLowerBound T14.α n` is eventually `≤ c /
(Real.log n) ^ β`, for any `β < T14.α` and any real multiplier `A`. -/
theorem theorem10hrChoiceErrorLowerBound_le_floor (A : ℝ) {β c : ℝ} (hβ_small : β < T14.α)
    (hc_pos : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      A * theorem14ErrorLowerBound T14.α n ≤ c / Real.log n ^ β := by
  obtain ⟨N, hN⟩ := theorem10hrChoiceLogPow_eventually_ge T14 hβ_small
    (A * Real.log 2 ^ T14.α / c)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  exact theorem10hrChoiceSoundnessNumeric T14 hn2 hc_pos (hN n hnN)

end

/-!
## The list-size term

For `envelope ≥ 0` and `e > 0`, the choice `η := e / (2 * envelope + 1)` gives
`envelope * η ≤ e / 2`. This is used twice below: with `envelope := T14.soundnessConstant` for
the soundness term, and with `envelope := theorem10hrListMaxEnvelope T14 δ n` for the list-size
term.
-/

/-- For `envelope ≥ 0` and `e > 0`, `envelope * (e / (2 * envelope + 1)) ≤ e / 2`. -/
theorem theorem10hrChoiceListMaxNumeric {envelope e : ℝ} (henv : 0 ≤ envelope) (he : 0 < e) :
    envelope * (e / (2 * envelope + 1)) ≤ e / 2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-!
## The choice of `δ` and the soundness term
-/

/-- The LDRC error `δ n := ε n / (2 * T14.soundnessConstant + 1)`, comparable to the target `ε`. It
is not Theorem 14's polylog floor: for a constant target `ε`, that choice would make the composed
LDRC's size and alphabet polylogarithmic in `n` instead of polynomial in `1/ε`. -/
noncomputable def theorem10hrChoiceDelta (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  ε n / (2 * T14.soundnessConstant + 1)

/-- `theorem10hrChoiceDelta T14 ε n` is positive whenever `ε n` is. -/
theorem theorem10hrChoiceDelta_pos (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ) (n : ℕ)
    (hε_pos : 0 < ε n) : 0 < theorem10hrChoiceDelta T14 ε n :=
  div_pos hε_pos (by linarith [T14.soundnessConstant_pos])

/-- The soundness term `T14.soundnessConstant * theorem10hrChoiceDelta T14 ε n` is at most `ε n / 2`
for every `n` with `ε n > 0`, by `theorem10hrChoiceListMaxNumeric`. -/
theorem theorem10hrChoiceDelta_soundnessTerm_le_half (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) (n : ℕ) (hε_pos : 0 < ε n) :
    T14.soundnessConstant * theorem10hrChoiceDelta T14 ε n ≤ ε n / 2 :=
  theorem10hrChoiceListMaxNumeric T14.soundnessConstant_pos.le hε_pos

/-!
## Admissibility of `δ`: `δ` eventually clears Theorem 14's polylog floor

This uses `theorem10hrChoiceErrorLowerBound_le_floor` with `A := 1`. -/

/-- Theorem 14's polylog floor at the composed LDRC size is at most the floor at the input size
`n`, by `T7.ldrcInputSize_lower` and antitonicity of `theorem14ErrorLowerBound`. -/
theorem theorem10hrChoiceFloorOf_le {η : ℕ → ℝ} (T7 : Theorem7LowErrorPCPFamily η)
    (T14 : Theorem14BipartiteLDRCConstruction) (n : ℕ) :
    theorem10hrFloorOf T7 T14 n ≤ theorem14ErrorLowerBound T14.α n :=
  theorem10hrChoiceErrorLowerBound_anti T14.α_pos.le (T7.ldrcInputSize_lower n)

/-- Admissibility of `δ`: if `c / (log n)^β ≤ ε n` for all `n ≥ N₀`, with `c > 0` and
`β < T14.α`, then `theorem10hrChoiceDelta T14 ε n` is eventually at least Theorem 14's polylog
floor at the composed LDRC size `theorem10hrNLDRC T7 n`. This is the `δ ≥ floor` conjunct of
`theorem14ParameterRange`. -/
theorem theorem10hrChoiceDelta_admissible {η : ℕ → ℝ} (T7 : Theorem7LowErrorPCPFamily η)
    (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ) {β c : ℝ} (hβ_small : β < T14.α)
    (hc_pos : 0 < c) (N₀ : ℕ) (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      theorem14ErrorLowerBound T14.α (theorem10hrNLDRC T7 n) ≤ theorem10hrChoiceDelta T14 ε n := by
  set c' := c / (2 * T14.soundnessConstant + 1) with hc'_def
  have hSpos : (0 : ℝ) < 2 * T14.soundnessConstant + 1 := by linarith [T14.soundnessConstant_pos]
  have hc'_pos : 0 < c' := div_pos hc_pos hSpos
  obtain ⟨N₂, hN₂⟩ := theorem10hrChoiceErrorLowerBound_le_floor T14 1 hβ_small hc'_pos
  refine ⟨max N₀ N₂, fun n hn => ?_⟩
  have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hN₂' : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have heq : c' / Real.log n ^ β = (c / Real.log n ^ β) / (2 * T14.soundnessConstant + 1) := by
    rw [hc'_def, div_div, div_div, mul_comm]
  calc theorem14ErrorLowerBound T14.α (theorem10hrNLDRC T7 n)
      ≤ theorem14ErrorLowerBound T14.α n :=
        theorem10hrChoiceErrorLowerBound_anti T14.α_pos.le (T7.ldrcInputSize_lower n)
    _ = 1 * theorem14ErrorLowerBound T14.α n := (one_mul _).symm
    _ ≤ c' / Real.log n ^ β := hN₂ n hN₂'
    _ = (c / Real.log n ^ β) / (2 * T14.soundnessConstant + 1) := heq
    _ ≤ ε n / (2 * T14.soundnessConstant + 1) :=
        (div_le_div_iff_of_pos_right hSpos).mpr (hε_floor n hN₀)
    _ = theorem10hrChoiceDelta T14 ε n := rfl

/-!
## The choice of `η` and the list-size term

`η` is chosen against the list-size bound `theorem10hrListMaxEnvelope` at
`theorem10hrChoiceDelta T14 ε`, as a function of `ε` and `T14` only. -/

/-- The base-verifier error `η n := ε n / (2 * envelope n + 1)`, where `envelope` is the list-size
bound `theorem10hrListMaxEnvelope` at `δ := theorem10hrChoiceDelta T14 ε`. -/
noncomputable def theorem10hrChoiceEta (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  ε n / (2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1)

/-- The list-size term `theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n *
theorem10hrChoiceEta T14 ε n` is at most `ε n / 2` for every `n` with `ε n > 0`, by
`theorem10hrChoiceListMaxNumeric`. -/
theorem theorem10hrChoiceEta_listMaxTerm_le_half (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) (n : ℕ) (hε_pos : 0 < ε n) :
    theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n * theorem10hrChoiceEta T14 ε n
      ≤ ε n / 2 :=
  theorem10hrChoiceListMaxNumeric
    (theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n
      (theorem10hrChoiceDelta_pos T14 ε n hε_pos).le) hε_pos

/-- `theorem10hrChoiceEta T14 ε n` is positive whenever `ε n` is, as `theorem7_main` requires. -/
theorem theorem10hrChoiceEta_pos (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ) (n : ℕ)
    (hε_pos : 0 < ε n) : 0 < theorem10hrChoiceEta T14 ε n := by
  unfold theorem10hrChoiceEta
  have henv_nonneg :=
    theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n
      (theorem10hrChoiceDelta_pos T14 ε n hε_pos).le
  exact div_pos hε_pos (by linarith)

/-- `theorem10hrChoiceEta T14 ε n < 1` whenever `0 < ε n < 1`, as `theorem7_main` requires. -/
theorem theorem10hrChoiceEta_lt_one (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ) (n : ℕ)
    (hε_pos : 0 < ε n) (hε_lt_one : ε n < 1) : theorem10hrChoiceEta T14 ε n < 1 := by
  unfold theorem10hrChoiceEta
  have henv_nonneg :=
    theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n
      (theorem10hrChoiceDelta_pos T14 ε n hε_pos).le
  rw [div_lt_one (by linarith)]
  linarith

/-!
## The arity of the composed LDRC

By the asymptotic bounds `T7.queryCount_bound` and `T7.answerBits_bound` and the formula for
`theorem10hrChoiceEta`, the arity `queryCount n * answerBits n` is `O(log log n)`. Any fixed
positive power of `log n` eventually dominates `log log n` (`isLittleO_log_rpow_atTop`), so the
arity is eventually below Theorem 14's threshold `theorem14TupleScale T14.α n = Θ((log n)^α)`. -/

/-- For `r > 0` and `c > 0`, eventually `Real.log (Real.log n) ≤ c * Real.log n ^ r`. This follows
from `isLittleO_log_rpow_atTop` composed with `Real.log n → ∞`. -/
theorem theorem10hrChoiceLogLog_le_logPow {r c : ℝ} (hr_pos : 0 < r) (hc_pos : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log (Real.log n) ≤ c * Real.log n ^ r := by
  have htendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, ‖Real.log (Real.log n)‖ ≤ c * ‖Real.log n ^ r‖ :=
    htendsto.eventually (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hr_pos) hc_pos)
  have hlogn_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log n := htendsto.eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and hlogn_ge1)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hloglogn_nonneg : 0 ≤ Real.log (Real.log n) := Real.log_nonneg h2
  have hlogpow_nonneg : 0 ≤ Real.log n ^ r := Real.rpow_nonneg (by linarith) r
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hloglogn_nonneg,
    abs_of_nonneg hlogpow_nonneg] at h1

/-- For `n ≥ 2` with `c / (log n)^β ≤ ε n` and `c > 0`,
`1 / theorem10hrChoiceDelta T14 ε n ≤ (2 * T14.soundnessConstant + 1) * (log n)^β / c`. -/
theorem theorem10hrChoiceDeltaInv_le (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (n : ℕ) {β c : ℝ} (hn2 : 2 ≤ n) (hc_pos : 0 < c) (hεn : c / Real.log n ^ β ≤ ε n) :
    1 / theorem10hrChoiceDelta T14 ε n ≤ (2 * T14.soundnessConstant + 1) * Real.log n ^ β / c := by
  have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlogpow_pos : (0 : ℝ) < Real.log n ^ β := Real.rpow_pos_of_pos hlogn_pos β
  have ha_pos : (0 : ℝ) < c / Real.log n ^ β := div_pos hc_pos hlogpow_pos
  have h1 : 1 / ε n ≤ Real.log n ^ β / c := by
    rw [← one_div_div c (Real.log n ^ β)]
    exact one_div_le_one_div_of_le ha_pos hεn
  have hSnn : (0 : ℝ) ≤ 2 * T14.soundnessConstant + 1 := by linarith [T14.soundnessConstant_pos]
  unfold theorem10hrChoiceDelta
  rw [one_div_div]
  calc (2 * T14.soundnessConstant + 1) / ε n
      = (2 * T14.soundnessConstant + 1) * (1 / ε n) := by ring
    _ ≤ (2 * T14.soundnessConstant + 1) * (Real.log n ^ β / c) :=
        mul_le_mul_of_nonneg_left h1 hSnn
    _ = (2 * T14.soundnessConstant + 1) * Real.log n ^ β / c := by ring

/-- Under the hypotheses of `theorem10hrChoiceDeltaInv_le`, the list-size bound at
`theorem10hrChoiceDelta T14 ε n` is at most
`T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
(Real.log n) ^ (β * T14.listMax_p)`. -/
theorem theorem10hrChoiceEnvelope_le (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (n : ℕ) {β c : ℝ} (hn2 : 2 ≤ n) (hc_pos : 0 < c) (hεn : c / Real.log n ^ β ≤ ε n) :
    theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n ≤
      T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
        Real.log n ^ (β * T14.listMax_p) := by
  have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlogpow_pos : (0 : ℝ) < Real.log n ^ β := Real.rpow_pos_of_pos hlogn_pos β
  have hinv_nonneg : (0 : ℝ) ≤ 1 / theorem10hrChoiceDelta T14 ε n := by
    have := theorem10hrChoiceDelta_pos T14 ε n (by
      have : (0:ℝ) < c / Real.log n ^ β := div_pos hc_pos hlogpow_pos
      linarith [hεn])
    positivity
  have hbound := theorem10hrChoiceDeltaInv_le T14 ε n hn2 hc_pos hεn
  have hrhs_nonneg : (0 : ℝ) ≤ (2 * T14.soundnessConstant + 1) * Real.log n ^ β / c := by
    have hSnn : (0 : ℝ) ≤ 2 * T14.soundnessConstant + 1 := by linarith [T14.soundnessConstant_pos]
    positivity
  unfold theorem10hrListMaxEnvelope PCP.inverseErrorScale
  have hstep1 : (1 / theorem10hrChoiceDelta T14 ε n) ^ T14.listMax_p ≤
      ((2 * T14.soundnessConstant + 1) * Real.log n ^ β / c) ^ T14.listMax_p :=
    Real.rpow_le_rpow hinv_nonneg hbound T14.listMax_p_nonneg
  have hstep2 : ((2 * T14.soundnessConstant + 1) * Real.log n ^ β / c) ^ T14.listMax_p =
      ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p * Real.log n ^ (β * T14.listMax_p) := by
    have hSnn : (0 : ℝ) ≤ 2 * T14.soundnessConstant + 1 := by linarith [T14.soundnessConstant_pos]
    have heq1 : (2 * T14.soundnessConstant + 1) * Real.log n ^ β / c =
        ((2 * T14.soundnessConstant + 1) / c) * Real.log n ^ β := by ring
    rw [heq1, Real.mul_rpow (by positivity) hlogpow_pos.le, ← Real.rpow_mul hlogn_pos.le β
      T14.listMax_p, mul_comm β T14.listMax_p]
  calc T14.listMax_C * (1 / theorem10hrChoiceDelta T14 ε n) ^ T14.listMax_p
      ≤ T14.listMax_C * (((2 * T14.soundnessConstant + 1) * Real.log n ^ β / c) ^ T14.listMax_p) :=
        mul_le_mul_of_nonneg_left hstep1 T14.listMax_C_pos.le
    _ = T14.listMax_C * (((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
          Real.log n ^ (β * T14.listMax_p)) := by rw [hstep2]
    _ = T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
          Real.log n ^ (β * T14.listMax_p) := by ring

/-- Under the hypotheses of `theorem10hrChoiceDeltaInv_le` and `ε n > 0`,
`1 / theorem10hrChoiceEta T14 ε n` is at most `(2 * B n + 1) * (Real.log n) ^ β / c`, where `B n`
is the bound of `theorem10hrChoiceEnvelope_le`. -/
theorem theorem10hrChoiceEtaInv_le (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ) (n : ℕ)
    {β c : ℝ} (hn2 : 2 ≤ n) (hc_pos : 0 < c) (hεn_pos : 0 < ε n)
    (hεn : c / Real.log n ^ β ≤ ε n) :
    1 / theorem10hrChoiceEta T14 ε n ≤
      (2 * (T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
            Real.log n ^ (β * T14.listMax_p)) + 1) * Real.log n ^ β / c := by
  have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlogpow_pos : (0 : ℝ) < Real.log n ^ β := Real.rpow_pos_of_pos hlogn_pos β
  have hδ_pos : 0 < theorem10hrChoiceDelta T14 ε n := theorem10hrChoiceDelta_pos T14 ε n hεn_pos
  have henv_nonneg : 0 ≤ theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n :=
    theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n hδ_pos.le
  have henv_le := theorem10hrChoiceEnvelope_le T14 ε n hn2 hc_pos hεn
  have hEnvBound_nonneg : (0 : ℝ) ≤
      T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
        Real.log n ^ (β * T14.listMax_p) := by
    have h1 : (0 : ℝ) ≤ ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p :=
      Real.rpow_nonneg (by have := T14.soundnessConstant_pos; positivity) _
    have h2 : (0 : ℝ) ≤ Real.log n ^ (β * T14.listMax_p) := Real.rpow_nonneg hlogn_pos.le _
    exact mul_nonneg (mul_nonneg T14.listMax_C_pos.le h1) h2
  have hA_nonneg : (0 : ℝ) ≤
      2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1 := by linarith
  have hA_le :
      2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1 ≤
        2 * (T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
              Real.log n ^ (β * T14.listMax_p)) + 1 := by linarith
  have hB_nonneg : (0 : ℝ) ≤ 1 / ε n := by positivity
  have hB_le : 1 / ε n ≤ Real.log n ^ β / c := by
    have ha_pos : (0 : ℝ) < c / Real.log n ^ β := div_pos hc_pos hlogpow_pos
    rw [← one_div_div c (Real.log n ^ β)]
    exact one_div_le_one_div_of_le ha_pos hεn
  unfold theorem10hrChoiceEta
  rw [one_div_div]
  calc
    (2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1) / ε n
        = (2 * theorem10hrListMaxEnvelope T14 (theorem10hrChoiceDelta T14 ε) n + 1) *
            (1 / ε n) := by ring
    _ ≤ (2 * (T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
            Real.log n ^ (β * T14.listMax_p)) + 1) * (Real.log n ^ β / c) :=
        mul_le_mul hA_le hB_le hB_nonneg (by linarith [hEnvBound_nonneg])
    _ = (2 * (T14.listMax_C * ((2 * T14.soundnessConstant + 1) / c) ^ T14.listMax_p *
            Real.log n ^ (β * T14.listMax_p)) + 1) * Real.log n ^ β / c := by ring

/-- `(Real.log n) ^ γ` tends to `+∞` along `n : ℕ`, for any `γ > 0`. -/
theorem theorem10hrChoiceRawLogPow_tendsto_atTop {γ : ℝ} (hγ_pos : 0 < γ) :
    Tendsto (fun n : ℕ => Real.log n ^ γ) atTop atTop :=
  (tendsto_rpow_atTop hγ_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Eventually `(Real.log n) ^ e ≥ 1`, for any `e ≥ 0`. -/
theorem theorem10hrChoiceLogPow_ge_one_eventual {e : ℝ} (he : 0 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (1 : ℝ) ≤ Real.log n ^ e := by
  have htendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htendsto.eventually_ge_atTop 1)
  exact ⟨N, fun n hn => Real.one_le_rpow (hN n hn) he⟩

/-- Eventually `Real.log (Real.log n) ≥ M`, for any real `M`. -/
theorem theorem10hrChoiceLogLog_ge_eventual (M : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ Real.log (Real.log n) := by
  have htendsto : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact Filter.eventually_atTop.mp (htendsto.eventually_ge_atTop M)

/-- `theorem14TupleScale T14.α n = (Real.log n)^α / (Real.log 2)^α` for `n ≥ 2`. -/
theorem theorem10hrChoiceTupleScale_eq {n : ℕ} (hn2 : 2 ≤ n) :
    theorem14TupleScale T14.α n = Real.log n ^ T14.α / Real.log 2 ^ T14.α := by
  have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogInput_eq : PCP.logInputSize n = Real.log n / Real.log 2 := by
    unfold PCP.logInputSize
    congr 2
    exact_mod_cast Nat.max_eq_left hn2
  unfold theorem14TupleScale
  rw [hlogInput_eq]
  exact Real.div_rpow hlogn_pos.le hlog2_pos.le T14.α

/-- Arity bound. Suppose `ε n > 0` for all `n` and `c / (log n)^β ≤ ε n` for all `n ≥ N₀`, with
`β > 0` and `c > 0`, and let `T7` be a `Theorem7LowErrorPCPFamily` for
`η := theorem10hrChoiceEta T14 ε`. Then eventually the composed LDRC arity
`queryCount n * answerBits n` is at most Theorem 14's threshold
`theorem14TupleScale T14.α (theorem10hrNLDRC T7 n)`; this is the arity conjunct of
`theorem14ParameterRange`.

Proof: by `theorem10hrChoiceEtaInv_le`, `1/η(n) ≤ K · (log n)^γ` with `γ = β·(listMax_p + 1)`, so
`errorLogScale (η n) ≤ (1 + γ) · log log n`; by `T7.queryCount_bound` and `T7.answerBits_bound`
the arity is at most `D · log log n`; and `theorem10hrChoiceLogLog_le_logPow` bounds this by
`theorem14TupleScale T14.α n`, which is at most the scale at the composed size. -/
theorem theorem10hrChoiceKLDRC_le_tupleScale_eventual (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c : ℝ}
    (hβ_pos : 0 < β) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (theorem10hrKLDRC T7 n : ℝ) ≤ theorem14TupleScale T14.α (theorem10hrNLDRC T7 n) := by
  obtain ⟨Cq, hCq_pos, hCq⟩ := T7.queryCount_bound
  obtain ⟨Ca, hCa_pos, hCa⟩ := T7.answerBits_bound
  set p := T14.listMax_p with hp_def
  set S := T14.soundnessConstant with hS_def
  set K1 : ℝ := T14.listMax_C * ((2 * S + 1) / c) ^ p with hK1_def
  set γ : ℝ := β * (p + 1) with hγ_def
  have hγ_pos : 0 < γ := mul_pos hβ_pos (by linarith [T14.listMax_p_nonneg])
  set K2 : ℝ := (2 * K1 + 1) / c with hK2_def
  have hK2_pos : 0 < K2 := by
    have hK1_nonneg : 0 ≤ K1 := by
      have : (0:ℝ) ≤ ((2 * S + 1) / c) ^ p := Real.rpow_nonneg (by
        have := T14.soundnessConstant_pos; positivity) _
      exact mul_nonneg T14.listMax_C_pos.le this
    positivity
  set D : ℝ := Cq * Ca * (1 + γ) with hD_def
  have hD_pos : 0 < D := by positivity
  set c_final : ℝ := 1 / (D * Real.log 2 ^ T14.α) with hc_final_def
  have hlog2_pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc_final_pos : 0 < c_final := by positivity
  obtain ⟨N_b, hN_b⟩ := theorem10hrChoiceLogPow_ge_one_eventual
    (e := β * p) (mul_nonneg hβ_pos.le T14.listMax_p_nonneg)
  obtain ⟨N_c, hN_c⟩ := Filter.eventually_atTop.mp
    ((theorem10hrChoiceRawLogPow_tendsto_atTop hγ_pos).eventually_ge_atTop (2 / K2))
  obtain ⟨N_d, hN_d⟩ := theorem10hrChoiceLogLog_ge_eventual (Real.log (2 * K2))
  obtain ⟨N_e, hN_e⟩ := theorem10hrChoiceLogLog_le_logPow T14.α_pos hc_final_pos
  refine ⟨max N₀ (max 2 (max N_b (max N_c (max N_d N_e)))), fun n hn => ?_⟩
  have hN₀ : N₀ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnb : N_b ≤ n := by omega
  have hnc : N_c ≤ n := by omega
  have hnd : N_d ≤ n := by omega
  have hne : N_e ≤ n := by omega
  have hεn : c / Real.log n ^ β ≤ ε n := hε_floor n hN₀
  have hεn_pos : 0 < ε n := hε_pos n
  have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  -- `1/η(n) ≤ K2 * (log n)^γ`.
  have hEtaInv_le := theorem10hrChoiceEtaInv_le T14 ε n hn2 hc_pos hεn_pos hεn
  have h_oneLe : (1:ℝ) ≤ Real.log n ^ (β * p) := hN_b n hnb
  have hK1_nonneg : 0 ≤ K1 := by
    have : (0:ℝ) ≤ ((2 * S + 1) / c) ^ p := Real.rpow_nonneg (by
      have := T14.soundnessConstant_pos; positivity) _
    exact mul_nonneg T14.listMax_C_pos.le this
  have hEnvBoundStep :
      2 * (T14.listMax_C * ((2 * S + 1) / c) ^ p * Real.log n ^ (β * p)) + 1 ≤
        (2 * K1 + 1) * Real.log n ^ (β * p) := by
    rw [← hK1_def]; nlinarith
  have hpow_split : Real.log n ^ (β * p) * Real.log n ^ β = Real.log n ^ γ := by
    rw [← Real.rpow_add hlogn_pos]; congr 1; rw [hγ_def]; ring
  have hEtaInv_le2 : 1 / theorem10hrChoiceEta T14 ε n ≤ K2 * Real.log n ^ γ := by
    have hlogpow_nonneg : (0:ℝ) ≤ Real.log n ^ β := (Real.rpow_pos_of_pos hlogn_pos β).le
    calc 1 / theorem10hrChoiceEta T14 ε n
        ≤ (2 * (T14.listMax_C * ((2 * S + 1) / c) ^ p * Real.log n ^ (β * p)) + 1) *
            Real.log n ^ β / c := hEtaInv_le
      _ ≤ ((2 * K1 + 1) * Real.log n ^ (β * p)) * Real.log n ^ β / c := by
          gcongr
      _ = (2 * K1 + 1) * (Real.log n ^ (β * p) * Real.log n ^ β) / c := by ring
      _ = (2 * K1 + 1) * Real.log n ^ γ / c := by rw [hpow_split]
      _ = K2 * Real.log n ^ γ := by rw [hK2_def]; ring
  have hη_pos : 0 < theorem10hrChoiceEta T14 ε n := by
    have hδ_pos := theorem10hrChoiceDelta_pos T14 ε n hεn_pos
    have henv_nonneg :=
      theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n hδ_pos.le
    unfold theorem10hrChoiceEta
    exact div_pos hεn_pos (by linarith)
  -- `errorLogScale (η n) ≤ (1 + γ) * log (log n)`.
  have hlogpow_γ_pos : (0:ℝ) < Real.log n ^ γ := Real.rpow_pos_of_pos hlogn_pos γ
  have hK2logpow_ge2 : (2:ℝ) ≤ K2 * Real.log n ^ γ := by
    have h := hN_c n hnc
    rw [div_le_iff₀ hK2_pos] at h
    linarith [h]
  have hInv_add2_le : 1 / theorem10hrChoiceEta T14 ε n + 2 ≤ 2 * (K2 * Real.log n ^ γ) := by
    linarith
  have hInv_add2_pos : (0:ℝ) < 1 / theorem10hrChoiceEta T14 ε n + 2 := by positivity
  have h2K2logpow_pos : (0:ℝ) < 2 * (K2 * Real.log n ^ γ) := by positivity
  have herrorLogScale_le :
      errorLogScale (theorem10hrChoiceEta T14 ε n) ≤
        Real.log (2 * K2) + γ * Real.log (Real.log n) := by
    unfold errorLogScale PCP.inverseErrorScale
    calc Real.log (1 / theorem10hrChoiceEta T14 ε n + 2)
        ≤ Real.log (2 * (K2 * Real.log n ^ γ)) :=
          Real.log_le_log hInv_add2_pos hInv_add2_le
      _ = Real.log (2 * K2) + Real.log (Real.log n ^ γ) := by
          rw [← mul_assoc]
          exact Real.log_mul (by positivity) (by positivity)
      _ = Real.log (2 * K2) + γ * Real.log (Real.log n) := by
          rw [Real.log_rpow hlogn_pos]
  have hlogK2_le : Real.log (2 * K2) ≤ Real.log (Real.log n) := hN_d n hnd
  have herrorLogScale_le2 :
      errorLogScale (theorem10hrChoiceEta T14 ε n) ≤ (1 + γ) * Real.log (Real.log n) := by
    have := herrorLogScale_le
    nlinarith
  -- `queryCount n * answerBits n ≤ D * log (log n)`.
  have hQC := hCq n hn2
  have hAB := hCa n hn2
  have hQC_nonneg : (0:ℝ) ≤ (T7.queryCount n : ℝ) := Nat.cast_nonneg _
  have hAB_nonneg : (0:ℝ) ≤ (T7.answerBits n : ℝ) := Nat.cast_nonneg _
  have herrorLogScale_nonneg : (0:ℝ) ≤ errorLogScale (theorem10hrChoiceEta T14 ε n) := by
    unfold errorLogScale
    apply Real.log_nonneg
    unfold PCP.inverseErrorScale
    have : (0:ℝ) < 1 / theorem10hrChoiceEta T14 ε n := by positivity
    linarith
  have hCqBound_nonneg : (0:ℝ) ≤ Cq * errorLogScale (theorem10hrChoiceEta T14 ε n) :=
    mul_nonneg hCq_pos.le herrorLogScale_nonneg
  have hKLDRC_le :
      (theorem10hrKLDRC T7 n : ℝ) ≤
        Cq * errorLogScale (theorem10hrChoiceEta T14 ε n) * Ca := by
    unfold theorem10hrKLDRC
    push_cast
    exact mul_le_mul hQC hAB hAB_nonneg hCqBound_nonneg
  have hKLDRC_le2 : (theorem10hrKLDRC T7 n : ℝ) ≤ D * Real.log (Real.log n) := by
    calc (theorem10hrKLDRC T7 n : ℝ)
        ≤ Cq * errorLogScale (theorem10hrChoiceEta T14 ε n) * Ca := hKLDRC_le
      _ ≤ Cq * ((1 + γ) * Real.log (Real.log n)) * Ca := by
          gcongr
      _ = D * Real.log (Real.log n) := by rw [hD_def]; ring
  -- Compare `D * log (log n)` with `theorem14TupleScale T14.α n`.
  have hloglogn_le : Real.log (Real.log n) ≤ c_final * Real.log n ^ T14.α := hN_e n hne
  have hKLDRC_le3 : (theorem10hrKLDRC T7 n : ℝ) ≤ D * (c_final * Real.log n ^ T14.α) := by
    calc (theorem10hrKLDRC T7 n : ℝ) ≤ D * Real.log (Real.log n) := hKLDRC_le2
      _ ≤ D * (c_final * Real.log n ^ T14.α) := by
          gcongr
  have hDcfinal_eq : D * c_final = 1 / Real.log 2 ^ T14.α := by
    rw [hc_final_def]
    field_simp
  have htupleScale_eq := theorem10hrChoiceTupleScale_eq (T14 := T14) hn2
  have hfinal_n : (theorem10hrKLDRC T7 n : ℝ) ≤ theorem14TupleScale T14.α n := by
    calc (theorem10hrKLDRC T7 n : ℝ) ≤ D * (c_final * Real.log n ^ T14.α) := hKLDRC_le3
      _ = (D * c_final) * Real.log n ^ T14.α := by ring
      _ = Real.log n ^ T14.α / Real.log 2 ^ T14.α := by rw [hDcfinal_eq]; ring
      _ = theorem14TupleScale T14.α n := htupleScale_eq.symm
  calc (theorem10hrKLDRC T7 n : ℝ)
      ≤ theorem14TupleScale T14.α n := hfinal_n
    _ ≤ theorem14TupleScale T14.α (theorem10hrNLDRC T7 n) :=
        theorem10hrChoiceTupleScale_mono T14.α_pos.le (T7.ldrcInputSize_lower n)

/-!
## The composition hypotheses and the error bound
-/

/-- `theorem10hrChoiceDelta T14 ε n < 1` whenever `0 < ε n < 1`. -/
theorem theorem10hrChoiceDelta_lt_one (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (n : ℕ) (hε_pos : 0 < ε n) (hε_lt_one : ε n < 1) :
    theorem10hrChoiceDelta T14 ε n < 1 := by
  unfold theorem10hrChoiceDelta
  rw [div_lt_one (by linarith [T14.soundnessConstant_pos])]
  linarith [T14.soundnessConstant_pos]

/-- The composition hypotheses for the chosen parameters. Suppose `0 < ε n < 1` for all `n` and
`c / (log n)^β ≤ ε n` for all `n ≥ N₀`, with `0 < β < T14.α` and `c > 0`, and let `T7` be a
`Theorem7LowErrorPCPFamily` for `η := theorem10hrChoiceEta T14 ε`. Then
`δ := theorem10hrChoiceDelta T14 ε` satisfies `Theorem10HighRegimeCompositionHypotheses`. The
threshold `N₁` is also at least the size threshold of `T14.size_bound`
(`theorem10hrChoiceCompositionHypotheses_N₁_ge_sizeN₀`). -/
noncomputable def theorem10hrChoiceCompositionHypotheses (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c : ℝ}
    (hβ_pos : 0 < β) (hβ_small : β < T14.α) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n)
    (hε_lt_one : ∀ n, ε n < 1) :
    Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε) := by
  -- The structure is data, so the thresholds are extracted with `Exists.choose`.
  have hArity_ex :=
    theorem10hrChoiceKLDRC_le_tupleScale_eventual T14 ε T7 hβ_pos hc_pos N₀ hε_floor hε_pos
  have hAdm_ex := theorem10hrChoiceDelta_admissible T7 T14 ε hβ_small hc_pos N₀ hε_floor
  set N_arity := hArity_ex.choose with hN_arity_def
  set N_adm := hAdm_ex.choose with hN_adm_def
  have hN_arity := hArity_ex.choose_spec
  have hN_adm := hAdm_ex.choose_spec
  -- `N₁` also dominates the size threshold of `T14.size_bound`, so that the size bound applies
  -- for every `n ≥ N₁` (`theorem10hrChoiceCompositionHypotheses_N₁_ge_sizeN₀`).
  set N_size := T14.size_bound.choose_spec.choose with hN_size_def
  refine ⟨max 2 (max T14.regime_n₀ (max N_arity (max N_adm N_size))), fun n hn => ?_,
    fun n hn => ?_⟩
  · have hnLDRC_ge : n ≤ theorem10hrNLDRC T7 n := T7.ldrcInputSize_lower n
    omega
  · have hn2 : 2 ≤ n := by omega
    have hnLDRC_ge : n ≤ theorem10hrNLDRC T7 n := T7.ldrcInputSize_lower n
    have hnarity : N_arity ≤ n := by omega
    have hnadm : N_adm ≤ n := by omega
    have hq := T7.queryCount_pos n
    have ha := T7.answerBits_pos n
    have hkLDRC_ge_one : 1 ≤ theorem10hrKLDRC T7 n := by
      unfold theorem10hrKLDRC
      have := Nat.mul_pos hq ha
      omega
    refine ⟨by omega, hkLDRC_ge_one, hN_arity n hnarity,
      theorem10hrChoiceDelta_pos T14 ε n (hε_pos n), hN_adm n hnadm,
      theorem10hrChoiceDelta_lt_one T14 ε n (hε_pos n) (hε_lt_one n)⟩

/-- The threshold `N₁` of `theorem10hrChoiceCompositionHypotheses` is at least the size threshold
`T14.size_bound.choose_spec.choose`. Since `n ≤ theorem10hrNLDRC T7 n`
(`T7.ldrcInputSize_lower`), `T14.size_bound` then applies to the composed LDRC for every
`n ≥ N₁`; this is used for the size bound in `theorem10hrChoiceAssemblyData`. -/
theorem theorem10hrChoiceCompositionHypotheses_N₁_ge_sizeN₀
    (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c : ℝ} (hβ_pos : 0 < β)
    (hβ_small : β < T14.α) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n)
    (hε_lt_one : ∀ n, ε n < 1) :
    T14.size_bound.choose_spec.choose ≤
      (theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor hε_pos
        hε_lt_one).N₁ := by
  unfold theorem10hrChoiceCompositionHypotheses
  dsimp only
  omega

/-- Error bound for the chosen parameters. Suppose `0 < ε n < 1` for all `n` and
`c / (log n)^β ≤ ε n` for all `n ≥ N₀`, with `0 < β < T14.α` and `c > 0`, and let `T7` be a
`Theorem7LowErrorPCPFamily` for `η := theorem10hrChoiceEta T14 ε`. Then there is `N₁` with
`theorem10hrEps n ≤ ε n` for all `n ≥ N₁`, for the composition hypotheses
`theorem10hrChoiceCompositionHypotheses`. -/
theorem theorem10hrChoice_eps_le_of_polylog_floor (T14 : Theorem14BipartiteLDRCConstruction)
    (ε : ℕ → ℝ) (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)) {β c : ℝ}
    (hβ_pos : 0 < β) (hβ_small : β < T14.α) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n) (hε_pos : ∀ n, 0 < ε n)
    (hε_lt_one : ∀ n, ε n < 1) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε)
        (theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor
          hε_pos hε_lt_one) n ≤
        ε n := by
  set H := theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor
    hε_pos hε_lt_one with hH_def
  refine ⟨H.N₁, fun n hn => ?_⟩
  unfold theorem10hrEps
  rw [ite_eq_left hn]
  have h1 := theorem10hrChoiceDelta_soundnessTerm_le_half T14 ε n (hε_pos n)
  have h2 := theorem10hrChoiceEta_listMaxTerm_le_half T14 ε n (hε_pos n)
  linarith

end
end PCP.MRTwoQuery
