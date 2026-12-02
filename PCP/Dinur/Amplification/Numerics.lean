import PCP.Dinur.Amplification.WindowRegime
import PCP.Dinur.SelfLoop.WalkMeasure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Numerical facts for Dinur's gap amplification

This file collects the purely arithmetic (`ℕ`/`ℝ`) facts needed for the numerical side
conditions of the amplification argument (`PoweringData.lazy_lemma_6_2On`,
`PoweringData.lazy_lemma_6_3_closedOn`, and the bounds around Eq. (9) of Dinur's
*The PCP theorem by gap amplification*), building on the length-recomposition arithmetic of
`PCP.Dinur.Amplification.WindowRegime`.

## Main results

* `middleWindow_card_le` — `|middleWindow t| ≤ √t + 1` (companion upper bound to
  `middleWindow_card_ge`).
* `middleWindow_hreg` — the hypothesis `hreg` of `lazy_lemma_6_3_closedOn`.
* `middleWindow_hi_bounds` — the index bounds `1 ≤ i ≤ t`, `1 ≤ i - 1`, `1 ≤ t - i`
  (see its docstring for two natural further bounds that are false for large `t`).
* `middleWindow_sqrt_size_prefix` / `_suffix` — the Eq. (9) size relations `n ≈ ballRadius t`
  with `√n` slack, for `n = i - 1` and `n = t - i` respectively.
* `lazy_decay_base_nonneg` / `lazy_decay_base_lt_one` — the decay base of the lazy walk lies in
  `[0, 1)`.
* `hwin_of_card` — the arithmetic hypothesis `hwin` of `lazy_lemma_6_2On`.
* `moveTail_eventually` — the move-count tail bounds hold on the whole middle window for large
  `t`.
* `exists_bridge_const`, `henv_arith` — the constants `c` and `c₂` of the first- and
  second-moment bounds.
-/

namespace PCP.Dinur
section

open scoped BigOperators

/-! ## Square-root comparisons

Two unconditional square-versus-square-root transfer lemmas, built directly from
`Real.le_sqrt_of_sq_le` / `Real.lt_sqrt_of_sq_lt` (which need no sign hypothesis on the linear
term). -/

/-- If `(n - m) ^ 2 ≤ n` then `n - √n ≤ m`.  (No sign hypotheses needed: the
underlying `Real.le_sqrt_of_sq_le` handles negative `n - m` automatically.) -/
theorem sub_sqrt_le_of_sq_le {n m : ℝ} (h : (n - m) ^ 2 ≤ n) :
    n - Real.sqrt n ≤ m := by
  have := Real.le_sqrt_of_sq_le h
  linarith

/-- If `(m - n) ^ 2 < n` then `m < n + √n`. -/
theorem lt_add_sqrt_of_sq_lt {n m : ℝ} (h : (m - n) ^ 2 < n) :
    m < n + Real.sqrt n := by
  have := Real.lt_sqrt_of_sq_lt h
  linarith

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Upper bound on the window size -/

/-- The middle window sits inside the half-open integer interval
`(⌊t/2-√t/2⌋₊, ⌊t/2+√t/2⌋₊]` (the reverse containment to
`Ioc_subset_middleWindow`). -/
theorem middleWindow_subset_Ioc (t : ℕ) :
    middleWindow t ⊆
      Finset.Ioc (⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊) (⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊) := by
  intro i hi
  have hi' := mem_middleWindow.mp hi
  obtain ⟨_, hlo, hhi⟩ := hi'
  rw [Finset.mem_Ioc]
  refine ⟨?_, Nat.le_floor hhi⟩
  rcases le_total (0 : ℝ) ((t : ℝ) / 2 - Real.sqrt t / 2) with ha | ha
  · exact (Nat.floor_lt ha).mpr hlo
  · have hfloor0 : ⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by linarith)
    rw [hfloor0]
    have h1 : 1 ≤ i := middleWindow_one_le hi
    omega

/-- `|middleWindow t| ≤ √t + 1`, the companion upper bound to `middleWindow_card_ge`.  The
window interval `(t/2-√t/2, t/2+√t/2]` has real length `√t`, so it contains at most `√t + 1`
integers. -/
theorem middleWindow_card_le (t : ℕ) :
    ((middleWindow t).card : ℝ) ≤ Real.sqrt t + 1 := by
  have hsub := middleWindow_subset_Ioc (t := t)
  have hcard : (middleWindow t).card ≤
      (Finset.Ioc (⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊)
        (⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊)).card :=
    Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  set a := ⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ with ha_def
  set b := ⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊ with hb_def
  rcases le_total a b with hab | hab
  · have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by rw [Nat.cast_sub hab]
    have hb_le : (b : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := Nat.floor_le (by positivity)
    have ha_gt : (t : ℝ) / 2 - Real.sqrt t / 2 - 1 < (a : ℝ) := by
      have := Nat.lt_floor_add_one ((t : ℝ) / 2 - Real.sqrt t / 2)
      rw [← ha_def] at this
      linarith
    calc ((middleWindow t).card : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (b : ℝ) - (a : ℝ) := hba
      _ ≤ Real.sqrt t + 1 := by linarith
  · have hz : b - a = 0 := by omega
    rw [hz] at hcard
    have hz' : (middleWindow t).card = 0 := Nat.le_zero.mp hcard
    rw [hz', Nat.cast_zero]
    positivity

/-! ## Index bounds on the middle window -/

/-- For `t ≥ 2`, every middle index satisfies `i < t`.  (If `i = t` then
`t ≤ t/2 + √t/2`, i.e. `t ≤ √t`, which forces `t ∈ {0, 1}`.) -/
theorem middleWindow_lt_of_two_le {t i : ℕ} (ht : 2 ≤ t) (hi : i ∈ middleWindow t) :
    i < t := by
  rcases lt_or_eq_of_le (mem_middleWindow.mp hi).1 with hlt | heq
  · exact hlt
  · exfalso
    have hhi : (i : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := (mem_middleWindow.mp hi).2.2
    rw [heq] at hhi
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have hsqrt_le : Real.sqrt t ≤ (t : ℝ) := sqrt_le_self_of_one_le (by omega : 1 ≤ t)
    have hle : (t : ℝ) ≤ Real.sqrt t := by linarith
    have hsq : (t : ℝ) ^ 2 ≤ (Real.sqrt t) ^ 2 := by nlinarith [Real.sqrt_nonneg (t : ℝ)]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ))] at hsq
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith

/-- For `t ≥ 4`, every middle index satisfies `2 ≤ i`. (`√t ≤ t/2` for `t ≥ 4`,
so `t/2 - √t/2 ≥ t/4 ≥ 1`.) -/
theorem two_le_of_four_le_window {t i : ℕ} (ht : 4 ≤ t) (hi : i ∈ middleWindow t) :
    2 ≤ i := by
  have hlo : (t : ℝ) / 2 - Real.sqrt t / 2 < (i : ℝ) := (mem_middleWindow.mp hi).2.1
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsqrt_le_half : Real.sqrt t ≤ (t : ℝ) / 2 := by
    have hstep : Real.sqrt t ≤ Real.sqrt ((t : ℝ) / 2 * ((t : ℝ) / 2)) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    rwa [Real.sqrt_mul_self (by positivity)] at hstep
  have h1 : (1 : ℝ) < (i : ℝ) := by linarith
  have h2 : (1 : ℕ) < i := by exact_mod_cast h1
  omega

/-- The hypothesis `hreg` of `lazy_lemma_6_3_closedOn`: for `t ≥ 4`, every middle index `i`
satisfies the three length-recomposition identities and bounds
`(i - 1) + (t - (i - 1)) = t`, `1 + (t - (i - 1) - 1) = t - (i - 1)` and `1 ≤ t - (i - 1) - 1`
(the `j` argument is unused, matching the shape of that hypothesis). -/
theorem middleWindow_hreg (t : ℕ) (ht : 4 ≤ t) :
    ∀ i ∈ middleWindow t, ∀ _j ∈ (middleWindow t).erase i,
      (i - 1 + (t - (i - 1)) = t) ∧
        (1 + (t - (i - 1) - 1) = t - (i - 1)) ∧
        (1 ≤ t - (i - 1) - 1) := by
  intro i hi j _hj
  obtain ⟨h1, _h2, h3, h4, _h5⟩ := middleWindow_regime hi
  have hlt : i < t := middleWindow_lt_of_two_le (by omega) hi
  exact ⟨h3, h4, by omega⟩

/-- Index bounds on the middle window: for `t ≥ 4`, every middle index `i` satisfies
`1 ≤ i ≤ t`, `1 ≤ i - 1` and `1 ≤ t - i`.

The further bounds `i - 1 ≤ ballRadius t` and `t - i ≤ ballRadius t` are false
for large `t`: e.g. at `t = 100`, `i = 55 ∈ middleWindow 100`
(since `50 - 5 = 45 < 55 ≤ 50 + 5 = 55`), but `i - 1 = 54 > ballRadius 100 = 50`.
The window half-width `√t/2` grows without bound while `ballRadius t ≈ t/2` only
tracks the window's center, so indices near the window's edge overshoot
`ballRadius t` once `t` is large.  The bounds that do hold (`i - 1` and `t - i` lie
within `√n` of `ballRadius t`) are `middleWindow_sqrt_size_prefix` /
`middleWindow_sqrt_size_suffix` below. -/
theorem middleWindow_hi_bounds (t : ℕ) (ht : 4 ≤ t) {i : ℕ} (hi : i ∈ middleWindow t) :
    1 ≤ i ∧ i ≤ t ∧ 1 ≤ i - 1 ∧ 1 ≤ t - i := by
  have h2i := two_le_of_four_le_window ht hi
  have hlt := middleWindow_lt_of_two_le (by omega) hi
  have hit : i ≤ t := (mem_middleWindow.mp hi).1
  exact ⟨by omega, hit, by omega, by omega⟩

/-! ## Size relations for the Eq. (9) side conditions -/

/-- `ballRadius t = (t+1)/2` (`Nat` division) satisfies `t/2 ≤ ballRadius t ≤ t/2 + 1/2`
as a real number. -/
theorem ballRadius_real_bounds (t : ℕ) :
    (t : ℝ) / 2 ≤ (ballRadius t : ℝ) ∧ (ballRadius t : ℝ) ≤ (t : ℝ) / 2 + 1 / 2 := by
  unfold ballRadius
  have h1 : t ≤ 2 * ((t + 1) / 2) := by omega
  have h2 : 2 * ((t + 1) / 2) ≤ t + 1 := by omega
  have h1' : (t : ℝ) ≤ 2 * (((t + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : 2 * (((t + 1) / 2 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h2
  constructor <;> linarith

/-- An explicit (generous, non-optimized) threshold ensuring `t` is large enough,
relative to a target real `n₀`, for the Eq. (9) window/ball-radius size relations
(`middleWindow_sqrt_size_prefix` / `middleWindow_sqrt_size_suffix`) to hold. -/
noncomputable def sizeThreshold (n₀ : ℝ) : ℕ :=
  max 100 (Nat.ceil ((3 * (max n₀ 0 + 1) + 10) ^ 2))

/-- Common core of the Eq. (9) size relations.  Given a real `n_r` sandwiched around
`t/2` with half-width `√t/2` and offset `c ∈ [0,1]` (`n_r` plays the role
of `i - 1` with `c = 1`, or `t - i` with `c = 0`), and `t` past `sizeThreshold
n₀`, the three size relations hold against `m₂ = ballRadius t`. -/
theorem size_relations_core {t : ℕ} {n₀ c n_r : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht : sizeThreshold n₀ ≤ t)
    (hlo : (t : ℝ) / 2 - Real.sqrt t / 2 - c ≤ n_r)
    (hhi : n_r ≤ (t : ℝ) / 2 + Real.sqrt t / 2 - c)
    (hn_le : n_r ≤ (t : ℝ)) :
    n₀ < n_r - Real.sqrt n_r ∧
      n_r - Real.sqrt n_r ≤ (ballRadius t : ℝ) ∧
      (ballRadius t : ℝ) < n_r + Real.sqrt n_r := by
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hs2 : Real.sqrt t ^ 2 = (t : ℝ) := Real.sq_sqrt ht_nonneg
  have hs_nonneg : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  have ht100 : (100 : ℕ) ≤ t := le_trans (le_max_left _ _) ht
  have ht100' : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
  have hs10 : (10 : ℝ) ≤ Real.sqrt t := by
    have h100 : Real.sqrt 100 ≤ Real.sqrt t := Real.sqrt_le_sqrt ht100'
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] at h100
  have hM0 : (0 : ℝ) ≤ max n₀ 0 := le_max_right _ _
  have hMn : n₀ ≤ max n₀ 0 := le_max_left _ _
  have hCnonneg : (0 : ℝ) ≤ 3 * (max n₀ 0 + 1) + 10 := by linarith
  have hTC : Nat.ceil ((3 * (max n₀ 0 + 1) + 10) ^ 2) ≤ t := le_trans (le_max_right _ _) ht
  have hTC' : ((3 * (max n₀ 0 + 1) + 10) ^ 2 : ℝ) ≤ (t : ℝ) := by
    have hc1' : ((3 * (max n₀ 0 + 1) + 10) ^ 2 : ℝ) ≤
        (Nat.ceil ((3 * (max n₀ 0 + 1) + 10) ^ 2) : ℝ) := Nat.le_ceil _
    have hc2' : (Nat.ceil ((3 * (max n₀ 0 + 1) + 10) ^ 2) : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast hTC
    linarith
  have hsC : 3 * (max n₀ 0 + 1) + 10 ≤ Real.sqrt t :=
    (Real.le_sqrt hCnonneg ht_nonneg).mpr hTC'
  have hsqrtn_le : Real.sqrt n_r ≤ Real.sqrt t := Real.sqrt_le_sqrt hn_le
  obtain ⟨hballlo, hballhi⟩ := ballRadius_real_bounds t
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hlo, hc1, hsqrtn_le, hsC, hMn, hM0, hs2, hs10]
  · have hsq : (n_r - (ballRadius t : ℝ)) ^ 2 ≤ n_r := by
      nlinarith [hhi, hc0, hballlo, hs2, hs10]
    have hstep := sub_sqrt_le_of_sq_le hsq
    linarith
  · have hsq : ((ballRadius t : ℝ) - n_r) ^ 2 < n_r := by
      nlinarith [hlo, hc1, hballhi, hs2, hs10]
    exact lt_add_sqrt_of_sq_lt hsq

/-- Eq. (9) size relations, prefix case (`n = i - 1`): for `t` past
`sizeThreshold n₀` and `i` in the middle window, `n₀ < n - √n ≤ ballRadius t <
n + √n`. -/
theorem middleWindow_sqrt_size_prefix (n₀ : ℝ) :
    ∀ t, sizeThreshold n₀ ≤ t → ∀ i ∈ middleWindow t,
      n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ∧
        ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ) ∧
        (ballRadius t : ℝ) <
          ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ) := by
  intro t ht i hi
  have h1 : 1 ≤ i := middleWindow_one_le hi
  obtain ⟨hit, hlo, hhi⟩ := mem_middleWindow.mp hi
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    have heq : i - 1 + 1 = i := by omega
    have heq' : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast heq
    linarith
  apply size_relations_core (t := t) (n₀ := n₀) (c := 1) (n_r := ((i - 1 : ℕ) : ℝ))
    (by norm_num) (le_refl 1) ht
  · rw [hcast]; linarith
  · rw [hcast]; linarith
  · rw [hcast]
    have : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hit
    linarith

/-- Eq. (9) size relations, suffix case (`n = t - i`): for `t` past
`sizeThreshold n₀` and `i` in the middle window, `n₀ < n - √n ≤ ballRadius t <
n + √n`. -/
theorem middleWindow_sqrt_size_suffix (n₀ : ℝ) :
    ∀ t, sizeThreshold n₀ ≤ t → ∀ i ∈ middleWindow t,
      n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ∧
        ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ) ∧
        (ballRadius t : ℝ) <
          ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ) := by
  intro t ht i hi
  obtain ⟨hit, hlo, hhi⟩ := mem_middleWindow.mp hi
  have hcast : ((t - i : ℕ) : ℝ) = (t : ℝ) - (i : ℝ) := by
    have heq : (t - i) + i = t := by omega
    have heq' : ((t - i : ℕ) : ℝ) + (i : ℝ) = (t : ℝ) := by exact_mod_cast heq
    linarith
  apply size_relations_core (t := t) (n₀ := n₀) (c := 0) (n_r := ((t - i : ℕ) : ℝ))
    (le_refl 0) (by norm_num) ht
  · rw [hcast]; linarith
  · rw [hcast]; linarith
  · rw [hcast]
    have h0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
    linarith

/-! ## The `hwin` arithmetic -/

/-- The arithmetic hypothesis `hwin` of `lazy_lemma_6_2On` with `c1 := c0^2/2`: for `t ≥ 4`,
`(c0^2/2) * √t ≤ c0^2 * |middleWindow t|`. -/
theorem hwin_of_card (c0 : ℝ) (t : ℕ) (ht : 4 ≤ t) (_hc0 : 0 < c0) :
    (c0 ^ 2 / 2) * Real.sqrt t ≤ c0 ^ 2 * ((middleWindow t).card : ℝ) := by
  have hcard := middleWindow_card_ge (t := t) (by omega : 1 ≤ t)
  have hs2 : (2 : ℝ) ≤ Real.sqrt t := by
    have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hstep : Real.sqrt 4 ≤ Real.sqrt t := Real.sqrt_le_sqrt ht4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hstep
  have hhalf : Real.sqrt t / 2 ≤ Real.sqrt t - 1 := by linarith
  have hfinal : Real.sqrt t / 2 ≤ ((middleWindow t).card : ℝ) := le_trans hhalf hcard
  nlinarith [mul_le_mul_of_nonneg_left hfinal (sq_nonneg c0)]

/-! ## The decay base `r = stay + move·(λ/2d)` -/

omit [Fintype S] [DecidableEq S] in
/-- The lazy-walk decay base `r = stay + move·(λ/2d)` is nonnegative, given
`d > 0` and `λ ≥ 0`. -/
theorem lazy_decay_base_nonneg (P : PoweringData V S) (hd : 0 < P.d)
    (lam : ℝ) (hlam0 : 0 ≤ lam) :
    0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) := by
  have hstay : 0 ≤ P.lazyStayProb := P.lazyStayProb_nonneg hd
  have hmove : 0 ≤ P.lazyMoveProb := P.lazyMoveProb_nonneg hd
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hfrac : 0 ≤ lam / (2 * P.d) := by positivity
  have hprod : 0 ≤ P.lazyMoveProb * (lam / (2 * P.d)) := mul_nonneg hmove hfrac
  linarith

omit [Fintype S] [DecidableEq S] in
/-- The lazy-walk decay base `r = stay + move·(λ/2d)` is strictly below `1`,
given `d ≥ 2` and `0 ≤ λ < 2d`.

The hypothesis `0 < P.d` would not suffice: at `d = 1`, `lazyMoveProb = 0`, so
`r = lazyStayProb = 1` regardless of `λ`, never `< 1`.  The minimal
hypothesis is `2 ≤ P.d`, which is also the hypothesis of `lazyMoveProb_pos`
(positivity of the move probability). -/
theorem lazy_decay_base_lt_one (P : PoweringData V S) (hd2 : 2 ≤ P.d)
    (lam : ℝ) (_hlam0 : 0 ≤ lam) (hlam : lam < 2 * P.d) :
    P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1 := by
  have hd : 0 < P.d := by omega
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hmove_pos : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  have hfrac_lt : lam / (2 * P.d) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hprod_lt : P.lazyMoveProb * (lam / (2 * P.d)) < P.lazyMoveProb * 1 :=
    mul_lt_mul_of_pos_left hfrac_lt hmove_pos
  have hsum : P.lazyStayProb + P.lazyMoveProb = 1 := P.lazy_stay_add_move
  linarith

/-! ## Move-concentration bounds on the whole window

The Eq. (9) bounds at the anchor, `selfLoop_eq9_count_bounds_anchor_v3`, take, after the
`τ` binder, the move-concentration side conditions `hmoveP`/`hmoveS` (the move-count
Chebyshev tail `n·p(1−p)/((ballRadius t) − p·n)²` is at most the target) and `hradP`/`hradS`
(`p·n < ballRadius t`).  This section proves them for every middle index once `t` is large: the
radius–mean gap is `≥ t/(4d)` (so the tail is `≤ 4d²/t → 0`), for the lazy-walk move
probability `p ≤ 1 − 1/d`. -/

/-- **Radius–mean gap (core).**  For `2 ≤ d`, `0 ≤ p ≤ 1 − 1/d`, `16d² ≤ t` and any length `x`
with `0 ≤ x ≤ t/2 + √t/2` (the middle-window length envelope), the gap between the ball radius
and the binomial mean `p·x` is at least `t/(4d)`:
`t/(4d) ≤ ballRadius t − p·x`.  (`radius ≥ t/2`, `p·x ≤ (1−1/d)(t/2+√t/2) ≤ t/2 + √t/2 − t/(2d)`,
gap `≥ t/(2d) − √t/2 ≥ t/(4d)` once `√t ≥ 4d`.) -/
theorem moveTail_radius_gap_core {t d : ℕ} {p x : ℝ} (hd2 : 2 ≤ d) (_hp0 : 0 ≤ p)
    (hpd : p ≤ 1 - 1 / (d : ℝ)) (ht : 16 * d ^ 2 ≤ t) (hxnn : 0 ≤ x)
    (hxub : x ≤ (t : ℝ) / 2 + Real.sqrt t / 2) :
    (t : ℝ) / (4 * (d : ℝ)) ≤ (ballRadius t : ℝ) - p * x := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hsnn : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hs2 : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt ht_nonneg
  have hsqt : 4 * (d : ℝ) ≤ Real.sqrt t := by
    have h16 : (4 * (d : ℝ)) ^ 2 ≤ (t : ℝ) := by
      have hcast : ((16 * d ^ 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      push_cast at hcast; nlinarith [hcast]
    exact (Real.le_sqrt (by positivity) ht_nonneg).mpr h16
  have hR : (t : ℝ) / 2 ≤ (ballRadius t : ℝ) := (ballRadius_real_bounds t).1
  have hdp : (d : ℝ) * p ≤ (d : ℝ) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hpd hd0.le
    have hcancel : (d : ℝ) * (1 - 1 / (d : ℝ)) = (d : ℝ) - 1 := by field_simp
    linarith [hmul, hcancel.le, hcancel.ge]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
  nlinarith [hR, hdp, hxnn, hxub, hsqt, hs2, hsnn, hd1,
    mul_nonneg hxnn (sub_nonneg.mpr hdp),
    mul_nonneg (sub_nonneg.mpr hxub) (by linarith [hd1] : (0 : ℝ) ≤ (d : ℝ) - 1),
    mul_nonneg hsnn (by linarith [hsqt, hd1] : (0 : ℝ) ≤ Real.sqrt t - 2 * ((d : ℝ) - 1))]

/-- **Move-count Chebyshev tail bound (core).**  With the radius–mean gap `≥ t/(4d)`
(`moveTail_radius_gap_core`) and numerator `x·p(1−p) ≤ t/4` (`p(1−p) ≤ 1/4`, `x ≤ t`), the
move-count tail is `≤ 4d²/t` (→ 0 as `t → ∞`), for `2 ≤ d`, `0 ≤ p ≤ 1`, `p ≤ 1 − 1/d`,
`16d² ≤ t`, `0 ≤ x ≤ t` and `x ≤ t/2 + √t/2`:
`x·p(1−p)/((ballRadius t) − p·x)² ≤ 4d²/t`. -/
theorem moveTail_le_core {t d : ℕ} {p x : ℝ} (hd2 : 2 ≤ d) (hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hpd : p ≤ 1 - 1 / (d : ℝ)) (ht : 16 * d ^ 2 ≤ t) (hxnn : 0 ≤ x) (hxt : x ≤ (t : ℝ))
    (hxub : x ≤ (t : ℝ) / 2 + Real.sqrt t / 2) :
    x * p * (1 - p) / ((ballRadius t : ℝ) - p * x) ^ 2 ≤ 4 * (d : ℝ) ^ 2 / (t : ℝ) := by
  have hdpos : 0 < d := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have h16 : 0 < 16 * d ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le h16 ht
  have hgap := moveTail_radius_gap_core hd2 hp0 hpd ht hxnn hxub
  have hgap' : (t : ℝ) ≤ ((ballRadius t : ℝ) - p * x) * (4 * (d : ℝ)) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mp hgap
  have hgap0 : 0 < (ballRadius t : ℝ) - p * x := by
    have hpos : 0 < (t : ℝ) / (4 * (d : ℝ)) := by positivity
    linarith [hgap]
  have hgap2 : 0 < ((ballRadius t : ℝ) - p * x) ^ 2 := by positivity
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hnum : x * p * (1 - p) ≤ (t : ℝ) / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hp1p hxnn, hxt, hxnn]
  rw [div_le_div_iff₀ hgap2 ht0]
  nlinarith [hnum, hgap', hgap0, ht0.le, mul_nonneg (sub_nonneg.mpr hnum) ht0.le,
    mul_le_mul hgap' hgap' ht0.le
      (by positivity : (0 : ℝ) ≤ ((ballRadius t : ℝ) - p * x) * (4 * (d : ℝ)))]

/-- **Move-concentration on the whole window.**  For the lazy-walk move
probability `0 ≤ p ≤ 1 − 1/d` (`2 ≤ d`) and any target slack `ε > 0`, there is a threshold `T`
past which every middle index `i` satisfies both the prefix and suffix move-tail bounds
(`≤ ε`) and radius conditions (`p·(i−1) < ballRadius t`, `p·(t−i) < ballRadius t`).  These supply
the hypotheses `hmoveP`/`hmoveS`/`hradP`/`hradS` of `selfLoop_eq9_count_bounds_anchor_v3` and
`lazy_expectNiOn_ge_v3` (with `ε := τ/(4|S|)`) for the whole window.  `T := max (16d²)
⌈4d²/ε⌉` (the cores need `16d² ≤ t`; `⌈4d²/ε⌉ ≤ t` gives `4d²/t ≤ ε`). -/
theorem moveTail_eventually {d : ℕ} {p : ℝ} (hd2 : 2 ≤ d) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpd : p ≤ 1 - 1 / (d : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ i ∈ middleWindow t,
      ((i - 1 : ℕ) : ℝ) * p * (1 - p)
          / ((ballRadius t : ℝ) - p * ((i - 1 : ℕ) : ℝ)) ^ 2 ≤ ε ∧
      p * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ) ∧
      ((t - i : ℕ) : ℝ) * p * (1 - p)
          / ((ballRadius t : ℝ) - p * ((t - i : ℕ) : ℝ)) ^ 2 ≤ ε ∧
      p * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ) := by
  refine ⟨max (16 * d ^ 2) (Nat.ceil (4 * (d : ℝ) ^ 2 / ε)), ?_⟩
  intro t hT i hi
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have ht16 : 16 * d ^ 2 ≤ t := le_trans (le_max_left _ _) hT
  have htc : Nat.ceil (4 * (d : ℝ) ^ 2 / ε) ≤ t := le_trans (le_max_right _ _) hT
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have h16 : 0 < 16 * d ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le h16 ht16
  have hle : i ≤ t := (mem_middleWindow.mp hi).1
  have hib : (i : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := (mem_middleWindow.mp hi).2.2
  have hlo : (t : ℝ) / 2 - Real.sqrt t / 2 < (i : ℝ) := (mem_middleWindow.mp hi).2.1
  have hiP_nn : (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hiP_i : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
  have hiP_ub : ((i - 1 : ℕ) : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := le_trans hiP_i hib
  have hiP_t : ((i - 1 : ℕ) : ℝ) ≤ (t : ℝ) := le_trans hiP_i (by exact_mod_cast hle)
  have hiScast : ((t - i : ℕ) : ℝ) = (t : ℝ) - (i : ℝ) := by
    have heq : (t - i) + i = t := by omega
    have hcast : ((t - i : ℕ) : ℝ) + (i : ℝ) = (t : ℝ) := by exact_mod_cast heq
    linarith
  have hiS_nn : (0 : ℝ) ≤ ((t - i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hiS_ub : ((t - i : ℕ) : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := by
    rw [hiScast]; linarith
  have hiS_t : ((t - i : ℕ) : ℝ) ≤ (t : ℝ) := by
    rw [hiScast]; have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  have hεt : 4 * (d : ℝ) ^ 2 / (t : ℝ) ≤ ε := by
    have hceil : (4 * (d : ℝ) ^ 2 / ε) ≤ (t : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast htc)
    rw [div_le_iff₀ hε] at hceil
    rw [div_le_iff₀ ht0]
    linarith [hceil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (moveTail_le_core hd2 hp0 hp1 hpd ht16 hiP_nn hiP_t hiP_ub) hεt
  · have hgap := moveTail_radius_gap_core hd2 hp0 hpd ht16 hiP_nn hiP_ub
    have hpos : 0 < (t : ℝ) / (4 * (d : ℝ)) := by positivity
    linarith [hgap]
  · exact le_trans (moveTail_le_core hd2 hp0 hp1 hpd ht16 hiS_nn hiS_t hiS_ub) hεt
  · have hgap := moveTail_radius_gap_core hd2 hp0 hpd ht16 hiS_nn hiS_ub
    have hpos : 0 < (t : ℝ) / (4 * (d : ℝ)) := by positivity
    linarith [hgap]

/-! ## The constants `c` and `c₂` of the moment bounds

The self-loop amplification theorem needs two more numerical facts beyond the
window/decay facts above:

* `exists_bridge_const` — for the constant-choice side condition
  `hS : 2·p(1−p)/(c−p)² ≤ 1/(2|S|)` of the first-moment bound `lazy_expectNiOn_ge_v3`, an
  explicit witness `c` (take `c := p + √(4·p(1−p)·|S|)`, so `(c−p)² = 4p(1−p)|S|` and the left
  side equals `1/(2|S|)`).
* `henv_arith` — the sparse case of the envelope hypothesis `henv` of
  `lazy_lemma_6_3_closedOn`: with `|I| ≤ √t+1`, `0 ≤ ρ`, `ρ·t ≤ 1` and the decay base `r < 1`,
  the quadratic envelope is dominated by `(6 + 4/(1−r))·√t·ρ`, giving `c₂ := 6 + 4/(1−r)`. -/

/-- **Bridge constant existence.**  For `0 < p < 1` and any positive `N`, there is a
`c > p` with `2·p(1−p)/(c−p)² ≤ 1/(2N)`.  Witness `c := p + √(4·p(1−p)·N)`, where
`(c−p)² = 4·p(1−p)·N`, so the LHS equals `1/(2N)` exactly. -/
theorem exists_bridge_const {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) (hN : 0 < N) :
    ∃ c : ℝ, p < c ∧ 2 * p * (1 - p) / (c - p) ^ 2 ≤ 1 / (2 * (N : ℝ)) := by
  have h1p : 0 < 1 - p := by linarith
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set A : ℝ := 4 * p * (1 - p) * (N : ℝ) with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have hsqrtpos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
  refine ⟨p + Real.sqrt A, by linarith [hsqrtpos], ?_⟩
  have hsq : (p + Real.sqrt A - p) ^ 2 = A := by
    rw [show p + Real.sqrt A - p = Real.sqrt A by ring, Real.sq_sqrt hApos.le]
  rw [hsq]
  have hval : 2 * p * (1 - p) / A = 1 / (2 * (N : ℝ)) := by
    rw [hA]; field_simp; ring
  rw [hval]

/-- **Sparse-case envelope bound.**  With `L := |I| ≤ √t + 1` (`0 ≤ L`),
`0 ≤ ρ`, `ρ·t ≤ 1` (the sparse density `ρ ≤ 1/t`), and decay base `r` with `0 < 1 − r`,
the envelope of `lazy_lemma_6_3_closedOn` is dominated:

  `L·ρ + (L²·ρ² + L·ρ·(2/(1−r))) ≤ (6 + 4/(1−r))·√t·ρ`.

Bounds: `L ≤ 2√t`, so `L·ρ ≤ 2√t·ρ`; `L²·ρ² ≤ 4t·ρ² ≤ 4ρ ≤ 4√t·ρ` (using `ρ·t ≤ 1`,
`√t ≥ 1`); `L·ρ·(2/(1−r)) ≤ 2√t·ρ·(2/(1−r))`. -/
theorem henv_arith (L ρ r : ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hL0 : 0 ≤ L) (hLub : L ≤ Real.sqrt t + 1) (hρ0 : 0 ≤ ρ) (hρt : ρ * (t : ℝ) ≤ 1)
    (hr : 0 < 1 - r) :
    L * ρ + (L ^ 2 * ρ ^ 2 + L * ρ * (2 / (1 - r)))
      ≤ (6 + 4 / (1 - r)) * Real.sqrt t * ρ := by
  set s := Real.sqrt t with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (t : ℝ) := by rw [hsdef]; exact Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    rw [hsdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  set w := 2 / (1 - r) with hwdef
  have hw0 : 0 ≤ w := by rw [hwdef]; positivity
  have h4w : 4 / (1 - r) = 2 * w := by rw [hwdef]; ring
  rw [h4w]
  have hL2s : L ≤ 2 * s := by nlinarith [hLub, hs1]
  have hρs2 : ρ * s ^ 2 ≤ 1 := by rw [hs2]; exact hρt
  have hb1 : L * ρ ≤ 2 * s * ρ := mul_le_mul_of_nonneg_right hL2s hρ0
  have hb3 : L * ρ * w ≤ 2 * s * ρ * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL2s hρ0) hw0
  have hLsq : L ^ 2 ≤ 4 * s ^ 2 := by nlinarith [hL2s, hL0, hs0]
  have hb2a : L ^ 2 * ρ ^ 2 ≤ 4 * s ^ 2 * ρ ^ 2 := by nlinarith [hLsq, sq_nonneg ρ]
  have hb2b : 4 * s ^ 2 * ρ ^ 2 ≤ 4 * ρ := by
    nlinarith [mul_le_mul_of_nonneg_right hρs2 hρ0, hρ0]
  have hb2c : 4 * ρ ≤ 4 * s * ρ := by nlinarith [hs1, hρ0]
  have hb2 : L ^ 2 * ρ ^ 2 ≤ 4 * s * ρ := le_trans hb2a (le_trans hb2b hb2c)
  calc L * ρ + (L ^ 2 * ρ ^ 2 + L * ρ * w)
      ≤ 2 * s * ρ + (4 * s * ρ + 2 * s * ρ * w) := by linarith [hb1, hb2, hb3]
    _ = (6 + 2 * w) * s * ρ := by ring

end PoweringData
end
end PCP.Dinur
