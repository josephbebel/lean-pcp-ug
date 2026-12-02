import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.AroraSudan.Lemma5CS
import PCP.HarshaSudan.Lemma6
import PCP.HarshaSudan.Schedule

/-!
# Harsha–Sudan, Theorem 2: `SAT ∈ PCP_{1,½+μ}[(3+ε) log n, 16]`

This file proves the main result of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

> **Theorem 2** For every `ε, μ > 0`, `SAT ∈ PCP_{1,½+μ}[(3+ε) log n, 16]`.

> **Proof of Theorem 2:** The proof is straightforward given the above lemmas. We first apply
> Lemma 4 to get a 3-prover MIP for SAT, then apply Lemma 5 twice to get a 6- and then a 9-prover
> MIP for SAT. The answer size in the final stage is poly log log log n. Applying Lemma 6 at this
> stage we obtain a 16-query PCP for SAT; and the total randomness in all stages remains
> `(3+ε) log n`.

`theorem2` proves the statement with randomness `(6+ε) log n`. It instantiates
`theorem2_of_lemma4_cube`, which carries out the proof above
from any 3-prover MIP for SAT with randomness `(b + ε) log n`.

## Outline of `theorem2_of_lemma4_cube`

* `PCP.HarshaSudan.lemma6 9 _ μ` supplies the soundness `γ > 0` that the 9-prover MIP must have,
  and the randomness constant `K`; the query count is `9 + 7 = 16`.
* `PCP.HarshaSudan.lemma5_cs` is applied at `p = 3` and then at `p = 6`; its soundness is chosen
  backwards from `γ`.  Lemma 5 at `p` maps soundness `x` to `α·x^{1/(2p+2)}`, so the input
  soundness of the `p = 6` step is `α₃·δ^{14}` and that of the `p = 3` step is `δ^{112}`, where
  `δ` is at most `γ/(α₆·α₃^{1/14})` (`theorem2_exponent_p3`, `theorem2_const_p6`).
* The base 3-prover MIP is applied with randomness slack `ε/2` and soundness `δ^{112}`.
* The randomness bound uses `PCP.HarshaSudan.exists_schedule_bound` for the `K·2^{9a}` term of
  Lemma 6, and the `Nat.clog` estimates of this file (`exists_clog_step`, `exists_loglog_le`) for
  the two `c₁ log a` terms of Lemma 5.

The randomness accounting is: with `L n := log n`,

`r_final = r₀ + c₁⁽³⁾ log a₀ + c₁⁽⁶⁾ log a₁ + K·2^{9 a₂}
        ≤ (b + ε/2) L + (ε/6) L + (ε/6) L + (ε/6) L = (b + ε) L`,

each of the last three terms being `o(log n)` because `a₀ = poly log n`, hence
`a₁ = poly log log n` (one `Nat.clog`), hence `a₂ = poly log log log n` (a second `Nat.clog`),
which is the paper's "The answer size in the final stage is poly log log log n."

## Formalization choices

* **The randomness bound is asymptotic** (`∃ N, ∀ n ≥ N`), matching the paper's own "for
  sufficiently large `n`" (proof of Lemma 4) and the form of `lemma4`.
* **`Real.log n`, not `PCP.logInputSize n`, in the intermediate estimates.** These are
  iterated-logarithm asymptotics where the base is irrelevant; `Real.log n ≤ logInputSize n`
  for `n ≥ 2` (because `Real.log 2 < 1`), so every bound proved against `Real.log n` transfers to
  `logInputSize n` (`logInputSize_ge_log`).
* **`Nat.clog 2 (a + 2)` for `log a`**, the convention of `PCP.HarshaSudan.lemma5_cs`.
  `clog_le_logb_add_one` converts back to `Real.log`.

## The paper's coefficient

`PCP.HarshaSudan.Obstruction.paper_schedule_infeasible` shows that the paper's construction
cannot reach the printed `(3+ε) log n` bound. A construction attaining that bound remains open
in this development.
-/

namespace PCP.HarshaSudan
section

open Filter Asymptotics

noncomputable section

/-! ## `Nat.clog` versus `Real.log` -/

/-- `Nat.clog 2 (a+2) ≤ log₂(a+2) + 1`: the conversion from `PCP.HarshaSudan.lemma5_cs`'s integer
bit-count convention back to real logarithms. -/
theorem clog_le_logb_add_one (a : ℕ) :
    (Nat.clog 2 (a + 2) : ℝ) ≤ Real.log ((a : ℝ) + 2) / Real.log 2 + 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hane : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hloga : (0 : ℝ) ≤ Real.log ((a : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  set M : ℕ := Nat.clog 2 (a + 2) with hM
  have key : ((M : ℝ) - 1) * Real.log 2 ≤ Real.log ((a : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0]
      push_cast
      nlinarith
    · have hlt : 2 ^ (M - 1) < a + 2 :=
        Nat.pow_pred_clog_lt_self 2 (x := a + 2) (by omega)
      have hltR : (2 : ℝ) ^ (M - 1) < (a : ℝ) + 2 := by
        have h := (Nat.cast_lt (α := ℝ)).mpr hlt
        push_cast at h
        exact h
      have hle : Real.log ((2 : ℝ) ^ (M - 1)) ≤ Real.log ((a : ℝ) + 2) :=
        Real.log_le_log (by positivity) hltR.le
      rw [Real.log_pow] at hle
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        have : (1 : ℕ) ≤ M := hMpos
        push_cast [Nat.cast_sub this]
        ring
      rwa [hcast] at hle
  rw [div_add' _ _ _ (ne_of_gt hlog2), le_div_iff₀ hlog2]
  nlinarith

/-- **One step of the answer-size schedule.**  If an answer length `a` is bounded by `c · g^k` for
a scale `g → ∞`, then after one `Nat.clog` (i.e. after one application of
`PCP.HarshaSudan.lemma5_cs`, whose randomness overhead is `c₁ · Nat.clog 2 (a+2)`) the resulting
quantity is `O(log g)`.

Applied with `g = log n` this says "`a₀ = poly log n` ⟹ `log a₀ = O(log log n)`", and applied
with `g = log log n` it says "`a₁ = poly log log n` ⟹ `log a₁ = O(log log log n)`" — the two
steps of the proof of Theorem 2's "The answer size in the final stage is poly log log log n". -/
theorem exists_clog_step (c k : ℝ) (hc : 0 < c) {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ a : ℕ,
      (a : ℝ) ≤ c * g n ^ k → (Nat.clog 2 (a + 2) : ℝ) ≤ C * Real.log (g n) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set k' : ℝ := max k 0 with hk'def
  have hk' : (0 : ℝ) ≤ k' := le_max_right _ _
  have hkk' : k ≤ k' := le_max_left _ _
  have hlc : (0 : ℝ) ≤ Real.log (c + 2) := Real.log_nonneg (by linarith)
  refine ⟨(Real.log (c + 2) + k') / Real.log 2 + 1, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg.eventually_ge_atTop (Real.exp 1))
  refine ⟨N, fun n hn a ha => ?_⟩
  set x : ℝ := g n with hxdef
  have hex : Real.exp 1 ≤ x := hN n hn
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 1) hex
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hex
    rwa [Real.log_exp] at h
  have hx1 : (1 : ℝ) ≤ x := by
    have := Real.exp_one_gt_d9
    linarith
  have hxk : x ^ k ≤ x ^ k' := Real.rpow_le_rpow_of_exponent_le hx1 hkk'
  have hxk'1 : (1 : ℝ) ≤ x ^ k' := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hk'
    rwa [Real.rpow_zero] at h
  have ha2 : (a : ℝ) + 2 ≤ (c + 2) * x ^ k' := by nlinarith
  have hlogle : Real.log ((a : ℝ) + 2) ≤ Real.log (c + 2) + k' * Real.log x := by
    have h1 : Real.log ((a : ℝ) + 2) ≤ Real.log ((c + 2) * x ^ k') :=
      Real.log_le_log (by positivity) ha2
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hxpos] at h1
  have hkey : Real.log ((a : ℝ) + 2) ≤ (Real.log (c + 2) + k') * Real.log x := by nlinarith
  have h5 := clog_le_logb_add_one a
  have hdiv : Real.log ((a : ℝ) + 2) / Real.log 2
      ≤ ((Real.log (c + 2) + k') * Real.log x) / Real.log 2 := by gcongr
  have hfin : ((Real.log (c + 2) + k') * Real.log x) / Real.log 2 + 1
      ≤ ((Real.log (c + 2) + k') / Real.log 2 + 1) * Real.log x := by
    have : ((Real.log (c + 2) + k') / Real.log 2 + 1) * Real.log x
        = ((Real.log (c + 2) + k') * Real.log x) / Real.log 2 + Real.log x := by
      field_simp
    rw [this]
    linarith
  linarith

/-! ## `log log n = o(log n)` -/

/-- `C · log log n ≤ ε · log n` for all large `n`: the estimate that absorbs Lemma 5's
`c₁ log a` randomness overhead into Theorem 2's `ε log n` slack.  Immediate from
`Real.isLittleO_log_id_atTop` composed with `Real.log → ∞`. -/
theorem exists_loglog_le (C ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → C * Real.log (Real.log n) ≤ ε * Real.log n := by
  have hcomp : (fun x : ℝ => Real.log (Real.log x)) =o[atTop] (fun x : ℝ => Real.log x) :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hc : (0 : ℝ) < ε / (|C| + 1) := by positivity
  have hev := hcomp.bound hc
  have hev1 : ∀ᶠ x : ℝ in atTop, (0 : ℝ) ≤ Real.log x := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.log_nonneg hx
  have hevN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hev.and hev1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevN
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hb, hpos⟩ := hN n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at hb
  have h1 : C * Real.log (Real.log n) ≤ |C| * |Real.log (Real.log n)| := by
    calc C * Real.log (Real.log n) ≤ |C * Real.log (Real.log n)| := le_abs_self _
      _ = |C| * |Real.log (Real.log n)| := abs_mul _ _
  have h2 : |C| * |Real.log (Real.log n)| ≤ |C| * (ε / (|C| + 1) * Real.log n) :=
    mul_le_mul_of_nonneg_left hb (abs_nonneg C)
  have h3 : |C| * (ε / (|C| + 1) * Real.log n) ≤ ε * Real.log n := by
    have hle : |C| * (ε / (|C| + 1)) ≤ ε := by
      rw [mul_div_assoc'] at *
      rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg C, hε.le]
    nlinarith [abs_nonneg C, hpos]
  linarith

/-- The triple-logarithm form of `exists_loglog_le`, used for Lemma 5's *second* application
(whose answer size is already `poly log log n`, so its `log a` overhead is `O(log log log n)`). -/
theorem exists_logloglog_le (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      C * Real.log (Real.log (Real.log n)) ≤ ε * Real.log n := by
  obtain ⟨N₁, hN₁⟩ := exists_loglog_le C ε hε
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log n) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  have h3 : Real.log (Real.log (Real.log n)) ≤ Real.log (Real.log n) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  nlinarith

/-! ## `PCP.logInputSize` versus `Real.log` -/

theorem logInputSize_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    PCP.logInputSize n = Real.log n / Real.log 2 := by
  unfold PCP.logInputSize
  rw [show Nat.max n 2 = n from Nat.max_eq_left hn]

theorem log_le_logInputSize {n : ℕ} (hn : 2 ≤ n) :
    Real.log n ≤ PCP.logInputSize n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [logInputSize_eq_of_two_le hn, le_div_iff₀ hlog2]
  nlinarith

theorem logInputSize_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    PCP.logInputSize n ≤ 2 * Real.log n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [logInputSize_eq_of_two_le hn, div_le_iff₀ hlog2]
  nlinarith

/-! ## The soundness exponents of the two `PCP.HarshaSudan.lemma5_cs` applications -/

/-- Lemma 5 at `p = 3` raises soundness to the power `1/(2·3+2) = 1/8`, so an input soundness of
`γ^112` produces `γ^14` (the first application in the proof of Theorem 2). -/
theorem theorem2_exponent_p3 {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ (112 : ℕ)) ^ ((1 : ℝ) / (2 * ((3 : ℕ) : ℝ) + 2)) = γ ^ (14 : ℕ) := by
  rw [← Real.rpow_natCast γ 112, ← Real.rpow_mul hγ.le, ← Real.rpow_natCast γ 14]
  norm_num

/-- Lemma 5 at `p = 6` raises soundness to the power `1/(2·6+2) = 1/14`, so an input soundness of
`γ^14` produces `γ`.  The proof of Theorem 2 uses the form `theorem2_const_p6`, which also
carries Lemma 5's constant `α`. -/
theorem theorem2_exponent_p6 {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ (14 : ℕ)) ^ ((1 : ℝ) / (2 * ((6 : ℕ) : ℝ) + 2)) = γ := by
  rw [← Real.rpow_natCast γ 14, ← Real.rpow_mul hγ.le]
  norm_num

/-! ### Absorbing Lemma 5's soundness constants (`PCP/HarshaSudan/ERRATA.md` E166)

`PCP.HarshaSudan.lemma5_cs` produces soundness `α·ε^{1/(2p+2)}`, not `ε^{1/(2p+2)}`.  Chaining
the lemma twice therefore ends at `α₆·α₃^{1/14}·δ` rather than `δ`, so the base soundness given
to Lemma 4 must be shrunk to absorb both constants.  This is possible because `α` is quantified
before `ε` in `lemma5_cs`: the two constants are known before the base soundness is chosen.

Writing `β = α₆·α₃^{1/14}` and taking `δ ≤ γ/β`, feeding Lemma 4 the soundness `δ^112` makes the
chain end at soundness at most `γ`, which is what Lemma 6 takes as input. -/

/-- The second application's constant, pulled out of the `1/14` power. -/
theorem theorem2_const_p6 {δ α₃ α₆ : ℝ} (hδ : 0 < δ) (hα₃ : 0 < α₃) :
    α₆ * (α₃ * δ ^ (14 : ℕ)) ^ ((1 : ℝ) / (2 * ((6 : ℕ) : ℝ) + 2)) =
      α₆ * α₃ ^ ((1 : ℝ) / 14) * δ := by
  have h14 : (1 : ℝ) / (2 * ((6 : ℕ) : ℝ) + 2) = (1 : ℝ) / 14 := by norm_num
  have hpow : (δ ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) = δ := by
    rw [← Real.rpow_natCast δ 14, ← Real.rpow_mul hδ.le]
    norm_num
  rw [h14, Real.mul_rpow hα₃.le (by positivity), hpow]
  ring

/-- `β·(γ/β) = γ`; with `δ ≤ γ/β` it gives `β·δ ≤ γ` in the proof of Theorem 2. -/
theorem theorem2_beta_cancel {γ β : ℝ} (hβ : 0 < β) : β * (γ / β) = γ := by
  field_simp

/-! ## Chaining the answer-size schedule -/

/-- Chaining an answer-size bound `a' ≤ c₂ · M^{c₃}` (`PCP.HarshaSudan.lemma5_cs`'s conclusion,
with `M` the integer bit-count `Nat.clog 2 (a+2)`) through a real bound `M ≤ C · g` on that
bit-count. -/
theorem answer_pow_chain {a' c₂ c₃ M : ℕ} {C g : ℝ}
    (ha : a' ≤ c₂ * M ^ c₃) (hM : (M : ℝ) ≤ C * g) :
    (a' : ℝ) ≤ ((c₂ : ℝ) * C ^ c₃) * g ^ ((c₃ : ℕ) : ℝ) := by
  have h1 : (a' : ℝ) ≤ (c₂ : ℝ) * (M : ℝ) ^ c₃ := by exact_mod_cast ha
  have h2 : (M : ℝ) ^ c₃ ≤ (C * g) ^ c₃ :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hM c₃
  have h3 : ((c₂ : ℝ) * C ^ c₃) * g ^ ((c₃ : ℕ) : ℝ) = (c₂ : ℝ) * (C * g) ^ c₃ := by
    rw [Real.rpow_natCast, mul_pow]
    ring
  rw [h3]
  exact h1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) c₂])

/-- Rescaling a `poly logInputSize n` answer bound into a `poly (Real.log n)` one, so that all
the `Nat.clog` estimates can be stated with natural logarithms (see the module docstring). -/
theorem answer_bound_log {c k : ℝ} (hc : 0 < c) :
    ∃ c' k' : ℝ, 0 < c' ∧ 0 ≤ k' ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℕ,
      (a : ℝ) ≤ c * PCP.logInputSize n ^ k → (a : ℝ) ≤ c' * Real.log n ^ k' := by
  refine ⟨c * 2 ^ (max k 0), max k 0, by positivity, le_max_right _ _, ?_⟩
  intro n hn a ha
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by linarith)
  have hL1 : (1 : ℝ) ≤ PCP.logInputSize n := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hmono : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2
    rw [logInputSize_eq_of_two_le hn, le_div_iff₀ hlog2]
    linarith
  have hstep1 : PCP.logInputSize n ^ k ≤ PCP.logInputSize n ^ (max k 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hstep2 : PCP.logInputSize n ^ (max k 0) ≤ (2 * Real.log n) ^ (max k 0) :=
    Real.rpow_le_rpow (by linarith) (logInputSize_le_two_log hn) (le_max_right _ _)
  have hstep3 : (2 * Real.log n) ^ (max k 0) = 2 ^ (max k 0) * Real.log n ^ (max k 0) :=
    Real.mul_rpow (by norm_num) hlogn
  have : PCP.logInputSize n ^ k ≤ 2 ^ (max k 0) * Real.log n ^ (max k 0) := by
    rw [← hstep3]; linarith
  calc (a : ℝ) ≤ c * PCP.logInputSize n ^ k := ha
    _ ≤ c * (2 ^ (max k 0) * Real.log n ^ (max k 0)) := by nlinarith
    _ = c * 2 ^ (max k 0) * Real.log n ^ (max k 0) := by ring

/-! ## Tendsto facts for the three logarithm levels -/

theorem tendsto_log_nat : Filter.Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_loglog_nat :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

/-! ## Theorem 2 -/


/-- **Theorem 2 from a base 3-prover MIP.**  Suppose that for all `ε', μ' > 0` there is a
3-prover MIP for 3SAT (with Definition 5's decision-circuit-size bound) with perfect completeness,
soundness `μ'`, randomness eventually at most `(base + ε') log n` and answer size
`poly(log n)`.  Then for all `ε, μ > 0`, 3SAT has a 16-query PCP with perfect completeness,
soundness `½ + μ` and randomness eventually at most `(base + ε) log n`.

The circuit-size bound is used by both Arora–Sudan compositions (`lemma5_cs`) and dropped only
before Lemma 6. -/
theorem theorem2_of_lemma4_cube (base ε μ : ℝ) (hε : 0 < ε) (hμ : 0 < μ)
    (hbase : ∀ ε' μ' : ℝ, 0 < ε' → 0 < μ' →
      ∃ (r a size : ℕ → ℕ) (N : ℕ) (c k : ℝ), 0 < c ∧
        (∀ n ≥ N, (r n : ℝ) ≤ (base + ε') * PCP.logInputSize n) ∧
        (∀ n ≥ N, (a n : ℝ) ≤ c * PCP.logInputSize n ^ k) ∧
        Nonempty (AroraSudan.MIPMembershipCube.{0} 3 PCP.SizedThreeSAT
          (fun _ => PCP.sizedThreeSATSatisfiable) μ' r a size)) :
    ∃ (r : ℕ → ℕ) (N : ℕ),
      (∀ n ≥ N, (r n : ℝ) ≤ (base + ε) * PCP.logInputSize n) ∧
      Nonempty (PCPMembership PCP.SizedThreeSAT
        (fun _ => PCP.sizedThreeSATSatisfiable) 1 (1/2 + μ) r (fun _ => 16)) := by
  classical
  obtain ⟨γ, hγ, K, h6⟩ := lemma6.{0} 9 (by norm_num) μ hμ
  obtain ⟨α₃, hα₃, h5a⟩ := lemma5_cs 3
  obtain ⟨α₆, hα₆, h5b⟩ := lemma5_cs 6
  set β : ℝ := α₆ * α₃ ^ ((1 : ℝ) / 14) with hβdef
  have hβ : 0 < β := by rw [hβdef]; positivity
  set δ : ℝ := min (γ / β) (min 1 (1 / α₃)) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (by positivity) (lt_min one_pos (by positivity))
  have hδγ : δ ≤ γ / β := by rw [hδdef]; exact min_le_left _ _
  have hδone : δ ≤ 1 := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδα : δ ≤ 1 / α₃ := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hδ14 : δ ^ (14 : ℕ) ≤ δ := by
    calc
      δ ^ (14 : ℕ) = δ ^ (13 : ℕ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le hδone) hδ.le
      _ = δ := one_mul _
  have hαδ : α₃ * δ ≤ 1 := by
    calc
      α₃ * δ ≤ α₃ * (1 / α₃) := mul_le_mul_of_nonneg_left hδα hα₃.le
      _ = 1 := by field_simp
  have hinput6 : α₃ * δ ^ (14 : ℕ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ14 hα₃.le).trans hαδ
  have hinput3 : δ ^ (112 : ℕ) ≤ 1 := pow_le_one₀ hδ.le hδone
  obtain ⟨r₀, a₀, size₀, N₀, c, k, hc, hr₀, ha₀, hM₀⟩ :=
    hbase (ε / 2) (δ ^ (112 : ℕ)) (by linarith) (by positivity)
  obtain ⟨c₁₃, c₂₃, c₃₃, hc₂₃, r₁, a₁, size₁, hr₁, ha₁, hM₁⟩ :=
    h5a (δ ^ (112 : ℕ)) (by positivity) hinput3
      PCP.SizedThreeSAT (fun _ => PCP.sizedThreeSATSatisfiable)
      r₀ a₀ size₀ hM₀
  rw [theorem2_exponent_p3 hδ] at hM₁
  obtain ⟨c₁₆, c₂₆, c₃₆, hc₂₆, r₂, a₂, size₂, hr₂, ha₂, hM₂⟩ :=
    h5b (α₃ * δ ^ (14 : ℕ)) (by positivity) hinput6
      PCP.SizedThreeSAT (fun _ => PCP.sizedThreeSATSatisfiable)
      r₁ a₁ size₁ hM₁
  rw [theorem2_const_p6 hδ hα₃, ← hβdef] at hM₂
  have hβδ : β * δ ≤ γ := by
    calc
      β * δ ≤ β * (γ / β) := mul_le_mul_of_nonneg_left hδγ hβ.le
      _ = γ := theorem2_beta_cancel hβ
  obtain ⟨M₂⟩ := hM₂
  let M₂' : MIPMembership.{0} 9 PCP.SizedThreeSAT
      (fun _ => PCP.sizedThreeSATSatisfiable) 1 γ r₂ a₂ :=
    M₂.membership.mono le_rfl hβδ (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨MP⟩ :=
    h6 PCP.SizedThreeSAT (fun _ => PCP.sizedThreeSATSatisfiable) r₂ a₂ ⟨M₂'⟩
  have hc₂₃R : (0 : ℝ) < (c₂₃ : ℝ) := by exact_mod_cast hc₂₃
  obtain ⟨c', k', hc', hk', hscale⟩ := answer_bound_log (c := c) (k := k) hc
  obtain ⟨C₀, hC₀, N₁, hclog₀⟩ := exists_clog_step c' k' hc' tendsto_log_nat
  obtain ⟨C₁, hC₁, N₂, hclog₁⟩ :=
    exists_clog_step ((c₂₃ : ℝ) * C₀ ^ c₃₃) ((c₃₃ : ℕ) : ℝ) (by positivity) tendsto_loglog_nat
  obtain ⟨N₃, hsched⟩ :=
    exists_schedule_bound 9 K (⌈(c₂₆ : ℝ) * C₁ ^ c₃₆⌉₊ + 1) c₃₆ (ε / 6) (by linarith)
  obtain ⟨N₄, hB⟩ := exists_loglog_le ((c₁₃ : ℝ) * C₀) (ε / 6) (by linarith)
  obtain ⟨N₅, hCc⟩ :=
    exists_logloglog_le ((c₁₆ : ℝ) * C₁) (ε / 6) (by positivity) (by linarith)
  obtain ⟨N₆, hN₆⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_loglog_nat).eventually_ge_atTop 0)
  refine ⟨fun n => r₂ n + K * 2 ^ (9 * a₂ n),
    N₀ + N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + 2, ?_, ⟨MP⟩⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hlogle : Real.log n ≤ PCP.logInputSize n := log_le_logInputSize hn2
  have hlogn0 : (0 : ℝ) ≤ Real.log n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact Real.log_nonneg (by linarith)
  have hA0 : (a₀ n : ℝ) ≤ c' * Real.log n ^ k' :=
    hscale n hn2 (a₀ n) (ha₀ n (by omega))
  have hK0 : (Nat.clog 2 (a₀ n + 2) : ℝ) ≤ C₀ * Real.log (Real.log n) :=
    hclog₀ n (by omega) (a₀ n) hA0
  have hA1 : (a₁ n : ℝ)
      ≤ ((c₂₃ : ℝ) * C₀ ^ c₃₃) * Real.log (Real.log n) ^ ((c₃₃ : ℕ) : ℝ) :=
    answer_pow_chain (ha₁ n) hK0
  have hK1 : (Nat.clog 2 (a₁ n + 2) : ℝ)
      ≤ C₁ * Real.log (Real.log (Real.log n)) :=
    hclog₁ n (by omega) (a₁ n) hA1
  have hA2 : (a₂ n : ℝ)
      ≤ ((c₂₆ : ℝ) * C₁ ^ c₃₆) * Real.log (Real.log (Real.log n)) ^ ((c₃₆ : ℕ) : ℝ) :=
    answer_pow_chain (ha₂ n) hK1
  have hL3 : (0 : ℝ) ≤ Real.log (Real.log (Real.log n)) := hN₆ n (by omega)
  have hA2' : (a₂ n : ℝ) ≤ ((⌈(c₂₆ : ℝ) * C₁ ^ c₃₆⌉₊ + 1 : ℕ) : ℝ)
      * Real.log (Real.log (Real.log n)) ^ ((c₃₆ : ℕ) : ℝ) := by
    refine hA2.trans ?_
    have hnn : (0 : ℝ) ≤ Real.log (Real.log (Real.log n)) ^ ((c₃₆ : ℕ) : ℝ) :=
      Real.rpow_nonneg hL3 _
    have hceil : (c₂₆ : ℝ) * C₁ ^ c₃₆ ≤ ((⌈(c₂₆ : ℝ) * C₁ ^ c₃₆⌉₊ + 1 : ℕ) : ℝ) := by
      exact (Nat.le_ceil ((c₂₆ : ℝ) * C₁ ^ c₃₆)).trans
        (Nat.cast_le.mpr (Nat.le_succ _))
    exact mul_le_mul_of_nonneg_right hceil hnn
  have hD : ((K * 2 ^ (9 * a₂ n) : ℕ) : ℝ) ≤ ε / 6 * PCP.logInputSize n :=
    hsched n (by omega) (a₂ n) hA2'
  have hc₁₃0 : (0 : ℝ) ≤ (c₁₃ : ℝ) := Nat.cast_nonneg _
  have hc₁₆0 : (0 : ℝ) ≤ (c₁₆ : ℝ) := Nat.cast_nonneg _
  have hlogScale : ε / 6 * Real.log n ≤ ε / 6 * PCP.logInputSize n :=
    mul_le_mul_of_nonneg_left (log_le_logInputSize hn2) (div_nonneg hε.le (by norm_num))
  have hB' : (c₁₃ : ℝ) * (Nat.clog 2 (a₀ n + 2) : ℝ) ≤ ε / 6 * PCP.logInputSize n := by
    calc
      _ ≤ (c₁₃ : ℝ) * (C₀ * Real.log (Real.log n)) :=
        mul_le_mul_of_nonneg_left hK0 hc₁₃0
      _ = ((c₁₃ : ℝ) * C₀) * Real.log (Real.log n) := (mul_assoc _ _ _).symm
      _ ≤ ε / 6 * Real.log n := hB n (by omega)
      _ ≤ _ := hlogScale
  have hC' : (c₁₆ : ℝ) * (Nat.clog 2 (a₁ n + 2) : ℝ) ≤ ε / 6 * PCP.logInputSize n := by
    calc
      _ ≤ (c₁₆ : ℝ) * (C₁ * Real.log (Real.log (Real.log n))) :=
        mul_le_mul_of_nonneg_left hK1 hc₁₆0
      _ = ((c₁₆ : ℝ) * C₁) * Real.log (Real.log (Real.log n)) := (mul_assoc _ _ _).symm
      _ ≤ ε / 6 * Real.log n := hCc n (by omega)
      _ ≤ _ := hlogScale
  have hr₂n : (r₂ n : ℝ) ≤ (r₀ n : ℝ) + (c₁₃ : ℝ) * (Nat.clog 2 (a₀ n + 2) : ℝ)
      + (c₁₆ : ℝ) * (Nat.clog 2 (a₁ n + 2) : ℝ) := by
    have hnat : r₂ n ≤ r₀ n + c₁₃ * Nat.clog 2 (a₀ n + 2) + c₁₆ * Nat.clog 2 (a₁ n + 2) := by
      have h1 := hr₂ n
      have h2 := hr₁ n
      omega
    exact_mod_cast hnat
  have hr₀n : (r₀ n : ℝ) ≤ (base + ε / 2) * PCP.logInputSize n := hr₀ n (by omega)
  have hcast : ((r₂ n + K * 2 ^ (9 * a₂ n) : ℕ) : ℝ)
      = (r₂ n : ℝ) + ((K * 2 ^ (9 * a₂ n) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  linarith

/-- **Theorem 2, at the corrected randomness coefficient**: for every `ε, μ > 0`,
`SAT ∈ PCP_{1, ½+μ}[(6+ε) log n, 16]`.  The randomness bound is asymptotic (`∃ N, ∀ n ≥ N`),
matching the paper's own "for sufficiently large `n`" in the proof of Lemma 4.

The coefficient is `6`, not the paper's `3`, because the paper's own construction forces the outer
field to be a *quadratic* extension of the routing field; see `PCP.HarshaSudan.lemma4`,
`PCP/HarshaSudan/ERRATA.md` E163 and `PCP.HarshaSudan.Obstruction.paper_schedule_infeasible`.
The query count `16`, the completeness `1` and the soundness `½+μ` are as stated in the paper. -/
theorem theorem2 (ε μ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ (r : ℕ → ℕ) (N : ℕ),
      (∀ n ≥ N, (r n : ℝ) ≤ (6 + ε) * PCP.logInputSize n) ∧
      Nonempty (PCPMembership PCP.SizedThreeSAT
        (fun _ => PCP.sizedThreeSATSatisfiable) 1 (1/2 + μ) r (fun _ => 16)) :=
  theorem2_of_lemma4_cube 6 ε μ hε hμ
    (fun ε' μ' hε' hμ' => lemma4_cube.{0} ε' μ' hε' hμ')

end

end
end PCP.HarshaSudan
