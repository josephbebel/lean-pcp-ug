import PCP.DinurReingold.Aggregation.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The mental-experiment test `T'` (Dinur–Reingold, Appendix A)

This file formalizes Definitions A.5/A.6, Proposition A.7 and Lemma A.8 of Dinur and Reingold,
*Assignment Testers: Towards a Combinatorial Proof of the PCP Theorem*: the "mental experiment"
half of the Appendix A analysis of the consistency test of Figure 3, whose rejection probability
is `PCP.DinurReingold.consistencyRejectProb`.

The paper introduces a *non-implementable* revised test `T'`:

1. Choose `xbar ∈ X̄` uniformly at random.
2. Set `k(xbar) = max {16/α, |wrong(xbar)|}`. Select `i ∈ [ℓ] ∪ {0}` so that each
   `i ∈ wrong(xbar)` is selected with probability `1/k(xbar)`, and `i = 0` with the remaining
   probability. If `i = 0` then `T'` accepts and halts.
3. Let `x = xbar i`. Take a random step from `xbar` to `xbar'` according to `G_{x,i}`
   (Definition A.3): `xbar' i = x`, and for each `j ≠ i`, with probability `α` we set
   `xbar' j = xbar j`, otherwise `xbar' j` is uniform in `X`, independently.
4. If `F(xbar')_i ≠ F(xbar)_i` reject, otherwise accept.

Step 3's transition rule is written out directly here (it is the per-coordinate randomization of
the original test `T` in `consistencyRejectProb`, with the coordinate `i` kept), so this file does
not use the Markov chain `G_{x,i}` as such; only its spectral analysis (Proposition A.4 and
Lemma A.9) does.

## Contents

* `coinWeight` / `coinWeightAt`: the coin-pattern weights of `T` and of `T'` (given the selected
  index `i`). `coinWeightAt` is `T`'s weight with the `i`-th coin forced to "keep `xbar i`",
  matching Definition A.3's `xbar' i = x`.
* `kFun`, `jPrimeWrong`, `BadEvent`: `k(xbar)`, the random set `J_{T'} ∩ wrong(xbar)`
  (Definition A.5), and the bad event `B` (Definition A.6).
* `tPrimeRejectProb`, `tPrimeRejectNotBadProb`: `Pr[T' rejects]` and `Pr[T' rejects ∧ ¬B]`, as
  explicit finite weighted sums, in the same style as `consistencyRejectProb`.
* `badEvent_prob_lt_two_ninths`: **Proposition A.7**: conditioned on any `xbar` and any selected
  index `i ∈ wrong(xbar)`, `Pr[B] < 2/9`. (The case `i = 0` is the separate, trivial
  `not_badEvent_of_jPrimeWrong_empty`.) Proved with the weighted Markov inequality
  `weightedMarkov`.
* `tPrimeRejectNotBadProb_le`: **Lemma A.8**: `Pr[T' rejects ∧ ¬B] ≤ 9 * Pr[T rejects]`.

Lemma A.9 (the `Ω(γ)` lower bound on `Pr[T' rejects ∧ ¬B]`), which needs the spectral analysis
of `G_{x,i}` (Propositions A.4, A.10–A.12), is `tPrimeRejectNotBadProb_ge` in
`PCP.DinurReingold.Aggregation.Assembly`.
-/

namespace PCP.DinurReingold
section

open scoped Classical
open Finset

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {ℓ : ℕ}

/-! ## A finite weighted Markov inequality -/

/-- **Markov's inequality** for a finite weighted (sub-)probability space: if `μ ≥ 0` is a weight
function and `X ≥ 0` a random variable, then the weight of `{X > t}` is at most `E[X]/t`.

The Markov inequalities stated via `eventProb` (e.g. `PCP.ALMSS.eventProb_ge_le_avg_div'`) are
for the uniform distribution on a finite type; the distribution on coin patterns used here is a
nonuniform product measure, so we need the weighted form. -/
theorem weightedMarkov {ι : Type*} [Fintype ι] (μ X : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hX : ∀ i, 0 ≤ X i) {t : ℝ} (ht : 0 < t) :
    ∑ i, μ i * (if t < X i then (1 : ℝ) else 0) ≤ (∑ i, μ i * X i) / t := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : t < X i
  · simp only [h, ite_true, mul_one]
    rw [le_div_iff₀ ht]
    exact mul_le_mul_of_nonneg_left h.le (hμ i)
  · simp only [h, ite_false, mul_zero]
    exact div_nonneg (mul_nonneg (hμ i) (hX i)) ht.le

/-! ## Coin weights

Both `T` and `T'` build `xbar'` from `xbar` by, for each coordinate `j`, either *keeping*
`xbar j` (probability `α`) or replacing it by a fresh uniform value (probability `1 - α`). We
record the coin pattern as `b : Fin ℓ → Bool` (`b j = true` meaning "keep"), so that
`J_T = J_{T'} = {j | b j}`, and use a separate uniform "filler" tuple `y` for the fresh values —
exactly the encoding used by `consistencyRejectProb`. -/

/-- The tuple `xbar'` built from `xbar` using the coin pattern `b` and the filler tuple `y`:
`xbar' j = xbar j` if `b j`, else `y j`. -/
def mixTuple (xbar y : Fin ℓ → V) (b : Fin ℓ → Bool) : Fin ℓ → V :=
  fun j => if b j then xbar j else y j

/-- The probability that the original test `T` draws the coin pattern `b`, i.e. that `J_T = {j |
b j}`: `α^|J| (1-α)^(ℓ-|J|)`. -/
def coinWeight (α : ℝ) (b : Fin ℓ → Bool) : ℝ :=
  ∏ j, if b j then α else (1 - α)

/-- The probability that `T'`, *having selected the index `i`*, draws the coin pattern `b`. This
is `coinWeight` with the `i`-th coin forced to `true`: Definition A.3's chain `G_{x,i}` always
sets `xbar' i = x = xbar i`, and randomizes every `j ≠ i` exactly as `T` does. Concretely this is
`α^(|J|-1) (1-α)^(ℓ-|J|)` when `i ∈ J = {j | b j}`, and `0` otherwise. -/
def coinWeightAt (α : ℝ) (i : Fin ℓ) (b : Fin ℓ → Bool) : ℝ :=
  ∏ j, if j = i then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem coinWeight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (b : Fin ℓ → Bool) :
    0 ≤ coinWeight α b :=
  Finset.prod_nonneg fun _ _ => by split <;> linarith

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem coinWeightAt_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : Fin ℓ) (b : Fin ℓ → Bool) :
    0 ≤ coinWeightAt α i b :=
  Finset.prod_nonneg fun _ _ => by
    split
    · split <;> norm_num
    · split <;> linarith

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- If the `i`-th coin came up "resample", `T'` (which forces `xbar' i = xbar i`) could not have
produced this pattern. -/
theorem coinWeightAt_eq_zero {α : ℝ} {i : Fin ℓ} {b : Fin ℓ → Bool} (hb : b i = false) :
    coinWeightAt α i b = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hb])

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- The two coin weights differ by exactly the factor `α` carried by the forced coordinate `i`. -/
theorem coinWeightAt_eq {α : ℝ} (hα : α ≠ 0) (i : Fin ℓ) (b : Fin ℓ → Bool) :
    coinWeightAt α i b = if b i then α⁻¹ * coinWeight α b else 0 := by
  by_cases hb : b i = true
  · rw [ite_eq_left hb]
    have h1 : coinWeightAt α i b
        = ∏ j ∈ Finset.univ.erase i, (if b j then α else (1 - α)) := by
      rw [coinWeightAt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [ite_eq_left rfl, ite_eq_left hb, one_mul]
      exact Finset.prod_congr rfl fun j hj => by
        rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    have h2 : coinWeight α b = α * ∏ j ∈ Finset.univ.erase i, (if b j then α else (1 - α)) := by
      rw [coinWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left hb]
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  · rw [ite_eq_right hb, coinWeightAt_eq_zero (by simpa using hb)]

/-! ### Sums over coin patterns

The coin patterns form a product space, so sums of products factor. -/

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- Sum over all coin patterns of a product weight equals the product of the per-coordinate
sums. -/
theorem sum_bool_pi_prod (w : Fin ℓ → Bool → ℝ) :
    ∑ b : Fin ℓ → Bool, ∏ j, w j (b j) = ∏ j, (w j true + w j false) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun j _ => by simp [Fintype.univ_bool]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- `coinWeightAt α i` is a probability distribution on coin patterns. -/
theorem sum_coinWeightAt (α : ℝ) (i : Fin ℓ) :
    ∑ b : Fin ℓ → Bool, coinWeightAt α i b = 1 := by
  have h := sum_bool_pi_prod (ℓ := ℓ)
    (fun j c => if j = i then (if c then (1 : ℝ) else 0) else (if c then α else (1 - α)))
  rw [show (∑ b : Fin ℓ → Bool, coinWeightAt α i b)
      = ∑ b : Fin ℓ → Bool,
          ∏ j, (fun j c => if j = i then (if c then (1 : ℝ) else 0) else
            (if c then α else (1 - α))) j (b j) from rfl, h]
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases hj : j = i <;> simp [hj]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- The marginal of `coinWeightAt α i` at coordinate `j`: the forced coordinate `i` is kept with
probability one, every other coordinate is kept with probability `α`. This is the
"each index in `wrong(xbar) \ {i}` is placed into `J_{T'}` with probability `α` (and `i` with
probability one)" step of Proposition A.7's proof. -/
theorem sum_coinWeightAt_mul_coord (α : ℝ) (i j : Fin ℓ) :
    ∑ b : Fin ℓ → Bool, coinWeightAt α i b * (if b j then (1 : ℝ) else 0)
      = if j = i then 1 else α := by
  set w : Fin ℓ → Bool → ℝ := fun j' c =>
    (if j' = i then (if c then (1 : ℝ) else 0) else (if c then α else (1 - α))) *
      (if j' = j then (if c then (1 : ℝ) else 0) else 1) with hw
  have key : ∀ b : Fin ℓ → Bool,
      coinWeightAt α i b * (if b j then (1 : ℝ) else 0) = ∏ j', w j' (b j') := by
    intro b
    rw [hw]
    simp only
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ j (fun j' => if b j' then (1 : ℝ) else 0),
      ite_eq_left (Finset.mem_univ j)]
  rw [Finset.sum_congr rfl fun b _ => key b, sum_bool_pi_prod w]
  rw [Finset.prod_eq_single j]
  · by_cases hj : j = i <;> simp [hw, hj]
  · intro j' _ hj'
    by_cases hji : j' = i <;> simp [hw, hji, hj']
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ## `k(xbar)`, `J_{T'}` (Definition A.5) and the bad event `B` (Definition A.6) -/

/-- `k(xbar) = max {16/α, |wrong(xbar)|}` (step 2 of `T'`). -/
def kFun (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) : ℝ :=
  max (16 / α) ((wrongCoords F f xbar).card : ℝ)

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem kFun_pos {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) : 0 < kFun α F f xbar :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem sixteen_le_alpha_mul_kFun {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) : 16 ≤ α * kFun α F f xbar := by
  have h : 16 / α ≤ kFun α F f xbar := le_max_left _ _
  calc (16 : ℝ) = α * (16 / α) := by field_simp
    _ ≤ α * kFun α F f xbar := by exact mul_le_mul_of_nonneg_left h hα.le

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem card_wrongCoords_le_kFun (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) : ((wrongCoords F f xbar).card : ℝ) ≤ kFun α F f xbar :=
  le_max_right _ _

/-- **Definition A.5**, intersected with `wrong(xbar)`: given that `T'` selected the index `i`
(so that the coin pattern is distributed as `coinWeightAt α i`), `J_{T'} = {j | b j}` and this is
`J_{T'} ∩ wrong(xbar)`. (When `T'` selects `i = 0` it halts, and `J_{T'} = ∅`; that case is
`not_badEvent_of_jPrimeWrong_empty` below.) -/
def jPrimeWrong (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V)
    (b : Fin ℓ → Bool) : Finset (Fin ℓ) :=
  (wrongCoords F f xbar).filter fun j => b j = true

/-- **Definition A.6**: the bad event `B`, namely `|J_{T'} ∩ wrong(xbar)| / k(xbar) > 9α`. -/
def BadEvent (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V)
    (b : Fin ℓ → Bool) : Prop :=
  9 * α < ((jPrimeWrong F f xbar b).card : ℝ) / kFun α F f xbar

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- The case `i = 0` of Proposition A.7: if `J_{T'}` is empty (which is what `T'` produces when
it selects `i = 0`), the bad event cannot occur. -/
theorem not_badEvent_of_jPrimeWrong_empty {α : ℝ} (hα : 0 ≤ α)
    {F : (Fin ℓ → V) → Fin ℓ → A} {f : V → A} {xbar : Fin ℓ → V} {b : Fin ℓ → Bool}
    (hb : jPrimeWrong F f xbar b = ∅) : ¬ BadEvent α F f xbar b := by
  rw [BadEvent, hb]
  simp
  linarith

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- Restated form of `¬ B`, convenient for Lemma A.8. -/
theorem not_badEvent_iff (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) (b : Fin ℓ → Bool) :
    ¬ BadEvent α F f xbar b ↔
      ((jPrimeWrong F f xbar b).card : ℝ) / kFun α F f xbar ≤ 9 * α := by
  rw [BadEvent, not_lt]

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- `B` in the "multiplied out" form `|J_{T'} ∩ wrong(xbar)| > 9α·k(xbar)` used by Markov's
inequality. -/
theorem badEvent_iff {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) (b : Fin ℓ → Bool) :
    BadEvent α F f xbar b ↔
      9 * α * kFun α F f xbar < ((jPrimeWrong F f xbar b).card : ℝ) := by
  rw [BadEvent, lt_div_iff₀ (kFun_pos hα F f xbar)]

/-! ## The rejection probability of `T'` -/

/-- The rejection probability of the mental-experiment test `T'`.

Sampling, following steps 1–4: `xbar` uniform in `V^ℓ`; an index `i` selected from
`wrong(xbar)` with probability `1/k(xbar)` each (with the remaining probability `T'` halts and
accepts, which is why only `i ∈ wrong(xbar)` appears in the sum: the case `i = 0` contributes
`0` to the rejection probability); the coin pattern `b` with weight `coinWeightAt α i b`
(Definition A.3's chain `G_{xbar i, i}`: coordinate `i` is kept, every other coordinate is kept
with probability `α` and resampled otherwise); and the uniform filler tuple `y` supplying the
resampled values. `T'` rejects iff `F(xbar')_i ≠ F(xbar)_i`. -/
def tPrimeRejectProb (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) : ℝ :=
  (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
    ∑ xbar : Fin ℓ → V,
      ∑ i ∈ wrongCoords F f xbar,
        (1 / kFun α F f xbar) *
          ∑ b : Fin ℓ → Bool,
            coinWeightAt α i b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (if F xbar i ≠ F (mixTuple xbar y b) i then (1 : ℝ) else 0))

/-- `Pr[T' rejects ∧ ¬B]`: the same weighted sum as `tPrimeRejectProb`, with the rejection
indicator strengthened by the complement of the bad event `B` of Definition A.6. -/
def tPrimeRejectNotBadProb (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) : ℝ :=
  (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
    ∑ xbar : Fin ℓ → V,
      ∑ i ∈ wrongCoords F f xbar,
        (1 / kFun α F f xbar) *
          ∑ b : Fin ℓ → Bool,
            coinWeightAt α i b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                    (1 : ℝ) else 0))

omit [Fintype A] [DecidableEq V] in
/-- `Pr[T' rejects ∧ ¬B] ≤ Pr[T' rejects]`. -/
theorem tPrimeRejectNotBadProb_le_tPrimeRejectProb {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) :
    tPrimeRejectNotBadProb α F f ≤ tPrimeRejectProb α F f := by
  have hNnn : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  rw [tPrimeRejectNotBadProb, tPrimeRejectProb]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xbar _ => ?_) hNnn
  refine Finset.sum_le_sum fun i _ => ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_)
    (div_nonneg zero_le_one (kFun_pos hα0 F f xbar).le)
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hNnn)
    (coinWeightAt_nonneg hα0.le hα1 i b)
  split_ifs with h1 h2 <;> simp_all

omit [Fintype A] [DecidableEq V] in
/-- `consistencyRejectProb` (the rejection probability of the original test `T`, Figure 3),
restated with the abbreviations `coinWeight`/`mixTuple` used here. -/
theorem consistencyRejectProb_eq (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) :
    consistencyRejectProb α F
      = (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ xbar : Fin ℓ → V,
          ∑ b : Fin ℓ → Bool,
            coinWeight α b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (if ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j then (1 : ℝ) else 0)) :=
  rfl

/-! ## Proposition A.7 -/

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- The expected size of `J_{T'} ∩ wrong(xbar)`, conditioned on `xbar` and on the selected index
`i`: each `j ∈ wrong(xbar) \ {i}` contributes `α`, and `i` itself contributes `1`. -/
theorem expected_card_jPrimeWrong (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (xbar : Fin ℓ → V) (i : Fin ℓ) :
    ∑ b : Fin ℓ → Bool, coinWeightAt α i b * ((jPrimeWrong F f xbar b).card : ℝ)
      = ∑ j ∈ wrongCoords F f xbar, (if j = i then 1 else α) := by
  have hcard : ∀ b : Fin ℓ → Bool, ((jPrimeWrong F f xbar b).card : ℝ)
      = ∑ j ∈ wrongCoords F f xbar, (if b j then (1 : ℝ) else 0) := by
    intro b
    rw [jPrimeWrong, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by split <;> simp_all
  calc ∑ b : Fin ℓ → Bool, coinWeightAt α i b * ((jPrimeWrong F f xbar b).card : ℝ)
      = ∑ b : Fin ℓ → Bool, ∑ j ∈ wrongCoords F f xbar,
          coinWeightAt α i b * (if b j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hcard b, Finset.mul_sum]
    _ = ∑ j ∈ wrongCoords F f xbar, ∑ b : Fin ℓ → Bool,
          coinWeightAt α i b * (if b j then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ j ∈ wrongCoords F f xbar, (if j = i then 1 else α) :=
        Finset.sum_congr rfl fun j _ => sum_coinWeightAt_mul_coord α i j

/-- Evaluating the expectation of `|J_{T'} ∩ wrong(xbar)|`. -/
theorem sum_ite_eq_over_wrong (α : ℝ) (W : Finset (Fin ℓ)) (i : Fin ℓ) (hi : i ∈ W) :
    ∑ j ∈ W, (if j = i then (1 : ℝ) else α) = α * W.card + (1 - α) := by
  have h : ∀ j : Fin ℓ, (if j = i then (1 : ℝ) else α) = α + (if j = i then 1 - α else 0) := by
    intro j; split <;> ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' W i (fun _ => (1 : ℝ) - α),
    ite_eq_left hi, nsmul_eq_mul]
  ring

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- The bound `E[|J_{T'} ∩ wrong(xbar)|] < 2α·k(xbar)` from Proposition A.7's proof: the
expectation is at most `1 + α|wrong(xbar)| ≤ 1 + α·k(xbar) < 2α·k(xbar)`, the last step using
`α·k(xbar) ≥ 16 > 1`. -/
theorem expected_card_jPrimeWrong_lt {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A)
    (f : V → A) (xbar : Fin ℓ → V) {i : Fin ℓ} (hi : i ∈ wrongCoords F f xbar) :
    ∑ b : Fin ℓ → Bool, coinWeightAt α i b * ((jPrimeWrong F f xbar b).card : ℝ)
      < 2 * (α * kFun α F f xbar) := by
  rw [expected_card_jPrimeWrong α F f xbar i,
    sum_ite_eq_over_wrong α (wrongCoords F f xbar) i hi]
  have h1 : α * ((wrongCoords F f xbar).card : ℝ) ≤ α * kFun α F f xbar :=
    mul_le_mul_of_nonneg_left (card_wrongCoords_le_kFun α F f xbar) hα.le
  have h2 : (16 : ℝ) ≤ α * kFun α F f xbar := sixteen_le_alpha_mul_kFun hα F f xbar
  linarith

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- **Proposition A.7.** Conditioned on any particular value of `xbar` and of the selected index
`i` (necessarily an element of `wrong(xbar)` when `i ≠ 0`), the probability of the bad event `B`
is smaller than `2/9`.

The conditional distribution of the coin pattern given `xbar` and `i` is `coinWeightAt α i`
(a probability distribution by `sum_coinWeightAt`), so this is exactly the paper's statement. -/
theorem badEvent_prob_lt_two_ninths {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) {i : Fin ℓ}
    (hi : i ∈ wrongCoords F f xbar) :
    ∑ b : Fin ℓ → Bool,
        coinWeightAt α i b * (if BadEvent α F f xbar b then (1 : ℝ) else 0) < 2 / 9 := by
  have hk : 0 < kFun α F f xbar := kFun_pos hα0 F f xbar
  have ht : 0 < 9 * α * kFun α F f xbar := by positivity
  have hmarkov : ∑ b : Fin ℓ → Bool,
      coinWeightAt α i b * (if BadEvent α F f xbar b then (1 : ℝ) else 0)
        ≤ (∑ b : Fin ℓ → Bool, coinWeightAt α i b * ((jPrimeWrong F f xbar b).card : ℝ)) /
            (9 * α * kFun α F f xbar) := by
    have hrw : ∀ b : Fin ℓ → Bool,
        (if BadEvent α F f xbar b then (1 : ℝ) else 0)
          = (if 9 * α * kFun α F f xbar < ((jPrimeWrong F f xbar b).card : ℝ) then
              (1 : ℝ) else 0) := by
      intro b
      by_cases h : BadEvent α F f xbar b
      · rw [ite_eq_left h, ite_eq_left ((badEvent_iff hα0 F f xbar b).mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun hc => h ((badEvent_iff hα0 F f xbar b).mpr hc))]
    simp only [hrw]
    exact weightedMarkov (fun b => coinWeightAt α i b)
      (fun b => ((jPrimeWrong F f xbar b).card : ℝ))
      (fun b => coinWeightAt_nonneg hα0.le hα1 i b) (fun b => by positivity) ht
  have hE := expected_card_jPrimeWrong_lt hα0 F f xbar hi
  have hfinal : (∑ b : Fin ℓ → Bool, coinWeightAt α i b * ((jPrimeWrong F f xbar b).card : ℝ)) /
      (9 * α * kFun α F f xbar) < 2 / 9 := by
    rw [div_lt_div_iff₀ ht (by norm_num : (0 : ℝ) < 9)]
    nlinarith [hE]
  linarith

/-! ## Lemma A.8 -/

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- The pointwise core of Lemma A.8, at a fixed tuple `xbar`, coin pattern `b`, and filler `y`:
summing `T'`'s weight over the possible choices of the index `i` (all of which lie in
`wrong(xbar)`), the total weight of "`T'` rejects at `i` and `¬B`" is at most `9` times `T`'s
weight of "`T` rejects".

This is the combination of the paper's inequality (2) (`T'` rejects only on the single coordinate
`i ∈ J`, whereas `T` rejects on *any* coordinate of `J`, and `xbar'` has the same conditional
distribution in both tests) with the estimate `Pr[J_{T'} = J] ≤ 9 · Pr[J_T = J]` for every `J`
on which `B` does not occur (the case `J ∩ wrong(xbar) = ∅` gives `0` on the left, and `¬B` bounds
`|J ∩ wrong(xbar)|/k(xbar)` by `9α`). -/
theorem tPrime_pointwise_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar y : Fin ℓ → V) (b : Fin ℓ → Bool) :
    (∑ i ∈ wrongCoords F f xbar,
        (1 / kFun α F f xbar) *
          (coinWeightAt α i b *
            (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
              (1 : ℝ) else 0)))
      ≤ 9 * (coinWeight α b *
          (if ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j then (1 : ℝ) else 0)) := by
  have hcw : 0 ≤ coinWeight α b := coinWeight_nonneg hα0.le hα1 b
  have hk : 0 < kFun α F f xbar := kFun_pos hα0 F f xbar
  have hRHSnonneg : 0 ≤ 9 * (coinWeight α b *
      (if ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j then (1 : ℝ) else 0)) := by
    refine mul_nonneg (by norm_num) (mul_nonneg hcw ?_)
    split <;> norm_num
  by_cases hB : BadEvent α F f xbar b
  · -- The bad event occurred: the left-hand side is identically zero.
    have hzero : ∀ i ∈ wrongCoords F f xbar,
        (1 / kFun α F f xbar) *
          (coinWeightAt α i b *
            (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
              (1 : ℝ) else 0)) = 0 := by
      intro i _
      rw [ite_eq_right (fun h => h.2 hB)]
      ring
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    exact hRHSnonneg
  · by_cases hrej : ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j
    · -- `T` rejects too; bound the left-hand side by the total `T'`-weight.
      rw [ite_eq_left hrej, mul_one]
      have hstep1 : (∑ i ∈ wrongCoords F f xbar,
          (1 / kFun α F f xbar) *
            (coinWeightAt α i b *
              (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                (1 : ℝ) else 0)))
          ≤ ∑ i ∈ wrongCoords F f xbar, (1 / kFun α F f xbar) * coinWeightAt α i b := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnn : 0 ≤ coinWeightAt α i b := coinWeightAt_nonneg hα0.le hα1 i b
        rcases (by split <;> simp :
            (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then (1 : ℝ) else 0)
              = 1 ∨
            (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then (1 : ℝ) else 0)
              = 0) with h | h <;> rw [h] <;> linarith
      have hstep2 : (∑ i ∈ wrongCoords F f xbar, (1 / kFun α F f xbar) * coinWeightAt α i b)
          = (1 / kFun α F f xbar) *
            (((jPrimeWrong F f xbar b).card : ℝ) * (α⁻¹ * coinWeight α b)) := by
        rw [← Finset.mul_sum]
        congr 1
        have : ∀ i ∈ wrongCoords F f xbar,
            coinWeightAt α i b = if b i = true then α⁻¹ * coinWeight α b else 0 := by
          intro i _
          exact coinWeightAt_eq (ne_of_gt hα0) i b
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          jPrimeWrong]
      have hnb : ((jPrimeWrong F f xbar b).card : ℝ) / kFun α F f xbar ≤ 9 * α :=
        (not_badEvent_iff α F f xbar b).mp hB
      have hfin : (1 / kFun α F f xbar) *
          (((jPrimeWrong F f xbar b).card : ℝ) * (α⁻¹ * coinWeight α b))
            ≤ 9 * coinWeight α b := by
        have hnn : 0 ≤ α⁻¹ * coinWeight α b := mul_nonneg (by positivity) hcw
        have h1 : (1 / kFun α F f xbar) *
            (((jPrimeWrong F f xbar b).card : ℝ) * (α⁻¹ * coinWeight α b))
              = (((jPrimeWrong F f xbar b).card : ℝ) / kFun α F f xbar) *
                (α⁻¹ * coinWeight α b) := by ring
        have h2 : (((jPrimeWrong F f xbar b).card : ℝ) / kFun α F f xbar) *
            (α⁻¹ * coinWeight α b) ≤ (9 * α) * (α⁻¹ * coinWeight α b) :=
          mul_le_mul_of_nonneg_right hnb hnn
        have h3 : (9 * α) * (α⁻¹ * coinWeight α b) = 9 * coinWeight α b := by
          field_simp
        rw [h1, ← h3]
        exact h2
      exact hstep1.trans (hstep2.trans_le hfin)
    · -- `T` accepts, hence so does `T'` at every candidate index.
      have hzero : ∀ i ∈ wrongCoords F f xbar,
          (1 / kFun α F f xbar) *
            (coinWeightAt α i b *
              (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                (1 : ℝ) else 0)) = 0 := by
        intro i _
        by_cases hbi : b i = true
        · have hne : ¬ (F xbar i ≠ F (mixTuple xbar y b) i) := fun h => hrej ⟨i, hbi, h⟩
          rw [ite_eq_right (fun h => hne h.1)]
          ring
        · rw [coinWeightAt_eq_zero (by simpa using hbi)]
          ring
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      exact hRHSnonneg

omit [Fintype A] [DecidableEq V] in
/-- Lemma A.8 conditioned on a fixed value of `xbar` (both tests draw `xbar` uniformly, so this
is the whole content of the lemma). -/
theorem tPrime_inner_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) :
    (∑ i ∈ wrongCoords F f xbar,
        (1 / kFun α F f xbar) *
          ∑ b : Fin ℓ → Bool,
            coinWeightAt α i b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                    (1 : ℝ) else 0)))
      ≤ 9 * ∑ b : Fin ℓ → Bool,
            coinWeight α b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (if ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j then (1 : ℝ) else 0)) := by
  set N : ℝ := (Fintype.card (Fin ℓ → V) : ℝ) with hN
  have hNnn : (0 : ℝ) ≤ 1 / N := by positivity
  -- Flatten both sides into `∑ b, ∑ y, …`.
  have hpush : ∀ (c : ℝ) (g : (Fin ℓ → V) → ℝ),
      c * ((1 / N) * ∑ y : Fin ℓ → V, g y) = ∑ y : Fin ℓ → V, (1 / N) * (c * g y) := by
    intro c g
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hLHS : (∑ i ∈ wrongCoords F f xbar,
      (1 / kFun α F f xbar) *
        ∑ b : Fin ℓ → Bool,
          coinWeightAt α i b *
            ((1 / N) * ∑ y : Fin ℓ → V,
              (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                (1 : ℝ) else 0)))
      = ∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, (1 / N) *
          ∑ i ∈ wrongCoords F f xbar,
            (1 / kFun α F f xbar) *
              (coinWeightAt α i b *
                (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                  (1 : ℝ) else 0)) := by
    have h1 : ∀ i : Fin ℓ,
        (1 / kFun α F f xbar) *
          ∑ b : Fin ℓ → Bool,
            coinWeightAt α i b *
              ((1 / N) * ∑ y : Fin ℓ → V,
                (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                  (1 : ℝ) else 0))
          = ∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, (1 / N) *
              ((1 / kFun α F f xbar) *
                (coinWeightAt α i b *
                  (if F xbar i ≠ F (mixTuple xbar y b) i ∧ ¬ BadEvent α F f xbar b then
                    (1 : ℝ) else 0))) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hpush (coinWeightAt α i b) _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  have hRHS : (9 : ℝ) * ∑ b : Fin ℓ → Bool,
      coinWeight α b *
        ((1 / N) * ∑ y : Fin ℓ → V,
          (if ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j then (1 : ℝ) else 0))
      = ∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, (1 / N) *
          (9 * (coinWeight α b *
            (if ∃ j, b j ∧ F xbar j ≠ F (mixTuple xbar y b) j then (1 : ℝ) else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hpush (coinWeight α b) _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left (tPrime_pointwise_le hα0 hα1 F f xbar y b) hNnn

omit [Fintype A] [DecidableEq V] in
/-- **Lemma A.8** (Dinur–Reingold, Appendix A): `Pr[T' rejects ∧ ¬B] ≤ 9 · Pr[T rejects]`, with
the paper's explicit constant `9`.

`T` here is the consistency test of Figure 3, whose rejection probability is
`consistencyRejectProb`; `T'` is the mental-experiment test of Appendix A, whose rejection
probability jointly with the complement of the bad event `B` of Definition A.6 is
`tPrimeRejectNotBadProb`. -/
theorem tPrimeRejectNotBadProb_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) :
    tPrimeRejectNotBadProb α F f ≤ 9 * consistencyRejectProb α F := by
  have hNnn : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  rw [tPrimeRejectNotBadProb, consistencyRejectProb_eq]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun xbar _ => tPrime_inner_le hα0 hα1 F f xbar) hNnn) (le_of_eq ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun xbar _ => by ring_nf

end

end
end PCP.DinurReingold
