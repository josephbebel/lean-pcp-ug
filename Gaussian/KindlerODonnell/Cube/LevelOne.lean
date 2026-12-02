import Gaussian.KindlerODonnell.Cube.RandomRestriction
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kindler–O'Donnell §3.3: the Level-1 Inequality and Propositions 3.4, 3.5

This file proves the Level-1 Inequality for Boolean functions and Propositions 3.4 and 3.5 of
§3.3 of G. Kindler and R. O'Donnell, *Gaussian noise sensitivity and Fourier tails*, together with
the facts about `ψ` used in Proposition 3.5 and Lemma 3.9.

## Main definitions and results

* `psi t = ψ(t) = 3 t √(log₂(2/t))`.
* Level 1 Inequality with constant 9: `level_one` (`W^1[f] ≤ 9 Var[f]² log₂(2/Var[f])`).
* Remark 3.3 (shifted functions `f + c`): `level_one_shift`, with `W1_add_const`, `var_add_const`.
* Proposition 3.4: `inner_linear_le` (`⟨f, L⟩ ≤ ‖L‖₂ ψ(Var[f])`), and its shifted version
  `inner_linear_le_shift` (the form the paper's proof sketch of Theorem 3.20 uses).
* Proposition 3.5: `sum_sq_level_one_le` (`∑_{j∈R} f̂(j)² ≤ ψ²(Vr_R[f])`).
* Analytic facts about `ψ` used in Prop 3.5 / Fact 3.7: `psi_concaveOn`, `psi_sq_monotoneOn`.

Logarithms: the paper writes `log` without a base.  We use `log₂` (`Real.logb 2`) throughout §3:
the proof of Theorem 3.17 telescopes over `r = ⌊log₂(1/δ)⌋` dyadic scales and needs
`r ≤ log(8/δ)`, which holds for `log = log₂` but fails for `log = ln` once `δ < 0.009`.
With `log₂` the Level-1 Inequality with constant 9 is weaker than (hence implied by) the standard
`W^1[f] ≤ 2 Var[f]² ln(2/Var[f])` (O'Donnell, *Analysis of Boolean Functions*, Level-1 Inequality:
`W^1 ≤ 2α² ln(1/α)` for `{0,1}`-valued `f` of mean `α ≤ ½`).

## Proof outline

* Core estimate `ip_linSum_le_psi`: for Boolean `f` and `L = ∑ a_i x_i` (`linSum a`),
  `⟨f, L⟩ ≤ ‖a‖₂ ψ(Var[f])`.  Hoeffding's mgf bound `avg_exp_linSum_le`
  (`𝔼 e^{λL} = ∏ cosh(λ a_i) ≤ e^{λ²‖a‖²/2}`, via `Boolean.Cube.avg_prod_of_dependsOn`); the
  entropy step
  `chernoff_step` (pointwise `λL ≤ e^{λL-c} + c - 1` against the indicator `g` of `{f = ±1}` of mass
  `α`, `c = λ²‖a‖²/2 + ln(1/α)`), optimised over `λ` in `sq_le_of_chernoff`:
  `𝔼[gL]² ≤ 2α²‖a‖² ln(1/α)`.  Using the side of mass `α ≤ ½` and `⟨f,L⟩ = ±2𝔼[gL]`,
  `⟨f,L⟩² ≤ 8α²‖a‖² ln(1/α) ≤ ‖a‖² ψ(4α(1-α))²` (`eight_sq_log_le_psi_sq`, from monotonicity of
  `ψ²` and `Var f = 4α(1-α) ≥ 2α`).  So the constant 9 with `log₂` holds with room to spare: the
  argument gives `W^1 ≤ 8α² ln(1/α)`, while `9 V² log₂(2/V) ≥ 36α² log₂(1/α)`.
* `level_one`: core estimate with `a_i = f̂(i)`; Prop 3.4: core estimate after expanding a linear
  `L` (`eq_linSum_of_isLinear`).
* Prop 3.5: `⟨f, L⟩ = 𝔼_z ⟨f_{R|z}, L⟩` for `L = ∑_{j∈R} f̂(j) x_j` (`ip_eq_avg_restr`, Fubini
  `Boolean.Cube.avg_avg_mix`), the core estimate for each restriction, and Jensen
  (`avg_comp_le_of_concaveOn`) with `psi_concaveOn`.
* `psi_concaveOn`: `ψ(t) = 3 t φ(1/t)` is the perspective of the concave `φ(u) = √(log₂(2u))`
  on `[1, ∞)`; the endpoint `t = 0` via `mul_psi_le`.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-- `ψ(t) = 3 t √(log₂(2/t))`. -/
def psi (t : ℝ) : ℝ := 3 * t * Real.sqrt (Real.logb 2 (2 / t))

/-! ### Elementary facts about `ψ` -/

@[simp] lemma psi_zero : psi 0 = 0 := by simp [psi]

lemma psi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ psi t := by
  unfold psi; positivity

lemma logb_two_div_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2) : 0 ≤ Real.logb 2 (2 / t) := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simp
  · exact Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ htpos]; linarith)

/-- `ψ(t)² = 9 t² log₂(2/t)` for `0 ≤ t ≤ 2`. -/
lemma psi_sq_eq {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2) :
    psi t ^ 2 = 9 * t ^ 2 * Real.logb 2 (2 / t) := by
  unfold psi
  rw [mul_pow, mul_pow, Real.sq_sqrt (logb_two_div_nonneg ht0 ht)]
  ring

/-- `s² ln(2/s) ≤ t² ln(2/t)` for `0 < s ≤ t ≤ 1`. -/
lemma sq_mul_log_two_div_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    s ^ 2 * Real.log (2 / s) ≤ t ^ 2 * Real.log (2 / t) := by
  have ht0 : 0 < t := lt_of_lt_of_le hs hst
  have hsplit : Real.log (2 / s) = Real.log (2 / t) + Real.log (t / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog_ts : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl2t : Real.log 2 ≤ Real.log (2 / t) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ht0]; linarith)
  have hl2 : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h1 : s ^ 2 * Real.log (t / s) ≤ s * (t - s) := by
    have e : s ^ 2 * (t / s - 1) = s * (t - s) := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hlog_ts (sq_nonneg s)
  have h3 : 0 ≤ (t + s) * Real.log (2 / t) - s := by nlinarith
  have h2 : s * (t - s) ≤ (t ^ 2 - s ^ 2) * Real.log (2 / t) := by
    have := mul_nonneg (sub_nonneg.2 hst) h3
    nlinarith
  rw [hsplit]
  nlinarith

/-- `ψ²(t) = 9 t² log₂(2/t)` is monotone on `[0, 1]`. -/
theorem psi_sq_monotoneOn : MonotoneOn (fun t => psi t ^ 2) (Set.Icc 0 1) := by
  intro s hs t ht hst
  simp only
  rw [psi_sq_eq hs.1 (by linarith [hs.2]), psi_sq_eq ht.1 (by linarith [ht.2])]
  rcases hs.1.eq_or_lt with h0 | hspos
  · rw [← h0]
    have := logb_two_div_nonneg ht.1 (by linarith [ht.2])
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity
  · have hm := sq_mul_log_two_div_mono hspos hst ht.2
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    unfold Real.logb
    have e1 : 9 * s ^ 2 * (Real.log (2 / s) / Real.log 2)
        = 9 / Real.log 2 * (s ^ 2 * Real.log (2 / s)) := by ring
    have e2 : 9 * t ^ 2 * (Real.log (2 / t) / Real.log 2)
        = 9 / Real.log 2 * (t ^ 2 * Real.log (2 / t)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- `u ↦ √(log₂(2u))` is concave on `[1, ∞)`. -/
lemma sqrt_logb_two_mul_concaveOn :
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun u => Real.sqrt (Real.logb 2 (2 * u))) := by
  refine ⟨convex_Ici 1, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_Ici] at hu hv
  simp only [smul_eq_mul]
  have hlu : 0 ≤ Real.logb 2 (2 * u) := Real.logb_nonneg one_lt_two (by linarith)
  have hlv : 0 ≤ Real.logb 2 (2 * v) := Real.logb_nonneg one_lt_two (by linarith)
  have hsq := Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.2 hlu) (Set.mem_Ici.2 hlv)
    ha hb hab
  simp only [smul_eq_mul] at hsq
  refine hsq.trans (Real.sqrt_le_sqrt ?_)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (show (0 : ℝ) < 2 * u by
    linarith)) (Set.mem_Ioi.2 (show (0 : ℝ) < 2 * v by linarith)) ha hb hab
  simp only [smul_eq_mul] at hlog
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold Real.logb
  have e : a * (Real.log (2 * u) / Real.log 2) + b * (Real.log (2 * v) / Real.log 2)
      = (a * Real.log (2 * u) + b * Real.log (2 * v)) / Real.log 2 := by ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hl.le
  calc a * Real.log (2 * u) + b * Real.log (2 * v) ≤ Real.log (a * (2 * u) + b * (2 * v)) := hlog
    _ = Real.log (2 * (a * u + b * v)) := by ring_nf

/-- `ψ(t) = 3 t φ(1/t)` with `φ(u) = √(log₂(2u))` (the perspective form). -/
lemma psi_eq_perspective (t : ℝ) :
    psi t = 3 * t * Real.sqrt (Real.logb 2 (2 * (1 / t))) := by
  rw [psi, mul_one_div]

/-- `b ψ(y) ≤ ψ(b y)` for `b ∈ [0, 1]`, `y ≥ 0`. -/
lemma mul_psi_le {b y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hy : 0 ≤ y) : b * psi y ≤ psi (b * y) := by
  rcases hb0.eq_or_lt with rfl | hbpos
  · simp
  rcases hy.eq_or_lt with rfl | hypos
  · simp
  unfold psi
  have hby : 0 < b * y := mul_pos hbpos hypos
  have hle : 2 / y ≤ 2 / (b * y) :=
    div_le_div_of_nonneg_left (by norm_num) hby (by nlinarith)
  have hlog : Real.logb 2 (2 / y) ≤ Real.logb 2 (2 / (b * y)) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hle
  have := Real.sqrt_le_sqrt hlog
  calc b * (3 * y * Real.sqrt (Real.logb 2 (2 / y)))
      = 3 * (b * y) * Real.sqrt (Real.logb 2 (2 / y)) := by ring
    _ ≤ 3 * (b * y) * Real.sqrt (Real.logb 2 (2 / (b * y))) :=
        mul_le_mul_of_nonneg_left this (by positivity)

/-- The perspective step: concavity of `ψ` at two strictly positive points. -/
lemma psi_concave_pos {x y a b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * psi x + b * psi y ≤ psi (a * x + b * y) := by
  set T := a * x + b * y with hT
  have hTpos : 0 < T := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) ha,
      mul_le_mul_of_nonneg_left (min_le_right x y) hb, lt_min hx0 hy0]
  set φ : ℝ → ℝ := fun u => Real.sqrt (Real.logb 2 (2 * u)) with hφ
  have hu : (1 / x) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.2 (one_le_one_div hx0 hx1)
  have hv : (1 / y) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.2 (one_le_one_div hy0 hy1)
  have hp : 0 ≤ a * x / T := by positivity
  have hq : 0 ≤ b * y / T := by positivity
  have hpq : a * x / T + b * y / T = 1 := by rw [← add_div, ← hT]; exact div_self hTpos.ne'
  have key := sqrt_logb_two_mul_concaveOn.2 hu hv hp hq hpq
  simp only [smul_eq_mul] at key
  have hcomb : a * x / T * (1 / x) + b * y / T * (1 / y) = 1 / T := by
    field_simp
    rw [hab]
  rw [hcomb] at key
  rw [psi_eq_perspective x, psi_eq_perspective y, psi_eq_perspective T]
  calc a * (3 * x * Real.sqrt (Real.logb 2 (2 * (1 / x))))
        + b * (3 * y * Real.sqrt (Real.logb 2 (2 * (1 / y))))
      = 3 * T * (a * x / T * Real.sqrt (Real.logb 2 (2 * (1 / x)))
        + b * y / T * Real.sqrt (Real.logb 2 (2 * (1 / y)))) := by
        field_simp
    _ ≤ 3 * T * Real.sqrt (Real.logb 2 (2 * (1 / T))) :=
        mul_le_mul_of_nonneg_left key (by positivity)

/-- `ψ` is concave on `[0, 1]`. -/
theorem psi_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) psi := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [psi_zero, mul_zero, zero_add]
    exact mul_psi_le hb (by linarith) hy0
  rcases hy0.eq_or_lt with rfl | hypos
  · simp only [psi_zero, mul_zero, add_zero]
    exact mul_psi_le ha (by linarith) hx0
  exact psi_concave_pos hxpos hx1 hypos hy1 ha hb hab

/-! ### Averages on the cube -/

lemma avg_add_fn (f g : PM n → ℝ) : Boolean.Cube.avg (fun x => f x + g x) = Boolean.Cube.avg f + Boolean.Cube.avg g := by
  simpa using Boolean.Cube.avg_linear 1 f g

lemma avg_const_fn (c : ℝ) : Boolean.Cube.avg (fun _ : PM n => c) = c := by
  have h := Boolean.Cube.avg_const_mul_left (ι := Fin n) c (fun _ => 1)
  simp only [mul_one] at h
  rw [h, Boolean.Cube.avg_const_one, mul_one]

lemma avg_finsum {β : Type*} (s : Finset β) (F : β → PM n → ℝ) :
    Boolean.Cube.avg (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, Boolean.Cube.avg (F i) := by
  unfold Boolean.Cube.avg
  rw [Finset.sum_comm, Finset.mul_sum]

lemma avg_nonneg' {g : PM n → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ Boolean.Cube.avg g := by
  have := Boolean.Cube.avg_le_avg (f := fun _ : PM n => (0 : ℝ)) hg
  rwa [avg_const_fn] at this

lemma eq_zero_of_avg_eq_zero {g : PM n → ℝ} (hg : ∀ x, 0 ≤ g x) (h : Boolean.Cube.avg g = 0) (x : PM n) :
    g x = 0 := by
  unfold Boolean.Cube.avg at h
  have hc : (0 : ℝ) < Fintype.card (PM n) := by exact_mod_cast Fintype.card_pos
  have hs : ∑ y : PM n, g y = 0 := by
    rcases mul_eq_zero.1 h with h1 | h1
    · exfalso; simp at h1
    · exact h1
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hg y)).1 hs x (Finset.mem_univ x)

lemma avg_chi_singleton (i : Fin n) : Boolean.Cube.avg (Boolean.Cube.χ ({i} : Finset (Fin n))) = 0 := by
  have h := Boolean.Cube.χ_orthonormal ({i} : Finset (Fin n)) ∅
  simpa using h

/-- Jensen's inequality for the uniform average and a concave function. -/
lemma avg_comp_le_of_concaveOn {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ) (v : PM n → ℝ)
    (hv : ∀ z, v z ∈ s) : Boolean.Cube.avg (fun z => φ (v z)) ≤ φ (Boolean.Cube.avg v) := by
  unfold Boolean.Cube.avg
  have hc : (0 : ℝ) < Fintype.card (PM n) := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _z : PM n, (1 / (Fintype.card (PM n) : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have := hφ.le_map_sum (t := Finset.univ) (w := fun _ => 1 / (Fintype.card (PM n) : ℝ))
    (p := v) (fun _ _ => by positivity) hw (fun z _ => hv z)
  simp only [smul_eq_mul] at this
  rw [Finset.mul_sum, Finset.mul_sum]
  exact this

/-! ### Linear forms `∑ a_i x_i` -/

/-- The linear form `∑_i a_i x_i`. -/
def linSum (a : Fin n → ℝ) : PM n → ℝ := fun x => ∑ i, a i * Boolean.Cube.χ {i} x

lemma ip_linSum (g : PM n → ℝ) (a : Fin n → ℝ) :
    Boolean.Cube.ip g (linSum a) = ∑ i, a i * Boolean.Cube.fhat g {i} := by
  unfold Boolean.Cube.ip linSum
  simp_rw [Finset.mul_sum]
  rw [avg_finsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun x => g x * (a i * Boolean.Cube.χ {i} x)) = fun x => a i * (g x * Boolean.Cube.χ {i} x) from
    funext fun x => by ring, Boolean.Cube.avg_const_mul_left]
  rfl

lemma fhat_linSum (a : Fin n → ℝ) (S : Finset (Fin n)) :
    Boolean.Cube.fhat (linSum a) S = ∑ i, a i * (if ({i} : Finset (Fin n)) = S then 1 else 0) := by
  unfold Boolean.Cube.fhat Boolean.Cube.ip linSum
  simp_rw [Finset.sum_mul]
  rw [avg_finsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun x => a i * Boolean.Cube.χ {i} x * Boolean.Cube.χ S x) = fun x => a i * (Boolean.Cube.χ {i} x * Boolean.Cube.χ S x)
    from funext fun x => by ring, Boolean.Cube.avg_const_mul_left, Boolean.Cube.χ_orthonormal]

lemma ip_linSum_self (a : Fin n → ℝ) : Boolean.Cube.ip (linSum a) (linSum a) = ∑ i, a i ^ 2 := by
  rw [ip_linSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fhat_linSum]
  simp [Finset.singleton_inj, sq]

lemma avg_linSum (a : Fin n → ℝ) : Boolean.Cube.avg (linSum a) = 0 := by
  unfold linSum
  rw [avg_finsum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Boolean.Cube.avg_const_mul_left (a i) (Boolean.Cube.χ {i}), avg_chi_singleton, mul_zero]

lemma avg_exp_mul_chi_singleton (i : Fin n) (c : ℝ) :
    Boolean.Cube.avg (fun x : PM n => Real.exp (c * Boolean.Cube.χ {i} x)) = Real.cosh c := by
  have h : ∀ x : PM n,
      Real.exp (c * Boolean.Cube.χ {i} x) = Real.sinh c * Boolean.Cube.χ {i} x + Real.cosh c := by
    intro x
    simp only [Boolean.Cube.χ, Finset.prod_singleton, Boolean.Cube.sgn]
    cases x i
    · simp [Real.cosh_add_sinh, add_comm]
    · simp only [ite_true, mul_neg, mul_one]
      rw [← Real.cosh_sub_sinh]
      ring
  simp_rw [h]
  rw [Boolean.Cube.avg_linear (Real.sinh c) (Boolean.Cube.χ {i}) (fun _ => Real.cosh c), avg_chi_singleton,
    avg_const_fn]
  ring

/-- Hoeffding's moment-generating-function bound for a Rademacher linear form:
`𝔼 exp(λ ∑ a_i x_i) ≤ exp(λ² ∑ a_i² / 2)`. -/
theorem avg_exp_linSum_le (a : Fin n → ℝ) (l : ℝ) :
    Boolean.Cube.avg (fun x => Real.exp (l * linSum a x)) ≤ Real.exp (l ^ 2 * (∑ i, a i ^ 2) / 2) := by
  have hprod : (fun x => Real.exp (l * linSum a x))
      = fun x => ∏ i ∈ Finset.univ, (fun (j : Fin n) (y : PM n) =>
          Real.exp ((l * a j) * Boolean.Cube.χ {j} y)) i x := by
    funext x
    rw [linSum, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by ring_nf
  rw [hprod, Boolean.Cube.avg_prod_of_dependsOn (fun i : Fin n => ({i} : Finset (Fin n))) _ ?_ ?_]
  · simp only [avg_exp_mul_chi_singleton]
    calc ∏ i, Real.cosh (l * a i) ≤ ∏ i, Real.exp ((l * a i) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
            (fun i _ => Real.cosh_le_exp_half_sq _)
      _ = Real.exp (l ^ 2 * (∑ i, a i ^ 2) / 2) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
  · intro i x y hxy
    simp [Boolean.Cube.χ, hxy i (Finset.mem_singleton_self i)]
  · intro i j hij
    exact Finset.disjoint_singleton.mpr hij

/-! ### The Chernoff/entropy step -/

/-- Pointwise `λ Y ≤ e^{λY - c} + c - 1`, multiplied by an indicator-like `0 ≤ g ≤ 1` and averaged,
with `c = λ² s/2 - ln α`: `λ 𝔼[g Y] ≤ α (λ² s/2 + ln(1/α))`, `α = 𝔼[g]`. -/
theorem chernoff_step (g Y : PM n → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (s l : ℝ)
    (hY : Boolean.Cube.avg (fun x => Real.exp (l * Y x)) ≤ Real.exp (l ^ 2 * s / 2))
    (hα : 0 < Boolean.Cube.avg g) :
    l * Boolean.Cube.avg (fun x => g x * Y x) ≤
      Boolean.Cube.avg g * (l ^ 2 * s / 2 - Real.log (Boolean.Cube.avg g)) := by
  set α := Boolean.Cube.avg g with hαdef
  set c := l ^ 2 * s / 2 - Real.log α with hc
  have hpt : ∀ x, l * (g x * Y x) ≤ Real.exp (-c) * Real.exp (l * Y x) + (c - 1) * g x := by
    intro x
    have h1 := Real.add_one_le_exp (l * Y x - c)
    have h2 : Real.exp (l * Y x - c) = Real.exp (-c) * Real.exp (l * Y x) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2] at h1
    have h3 : 0 ≤ Real.exp (-c) * Real.exp (l * Y x) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (hg0 x), mul_nonneg (sub_nonneg.2 (hg1 x)) h3]
  have hav := Boolean.Cube.avg_le_avg hpt
  rw [Boolean.Cube.avg_const_mul_left l (fun x => g x * Y x),
    Boolean.Cube.avg_linear (Real.exp (-c)) (fun x => Real.exp (l * Y x)) (fun x => (c - 1) * g x),
    Boolean.Cube.avg_const_mul_left (c - 1) g] at hav
  have hexp : Real.exp (-c) * Real.exp (l ^ 2 * s / 2) = α := by
    rw [← Real.exp_add, hc]
    ring_nf
    exact Real.exp_log hα
  have hmono := mul_le_mul_of_nonneg_left hY (Real.exp_pos (-c)).le
  rw [← hαdef] at hav
  nlinarith

/-- Optimising `λ` in `chernoff_step`: `m² ≤ 2 α² s ln(1/α)`. -/
theorem sq_le_of_chernoff {α m s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (h : ∀ l : ℝ, l * m ≤ α * (l ^ 2 * s / 2 - Real.log α)) :
    m ^ 2 ≤ 2 * α ^ 2 * s * (-Real.log α) := by
  have hl := h (m / (α * s))
  have hαs : 0 < α * s := mul_pos hα hs
  have e1 : m / (α * s) * m = 2 * (m ^ 2 / (2 * (α * s))) := by field_simp
  have e2 : α * ((m / (α * s)) ^ 2 * s / 2 - Real.log α)
      = m ^ 2 / (2 * (α * s)) - α * Real.log α := by
    field_simp
  rw [e1, e2] at hl
  have h3 : m ^ 2 / (2 * (α * s)) ≤ -α * Real.log α := by linarith
  rw [div_le_iff₀ (by positivity)] at h3
  nlinarith

/-- `8 α² ln(1/α) ≤ ψ(4α(1-α))²` for `0 < α ≤ ½`. -/
lemma eight_sq_log_le_psi_sq {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    8 * α ^ 2 * (-Real.log α) ≤ psi (4 * α * (1 - α)) ^ 2 := by
  have hmono := psi_sq_monotoneOn (a := 2 * α) (b := 4 * α * (1 - α))
    ⟨by linarith, by linarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  simp only at hmono
  refine le_trans ?_ hmono
  rw [psi_sq_eq (by linarith) (by linarith)]
  have e : (2 : ℝ) / (2 * α) = α⁻¹ := by field_simp
  rw [e, Real.logb, Real.log_inv]
  have hlogα : Real.log α ≤ 0 := Real.log_nonpos hα0.le (by linarith)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hdiv : -Real.log α ≤ -Real.log α / Real.log 2 := by
    rw [le_div_iff₀ hl]; nlinarith
  have : 0 ≤ α ^ 2 := sq_nonneg α
  nlinarith

/-- One-sided core: `g` the indicator of a set of measure `α ≤ ½`, `Y` with Gaussian mgf of
variance proxy `s`, `m = 𝔼[g Y] ≥ 0`.  Then `(2m)² ≤ s ψ(4α(1-α))²`. -/
theorem two_avg_sq_le (g Y : PM n → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {s : ℝ}
    (hs : 0 < s) (hY : ∀ l : ℝ, Boolean.Cube.avg (fun x => Real.exp (l * Y x)) ≤ Real.exp (l ^ 2 * s / 2))
    (hα : Boolean.Cube.avg g ≤ 1 / 2) :
    (2 * Boolean.Cube.avg (fun x => g x * Y x)) ^ 2 ≤ s * psi (4 * Boolean.Cube.avg g * (1 - Boolean.Cube.avg g)) ^ 2 := by
  rcases (avg_nonneg' hg0).eq_or_lt with h0 | hpos
  · have hz : ∀ x, g x = 0 := eq_zero_of_avg_eq_zero hg0 h0.symm
    have : Boolean.Cube.avg (fun x => g x * Y x) = 0 := by
      simp only [hz, zero_mul]; exact avg_const_fn 0
    rw [this]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hsq := sq_le_of_chernoff hpos hs
      (fun l => chernoff_step g Y hg0 hg1 s l (hY l) hpos)
    have h8 := eight_sq_log_le_psi_sq hpos hα
    have := mul_le_mul_of_nonneg_left h8 hs.le
    nlinarith

/-- For Boolean-valued `f`, splitting into the indicators of `{f = 1}` and `{f = -1}`. -/
lemma boolean_split (f : PM n → ℝ) (hf : IsBooleanValued f) :
    let gA : PM n → ℝ := fun x => if f x = 1 then 1 else 0
    let gB : PM n → ℝ := fun x => if f x = 1 then 0 else 1
    (∀ x, f x = gA x - gB x) ∧ (∀ x, gA x + gB x = 1) ∧
      Boolean.Cube.avg gA + Boolean.Cube.avg gB = 1 ∧
      Boolean.Cube.var f = 4 * Boolean.Cube.avg gA * Boolean.Cube.avg gB := by
  intro gA gB
  have hfx : ∀ x, f x = gA x - gB x := by
    intro x
    rcases hf x with h | h
    · simp [gA, gB, h]
    · simp [gA, gB, h]; norm_num
  have hsum : ∀ x, gA x + gB x = 1 := by
    intro x
    by_cases h : f x = 1 <;> simp [gA, gB, h]
  have hav : Boolean.Cube.avg gA + Boolean.Cube.avg gB = 1 := by
    rw [← avg_add_fn]
    simp only [hsum]
    exact avg_const_fn 1
  refine ⟨hfx, hsum, hav, ?_⟩
  have hff : Boolean.Cube.ip f f = 1 := by
    unfold Boolean.Cube.ip
    have : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
      funext x; rcases hf x with h | h <;> rw [h] <;> norm_num
    rw [this]; exact avg_const_fn 1
  have hf_avg : Boolean.Cube.avg f = Boolean.Cube.avg gA - Boolean.Cube.avg gB := by
    have : f = fun x => 1 * gA x + (-1) * gB x := by funext x; rw [hfx]; ring
    rw [this, Boolean.Cube.avg_linear, Boolean.Cube.avg_const_mul_left]
    ring
  rw [Boolean.Cube.var, hff, hf_avg]
  have hB : Boolean.Cube.avg gB = 1 - Boolean.Cube.avg gA := by linarith
  rw [hB]
  ring

/-- For Boolean-valued `f`, `0 ≤ Var[f] ≤ 1`. -/
lemma var_mem_Icc_of_boolean (f : PM n → ℝ) (hf : IsBooleanValued f) :
    Boolean.Cube.var f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, hsum, hav, hvar⟩ := boolean_split f hf
  have hA : 0 ≤ Boolean.Cube.avg (fun x => if f x = 1 then (1 : ℝ) else 0) :=
    avg_nonneg' fun x => by split_ifs <;> norm_num
  have hB : 0 ≤ Boolean.Cube.avg (fun x => if f x = 1 then (0 : ℝ) else 1) :=
    avg_nonneg' fun x => by split_ifs <;> norm_num
  rw [hvar]
  constructor
  · positivity
  · nlinarith [sq_nonneg (Boolean.Cube.avg (fun x => if f x = 1 then (1 : ℝ) else 0)
      - Boolean.Cube.avg (fun x => if f x = 1 then (0 : ℝ) else 1))]

/-- **Core estimate.** For Boolean-valued `f` and a linear form `L = ∑ a_i x_i`,
`⟨f, L⟩ ≤ ‖a‖₂ ψ(Var[f])`. -/
theorem ip_linSum_le_psi (f : PM n → ℝ) (hf : IsBooleanValued f) (a : Fin n → ℝ) :
    Boolean.Cube.ip f (linSum a) ≤ Real.sqrt (∑ i, a i ^ 2) * psi (Boolean.Cube.var f) := by
  obtain ⟨hfx, hsum, hav, hvar⟩ := boolean_split f hf
  set gA : PM n → ℝ := fun x => if f x = 1 then 1 else 0 with hgA
  set gB : PM n → ℝ := fun x => if f x = 1 then 0 else 1 with hgB
  set s := ∑ i, a i ^ 2 with hsdef
  set Y := linSum a with hYdef
  have hV := var_mem_Icc_of_boolean f hf
  have hRHS : 0 ≤ Real.sqrt s * psi (Boolean.Cube.var f) :=
    mul_nonneg (Real.sqrt_nonneg _) (psi_nonneg hV.1)
  rcases le_or_gt (Boolean.Cube.ip f Y) 0 with hneg | hpos
  · exact hneg.trans hRHS
  have hs : 0 < s := by
    rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)) : 0 ≤ s).eq_or_lt with h | h
    · exfalso
      have ha : ∀ i, a i = 0 := fun i =>
        pow_eq_zero_iff (n := 2) (by norm_num) |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).1 h.symm i
            (Finset.mem_univ i))
      have hY0 : Y = fun _ => 0 := by funext x; simp [hYdef, linSum, ha]
      have : Boolean.Cube.ip f Y = 0 := by
        rw [hY0]; unfold Boolean.Cube.ip; simp only [mul_zero]; exact avg_const_fn 0
      linarith
    · exact h
  have hgA0 : ∀ x, 0 ≤ gA x := fun x => by simp only [hgA]; split_ifs <;> norm_num
  have hgA1 : ∀ x, gA x ≤ 1 := fun x => by simp only [hgA]; split_ifs <;> norm_num
  have hgB0 : ∀ x, 0 ≤ gB x := fun x => by simp only [hgB]; split_ifs <;> norm_num
  have hgB1 : ∀ x, gB x ≤ 1 := fun x => by simp only [hgB]; split_ifs <;> norm_num
  -- `𝔼[gA Y] + 𝔼[gB Y] = 𝔼[Y] = 0`, `⟨f, Y⟩ = 𝔼[gA Y] - 𝔼[gB Y]`.
  have hmsum : Boolean.Cube.avg (fun x => gA x * Y x) + Boolean.Cube.avg (fun x => gB x * Y x) = 0 := by
    rw [← avg_add_fn]
    have : (fun x => gA x * Y x + gB x * Y x) = Y := by
      funext x; rw [← add_mul, hsum, one_mul]
    rw [this, hYdef, avg_linSum]
  have hipm : Boolean.Cube.ip f Y = Boolean.Cube.avg (fun x => gA x * Y x) - Boolean.Cube.avg (fun x => gB x * Y x) := by
    unfold Boolean.Cube.ip
    have : (fun x => f x * Y x) = fun x => 1 * (gA x * Y x) + (-1) * (gB x * Y x) := by
      funext x; rw [hfx]; ring
    rw [this, Boolean.Cube.avg_linear, Boolean.Cube.avg_const_mul_left]
    ring
  have hmgf : ∀ l : ℝ, Boolean.Cube.avg (fun x => Real.exp (l * Y x)) ≤ Real.exp (l ^ 2 * s / 2) :=
    fun l => avg_exp_linSum_le a l
  have hmgf' : ∀ l : ℝ, Boolean.Cube.avg (fun x => Real.exp (l * (-Y x))) ≤ Real.exp (l ^ 2 * s / 2) := by
    intro l
    have := hmgf (-l)
    simp only [neg_mul, mul_neg, neg_sq] at this ⊢
    exact this
  have hsq : Boolean.Cube.ip f Y ^ 2 ≤ s * psi (Boolean.Cube.var f) ^ 2 := by
    rcases le_or_gt (Boolean.Cube.avg gA) (1 / 2) with hA | hA
    · have h := two_avg_sq_le gA Y hgA0 hgA1 hs hmgf hA
      have hv : Boolean.Cube.var f = 4 * Boolean.Cube.avg gA * (1 - Boolean.Cube.avg gA) := by
        rw [hvar]; congr 1; linarith
      rw [hv]
      have : Boolean.Cube.ip f Y = 2 * Boolean.Cube.avg (fun x => gA x * Y x) := by linarith
      rw [this]; exact h
    · have hB : Boolean.Cube.avg gB ≤ 1 / 2 := by linarith
      have h := two_avg_sq_le gB (fun x => -Y x) hgB0 hgB1 hs hmgf' hB
      have hv : Boolean.Cube.var f = 4 * Boolean.Cube.avg gB * (1 - Boolean.Cube.avg gB) := by
        rw [hvar, show Boolean.Cube.avg gA = 1 - Boolean.Cube.avg gB by linarith]; ring
      rw [hv]
      have hneg : Boolean.Cube.avg (fun x => gB x * -Y x) = -Boolean.Cube.avg (fun x => gB x * Y x) := by
        have := Boolean.Cube.avg_const_mul_left (-1) (fun x => gB x * Y x)
        rw [show (fun x => gB x * -Y x) = fun x => -1 * (gB x * Y x) from
          funext fun x => by ring, this]
        ring
      have : Boolean.Cube.ip f Y = 2 * Boolean.Cube.avg (fun x => gB x * -Y x) := by rw [hneg]; linarith
      rw [this]; exact h
  have hψ := psi_nonneg hV.1
  calc Boolean.Cube.ip f Y ≤ Real.sqrt (s * psi (Boolean.Cube.var f) ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt s * psi (Boolean.Cube.var f) := by
        rw [Real.sqrt_mul hs.le, Real.sqrt_sq hψ]

/-- `S ≤ √S · P` with `S ≥ 0` gives `S ≤ P²`. -/
lemma le_sq_of_le_sqrt_mul {S P : ℝ} (hS : 0 ≤ S) (h : S ≤ Real.sqrt S * P) :
    S ≤ P ^ 2 := by
  have hr := Real.sq_sqrt hS
  have hr0 := Real.sqrt_nonneg S
  nlinarith

lemma sum_filter_card_one {β : Type*} [AddCommMonoid β] (F : Finset (Fin n) → β) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 1), F S = ∑ i, F {i} := by
  rw [show univ.filter (fun S : Finset (Fin n) => S.card = 1) = powersetCard 1 univ by
    rw [powersetCard_eq_filter, powerset_univ], powersetCard_one, sum_map]
  rfl

lemma W1_eq_sum_singleton (f : PM n → ℝ) : W1 f = ∑ i, Boolean.Cube.fhat f {i} ^ 2 := by
  unfold W1 W
  exact sum_filter_card_one (fun S => Boolean.Cube.fhat f S ^ 2)

/-- A linear function is the linear form of its degree-1 coefficients. -/
lemma eq_linSum_of_isLinear {L : PM n → ℝ} (hL : IsLinear L) :
    L = linSum (fun i => Boolean.Cube.fhat L {i}) := by
  funext x
  have hx := congrFun (Boolean.Cube.fourier_expand L) x
  rw [hx, linSum, ← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) => S.card = 1)]
  · exact sum_filter_card_one (fun S => Boolean.Cube.fhat L S * Boolean.Cube.χ S x)
  · intro S _ hS
    by_contra hc
    exact hS (by rw [hL S hc, zero_mul])

/-- **Level 1 Inequality** (constant 9, `log₂`): `W^1[f] ≤ 9 Var[f]² log₂(2/Var[f])`
for Boolean-valued `f` (at `Var[f] = 0` both sides vanish). -/
theorem level_one (f : PM n → ℝ) (hf : IsBooleanValued f) :
    W1 f ≤ 9 * Boolean.Cube.var f ^ 2 * Real.logb 2 (2 / Boolean.Cube.var f) := by
  have hV := var_mem_Icc_of_boolean f hf
  have hcore := ip_linSum_le_psi f hf (fun i => Boolean.Cube.fhat f {i})
  have hip : Boolean.Cube.ip f (linSum (fun i => Boolean.Cube.fhat f {i})) = W1 f := by
    rw [ip_linSum, W1_eq_sum_singleton]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hip, ← W1_eq_sum_singleton] at hcore
  have hW : 0 ≤ W1 f := by rw [W1_eq_sum_singleton]; positivity
  rw [← psi_sq_eq hV.1 (by linarith [hV.2])]
  exact le_sq_of_le_sqrt_mul hW hcore

lemma fhat_add_const (f : PM n → ℝ) (c : ℝ) (S : Finset (Fin n)) :
    Boolean.Cube.fhat (fun x => f x + c) S = Boolean.Cube.fhat f S + c * Boolean.Cube.avg (Boolean.Cube.χ S) := by
  unfold Boolean.Cube.fhat Boolean.Cube.ip
  rw [show (fun x => (f x + c) * Boolean.Cube.χ S x) = fun x => 1 * (f x * Boolean.Cube.χ S x) + c * Boolean.Cube.χ S x
    from funext fun x => by ring, Boolean.Cube.avg_linear, Boolean.Cube.avg_const_mul_left, one_mul]

lemma W1_add_const (f : PM n → ℝ) (c : ℝ) : W1 (fun x => f x + c) = W1 f := by
  rw [W1_eq_sum_singleton, W1_eq_sum_singleton]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fhat_add_const, avg_chi_singleton, mul_zero, add_zero]

lemma var_add_const (f : PM n → ℝ) (c : ℝ) : Boolean.Cube.var (fun x => f x + c) = Boolean.Cube.var f := by
  unfold Boolean.Cube.var Boolean.Cube.ip
  rw [show (fun x => (f x + c) * (f x + c)) = fun x => 1 * (f x * f x) + (2 * c * f x + c ^ 2)
    from funext fun x => by ring, Boolean.Cube.avg_linear, avg_add_fn, Boolean.Cube.avg_const_mul_left, avg_const_fn,
    avg_add_fn, avg_const_fn]
  ring

/-- **Remark 3.3.** The Level 1 Inequality holds for `f + c`, `f` Boolean-valued. -/
theorem level_one_shift (f : PM n → ℝ) (hf : IsBooleanValued f) (c : ℝ) :
    W1 (fun x => f x + c) ≤
      9 * Boolean.Cube.var (fun x => f x + c) ^ 2 * Real.logb 2 (2 / Boolean.Cube.var (fun x => f x + c)) := by
  rw [W1_add_const, var_add_const]
  exact level_one f hf

/-- **Proposition 3.4.** For Boolean-valued `f` and linear `L`, `⟨f, L⟩ ≤ ‖L‖₂ ψ(Var[f])`. -/
theorem inner_linear_le (f : PM n → ℝ) (hf : IsBooleanValued f) (L : PM n → ℝ)
    (hL : IsLinear L) :
    Boolean.Cube.ip f L ≤ Boolean.Cube.l2norm L * psi (Boolean.Cube.var f) := by
  rw [eq_linSum_of_isLinear hL, Boolean.Cube.l2norm, ip_linSum_self]
  exact ip_linSum_le_psi f hf _

/-- Proposition 3.4 for shifted Boolean functions `f + c` (Remark 3.3), the form the paper's proof
sketch of Theorem 3.20 uses. -/
theorem inner_linear_le_shift (f : PM n → ℝ) (hf : IsBooleanValued f) (c : ℝ) (L : PM n → ℝ)
    (hL : IsLinear L) :
    Boolean.Cube.ip (fun x => f x + c) L ≤ Boolean.Cube.l2norm L * psi (Boolean.Cube.var (fun x => f x + c)) := by
  have hip : Boolean.Cube.ip (fun x => f x + c) L = Boolean.Cube.ip f L := by
    have hL0 : Boolean.Cube.avg L = 0 := by rw [eq_linSum_of_isLinear hL, avg_linSum]
    unfold Boolean.Cube.ip
    rw [show (fun x => (f x + c) * L x) = fun x => 1 * (f x * L x) + c * L x
      from funext fun x => by ring, Boolean.Cube.avg_linear, Boolean.Cube.avg_const_mul_left, hL0]
    ring
  rw [hip, var_add_const]
  exact inner_linear_le f hf L hL

lemma mix_compl (R : Finset (Fin n)) (x z : PM n) : Boolean.Cube.mix Rᶜ z x = Boolean.Cube.mix R x z := by
  funext i
  by_cases h : i ∈ R <;> simp [Boolean.Cube.mix, h]

/-- Fubini for restrictions: if `Y` only depends on the `R`-coordinates,
`⟨f, Y⟩ = 𝔼_z ⟨f_{R|z}, Y⟩`. -/
lemma ip_eq_avg_restr (f Y : PM n → ℝ) (R : Finset (Fin n))
    (hY : ∀ x z, Y (Boolean.Cube.mix R x z) = Y x) :
    Boolean.Cube.ip f Y = Boolean.Cube.avg (fun z => Boolean.Cube.ip (restr R z f) Y) := by
  unfold Boolean.Cube.ip restr
  rw [← Boolean.Cube.avg_avg_mix Rᶜ (fun x => f x * Y x)]
  congr 1
  funext z
  congr 1
  funext x
  rw [mix_compl, hY]

/-- **Proposition 3.5.** For Boolean-valued `f` and `R ⊆ [n]`,
`∑_{j ∈ R} f̂(j)² ≤ ψ²(Vr_R[f])`. -/
theorem sum_sq_level_one_le (f : PM n → ℝ) (hf : IsBooleanValued f) (R : Finset (Fin n)) :
    ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 ≤ psi (Vr R f) ^ 2 := by
  set a : Fin n → ℝ := fun j => if j ∈ R then Boolean.Cube.fhat f {j} else 0 with ha
  have hR : ∀ F : Fin n → ℝ, ∑ j, (if j ∈ R then F j else 0) = ∑ j ∈ R, F j := by
    intro F
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hip : Boolean.Cube.ip f (linSum a) = ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 := by
    rw [ip_linSum, ← hR]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha]
    split_ifs <;> ring
  have hs : ∑ i, a i ^ 2 = ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 := by
    rw [← hR]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha]
    split_ifs <;> ring
  have hdep : ∀ x z, linSum a (Boolean.Cube.mix R x z) = linSum a x := by
    intro x z
    unfold linSum
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ R
    · simp [Boolean.Cube.χ, hj]
    · simp [ha, hj]
  have hVr : ∀ z, Boolean.Cube.var (restr R z f) ∈ Set.Icc (0 : ℝ) 1 :=
    fun z => var_mem_Icc_of_boolean _ (isBooleanValued_restr R z f hf)
  have hmain : Boolean.Cube.ip f (linSum a) ≤ Real.sqrt (∑ i, a i ^ 2) * psi (Vr R f) := by
    rw [ip_eq_avg_restr f _ R hdep]
    calc Boolean.Cube.avg (fun z => Boolean.Cube.ip (restr R z f) (linSum a))
        ≤ Boolean.Cube.avg (fun z => Real.sqrt (∑ i, a i ^ 2) * psi (Boolean.Cube.var (restr R z f))) :=
          Boolean.Cube.avg_le_avg fun z => ip_linSum_le_psi _ (isBooleanValued_restr R z f hf) a
      _ = Real.sqrt (∑ i, a i ^ 2) * Boolean.Cube.avg (fun z => psi (Boolean.Cube.var (restr R z f))) :=
          Boolean.Cube.avg_const_mul_left _ _
      _ ≤ Real.sqrt (∑ i, a i ^ 2) * psi (Vr R f) :=
          mul_le_mul_of_nonneg_left
            (avg_comp_le_of_concaveOn psi_concaveOn (fun z => Boolean.Cube.var (restr R z f)) hVr)
            (Real.sqrt_nonneg _)
  rw [hip, hs] at hmain
  exact le_sq_of_le_sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _) hmain

end Cube
end Gaussian.KindlerODonnell
