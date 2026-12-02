import Gaussian.KindlerODonnell.Cube.LevelOne
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kindler–O'Donnell §3.3: the function `𝒬` (Definition 3.6, Facts 3.7, 3.8, Lemma 3.9)

This file defines the function `𝒬` of §3.3 of G. Kindler and R. O'Donnell, *Gaussian noise
sensitivity and Fourier tails*, proves its analytic properties (Facts 3.7 and 3.8), and derives
Lemma 3.9, a lower bound on the restricted variance `Vr_R[f]` of a Boolean function.

## Main definitions and results

* Definition 3.6: `Q t = 𝒬(t) = ¼ √(t / log₂(8/t))` (meaningful on `[0, 1]`; `Q 0 = 0` holds by
  `simp`, since `8/0 = 0` and `log 0 = 0` in Lean).
* Fact 3.7: `Q_le_psi_sq_inv` (`ψ²(𝒬(t)) ≤ t` on `[0,1]`, i.e. `𝒬 ≤ (ψ²)⁻¹`), `Q_monotoneOn`,
  `Q_concaveOn`, `Q_zero`, `Q_subadditive`.
* Fact 3.8: `Q_add_ge_sub` (`𝒬(s + t) ≥ 𝒬(s) - 𝒬(|t|)`), with the domain made explicit
  (`s, s + t ∈ [0,1]`; off `[0,1]` the formula for `𝒬` is not monotone, and the paper's
  hypotheses `s ≥ 0, t ≥ -s` leave `s + t ≤ 1` implicit).
* Consequences used in Corollary 3.12 / Theorem 1.4: `Q_mul_ge` (`𝒬(a t) ≥ a 𝒬(t)`, `a ∈ [0,1]`)
  and `Q_le_quarter_sqrt` (`𝒬(t) ≤ ¼ √t / √(log₂ 8) ≤ ¼ √t` on `[0,1]`).
* Lemma 3.9: `Q_le_Vr` (`Vr_R[f] ≥ 𝒬(∑_{j∈R} f̂(j)²)`), equivalent to Proposition 3.5.

With `log₂`, Fact 3.7 holds strictly on `(0, 1]` (`Q_psi_sq_lt`), and concavity of `𝒬` holds on
`(0, 8 e^{-√3}] ⊇ (0, 1]` (`(√h)'' ∝ 3 - ln²(8/t)` for `h = t/ln(8/t)`).

Lemma 3.9 is deduced from Proposition 3.5 (`sum_sq_level_one_le`) and Fact 3.7.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}


/-- Definition 3.6: `𝒬(t) = ¼ √(t / log₂(8/t))`. -/
def Q (t : ℝ) : ℝ := (1 / 4) * Real.sqrt (t / Real.logb 2 (8 / t))

@[simp] lemma Q_zero : Q 0 = 0 := by simp [Q]

lemma Q_nonneg (t : ℝ) : 0 ≤ Q t := by unfold Q; positivity

/-! ### Elementary bounds on `log₂(8/t)` -/

lemma logb_ge_three (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 3 ≤ Real.logb 2 (8 / t) := by
  obtain ⟨h0, h1⟩ := ht
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  rw [show ((2 : ℝ) ^ (3 : ℝ)) = 8 by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
  rw [le_div_iff₀ h0]; linarith

lemma Q_pos (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < Q t := by
  have h := logb_ge_three t ht
  unfold Q
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos ht.1 (by linarith)))

/-- `𝒬(t) ≤ ¼ √t` on `[0, 1]` (as `log₂(8/t) ≥ 3 ≥ 1`). -/
theorem Q_le_quarter_sqrt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Q t ≤ (1 / 4) * Real.sqrt t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; simp
  · have hL := logb_ge_three t ⟨h, ht.2⟩
    have : t / Real.logb 2 (8 / t) ≤ t := div_le_self h.le (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num)

/-- Fact 3.7: `𝒬` is monotone on `[0, 1]`. -/
theorem Q_monotoneOn : MonotoneOn Q (Set.Icc 0 1) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h, Q_zero]; exact Q_nonneg t
  · have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨h, hs.2⟩
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨h.trans_le hst, ht.2⟩
    have hLs := logb_ge_three s hs'
    have hLt := logb_ge_three t ht'
    have hLst : Real.logb 2 (8 / t) ≤ Real.logb 2 (8 / s) :=
      Real.logb_le_logb_of_le (by norm_num) (by have := ht'.1; positivity)
        (div_le_div_of_nonneg_left (by norm_num) h hst)
    unfold Q
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    calc s / Real.logb 2 (8 / s) ≤ t / Real.logb 2 (8 / s) := by
          gcongr
      _ ≤ t / Real.logb 2 (8 / t) := by
          apply div_le_div_of_nonneg_left ht'.1.le (by linarith) hLst

/-- `a · log₂(1/a) ≤ (1 - a) · 3`. -/
lemma mul_logb_inv_le (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) :
    a * Real.logb 2 (1 / a) ≤ 3 * (1 - a) := by
  have hl2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog : Real.log (1 / a) ≤ 1 / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : a * Real.log (1 / a) ≤ 1 - a := by
    calc a * Real.log (1 / a) ≤ a * (1 / a - 1) := mul_le_mul_of_nonneg_left hlog h0.le
      _ = 1 - a := by field_simp
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

lemma Q_mul_ge_pos (a t : ℝ) (h : 0 < a) (ha1 : a ≤ 1) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    a * Q t ≤ Q (a * t) := by
  have hat : a * t ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos h ht.1, (by calc a * t ≤ 1 * 1 := mul_le_mul ha1 ht.2 ht.1.le zero_le_one
      _ = 1 := one_mul 1)⟩
  have hLt := logb_ge_three t ht
  have hLat := logb_ge_three _ hat
  have hrel : Real.logb 2 (8 / (a * t)) = Real.logb 2 (8 / t) + Real.logb 2 (1 / a) := by
    have := ht.1
    rw [← Real.logb_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hkey := mul_logb_inv_le a h ha1
  have hL' : a * Real.logb 2 (8 / (a * t)) ≤ Real.logb 2 (8 / t) := by
    rw [hrel]; nlinarith
  have e1 : a * Q t = (1 / 4) * Real.sqrt (a ^ 2 * t / Real.logb 2 (8 / t)) := by
    unfold Q
    have : a ^ 2 * t / Real.logb 2 (8 / t) = a ^ 2 * (t / Real.logb 2 (8 / t)) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq h.le]; ring
  rw [e1]
  unfold Q
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hat0 : 0 ≤ a * t := (mul_pos h ht.1).le
  calc a ^ 2 * t * Real.logb 2 (8 / (a * t))
      = (a * t) * (a * Real.logb 2 (8 / (a * t))) := by ring
    _ ≤ (a * t) * Real.logb 2 (8 / t) := mul_le_mul_of_nonneg_left hL' hat0
    _ = a * t * Real.logb 2 (8 / t) := by ring

/-- `𝒬(a t) ≥ a 𝒬(t)` for `a, t ∈ [0, 1]` (concavity and `𝒬(0) = 0`). -/
theorem Q_mul_ge (a t : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a * Q t ≤ Q (a * t) := by
  rcases eq_or_lt_of_le ha.1 with h | h
  · rw [← h]; simp
  rcases eq_or_lt_of_le ht.1 with h' | h'
  · rw [← h']; simp
  exact Q_mul_ge_pos a t h ha.2 ⟨h', ht.2⟩

/-- Fact 3.7: `𝒬` is subadditive on `[0, 1]`. -/
theorem Q_subadditive (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    Q (s + t) ≤ Q s + Q t := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h | h
  · have h1 : s = 0 := by linarith
    have h2 : t = 0 := by linarith
    simp [h1, h2]
  · have hm : s + t ≠ 0 := h.ne'
    have h1 := Q_mul_ge (s / (s + t)) (s + t)
      ⟨div_nonneg hs h.le, (div_le_one h).2 (by linarith)⟩ ⟨h.le, hst⟩
    have h2 := Q_mul_ge (t / (s + t)) (s + t)
      ⟨div_nonneg ht h.le, (div_le_one h).2 (by linarith)⟩ ⟨h.le, hst⟩
    rw [div_mul_cancel₀ _ hm] at h1 h2
    have : s / (s + t) * Q (s + t) + t / (s + t) * Q (s + t) = Q (s + t) := by
      rw [← add_mul, ← add_div, div_self hm, one_mul]
    linarith

/-- **Fact 3.8.** For `s ≥ 0`, `t ≥ -s`, `s ≤ 1`, `s + t ≤ 1`: `𝒬(s + t) ≥ 𝒬(s) - 𝒬(|t|)`. -/
theorem Q_add_ge_sub (s t : ℝ) (hs : 0 ≤ s) (hts : -s ≤ t) (hs1 : s ≤ 1) (hst : s + t ≤ 1) :
    Q s - Q |t| ≤ Q (s + t) := by
  rcases le_or_gt 0 t with h | h
  · have := Q_monotoneOn ⟨hs, hs1⟩ ⟨by linarith, hst⟩ (by linarith : s ≤ s + t)
    linarith [Q_nonneg |t|]
  · have habs : |t| = -t := abs_of_neg h
    have := Q_subadditive (s + t) (-t) (by linarith) (by linarith) (by linarith)
    rw [habs]
    have e : s + t + -t = s := by ring
    rw [e] at this
    linarith

/-! ### Concavity of `𝒬` -/

/-- `Qv t = (ln 8 - ln t)⁻¹`, which equals `1 / ln(8/t)` for `t > 0`. -/
def Qv (t : ℝ) : ℝ := (Real.log 8 - Real.log t)⁻¹

lemma two_le_log_eight : 2 ≤ Real.log 8 := by
  have h : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h]; linarith

lemma two_le_log_sub (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 2 ≤ Real.log 8 - Real.log t := by
  have := Real.log_nonpos ht.1.le ht.2
  linarith [two_le_log_eight]

lemma Qv_nonneg (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ Qv t :=
  inv_nonneg.2 (by linarith [two_le_log_sub t ht])

lemma hasDerivAt_Qv (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt Qv (1 / (t * (Real.log 8 - Real.log t) ^ 2)) t := by
  have h2 := two_le_log_sub t ht
  have hne : Real.log 8 - Real.log t ≠ 0 := by linarith
  have h := ((hasDerivAt_const t (Real.log 8)).sub (Real.hasDerivAt_log ht.1.ne')).inv hne
  have := ht.1.ne'
  have e : (1 / (t * (Real.log 8 - Real.log t) ^ 2))
      = -(0 - t⁻¹) / (Real.log 8 - Real.log t) ^ 2 := by
    field_simp; ring
  rw [e]; exact h

lemma key_ineq (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    s * (Real.log 8 - Real.log s) ^ 2 ≤ t * (Real.log 8 - Real.log t) ^ 2 := by
  have ht : 0 < t := hs.trans_le hst
  have hlt2 : 2 ≤ Real.log 8 - Real.log t := two_le_log_sub t ⟨ht, ht1⟩
  have hd0 : 0 ≤ Real.log t - Real.log s := by
    have := Real.log_le_log hs hst; linarith
  have hexp : Real.exp (Real.log t - Real.log s) = t / s := by
    rw [Real.exp_sub, Real.exp_log ht, Real.exp_log hs]
  have hls : Real.log 8 - Real.log s
      = (Real.log 8 - Real.log t) + (Real.log t - Real.log s) := by ring
  generalize Real.log 8 - Real.log t = l at *
  generalize Real.log t - Real.log s = d at *
  have h1 : l + d ≤ Real.exp (d / 2) * l := by
    have := Real.add_one_le_exp (d / 2)
    nlinarith [mul_nonneg hd0 (sub_nonneg.2 hlt2), mul_nonneg (sub_nonneg.2 this) (by linarith : (0:ℝ) ≤ l)]
  have h2 : (l + d) ^ 2 ≤ Real.exp d * l ^ 2 := by
    have e : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have := pow_le_pow_left₀ (by linarith) h1 2
    rw [e]; nlinarith [this]
  rw [hexp] at h2
  rw [hls]
  calc s * (l + d) ^ 2 ≤ s * (t / s * l ^ 2) := mul_le_mul_of_nonneg_left h2 hs.le
    _ = t * l ^ 2 := by field_simp

lemma Qv_concaveOn : ConcaveOn ℝ (Set.Ioc 0 1) Qv := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioc 0 1)
  · intro t ht
    exact (hasDerivAt_Qv t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro t ht
    exact (hasDerivAt_Qv t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro s hs t ht hst
    have h1 := (hasDerivAt_Qv s ⟨hs.1, hs.2.le⟩).deriv
    have h2 := (hasDerivAt_Qv t ⟨ht.1, ht.2.le⟩).deriv
    rw [h1, h2]
    have hpos : 0 < s * (Real.log 8 - Real.log s) ^ 2 := by
      have := two_le_log_sub s ⟨hs.1, hs.2.le⟩
      have := hs.1
      positivity
    exact one_div_le_one_div_of_le hpos (key_ineq s t hs.1 hst ht.2.le)

lemma sqrt_mul_cauchy (A B p q : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : (p * q) ^ 2 = A * B) : 2 * (p * q) ≤ A + B := by
  by_contra hc
  push Not at hc
  have h1 : (A + B) ^ 2 < (2 * (p * q)) ^ 2 :=
    pow_lt_pow_left₀ hc (by linarith) (by norm_num)
  nlinarith [sq_nonneg (A - B)]

lemma sqrt_mul_concaveOn {D : Set ℝ} (hD : Convex ℝ D) (u v : ℝ → ℝ)
    (hu : ConcaveOn ℝ D u) (hv : ConcaveOn ℝ D v) (hu0 : ∀ x ∈ D, 0 ≤ u x)
    (hv0 : ∀ x ∈ D, 0 ≤ v x) : ConcaveOn ℝ D (fun x => Real.sqrt (u x * v x)) := by
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := hD hx hy ha hb hab
  have hu' := hu.2 hx hy ha hb hab
  have hv' := hv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hu' hv' ⊢
  have hux := hu0 x hx
  have huy := hu0 y hy
  have hvx := hv0 x hx
  have hvy := hv0 y hy
  set p := Real.sqrt (u x * v x) with hp
  set q := Real.sqrt (u y * v y) with hq
  have hp2 : p ^ 2 = u x * v x := Real.sq_sqrt (mul_nonneg hux hvx)
  have hq2 : q ^ 2 = u y * v y := Real.sq_sqrt (mul_nonneg huy hvy)
  have hcs := sqrt_mul_cauchy (u x * v y) (u y * v x) p q (mul_nonneg hux hvy)
    (mul_nonneg huy hvx) (by rw [mul_pow, hp2, hq2]; ring)
  have hU : 0 ≤ a * u x + b * u y := by positivity
  have hV : 0 ≤ a * v x + b * v y := by positivity
  have hle : Real.sqrt ((a * u x + b * u y) * (a * v x + b * v y))
      ≤ Real.sqrt (u (a * x + b * y) * v (a * x + b * y)) :=
    Real.sqrt_le_sqrt (mul_le_mul hu' hv' hV (hu0 _ hz))
  refine le_trans ?_ hle
  apply Real.le_sqrt_of_sq_le
  have hab' : b = 1 - a := by linarith
  have : (a * p + b * q) ^ 2 = a ^ 2 * p ^ 2 + 2 * a * b * (p * q) + b ^ 2 * q ^ 2 := by ring
  rw [this, hp2, hq2]
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith [mul_le_mul_of_nonneg_left hcs hab0, hab]

lemma Q_eq_sqrt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Q t = (Real.sqrt (Real.log 2) / 4) * Real.sqrt (t * Qv t) := by
  have hl : Real.log (8 / t) = Real.log 8 - Real.log t := Real.log_div (by norm_num) ht.1.ne'
  have h2 := two_le_log_sub t ht
  have hpos : 0 < Real.log 8 - Real.log t := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Q Qv Real.logb
  rw [hl]
  have : t / ((Real.log 8 - Real.log t) / Real.log 2)
      = Real.log 2 * (t * (Real.log 8 - Real.log t)⁻¹) := by
    field_simp
  rw [this, Real.sqrt_mul hl2.le]
  ring

lemma Q_concaveOn_Ioc : ConcaveOn ℝ (Set.Ioc 0 1) Q := by
  have hg := sqrt_mul_concaveOn (convex_Ioc (0 : ℝ) 1) (fun t => t) Qv
    (concaveOn_id (convex_Ioc (0 : ℝ) 1)) Qv_concaveOn (fun x hx => hx.1.le) Qv_nonneg
  have hg' := hg.smul (c := Real.sqrt (Real.log 2) / 4) (by positivity)
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a * x + b * y ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa using (convex_Ioc (0 : ℝ) 1) hx hy ha hb hab
  have h := hg'.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [Q_eq_sqrt x hx, Q_eq_sqrt y hy, Q_eq_sqrt _ hz]
  linarith

/-- Fact 3.7: `𝒬` is concave on `[0, 1]`. -/
theorem Q_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) Q := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have ha1 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0]
    simpa [add_comm] using Q_mul_ge b y hb1 hy
  rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · rw [← hy0]
    simpa using Q_mul_ge a x ha1 hx
  have hz := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have hzpos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      subst this; rw [← h]; simpa using hy0
    · have := mul_pos h hx0
      have := mul_nonneg hb hy.1
      linarith
  have := Q_concaveOn_Ioc.2 (show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx0, hx.2⟩)
    (show y ∈ Set.Ioc (0 : ℝ) 1 from ⟨hy0, hy.2⟩) ha hb hab
  simpa using this

/-! ### Fact 3.7: `ψ² ∘ 𝒬 ≤ id` -/

lemma logb_lt_two_mul (L : ℝ) (hL : 3 ≤ L) : Real.logb 2 L ≤ 2 * (L - 1) := by
  have hl2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- `logb 2 (2 / Q t) = (3 + logb 2 L + L)/2` where `L = logb 2 (8/t)`. -/
lemma logb_two_div_Q (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Real.logb 2 (2 / Q t)
      = (3 + Real.logb 2 (Real.logb 2 (8 / t)) + Real.logb 2 (8 / t)) / 2 := by
  have hL := logb_ge_three t ht
  have hq := Q_pos t ht
  have h0 := ht.1
  have hLpos : 0 < Real.logb 2 (8 / t) := by linarith
  have hsq : (2 / Q t) ^ 2 = 8 * Real.logb 2 (8 / t) * (8 / t) := by
    unfold Q
    have h1 : 0 ≤ t / Real.logb 2 (8 / t) := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt h1]
    field_simp
    ring
  have h8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow]; simp
  have hpow : Real.logb 2 ((2 / Q t) ^ 2) = 2 * Real.logb 2 (2 / Q t) := by
    rw [Real.logb_pow]; norm_num
  rw [hsq, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by norm_num) (by positivity), h8] at hpow
  linarith

/-- Strict version of Fact 3.7 for `t ∈ (0, 1]`. -/
theorem Q_psi_sq_lt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : psi (Q t) ^ 2 < t := by
  have hL := logb_ge_three t ht
  have hq := Q_pos t ht
  have hqle : Q t ≤ 1 / 4 := by
    have := Q_le_quarter_sqrt t ⟨ht.1.le, ht.2⟩
    have : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht.2 |>.trans le_rfl
    linarith
  have h0 := ht.1
  set L := Real.logb 2 (8 / t) with hLdef
  have hlog2 : Real.logb 2 (2 / Q t) = (3 + Real.logb 2 L + L) / 2 := logb_two_div_Q t ht
  have hnn : 0 ≤ Real.logb 2 (2 / Q t) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hq]; linarith)
  have hq2 : Q t ^ 2 = t / L / 16 := by
    unfold Q
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpsi : psi (Q t) ^ 2 = 9 * Q t ^ 2 * Real.logb 2 (2 / Q t) := by
    unfold psi
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]; ring
  have hl := logb_lt_two_mul L hL
  rw [hpsi, hq2, hlog2]
  have hLpos : 0 < L := by linarith
  have : 9 * (t / L / 16) * ((3 + Real.logb 2 L + L) / 2) = t * (9 * (3 + Real.logb 2 L + L)) / (32 * L) := by
    field_simp; ring
  rw [this, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Fact 3.7: `𝒬 ≤ (ψ²)⁻¹` on `[0, 1]`, i.e. `ψ(𝒬(t))² ≤ t`. -/
theorem Q_le_psi_sq_inv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : psi (Q t) ^ 2 ≤ t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; simp [psi]
  · exact (Q_psi_sq_lt t ⟨h, ht.2⟩).le

/-! ### Lemma 3.9 -/

lemma avg_const' (c : ℝ) : Boolean.Cube.avg (fun _ : PM n => c) = c := by
  unfold Boolean.Cube.avg
  have : (Fintype.card (PM n) : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := PM n); positivity
  simp [Finset.sum_const]

lemma var_nonneg' (g : PM n → ℝ) : 0 ≤ Boolean.Cube.var g := by
  rw [Boolean.Cube.var_fourier]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma var_le_one_of_boolean (g : PM n → ℝ) (hg : IsBooleanValued g) : Boolean.Cube.var g ≤ 1 := by
  have h : Boolean.Cube.ip g g = 1 := by
    unfold Boolean.Cube.ip
    have : (fun x => g x * g x) = fun _ => (1 : ℝ) := by
      funext x; rcases hg x with h | h <;> rw [h] <;> norm_num
    rw [this, avg_const']
  unfold Boolean.Cube.var; rw [h]; nlinarith [sq_nonneg (Boolean.Cube.avg g)]

lemma Vr_mem (f : PM n → ℝ) (hf : IsBooleanValued f) (R : Finset (Fin n)) :
    0 ≤ Vr R f ∧ Vr R f ≤ 1 := by
  have hb : ∀ z, IsBooleanValued (restr R z f) := fun z x => hf _
  constructor
  · unfold Vr
    calc (0 : ℝ) = Boolean.Cube.avg (fun _ : PM n => (0 : ℝ)) := (avg_const' 0).symm
      _ ≤ _ := Boolean.Cube.avg_le_avg (fun z => var_nonneg' _)
  · unfold Vr
    calc _ ≤ Boolean.Cube.avg (fun _ : PM n => (1 : ℝ)) :=
          Boolean.Cube.avg_le_avg (fun z => var_le_one_of_boolean _ (hb z))
      _ = 1 := avg_const' 1

lemma sum_level_one_le_one (f : PM n → ℝ) (hf : IsBooleanValued f) (R : Finset (Fin n)) :
    ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 ≤ 1 := by
  classical
  have h : Boolean.Cube.ip f f = 1 := by
    unfold Boolean.Cube.ip
    have : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
      funext x; rcases hf x with h | h <;> rw [h] <;> norm_num
    rw [this, avg_const']
  have hinj : Set.InjOn (fun j : Fin n => ({j} : Finset (Fin n))) (R : Set (Fin n)) :=
    fun a _ b _ hab => by simpa using hab
  rw [← h, ← Boolean.Cube.parseval_coeffs, ← Finset.sum_image (f := fun S => Boolean.Cube.fhat f S ^ 2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)

/-- **Lemma 3.9.** For Boolean-valued `f` and `R ⊆ [n]`, `Vr_R[f] ≥ 𝒬(∑_{j ∈ R} f̂(j)²)`. -/
theorem Q_le_Vr (f : PM n → ℝ) (hf : IsBooleanValued f) (R : Finset (Fin n)) :
    Q (∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2) ≤ Vr R f := by
  obtain ⟨hV0, hV1⟩ := Vr_mem f hf R
  have hP := sum_sq_level_one_le f hf R
  have ha1 := sum_level_one_le_one f hf R
  have ha0 : 0 ≤ ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set a := ∑ j ∈ R, Boolean.Cube.fhat f {j} ^ 2 with ha
  rcases eq_or_lt_of_le ha0 with h | h
  · rw [← h, Q_zero]; exact hV0
  · by_contra hcon
    push Not at hcon
    have hlt := Q_psi_sq_lt a ⟨h, ha1⟩
    have hQ1 : Q a ≤ 1 := by
      have := Q_le_quarter_sqrt a ⟨h.le, ha1⟩
      have : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 ha1
      linarith
    have hmono := psi_sq_monotoneOn ⟨hV0, hV1⟩ ⟨Q_nonneg a, hQ1⟩ hcon.le
    simp only at hmono
    linarith

end Cube
end Gaussian.KindlerODonnell
