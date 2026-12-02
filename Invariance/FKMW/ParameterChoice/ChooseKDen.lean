import Invariance.FKMW.ExplicitDenominator.Endgame
import Invariance.FKMW.Lipschitz.Mollify
open Finset

/-!
# Choice of the denominator smoothing index `kDen`

In the cutoff argument of the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer
(CCC 2016), the bound with an explicit denominator error `Ed` needs `Ed/σ` to tend to zero in the
regime of the theorem. The choice `kDen := kFromSigma σ` leaves `Ed/σ` of constant order, so this
file takes instead

`kDenOf n σ := ⌈(sqrt n / σ)^(1/4)⌉`,

written with nested square roots, and proves explicit upper bounds on
`Ed_triBump_SBool n p σ (kDenOf n σ)`, of order `(1/σ) (σ / sqrt n)^(1/4)`
(`Ed_triBump_SBool_le_of_kDenOf'`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

/-- The denominator smoothing index `kDenOf n σ = ⌈sqrt (sqrt (sqrt n / σ))⌉`, that is
`(sqrt n / σ)^(1/4)` rounded up. It balances the two terms of `Ed_triBump_SBool`. -/
noncomputable def kDenOf (n : ℕ) (σ : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (Real.sqrt ((Real.sqrt (n : ℝ)) / σ)))

/-- The real number `sqrt (sqrt (sqrt n / σ))` whose ceiling is `kDenOf n σ`. -/
noncomputable def xDenOf (n : ℕ) (σ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt ((Real.sqrt (n : ℝ)) / σ))

lemma xDenOf_nonneg (n : ℕ) (σ : ℝ) : 0 ≤ xDenOf n σ := by
  -- Avoid rewriting `sqrt (a / b)` into `sqrt a / sqrt b` (which needs side conditions).
  unfold xDenOf
  exact Real.sqrt_nonneg _

lemma xDenOf_pos {n : ℕ} {σ : ℝ} (hn_pos : 0 < n) (hσ_pos : 0 < σ) : 0 < xDenOf n σ := by
  have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_posR
  have hdiv_pos : 0 < (Real.sqrt (n : ℝ) / σ) := div_pos hsqrt_pos hσ_pos
  have hsqrt1 : 0 < Real.sqrt (Real.sqrt (n : ℝ) / σ) := Real.sqrt_pos.2 hdiv_pos
  have hsqrt2 : 0 < Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ) / σ)) := Real.sqrt_pos.2 hsqrt1
  simpa [xDenOf] using hsqrt2

lemma xDenOf_le_kDenOf (n : ℕ) (σ : ℝ) : xDenOf n σ ≤ (kDenOf n σ : ℝ) := by
  simpa [kDenOf, xDenOf] using (Nat.le_ceil (a := xDenOf n σ))

lemma kDenOf_lt_xDenOf_add_one (n : ℕ) (σ : ℝ) : (kDenOf n σ : ℝ) < xDenOf n σ + 1 := by
  have hx0 : 0 ≤ xDenOf n σ := xDenOf_nonneg n σ
  simpa [kDenOf, xDenOf] using (Nat.ceil_lt_add_one (a := xDenOf n σ) hx0)

lemma xDenOf_le_kDenOf_add_one (n : ℕ) (σ : ℝ) : xDenOf n σ ≤ (kDenOf n σ : ℝ) + 1 := by
  exact le_trans (xDenOf_le_kDenOf (n := n) (σ := σ))
    (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))

lemma kDenOf_add_one_le_xDenOf_add_two (n : ℕ) (σ : ℝ) : (kDenOf n σ : ℝ) + 1 ≤ xDenOf n σ + 2 := by
  have hk1_lt : (kDenOf n σ : ℝ) + 1 < xDenOf n σ + 2 := by
    linarith [kDenOf_lt_xDenOf_add_one (n := n) (σ := σ)]
  exact le_of_lt hk1_lt

lemma inv_kDenOf_add_one_le_inv_xDenOf {n : ℕ} {σ : ℝ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    (1 : ℝ) / ((kDenOf n σ : ℝ) + 1) ≤ (1 : ℝ) / xDenOf n σ := by
  have hx_pos : 0 < xDenOf n σ := xDenOf_pos (n := n) (σ := σ) hn_pos hσ_pos
  have hx_le : xDenOf n σ ≤ (kDenOf n σ : ℝ) + 1 := xDenOf_le_kDenOf_add_one (n := n) (σ := σ)
  exact one_div_le_one_div_of_le hx_pos hx_le

lemma pow_three_le_pow_three_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := by
  have hb2 : 0 ≤ b ^ (2 : ℕ) := by positivity
  have hb : 0 ≤ b := le_trans ha hab
  have hsq : a ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := by
    -- `a^2 ≤ b^2` for `0 ≤ a ≤ b`.
    simpa [pow_two] using mul_le_mul hab hab ha hb
  calc
    a ^ (3 : ℕ) = a ^ (2 : ℕ) * a := by simp [pow_succ, mul_assoc]
    _ ≤ b ^ (2 : ℕ) * b := by
      -- `a^2 * a ≤ b^2 * b` using `a^2 ≤ b^2` and `a ≤ b`.
      exact mul_le_mul hsq hab ha hb2
    _ = b ^ (3 : ℕ) := by simp [pow_succ, mul_assoc]

lemma pow_three_kDenOf_add_one_le_pow_three_xDenOf_add_two (n : ℕ) (σ : ℝ) :
    ((kDenOf n σ : ℝ) + 1) ^ (3 : ℕ) ≤ (xDenOf n σ + 2) ^ (3 : ℕ) := by
  have hx2 : (kDenOf n σ : ℝ) + 1 ≤ xDenOf n σ + 2 := kDenOf_add_one_le_xDenOf_add_two (n := n) (σ := σ)
  have hnonneg : 0 ≤ (kDenOf n σ : ℝ) + 1 := by positivity
  exact pow_three_le_pow_three_of_nonneg hnonneg hx2

lemma xDenOf_ge_one {n : ℕ} {σ : ℝ} (hn_pos : 0 < n) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (1 : ℝ) ≤ xDenOf n σ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℕ) ≤ n := Nat.succ_le_iff.2 hn_pos
    exact_mod_cast this
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using (Real.sqrt_le_sqrt hn1)
  have hdiv_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) / σ := by
    have hone_div : (1 : ℝ) ≤ (1 : ℝ) / σ := by
      have := one_div_le_one_div_of_le hσ_pos hσ_le_one
      simpa using this
    have hmul : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * ((1 : ℝ) / σ) := by
      have h := mul_le_mul hsqrt_ge_one hone_div (by norm_num) (by positivity)
      simpa [div_eq_mul_inv] using h
    simpa [div_eq_mul_inv, mul_assoc] using hmul
  have hx1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ) / σ) := by
    simpa using (Real.sqrt_le_sqrt hdiv_ge_one)
  have hx2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ) / σ)) := by
    simpa using (Real.sqrt_le_sqrt hx1)
  simpa [xDenOf] using hx2

/-- A convenient coarse bound: if `x ≥ 1` then `(x+2)^3 ≤ 27*x^3`. -/
lemma add_two_pow_three_le (x : ℝ) (hx : (1 : ℝ) ≤ x) :
    (x + 2) ^ (3 : ℕ) ≤ (27 : ℝ) * x ^ (3 : ℕ) := by
  have h2le : (2 : ℝ) ≤ 2 * x := by
    simpa [two_mul] using mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)
  have hlin : x + 2 ≤ 3 * x := by
    calc
      x + 2 ≤ x + 2 * x := by gcongr
      _ = 3 * x := by ring
  have hnonneg : 0 ≤ x + 2 := by
    have hx_nonneg : 0 ≤ x := le_trans (by norm_num) hx
    positivity
  have hpow : (x + 2) ^ (3 : ℕ) ≤ (3 * x) ^ (3 : ℕ) :=
    pow_three_le_pow_three_of_nonneg hnonneg hlin
  have : (3 * x) ^ (3 : ℕ) = (27 : ℝ) * x ^ (3 : ℕ) := by
    ring_nf
  exact le_trans hpow (by simp [this])

lemma Ed_triBump_SBool_eq
    (n : ℕ) (p σ : ℝ) (k : ℕ) :
    Ed_triBump_SBool n p σ k =
      (((k : ℝ) + 1) ^ (3 : ℕ)) *
          (((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
        2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) := by
  -- Unfold and rewrite in two small steps, avoiding large `simp` normal forms and simp loops.
  classical
  -- Expand the `let`-bindings and the `rOut` term.
  simp [Ed_triBump_SBool, LipschitzSmoothApprox1D.mollifierBump_rOut,
    LipschitzSmoothApprox1D.mollifierRadius, div_eq_mul_inv]
  -- Rewrite the integral scaling at order `3` without invoking `simp` on it (avoids simp loops).
  rw [integral_abs_iteratedDeriv_three_mollifierKernel_eq (k := k)]
  ring_nf

/-- `Ed_triBump_SBool` at `kDenOf n σ` is bounded by an explicit expression in `xDenOf n σ` that
no longer involves the smoothing index. -/
lemma Ed_triBump_SBool_le_of_kDenOf
    {n : ℕ} {p σ : ℝ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    Ed_triBump_SBool n p σ (kDenOf n σ) ≤
      (27 : ℝ) *
          (((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ) +
        2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)) := by
  rw [Ed_triBump_SBool_eq (n := n) (p := p) (σ := σ) (k := kDenOf n σ)]

  have hx_ge_one : (1 : ℝ) ≤ xDenOf n σ := xDenOf_ge_one (n := n) (σ := σ) hn_pos hσ_pos hσ_le_one

  -- Bound `((k+1)^3)` via `xDenOf`.
  have hpow3 : ((kDenOf n σ : ℝ) + 1) ^ (3 : ℕ) ≤ (27 : ℝ) * (xDenOf n σ) ^ (3 : ℕ) := by
    have h1 : ((kDenOf n σ : ℝ) + 1) ^ (3 : ℕ) ≤ (xDenOf n σ + 2) ^ (3 : ℕ) :=
      pow_three_kDenOf_add_one_le_pow_three_xDenOf_add_two (n := n) (σ := σ)
    have h2 : (xDenOf n σ + 2) ^ (3 : ℕ) ≤ (27 : ℝ) * (xDenOf n σ) ^ (3 : ℕ) :=
      add_two_pow_three_le (x := xDenOf n σ) hx_ge_one
    exact le_trans h1 h2

  -- Bound `1/(k+1)` similarly.
  have hinv : (1 : ℝ) / ((kDenOf n σ : ℝ) + 1) ≤ (1 : ℝ) / xDenOf n σ :=
    inv_kDenOf_add_one_le_inv_xDenOf (n := n) (σ := σ) hn_pos hσ_pos

  -- Rewrite `‖1/σ‖₊` as `1/σ`.
  have hnorm : ((‖((1 / σ : ℝ))‖₊ : ℝ)) = (1 / σ : ℝ) := by
    have hnonneg : 0 ≤ (1 / σ : ℝ) := (one_div_pos.mpr hσ_pos).le
    calc
      ((‖((1 / σ : ℝ))‖₊ : ℝ)) = ‖(1 / σ : ℝ)‖ := by
        exact coe_nnnorm (1 / σ : ℝ)
      _ = |(1 / σ : ℝ)| := by
        simp [Real.norm_eq_abs]
      _ = (1 / σ : ℝ) := by
        simpa using abs_of_nonneg hnonneg

  -- The Berry–Esseen constant is nonnegative.
  have hK_nonneg : 0 ≤
      (((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) : ℝ) := by
    have hI : 0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) :=
      MeasureTheory.integral_nonneg (by intro _t; exact abs_nonneg _)
    have hdiv6 : 0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6 :=
      div_nonneg hI (by norm_num)
    have hfac : 0 ≤ (1 / Real.sqrt (p * (1 - p)) + 3 : ℝ) := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by
        have : 0 ≤ Real.sqrt (p * (1 - p)) := Real.sqrt_nonneg _
        exact one_div_nonneg.2 this
      positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have : 0 ≤ ((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) * (1 / Real.sqrt (p * (1 - p)) + 3) :=
      mul_nonneg hdiv6 hfac
    exact div_nonneg this hsqrt_nonneg

  -- Monotone bounds on each summand.
  have hBE :
      (((kDenOf n σ : ℝ) + 1) ^ (3 : ℕ)) *
            (((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
                ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ))
        ≤
        (27 : ℝ) *
            (((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
                ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
          (xDenOf n σ) ^ (3 : ℕ) := by
    have := mul_le_mul_of_nonneg_right hpow3 hK_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

  have hδ :
      2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * ((1 : ℝ) / ((kDenOf n σ : ℝ) + 1))) ≤
        2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)) := by
    have hσinv_nonneg : 0 ≤ (1 / σ : ℝ) := (one_div_pos.mpr hσ_pos).le
    have : (‖((1 / σ : ℝ))‖₊ : ℝ) * ((1 : ℝ) / ((kDenOf n σ : ℝ) + 1)) ≤
        (1 / σ) * ((1 : ℝ) / xDenOf n σ) := by
      have := mul_le_mul_of_nonneg_left hinv hσinv_nonneg
      have habs : (|σ| : ℝ) = σ := abs_of_pos hσ_pos
      -- Rewrite `|σ|⁻¹` to `σ⁻¹` (since `σ > 0`) and normalize `a⁻¹` vs `1/a`.
      simpa [habs, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using this
    exact mul_le_mul_of_nonneg_left this (by norm_num)

  exact add_le_add hBE hδ

/-- A normalization identity for `xDenOf`: the fourth power recovers `sqrt(n)/σ`. -/
lemma xDenOf_pow_four_eq {n : ℕ} {σ : ℝ} (hσ_pos : 0 < σ) :
    (xDenOf n σ) ^ (4 : ℕ) = Real.sqrt (n : ℝ) / σ := by
  set u : ℝ := Real.sqrt (n : ℝ) / σ
  have hu : 0 ≤ u := by
    have : 0 ≤ Real.sqrt (n : ℝ) / σ := div_nonneg (Real.sqrt_nonneg _) hσ_pos.le
    simpa [u] using this
  -- `xDenOf = sqrt(sqrt u)` and `(sqrt(sqrt u))^4 = u` for `u ≥ 0`.
  have hpow2 : (Real.sqrt (Real.sqrt u)) ^ (2 : ℕ) = Real.sqrt u := by
    calc
      (Real.sqrt (Real.sqrt u)) ^ (2 : ℕ)
          = Real.sqrt (Real.sqrt u) * Real.sqrt (Real.sqrt u) := by simp [pow_two]
      _ = Real.sqrt u := by simp
  calc
    (xDenOf n σ) ^ (4 : ℕ) = (Real.sqrt (Real.sqrt u)) ^ (4 : ℕ) := by
      simp [xDenOf, u]
    _ = ((Real.sqrt (Real.sqrt u)) ^ (2 : ℕ)) ^ (2 : ℕ) := by
      -- `a^4 = (a^2)^2`
      simpa using (pow_mul (Real.sqrt (Real.sqrt u)) 2 2)
    _ = (Real.sqrt u) ^ (2 : ℕ) := by simp [hpow2]
    _ = u := by simpa [pow_two] using (Real.sq_sqrt hu)
    _ = Real.sqrt (n : ℝ) / σ := by simp [u]

/-- A normalization identity: `xDenOf^3 / sqrt(n) = (1/σ) * (1/xDenOf)` (for `n>0, σ>0`). -/
lemma xDenOf_pow_three_div_sqrt_eq {n : ℕ} {σ : ℝ} (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    (xDenOf n σ) ^ (3 : ℕ) / Real.sqrt (n : ℝ) = (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ) := by
  have hx_pos : 0 < xDenOf n σ := xDenOf_pos (n := n) (σ := σ) hn_pos hσ_pos
  have hx_ne : xDenOf n σ ≠ 0 := hx_pos.ne'
  have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_posR).ne'
  have hx4 : (xDenOf n σ) ^ (4 : ℕ) = Real.sqrt (n : ℝ) / σ :=
    xDenOf_pow_four_eq (n := n) (σ := σ) hσ_pos
  have h1 : (xDenOf n σ) ^ (3 : ℕ) = (xDenOf n σ) ^ (4 : ℕ) / xDenOf n σ := by
    -- `x^3 = x^4 / x` for `x ≠ 0`.
    symm
    calc
      (xDenOf n σ) ^ (4 : ℕ) / xDenOf n σ
          = (xDenOf n σ) ^ (4 : ℕ) * (xDenOf n σ)⁻¹ := by simp [div_eq_mul_inv]
      _ = ((xDenOf n σ) ^ (3 : ℕ) * xDenOf n σ) * (xDenOf n σ)⁻¹ := by
            simp [pow_succ, mul_assoc]
      _ = (xDenOf n σ) ^ (3 : ℕ) * (xDenOf n σ * (xDenOf n σ)⁻¹) := by ring_nf
      _ = (xDenOf n σ) ^ (3 : ℕ) := by simp [hx_ne]
  calc
    (xDenOf n σ) ^ (3 : ℕ) / Real.sqrt (n : ℝ)
        = ((xDenOf n σ) ^ (4 : ℕ) / xDenOf n σ) / Real.sqrt (n : ℝ) := by
            simp [h1]
    _ = ((Real.sqrt (n : ℝ) / σ) / xDenOf n σ) / Real.sqrt (n : ℝ) := by
            simp [hx4]
    _ = (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ) := by
            field_simp [hsqrt_ne, hx_ne]

/-- `Ed_triBump_SBool` at `kDenOf n σ` is at most `K_p * (1/σ) * (1/xDenOf n σ)`, with
`K_p = 27 (∫|κ₀'''|/6) (1/sqrt(p(1-p)) + 3) + 2`. -/
lemma Ed_triBump_SBool_le_of_kDenOf'
    {n : ℕ} {p σ : ℝ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    Ed_triBump_SBool n p σ (kDenOf n σ) ≤
      ((27 : ℝ) * ((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) + 2) *
        ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)) := by
  have h0 := Ed_triBump_SBool_le_of_kDenOf (n := n) (p := p) (σ := σ) hn_pos hσ_pos hσ_le_one
  set A : ℝ := ((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) / 6) *
      ((1 / Real.sqrt (p * (1 - p))) + 3)
  let base : ℝ := (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)
  have hx : (xDenOf n σ) ^ (3 : ℕ) / Real.sqrt (n : ℝ) = (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ) :=
    xDenOf_pow_three_div_sqrt_eq (n := n) (σ := σ) hn_pos hσ_pos

  -- Rewrite `A/√n * x^3` as `A * (x^3/√n)` and then use `hx`.
  have hAx :
      (A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ) = A * base := by
    calc
      (A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)
          = A * ((xDenOf n σ) ^ (3 : ℕ) / Real.sqrt (n : ℝ)) := by
              simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = A * base := by simpa [base] using congrArg (fun t => A * t) hx

  have h0' :
      Ed_triBump_SBool n p σ (kDenOf n σ) ≤
        (27 : ℝ) * (A * base) + 2 * base := by
    -- Normalize the `h0` RHS into a shape where we can rewrite via `hAx`.
    have h0A :
        Ed_triBump_SBool n p σ (kDenOf n σ) ≤
          (27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) + 2 * base := by
      simpa [A, base, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h0
    -- Rewrite `(A/√n) * x^3` using `hAx`.
    simpa [hAx, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h0A

  have hlin : (27 : ℝ) * (A * base) + 2 * base = ((27 : ℝ) * A + 2) * base := by
    ring
  have h0'' : Ed_triBump_SBool n p σ (kDenOf n σ) ≤ ((27 : ℝ) * A + 2) * base := by
    simpa [hlin] using h0'
  simpa [base, A, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using h0''

end

end

end

end Invariance.FKMW
