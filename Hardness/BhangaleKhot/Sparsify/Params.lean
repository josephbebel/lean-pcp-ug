import Mathlib

/-!
# Parameter choice for Bhangale–Khot Theorem 1.3

The parameters of the independent-set reduction, following the "Choice of parameters" for
independent set in [AKS11] (Austrin–Khot–Safra).

`params_exist`: for the constant `c₀` of `aksGamma_lower`, and every large degree `D`, there are
`β = A log D / D` (`A = 400/c₀`), `p = 1/k` with `k = ⌈3 log D⌉ + 1`, rounding/blow-up parameters
`ε, η, R` of order `c₀β²/100`, and `dRate = D / 40`, satisfying every numerical side condition of
`Sparsify.sparsify_rgap` with `Dmax = D`, and with gap ratio
`(¼ · p · (1 - 3/R)) / (3β) ≥ D / (C log² D)`, `C = 96 A`.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Sparsify

open Real

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- `A log x ≤ x / 100` once `x ≥ 40000 A²`. -/
theorem mul_log_le_of_large {A x : ℝ} (hA : 0 < A) (hx : 40000 * A ^ 2 ≤ x) :
    A * Real.log x ≤ x / 100 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs : 200 * A ≤ Real.sqrt x :=
    (Real.le_sqrt (by positivity) hxpos.le).2 (by nlinarith)
  have hsq := Real.sq_sqrt hxpos.le
  have hl := log_le_two_sqrt hxpos
  have h0 := Real.sqrt_nonneg x
  nlinarith

/-- `exp(D/4) 2^{-(D+1)} ≤ 1/(12 D)` for `D ≥ 124`. -/
theorem exp_mul_half_pow_le (D : ℕ) (hD : 124 ≤ D) :
    Real.exp ((D : ℝ) / 4) * (1 / 2 : ℝ) ^ (D + 1) ≤ 1 / (12 * D) := by
  have hDR : (124 : ℝ) ≤ D := by exact_mod_cast hD
  have hhalf : (1 / 2 : ℝ) ^ (D + 1) ≤ Real.exp (-(D * Real.log 2)) := by
    calc (1 / 2 : ℝ) ^ (D + 1) ≤ (1 / 2 : ℝ) ^ D :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = Real.exp (-(D * Real.log 2)) := by
          rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_nat_mul]
          ring_nf
  have hl2 := Real.log_two_gt_d9
  have h1 : Real.exp ((D : ℝ) / 4) * (1 / 2 : ℝ) ^ (D + 1) ≤ Real.exp (-(0.44 * D)) := by
    calc Real.exp ((D : ℝ) / 4) * (1 / 2 : ℝ) ^ (D + 1)
        ≤ Real.exp ((D : ℝ) / 4) * Real.exp (-(D * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
      _ = Real.exp ((D : ℝ) / 4 - D * Real.log 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(0.44 * D)) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : 12 * (D : ℝ) ≤ Real.exp (0.44 * D) := by
    have := Real.pow_div_factorial_le_exp (0.44 * (D : ℝ)) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith
  refine h1.trans ?_
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) h2

theorem q_le_beta {c₀ β : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    c₀ * β ^ 2 / 100 ≤ β / 100 := by
  have h1 : c₀ * β ≤ 1 := by nlinarith
  have h2 : c₀ * β * β ≤ 1 * β := mul_le_mul_of_nonneg_right h1 hβ.le
  have : c₀ * β ^ 2 = c₀ * β * β := by ring
  rw [this]; linarith

/-- The bracket of the per-sample threshold is at least `c₀ β² / 2`. -/
theorem bracket_ge {c₀ β r e η : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 100) (hr0 : 0 ≤ r) (hr : r ≤ c₀ * β ^ 2 / 100)
    (he : e ≤ c₀ * β ^ 2 / 100) (hη : η ≤ c₀ * β ^ 2 / 100) :
    c₀ * β ^ 2 / 2 ≤ (1 - 1 / 128) ^ 3 * (c₀ * (β - r) ^ 2 - e - (c₀ * β ^ 2 / 100 + η)) -
      (1 + 1 / 128) ^ 3 * (r + 2 * η) := by
  set q := c₀ * β ^ 2 / 100 with hq
  have hqβ : q ≤ β / 100 := q_le_beta hc₀ hc₁ hβ (by linarith)
  have hβr : 0.99 * β ≤ β - r := by linarith
  have hsq : 0.9801 * β ^ 2 ≤ (β - r) ^ 2 := by nlinarith
  have hc : 98.01 * q ≤ c₀ * (β - r) ^ 2 := by rw [hq]; nlinarith
  have hI : 95 * q ≤ c₀ * (β - r) ^ 2 - e - (q + η) := by linarith
  have hq0 : 0 ≤ q := by positivity
  norm_num
  nlinarith

/-- `D / 40 ≥ D / 41` for `D ≥ 1640`. -/
theorem div40_ge (D : ℕ) (hD : 1640 ≤ D) : (D : ℝ) / 41 ≤ ((D / 40 : ℕ) : ℝ) := by
  have h := Nat.div_add_mod D 40
  have hm := Nat.mod_lt D (by norm_num : 40 > 0)
  have h' : (D : ℝ) = 40 * ((D / 40 : ℕ) : ℝ) + ((D % 40 : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hm' : ((D % 40 : ℕ) : ℝ) < 40 := by exact_mod_cast hm
  have hDR : (1640 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

theorem div40_le (D : ℕ) : ((D / 40 : ℕ) : ℝ) ≤ (D : ℝ) / 40 := by
  rw [le_div_iff₀ (by norm_num)]
  have : D / 40 * 40 ≤ D := Nat.div_mul_le_self D 40
  exact_mod_cast this

theorem ratio_bound {x A ℓ β k R : ℝ} (hA : 0 < A) (hℓ : 0 < ℓ) (hβ : 0 < β) (hk : 0 < k)
    (hk2 : k ≤ 5 * ℓ) (hR : 8 ≤ R) (hbx : β * x = A * ℓ) :
    x / (96 * (A * ℓ ^ 2)) ≤ (1 / 4 * (1 / k) * (1 - 3 / R)) / (3 * β) := by
  have hu : 1 / (5 * ℓ) ≤ 1 / k := one_div_le_one_div_of_le hk hk2
  have hv : 5 / 8 ≤ 1 - 3 / R := by
    have : 3 / R ≤ 3 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR
    linarith
  have hlhs : x / (96 * (A * ℓ ^ 2)) = 1 / (96 * ℓ * β) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (96 * ℓ) * hbx
  rw [hlhs]
  have huv : 1 / (8 * ℓ) ≤ 1 / k * (1 - 3 / R) := by
    calc 1 / (8 * ℓ) = 1 / (5 * ℓ) * (5 / 8) := by field_simp
      _ ≤ 1 / k * (1 - 3 / R) := mul_le_mul hu hv (by norm_num) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left huv (show (0 : ℝ) ≤ 24 * ℓ * β by positivity)
  have h2 : 24 * ℓ * β * (1 / (8 * ℓ)) = 3 * β := by field_simp; ring
  have e : 1 / 4 * (1 / k) * (1 - 3 / R) * (96 * ℓ * β) = 24 * ℓ * β * (1 / k * (1 - 3 / R)) := by
    ring
  rw [e]
  linarith

/-- **The parameter choice.**  For `c₀ ∈ (0, 1]` there are `C > 0` and `D₀ ≥ 1` such that for
every `D ≥ D₀` there are `β, ε, k, R, dRate, η` satisfying the numerical side conditions of
`sparsify_rgap` with `Dmax = D` (`k ≥ 4`, `ε, η > 0`, `R ≥ 8`, `β ≤ 1`, `βR ≥ 3`, the
marginal-deviation condition, the per-sample density condition and the degree condition) and the ratio bound `D / (C log² D) ≤ (¼ · (1/k) · (1 - 3/R)) / (3β)`. -/
theorem params_exist (c₀ : ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ (β ε : ℝ) (k R dRate : ℕ) (η : ℚ),
        4 ≤ k ∧ 0 < ε ∧ 0 < η ∧ 8 ≤ R ∧ β ≤ 1 ∧ 3 ≤ β * R ∧
        (2 * (η : ℝ)) / 2 + 1 / (R : ℝ) ≤ β / 2 ∧
        2 * β * Real.log (Real.exp 1 / β) ≤ (dRate : ℝ) *
          ((1 - 1 / 128) ^ 3 * (c₀ * (β - 1 / R) ^ 2 - Real.exp (-(k : ℝ)) - (ε + η)) -
            (1 + 1 / 128) ^ 3 * (1 / R + 2 * η)) ∧
        Real.exp (10 * dRate) * (1 / 2) ^ (D + 1) ≤ β / 12 ∧
        (D : ℝ) / (C * Real.log D ^ 2) ≤ (1 / 4 * (1 / (k : ℝ)) * (1 - 3 / R)) / (3 * β) := by
  set A : ℝ := 400 / c₀ with hA
  have hApos : 0 < A := by positivity
  have hA400 : 400 ≤ A := by rw [hA, le_div_iff₀ hc₀]; nlinarith
  have hcA : c₀ * A = 400 := by rw [hA]; field_simp
  refine ⟨96 * A, by positivity, ⌈40000 * A ^ 2⌉₊ + 1640, by omega, fun D hD => ?_⟩
  set x : ℝ := (D : ℝ) with hx
  have hx1640 : (1640 : ℝ) ≤ x := by
    have : 1640 ≤ D := by omega
    rw [hx]; exact_mod_cast this
  have hxA : 40000 * A ^ 2 ≤ x := by
    have h1 := Nat.le_ceil (40000 * A ^ 2)
    have h2 : ((⌈40000 * A ^ 2⌉₊ : ℕ) : ℝ) ≤ x := by
      have : ⌈40000 * A ^ 2⌉₊ ≤ D := by omega
      rw [hx]; exact_mod_cast this
    linarith
  have hxpos : 0 < x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hxpos]
    have := Real.exp_one_lt_d9
    linarith
  have hAℓ : A * ℓ ≤ x / 100 := mul_log_le_of_large hApos hxA
  set β : ℝ := A * ℓ / x with hβ
  have hβpos : 0 < β := by positivity
  have hβ100 : β ≤ 1 / 100 := by rw [hβ, div_le_iff₀ hxpos]; linarith
  have hβx : 1 / x ≤ β := by
    rw [hβ]; apply div_le_div_of_nonneg_right _ hxpos.le; nlinarith
  set q : ℝ := c₀ * β ^ 2 / 100 with hq
  have hqpos : 0 < q := by positivity
  set n : ℕ := ⌈1 / q⌉₊ with hn
  have hn1 : 1 / q ≤ n := Nat.le_ceil _
  set k : ℕ := ⌈3 * ℓ⌉₊ + 1 with hk
  have hk1 : 3 * ℓ + 1 ≤ k := by
    have := Nat.le_ceil (3 * ℓ); rw [hk]; push_cast; linarith
  have hk2 : (k : ℝ) ≤ 5 * ℓ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * ℓ by linarith); rw [hk]; push_cast; linarith
  set R : ℕ := n + 8 with hR
  have hRq : 1 / (R : ℝ) ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ R := by rw [hR]; push_cast; linarith
    rw [div_le_iff₀ hqpos] at hn1
    nlinarith
  set η : ℚ := 1 / ((n : ℚ) + 1) with hη
  have hηR : (η : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hη]; push_cast; ring
  have hηpos : (0 : ℝ) < η := by rw [hηR]; positivity
  have hηq : (η : ℝ) ≤ q := by
    rw [hηR, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hqpos] at hn1
    nlinarith
  have hek : Real.exp (-(k : ℝ)) ≤ q := by
    -- `exp(-k) ≤ exp(-3ℓ) = x⁻³ ≤ 1/x² ≤ q`
    have h1 : Real.exp (-(k : ℝ)) ≤ Real.exp (-(3 * ℓ)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(3 * ℓ)) = 1 / x ^ 3 := by
      rw [show -(3 * ℓ) = (3 : ℕ) * (-ℓ) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
        hℓ, Real.exp_log hxpos]
      field_simp
    have h3 : 1 / x ^ 3 ≤ q := by
      rw [hq, div_le_iff₀ (by positivity)]
      have hb : 1 / x ≤ β := hβx
      have hb2 : 1 / x ^ 2 ≤ β ^ 2 := by
        rw [show 1 / x ^ 2 = (1 / x) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) hb 2
      have : c₀ * β ^ 2 * x ^ 3 ≥ c₀ * (1 / x ^ 2) * x ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hc₀.le) (by positivity)
      have e : c₀ * (1 / x ^ 2) * x ^ 3 = c₀ * x := by field_simp
      rw [e] at this
      -- `c₀ x ≥ 100`: `c₀ x ≥ c₀ * 40000 A² ≥ 400 * 40000 * ...`
      have hcx : 100 ≤ c₀ * x := by
        have := mul_le_mul_of_nonneg_left hxA hc₀.le
        have : c₀ * (40000 * A ^ 2) = 40000 * 400 * A := by
          rw [show c₀ * (40000 * A ^ 2) = 40000 * (c₀ * A) * A by ring, hcA]
        nlinarith
      nlinarith
    linarith [h1, h2 ▸ h3]
  set dRate : ℕ := D / 40 with hd
  have hd1 : x / 41 ≤ dRate := div40_ge D (by omega)
  have hd2 : (dRate : ℝ) ≤ x / 40 := div40_le D
  have hRR : (8 : ℝ) ≤ R := by rw [hR]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hℓpos : 0 < ℓ := by linarith
  clear_value dRate R η k n q β ℓ
  refine ⟨β, q, k, R, dRate, η, ?_, hqpos, by exact_mod_cast hηpos, by omega, by linarith, ?_, ?_,
    ?_, ?_, ?_⟩
  · have : (4 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  · -- `β R ≥ β / q = 100 / (c₀ β) ≥ 3`
    have hRpos : (0 : ℝ) < R := by linarith
    have h1 : 1 ≤ q * R := by rw [div_le_iff₀ hRpos] at hRq; linarith
    have h2 : q ≤ β / 100 := by rw [hq]; exact q_le_beta hc₀ hc₁ hβpos (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hRpos.le
    linarith
  · have : q ≤ β / 100 := by rw [hq]; exact q_le_beta hc₀ hc₁ hβpos (by linarith)
    linarith
  · -- the density condition
    have hbr := bracket_ge hc₀ hc₁ hβpos hβ100 (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))
      (le_of_le_of_eq hRq hq) (le_of_le_of_eq hek hq) (le_of_le_of_eq hηq hq)
    rw [← hq] at hbr
    have hL : Real.log (Real.exp 1 / β) ≤ 2 * ℓ := by
      rw [Real.log_div (Real.exp_pos 1).ne' hβpos.ne', Real.log_exp]
      have : Real.log (1 / x) ≤ Real.log β := Real.log_le_log (by positivity) hβx
      rw [one_div, Real.log_inv] at this
      linarith
    have hbr0 : 0 ≤ c₀ * β ^ 2 / 2 := by positivity
    have hstep : x / 41 * (c₀ * β ^ 2 / 2) ≤ (dRate : ℝ) * ((1 - 1 / 128) ^ 3 *
        (c₀ * (β - 1 / R) ^ 2 - Real.exp (-(k : ℝ)) - (q + η)) -
          (1 + 1 / 128) ^ 3 * (1 / R + 2 * η)) :=
      mul_le_mul hd1 hbr hbr0 (by positivity)
    have hval : x / 41 * (c₀ * β ^ 2 / 2) = 400 / 82 * β * ℓ := by
      have : β * x = A * ℓ := by rw [hβ, div_mul_cancel₀ _ hxpos.ne']
      calc x / 41 * (c₀ * β ^ 2 / 2) = c₀ * β * (β * x) / 82 := by ring
        _ = c₀ * A * β * ℓ / 82 := by rw [this]; ring
        _ = _ := by rw [hcA]; ring
    have h4 : 2 * β * Real.log (Real.exp 1 / β) ≤ 2 * β * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h5 : 0 ≤ β * ℓ := by positivity
    linarith
  · -- degree
    have h1 : Real.exp (10 * (dRate : ℝ)) ≤ Real.exp (x / 4) := Real.exp_le_exp.2 (by linarith)
    have h2 := exp_mul_half_pow_le D (by omega)
    have h3 : 1 / (12 * x) ≤ β / 12 := by
      rw [show 1 / (12 * x) = (1 / x) / 12 by ring]; linarith
    calc Real.exp (10 * (dRate : ℝ)) * (1 / 2) ^ (D + 1)
        ≤ Real.exp (x / 4) * (1 / 2) ^ (D + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / (12 * x) := h2
      _ ≤ β / 12 := h3
  · -- ratio
    have hkpos : (0 : ℝ) < k := by linarith
    have hbx : β * x = A * ℓ := by rw [hβ, div_mul_cancel₀ _ hxpos.ne']
    have := ratio_bound hApos hℓpos hβpos hkpos hk2 hRR hbx
    rw [show (96 : ℝ) * A * ℓ ^ 2 = 96 * (A * ℓ ^ 2) by ring]
    exact this

end Hardness.BhangaleKhot.Sparsify
