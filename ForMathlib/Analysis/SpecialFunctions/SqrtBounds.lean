import Mathlib

/-!
# Elementary bounds for squares and square roots

Small real inequalities for numbers in `[0,1]`, squares, `Real.sqrt` and fourth roots: monotonicity
and subadditivity facts, numeric bounds such as `√ε ≤ 1/4` and `ε^(1/4) ≤ 1/2` for `0 ≤ ε ≤ 1/16`,
and `|√(1 - e^{-2t})| ≤ 1`.
-/

namespace ForMathlib

/-- If `u,v ∈ [0,1]`, then `|u - v| ≤ 1`. -/
lemma abs_sub_le_one_of_zero_le_le_one
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u - v| ≤ 1 := by
  refine abs_le.2 ?_
  constructor <;> linarith

/-- Alias of `abs_sub_le_one_of_zero_le_le_one`: if `u,v ∈ [0,1]`, then `|u - v| ≤ 1`. -/
lemma abs_sub_le_one_of_bounds
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u - v| ≤ 1 := by
  exact abs_sub_le_one_of_zero_le_le_one hu0 hu1 hv0 hv1

/-- If `u ∈ [0,1]`, then `|u| ≤ 1`. -/
lemma abs_le_one_of_zero_le_le_one
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u| ≤ 1 := by
  refine abs_le.2 ?_
  constructor <;> linarith

/-- If `|x| ≤ 1`, then `x^2 ≤ 1`. -/
lemma sq_le_one_of_abs_le_one_real {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  calc
    x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ 1 ^ 2 := by
      exact sq_le_sq' (by linarith [abs_nonneg x]) hx
    _ = 1 := by norm_num

/-- If `0 ≤ a ≤ b`, then `a^2 ≤ b^2`. -/
lemma sq_le_sq_of_nonneg_of_le_real
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  simpa [pow_two] using mul_le_mul hab hab ha hb

/-- `√2 ≤ 2`. -/
lemma sqrt_two_le_two : Real.sqrt 2 ≤ (2 : ℝ) := by
  refine (Real.sqrt_le_iff).2 ?_
  refine ⟨by norm_num, ?_⟩
  nlinarith

/-- If `0 ≤ x ≤ 1`, then `sqrt x ≤ 1`. -/
lemma sqrt_le_one_of_nonneg_of_le_one
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt x ≤ 1 := by
  have hx0' : 0 ≤ x := hx0
  have hx1' : x ≤ 1 ^ (2 : ℕ) := by
    nlinarith [hx0', hx1]
  exact (Real.sqrt_le_iff).2 ⟨by norm_num, hx1'⟩

/-- If `x ≤ y^2` and `0 ≤ y`, then `sqrt x ≤ y`. -/
lemma sqrt_le_of_sq_le
    {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y ^ (2 : ℕ)) :
    Real.sqrt x ≤ y := by
  exact (Real.sqrt_le_iff).2 ⟨hy, hxy⟩

/-- If `0 ≤ x`, `0 ≤ y ≤ 1` and `0 ≤ t ≤ √(x * y)`, then `t² ≤ x`. -/
lemma sq_le_left_factor_of_le_sqrt_product
    {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy_le_one : y ≤ 1)
    (ht_nonneg : 0 ≤ t) (ht : t ≤ Real.sqrt (x * y)) :
    t ^ 2 ≤ x := by
  have hxy_nonneg : 0 ≤ x * y := mul_nonneg hx hy
  have hsq : t ^ 2 ≤ x * y := by
    calc
      t ^ 2 = t * t := by ring
      _ ≤ Real.sqrt (x * y) * Real.sqrt (x * y) :=
        mul_le_mul ht ht ht_nonneg (Real.sqrt_nonneg _)
      _ = x * y := Real.mul_self_sqrt hxy_nonneg
  have hxy_le_x : x * y ≤ x := by
    calc
      x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy_le_one hx
      _ = x := by ring
  exact hsq.trans hxy_le_x

/-- If `0 ≤ x ≤ 1`, `0 ≤ y` and `0 ≤ t ≤ √(x * y)`, then `t² ≤ y`. -/
lemma sq_le_right_factor_of_le_sqrt_product
    {x y t : ℝ}
    (hx : 0 ≤ x) (hx_le_one : x ≤ 1) (hy : 0 ≤ y)
    (ht_nonneg : 0 ≤ t) (ht : t ≤ Real.sqrt (x * y)) :
    t ^ 2 ≤ y := by
  simpa [mul_comm] using
    sq_le_left_factor_of_le_sqrt_product
      (x := y) (y := x) (t := t) hy hx hx_le_one ht_nonneg
      (by simpa [mul_comm] using ht)

/-- If `1 ≤ x`, then `√x ≤ x`. -/
lemma sqrt_le_self_of_one_le
    {x : ℝ} (hx_nonneg : 0 ≤ x) (hx_ge_one : 1 ≤ x) :
    Real.sqrt x ≤ x := by
  have hx_le_sq : x ≤ x ^ (2 : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_left hx_ge_one hx_nonneg
    simpa [pow_two, one_mul] using hmul
  exact sqrt_le_of_sq_le hx_nonneg hx_le_sq

/-- `sqrt (a + b) ≤ sqrt a + sqrt b` for nonnegative `a,b`. -/
lemma sqrt_add_le
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (Real.sqrt_le_iff).2 ?_
  refine ⟨by positivity, ?_⟩
  have hab_nonneg : 0 ≤ (2 : ℝ) * Real.sqrt a * Real.sqrt b := by positivity
  calc
    a + b = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 := by
          simp [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 + (2 : ℝ) * Real.sqrt a * Real.sqrt b := by
          exact le_add_of_nonneg_right hab_nonneg
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

/-- If `0 ≤ ε ≤ 1/16`, then `sqrt ε ≤ 1/4`. -/
lemma sqrt_le_one_quarter_of_le_one_sixteenth
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1 / 16) :
    Real.sqrt ε ≤ 1 / 4 := by
  have _ : 0 ≤ ε := hε_nonneg
  have h1 : Real.sqrt ε ≤ Real.sqrt (1 / 16 : ℝ) := Real.sqrt_le_sqrt hε_le
  have h2 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

/-- If `0 ≤ ε ≤ 1/16`, then `1 - sqrt ε ≥ 3/4`. -/
lemma one_sub_sqrt_ge_three_quarters_of_le_one_sixteenth
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1 / 16) :
    3 / 4 ≤ 1 - Real.sqrt ε := by
  have hsqrt_le : Real.sqrt ε ≤ 1 / 4 :=
    sqrt_le_one_quarter_of_le_one_sixteenth hε_nonneg hε_le
  linarith

/-- If `0 ≤ ε ≤ 1/16`, then `ε^(1/4) ≤ 1/2`. -/
lemma rpow_one_quarter_le_one_half_of_le_one_sixteenth
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1 / 16) :
    ε ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
  have h1 : ε ^ (1 / 4 : ℝ) ≤ (1 / 16 : ℝ) ^ (1 / 4 : ℝ) := by
    apply Real.rpow_le_rpow hε_nonneg hε_le
    norm_num
  have h2 : (1 / 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 by ring]
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 4]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  linarith

/-- If `0 ≤ ε ≤ 1/16`, then `sqrt (sqrt ε) ≤ 1/2`. -/
lemma sqrt_sqrt_le_one_half_of_le_one_sixteenth
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1 / 16) :
    Real.sqrt (Real.sqrt ε) ≤ 1 / 2 := by
  have hsqrt_le : Real.sqrt ε ≤ 1 / 4 :=
    sqrt_le_one_quarter_of_le_one_sixteenth hε_nonneg hε_le
  have h1 : Real.sqrt (Real.sqrt ε) ≤ Real.sqrt (1 / 4 : ℝ) := by
    exact Real.sqrt_le_sqrt hsqrt_le
  have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- `|sqrt (1 - exp (-2t))| ≤ 1` for all `t`. -/
lemma abs_sqrt_one_sub_exp_neg_two_le_one_real (t : ℝ) :
    |Real.sqrt (1 - Real.exp (-2 * t))| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_le_one]
  have h : 0 < Real.exp (-2 * t) := Real.exp_pos _
  linarith

end ForMathlib
