import PCP.MRTwoQuery.Section9.GridAsymptotics

/-!
# Real inequalities for the Lemma 9.5 and Theorem 14 bounds

Small linear and nonlinear real inequalities used in the size, degree, alphabet and error bounds
of Lemma 9.5 and Theorem 14 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error". The
statements are purely algebraic and take few hypotheses: a caller proves the logarithmic
inequalities it needs locally and then applies one of these lemmas, so that `nlinarith` never
runs in a large dependent context.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

theorem two_le_two_mul_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ≤ 2 * x := by
  nlinarith [hx]

theorem one_le_mul_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1 : ℝ) ≤ x * y := by
  nlinarith [hx, hy]

theorem ceil_lt_add_one_le_two_mul_of_one_le {x y : ℝ}
    (hx : 1 ≤ x) (hy : y < x + 1) :
    y ≤ 2 * x := by
  nlinarith [hx, hy]

theorem nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ x := by
  nlinarith [hx]

theorem log_le_div_log_two_mul_scale {logC logTwo scale : ℝ}
    (hlogC_nonneg : 0 ≤ logC) (hlogTwo_le : logTwo ≤ scale)
    (hlogTwo_pos : 0 < logTwo) :
    logC ≤ (logC / logTwo) * scale := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogTwo_pos]
  nlinarith [hlogC_nonneg, hlogTwo_le]

theorem log_sum_le_scaled_error {logC logInv logTwo scale : ℝ}
    (hlogC_le : logC ≤ (logC / logTwo) * scale)
    (hlogInv_le : logInv ≤ scale) :
    logC + logInv ≤ (logC / logTwo + 1) * scale := by
  nlinarith [hlogC_le, hlogInv_le]

theorem four_log_budget_sum_le {a b c d a' b' c' d' scale : ℝ}
    (ha : a ≤ a' * scale) (hb : b ≤ b' * scale)
    (hc : c ≤ c' * scale) (hd : d ≤ d' * scale) :
    a + b + c + d ≤ (a' + b' + c' + d') * scale := by
  nlinarith [ha, hb, hc, hd]

theorem fold_one_add_mul_budget {x r A scale : ℝ}
    (hx : x ≤ scale + r * (A * scale)) :
    x ≤ (1 + r * A) * scale := by
  nlinarith [hx]

theorem div_add_two_le_scale_mul_inv_add_two {ε scale : ℝ}
    (hscale : 1 ≤ scale) :
    scale / ε + 2 ≤ scale * (1 / ε + 2) := by
  rw [mul_add, mul_one_div]
  nlinarith [hscale]

theorem one_add_mul_nonneg {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    0 ≤ 1 + r * (q + 1) := by
  nlinarith [hr, hq]

theorem error_scale_div_loglog_arith {x logScale err ELS LL : ℝ}
    (hdiv : x ≤ logScale + err) (hErr : err ≤ ELS * LL)
    (hLL : 1 ≤ LL) (hlogScale : 0 ≤ logScale) :
    x ≤ (logScale + ELS) * LL := by
  nlinarith [hdiv, hErr, hLL, hlogScale]

theorem log_inner_power_arith {logInner Cid LL p : ℝ}
    (hlogInner : logInner ≤ Cid * LL) (hp : 0 ≤ p) :
    p * logInner ≤ p * Cid * LL := by
  nlinarith [hlogInner, hp]

theorem log_shifted_decoding_arith {x logD LL log19 head Cd : ℝ}
    (hstep : x ≤ log19 + logD) (hlogD : logD ≤ head + Cd * LL)
    (hLL : 1 ≤ LL) (hlog19 : 0 ≤ log19) :
    x ≤ head + (log19 + Cd) * LL := by
  nlinarith [hstep, hlogD, hLL, hlog19]

theorem log_prime_factor_arith {logD logK LL logTwo head Cd : ℝ}
    (hlogD : logD ≤ head + Cd * LL)
    (hlogK : logK ≤ logTwo + LL) (hLL : 1 ≤ LL) (hlogTwo : 0 < logTwo) :
    logD + logK ≤ head + (Cd + (logTwo + 1)) * LL := by
  nlinarith [hlogD, hlogK, hLL, hlogTwo]

theorem log_prime_factor_to_loglog_arith {logK LL logTwo : ℝ}
    (hlogK : logK ≤ logTwo + LL) (hLL : 1 ≤ LL) (hlogTwo : 0 < logTwo) :
    logK ≤ (logTwo + 1) * LL := by
  nlinarith [hlogK, hLL, hlogTwo]

theorem log_prime_delta_arith {logD logK logDelta LL head Cd Kd : ℝ}
    (hlogD : logD ≤ head + Cd * LL)
    (hlogK : logK ≤ (Real.log 2 + 1) * LL)
    (hlogDelta : logDelta ≤ Kd * LL) :
    logD + logK + logDelta ≤ head + (Cd + (Real.log 2 + 1) + Kd) * LL := by
  nlinarith [hlogD, hlogK, hlogDelta]

theorem log_grid_pow_mul_arith {logGrid logD LL head Cg Cd : ℝ}
    (hlogGrid : logGrid ≤ Cg * LL) (hlogD : logD ≤ head + Cd * LL) :
    5 * logGrid + logD ≤ head + (5 * Cg + Cd) * LL := by
  nlinarith [hlogGrid, hlogD]

theorem one_le_four_mul_log_two :
    (1 : ℝ) ≤ 4 * Real.log 2 := by
  have hlogTwo := Real.log_two_gt_d9
  norm_num at hlogTwo ⊢
  nlinarith [hlogTwo]

theorem add_le_add_of_le_le {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    a + b ≤ c + d := by
  nlinarith [ha, hb]

theorem add_pos_of_pos_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a + b := by
  nlinarith [ha, hb]

theorem add_le_two_mul_max_of_le_right {a b : ℝ} (h : a ≤ b) :
    a + b ≤ 2 * max a b := by
  rw [max_eq_right h]
  nlinarith [h]

theorem add_le_two_mul_max_of_le_left {a b : ℝ} (h : b ≤ a) :
    a + b ≤ 2 * max a b := by
  rw [max_eq_left h]
  nlinarith [h]

theorem log_two_add_loglog_nonneg {LL : ℝ} (hlogTwo : 0 < Real.log 2) (hLL : 0 ≤ LL) :
    0 ≤ Real.log 2 + LL := by
  nlinarith [hlogTwo, hLL]

theorem logmax_cup_delta_branch_arith {logDelta LL Kd logCup : ℝ}
    (hlogDelta : logDelta ≤ Kd * LL) (hlogCup : logCup ≤ max 0 logCup)
    (hbase_nonneg : 0 ≤ Real.log 2 + LL) :
    logCup + logDelta ≤ (Real.log 2 + LL) + (max 0 logCup + Kd * LL) := by
  nlinarith [hlogDelta, hlogCup, hbase_nonneg]

theorem logmax_logn_branch_arith {LL Kd logCup : ℝ}
    (hmax_nonneg : 0 ≤ max 0 logCup) (hKdLL_nonneg : 0 ≤ Kd * LL) :
    Real.log 2 + LL ≤ (Real.log 2 + LL) + (max 0 logCup + Kd * LL) := by
  nlinarith [hmax_nonneg, hKdLL_nonneg]

theorem log_decoding_addT_arith {logD logsum logmax LL head Cd Kd logCup : ℝ}
    (hlogD : logD ≤ head + Cd * LL)
    (hlogsum : logsum ≤ Real.log 2 + logmax)
    (hlogmax : logmax ≤ (Real.log 2 + LL) + (max 0 logCup + Kd * LL))
    (hlog2le : Real.log 2 ≤ Real.log 2 * LL)
    (hmaxCuple : max 0 logCup ≤ max 0 logCup * LL) :
    logD + logsum ≤
      head + (Cd + (Real.log 2 + (Real.log 2 + 1) + max 0 logCup + Kd)) * LL := by
  nlinarith [hlogD, hlogsum, hlogmax, hlog2le, hmaxCuple]

theorem one_add_two_nonneg_pos {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    0 < 1 + K + A := by
  nlinarith [hK, hA]

theorem one_add_three_nonneg_pos {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    0 < 1 + K + 3 * A := by
  nlinarith [hK, hA]

theorem inv_add_two_le_three_mul_of_one_le {x S : ℝ} (hx : x ≤ S) (hS : 1 ≤ S) :
    x + 2 ≤ 3 * S := by
  nlinarith [hx, hS]

theorem three_mul_le_three_mul_of_le {x y : ℝ} (hxy : x ≤ y) :
    3 * x ≤ 3 * y := by
  nlinarith [hxy]

theorem right_degree_log_coef_absorb {K A L : ℝ} (hL : 0 < L) :
    (K + 3 * A) * L ≤ (1 + K + 3 * A) * L := by
  nlinarith [hL]

theorem delta_choice_log_coef_absorb {K A scale : ℝ} (hscale : 0 < scale) :
    (K + A) * scale ≤ (1 + K + A) * scale := by
  nlinarith [hscale]

theorem le_of_le_sub_one {x y : ℝ} (h : x ≤ y - 1) :
    x ≤ y := by
  nlinarith [h]

theorem succ_le_add_one_mul_of_le_mul {k C L : ℝ}
    (hk : k ≤ C * L) (hL : 1 ≤ L) :
    k + 1 ≤ (C + 1) * L := by
  nlinarith [hk, hL]

theorem grid_inner_cd_nonneg {loglogTwo logTwo : ℝ}
    (hloglogTwo : loglogTwo < 0) (hlogTwo : 0 < logTwo) :
    0 ≤ 2 * (1 - loglogTwo) + logTwo := by
  nlinarith [hloglogTwo, hlogTwo]

theorem add_nonneg_absorb_by_ge_one {x L : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) :
    x ≤ x * L := by
  nlinarith [hx, hL]

theorem theorem14_fact1_exponent_nonneg {P α : ℝ} (hP : 0 ≤ P) (hα : 0 ≤ α) :
    0 ≤ (4 * P + 1) * α := by
  nlinarith [hP, hα]

theorem theorem14_fact1_alpha_le_exponent {P α : ℝ} (hP : 0 ≤ P) (hα : 0 ≤ α) :
    α ≤ (4 * P + 1) * α := by
  nlinarith [hP, hα]

theorem fifteen_le_fifteen_mul_of_one_le {L : ℝ} (hL : 1 ≤ L) :
    (15 : ℝ) ≤ 15 * L := by
  nlinarith [hL]

theorem three_mul_add_one_pos {R : ℝ} (hR : 0 < R) :
    0 < 3 * R + 1 := by
  nlinarith [hR]

theorem two_mul_add_one_pos {R : ℝ} (hR : 0 < R) :
    0 < 2 * R + 1 := by
  nlinarith [hR]

theorem positive_linear_combo_pos {R A : ℝ} (hR : 0 < R) (hA : 0 < A) :
    0 < 2 * R + 6 * A := by
  nlinarith [hR, hA]

theorem two_mul_le_two_mul_right {x y : ℝ} (hxy : x ≤ y) :
    2 * x ≤ 2 * y := by
  nlinarith [hxy]

theorem two_mul_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 * x := by
  nlinarith [hx]

theorem one_le_two_mul_add_one_of_pos {R : ℝ} (hR : 0 < R) :
    (1 : ℝ) ≤ 2 * R + 1 := by
  nlinarith [hR]

theorem two_mul_nonneg_of_pos {R : ℝ} (hR : 0 < R) :
    0 ≤ 2 * R := by
  nlinarith [hR]

theorem four_mul_le_of_one_le {C : ℝ} (hC : 1 ≤ C) :
    C ≤ 4 * C := by
  nlinarith [hC]

theorem four_mul_one_le {C : ℝ} (hC : 1 ≤ C) :
    (1 : ℝ) ≤ (2 + 2) * C := by
  nlinarith [hC]

theorem six_mul_core_bound {x : ℝ} (hx : 1 ≤ x) :
    x + 5 ≤ 6 * x := by
  nlinarith [hx]

theorem one_minus_mul_one_div_pos {a : ℝ} (ha : 0 < a) :
    a * (1 / 787) ≤ a := by
  nlinarith [ha]

theorem four_sqrt_two_le_four_mul_div {C ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hC : Real.sqrt 2 ≤ C) :
    4 * Real.sqrt 2 ≤ 4 * C / ε := by
  rw [le_div_iff₀ hε0]
  nlinarith [hε1, hC, Real.sqrt_nonneg 2]

theorem one_lt_four_sqrt_two (hsqrt : 1 < Real.sqrt 2) :
    (1 : ℝ) ≤ 4 * Real.sqrt 2 := by
  nlinarith [hsqrt]

theorem div_div_lt_one_of_lt_one_of_one_le {ε S T : ℝ}
    (hεS : ε / S < 1) (hT : 1 ≤ T) (hTpos : 0 < T) :
    ε / S / T < 1 := by
  rw [div_lt_one hTpos]
  nlinarith [hεS, hT]

theorem ratio_lt_one_sixteen_of_sixteen_mul_lt {d F : ℝ} (h : 16 * d < F) :
    d < (1 / 16) * F := by
  nlinarith [h]

theorem four_mul_lt_one_of_lt_quarter {x : ℝ} (hx : x < 1 / 4) :
    (2 : ℝ) * 2 * x < 1 := by
  nlinarith [hx]

theorem square_le_square_of_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ (2 : ℕ) ≤ y ^ (2 : ℕ) := by
  nlinarith [hx, hxy]

theorem inner_code_small_transfer {a a' b scale : ℝ}
    (hsmall : (a + b) * scale < 1) (ha : a' ≤ a) (hscale : 0 ≤ scale) :
    (a' + b) * scale < 1 := by
  nlinarith [hsmall, ha, hscale]

theorem delta_min_small_transfer {δ C M : ℝ}
    (hbound : δ ≤ C * M) (hsmall : C * M < 1 / 4) :
    δ * (2 + 2) < 1 := by
  nlinarith [hbound, hsmall]

theorem reciprocal_term_small_of_sum_small {a b scale : ℝ}
    (hsmall : (a + b) * scale < 1) (ha : 0 ≤ a) (hscale : 0 ≤ scale) :
    b * scale < 1 := by
  nlinarith [hsmall, ha, hscale]

theorem one_le_inner_absorption_from_sqrt {x : ℝ} (hsqrt : (1 : ℝ) ≤ Real.sqrt 2) :
    1 ≤ 4 * max (Real.sqrt 2) x := by
  nlinarith [le_trans hsqrt (le_max_left _ x)]

theorem reciprocal_code_budget_mul {C ε M : ℝ} (hmul : C ≤ ε * M) :
    C ≤ M * ε := by
  nlinarith [hmul]

theorem one_div_subfield_le_dimension_scaled {e f m : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f) (hm : 1 ≤ m) :
    8 * e + 4 * f ≤ m * (8 * e + 4 * f) := by
  nlinarith [he, hf, hm]

theorem head_le_power_from_factors {a b A B : ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    a * b ≤ A * B := by
  exact mul_le_mul ha hb hb0 (le_trans ha0 ha)

theorem logb_alpha_le_power {x y P : ℝ}
    (hxy : x ≤ 2 * y) (hyP : y ≤ P) :
    x ≤ 2 * P := by
  nlinarith [hxy, hyP]

theorem one_le_square_of_one_le {L : ℝ} (hL : 1 ≤ L) :
    (1 : ℝ) ≤ L ^ (2 : ℕ) := by
  nlinarith [hL]

theorem le_mul_square_of_one_le {P L : ℝ} (hP : 0 ≤ P) (hL2 : 1 ≤ L ^ (2 : ℕ)) :
    P ≤ P * L ^ (2 : ℕ) := by
  nlinarith [hP, hL2]

theorem sq_mul_lt_eight_mul_sq {K d : ℝ} (hK : 0 < K) (hd : 0 < d) :
    d ^ (2 : ℕ) * K < 8 * K * d ^ (2 : ℕ) := by
  nlinarith [mul_pos hK (pow_pos hd 2)]

theorem mul_le_eight_mul_square {m P L : ℝ}
    (hm : m ≤ 8 * P) (hL0 : 0 ≤ L) (hL1 : 1 ≤ L) (hP0 : 0 ≤ P) :
    m * L ≤ 8 * (P * L ^ (2 : ℕ)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hL0,
    mul_nonneg hP0 (sub_nonneg.mpr hL1), hL0, hP0]

theorem three_KK_mL_le {m L KK Q : ℝ}
    (hmLQ : m * L ≤ 8 * Q) (hKK : 0 ≤ KK) :
    3 * m * (KK * L) ≤ 24 * KK * Q := by
  nlinarith [mul_le_mul_of_nonneg_left hmLQ (by positivity : 0 ≤ 3 * KK)]

theorem six_mul_le_of_le_le {head P Q : ℝ} (hhead : head ≤ P) (hPQ : P ≤ Q) :
    6 * head ≤ 6 * Q := by
  nlinarith [hhead, hPQ]

theorem Cmax_mL_le {m L Cmax Q : ℝ}
    (hmLQ : m * L ≤ 8 * Q) (hCmax : 0 ≤ Cmax) :
    m * (Cmax * L) ≤ 8 * Cmax * Q := by
  nlinarith [mul_le_mul_of_nonneg_left hmLQ hCmax]

theorem fact7_hfinal_from_parts {T1 T2 A B C D KK Cmax Q : ℝ}
    (hT1 : T1 ≤ A) (hT2 : T2 ≤ B + C + D)
    (hb1 : A ≤ 20 * Q) (hb2 : B ≤ 24 * KK * Q)
    (hb3 : C ≤ 6 * Q) (hb4 : D ≤ 8 * Cmax * Q) :
    T1 + T2 ≤ (26 + 24 * KK + 8 * Cmax) * Q := by
  nlinarith [hT1, hT2, hb1, hb2, hb3, hb4]

theorem fact7_K_finish {A K0 P L : ℝ}
    (h : A * (P * L ^ (2 : ℕ)) ≤ K0 * (P * L ^ (2 : ℕ))) :
    A * (P * L ^ (2 : ℕ)) ≤ K0 * L ^ (2 : ℕ) * P := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

theorem fact7_log_field_card_fold {logFC logK logB KK L head Cmax : ℝ}
    (hfield : logFC ≤ 3 * logK + logB) (hK : 3 * logK ≤ 3 * (KK * L))
    (hB : logB ≤ head + Cmax * L) :
    logFC ≤ 3 * (KK * L) + (head + Cmax * L) := by
  linarith [hfield, hK, hB]

theorem fact7_mhead_fold {m R1 head logn : ℝ}
    (h : m * head ≤ (R1 + 6) * head) (hid : R1 * head = logn) :
    m * head ≤ logn + 6 * head := by
  nlinarith [h, hid]

theorem fact7_log_gap_step {m logFC logAlpha bound logn : ℝ}
    (hub : m * logFC ≤ m * bound) (hcap : logn ≤ m * logAlpha) :
    m * (logFC - logAlpha) ≤ m * bound - logn := by
  nlinarith [hub, hcap]

theorem fact7_T2_fold {left step m head CmaxL logn : ℝ}
    (hstep : left ≤ step + m * head + m * CmaxL - logn)
    (hmhead : m * head ≤ logn + 6 * head) :
    left ≤ step + 6 * head + m * CmaxL := by
  nlinarith [hstep, hmhead]

theorem fact7_T1_sum_fold {R1 R2 P : ℝ}
    (hR1 : R1 ≤ 2 * P) (hR2 : R2 ≤ 2 * P) :
    R1 + 6 * R2 + 6 ≤ 2 * P + 6 * (2 * P) + 6 := by
  linarith [hR1, hR2]

theorem fact7_T1_sum2 {P : ℝ} (hP : 1 ≤ P) :
    2 * P + 6 * (2 * P) + 6 ≤ 20 * P := by
  linarith [hP]

theorem fact7_m_le_eightP {m R1 P : ℝ} (hm : m ≤ R1 + 6) (hR1 : R1 ≤ 2 * P)
    (hP : 1 ≤ P) :
    m ≤ 8 * P := by
  linarith [hm, hR1, hP]

theorem two_mul_nat_cast_le_of_le {w C α LL D : ℝ}
    (hw : w ≤ C * α * LL + D) :
    2 * w ≤ 2 * D + 2 * C * α * LL := by
  nlinarith [hw]

theorem field_log_scaled_by_alpha {KF LL Lα α : ℝ}
    (hloglog : LL ≤ Lα / α) (hKF : 0 ≤ KF) (hα : 0 < α) :
    KF * LL ≤ KF / α * Lα := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  have h := mul_le_mul_of_nonneg_left hloglog hKF
  calc
    KF * LL * α ≤ (KF * (Lα / α)) * α := mul_le_mul_of_nonneg_right h hα.le
    _ = KF * Lα := by field_simp [ne_of_gt hα]

theorem field_log_fold {lF KFLL KFα Lα : ℝ}
    (hlogF : lF ≤ KFLL + Lα) (hKFLL : KFLL ≤ KFα * Lα) :
    lF ≤ (KFα + 1) * Lα := by
  nlinarith [hlogF, hKFLL]

theorem two_mul_bound_via_eq {x y z : ℝ} (hstep : x ≤ y) (hEq_le : y ≤ z) :
    2 * x ≤ 2 * z := by
  nlinarith [hstep, hEq_le]

theorem exponent_gate_fold {BB α Cκ Cw : ℝ} (hBB : BB = 2 * Cw * α * Real.log 2)
    (hgate : 2 * Cw * Real.log 2 ≤ Cκ) (hα : 0 ≤ α) :
    BB + α ≤ (Cκ + 1) * α := by
  rw [hBB]
  nlinarith [hgate, hα]

theorem alpha_le_mul_of_one_le {P α : ℝ} (hP : 1 ≤ P) (hα : 0 ≤ α) :
    α ≤ P * α := by
  nlinarith [hP, hα]

theorem sum_three_le_scaled {k T C U Lp : ℝ}
    (hk : k ≤ C * Lp) (hT : T ≤ U * Lp) (hL : 1 ≤ Lp) :
    k + T + 1 ≤ (C + U + 1) * Lp := by
  nlinarith [hk, hT, hL]

theorem power_reduction_alpha_sep_fold {c logM t α LL P D : ℝ}
    (h4 : 4 * c ≤ 4 * (logM * t + 1))
    (hmul : logM * t ≤ ((P + 1) * α * LL + D) * t) :
    4 * c ≤ (4 * (P + 1) * t) * α * LL + (4 + 4 * t * D) := by
  nlinarith [h4, hmul]

theorem four_term_nonneg {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a + b + c + d := by
  nlinarith [ha, hb, hc, hd]

theorem fact8_logM2_fold {logM logJ logI LL α P Cj CI : ℝ}
    (hlogM : logM ≤ Real.log 2 + logJ + logI)
    (hparts : Real.log 2 + logJ + logI ≤ Real.log 2 + (P * α * LL + Cj) + (α * LL + CI))
    (hcomb : Real.log 2 + (P * α * LL + Cj) + (α * LL + CI)
        = (P + 1) * α * LL + (Real.log 2 + Cj + CI)) :
    logM ≤ (P + 1) * α * LL + (Real.log 2 + Cj + CI) := by
  calc
    logM ≤ Real.log 2 + logJ + logI := hlogM
    _ ≤ Real.log 2 + (P * α * LL + Cj) + (α * LL + CI) := hparts
    _ = (P + 1) * α * LL + (Real.log 2 + Cj + CI) := hcomb

theorem fact8_final_sum_fold {x y a b : ℝ} (hx : x ≤ a) (hy : y ≤ b) :
    x + y ≤ a + b := by
  linarith [hx, hy]

theorem section96GridFieldAEnvelope_nonneg_arith
    {decode atom log15 log2 base4 base2 base32 : ℝ}
    (hdecode : 0 ≤ decode) (hatom : 0 ≤ atom) (h15 : 0 ≤ log15)
    (h2 : 0 ≤ log2) (hb4 : 0 ≤ base4) (hb2 : 0 ≤ base2) (hb32 : 0 ≤ base32) :
    0 ≤ (decode + log15) + 8 * atom + (3 * log2 + base4 + 8 * base2 + base32) := by
  nlinarith [hdecode, hatom, h15, h2, hb4, hb2, hb32]

theorem theorem14_deltaExponent_min_floor_arith {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x / (4 * 787) ≤ min (x * (1 / 787)) (min ((x / 4) * (1 / 787)) 1) := by
  rw [le_min_iff]
  refine ⟨by nlinarith [hx0], ?_⟩
  rw [le_min_iff]
  refine ⟨by nlinarith [hx0], by nlinarith [hx1]⟩

theorem power_reduction_dim_loglog_fold {c logM Kw LL Ca logTwo : ℝ}
    (hclog : c * logTwo ≤ logM + logTwo)
    (hlogM : logM ≤ logTwo + 2 * (Ca * LL))
    (hlogTwo : 0 < logTwo)
    (hKwLL : (8 * logTwo + 8 * Ca) * LL ≤ Kw * logTwo * LL)
    (hlogTwoLL : 0 ≤ logTwo * (LL - 1)) :
    4 * c ≤ Kw * LL := by
  nlinarith [hclog, hlogM, hlogTwo, hKwLL, hlogTwoLL]

end

end
end PCP.MRTwoQuery
