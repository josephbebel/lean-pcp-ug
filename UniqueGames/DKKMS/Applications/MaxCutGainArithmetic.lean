import UniqueGames.DKKMS.Applications.MaxCutGain

namespace UniqueGames.DKKMS

/-- `log 13 < 2.78`, from `13 ≤ 2 ^ 4`.  The polynomial-time analogue of
`UniqueGames.DKKMS.log_12_lt`: the gadget runs at a rational `q ≤ 13ε`, not at `12ε` exactly. -/
lemma log_13_lt : Real.log 13 < 2.78 := by
  have h : Real.log 13 ≤ (4 : ℕ) * Real.log 2 :=
    log_le_of_le_two_pow (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  push_cast at h
  linarith

/-- **`log(1/ε) = log(1/(13ε)) + log 13`.**  `UniqueGames.DKKMS.log_one_div_split` at `13`. -/
lemma log_one_div_split13 {eps : ℝ} (heps : 0 < eps) :
    Real.log (1 / eps) = Real.log (1 / (13 * eps)) + Real.log 13 := by
  have hsplit : (1 : ℝ) / eps = (1 / (13 * eps)) * 13 := by
    field_simp
  rw [hsplit, Real.log_mul (by positivity) (by norm_num)]

/-- **The small-`ε` YES arithmetic, poly form.**  The gadget run at a parameter `q ≥ 12ε` delivers
`q/9`, and the two slack budgets cost `δ + η ≤ ε/log(1/ε)`; `log(1/ε) ≥ 6.93` is enough, since
already `12/9 - 1/6 = 7/6 > 1`. -/
lemma yes_side_arith_poly {q L eps δ η : ℝ} (heps : 0 < eps) (hL : 6.93 ≤ L)
    (hq : 12 * eps ≤ q) (hδη : δ + η ≤ eps / L) :
    eps ≤ q / 9 - δ - η := by
  have h : eps / L ≤ eps / 6 :=
    div_le_div_of_nonneg_left heps.le (by norm_num) (by linarith)
  linarith

/-- **The core of the NO comparison.**  With the two logarithms within a factor `1.7`, the gadget's
soundness bar at a parameter `q ≤ 13ε` fits inside `(49C+9)·ε/L`, since `2·13·1.7 = 44.2 ≤ 49`. -/
lemma no_side_core {C q L L' eps : ℝ} (hC : 0 < C) (hL : 0 < L) (hL' : 0 < L')
    (hratio : L ≤ 1.7 * L') (heps : 0 < eps) (hq : q ≤ 13 * eps) :
    2 * C * q / L' ≤ (49 * C + 9) * eps / L := by
  rw [div_le_div_iff₀ hL' hL]
  have h1 : 0 ≤ C * L * (13 * eps - q) :=
    mul_nonneg (mul_nonneg hC.le hL.le) (by linarith)
  have h2 : 0 ≤ C * eps * (1.7 * L' - L) :=
    mul_nonneg (mul_nonneg hC.le heps.le) (by linarith)
  have h3 : 0 ≤ (4.8 * C + 9) * (eps * L') :=
    mul_nonneg (by linarith) (mul_nonneg heps.le hL'.le)
  linarith

/-- **The small-`ε` NO arithmetic, poly form.**  `koGoodThreshold q + δ + η ≤ c₁ε/log(1/ε)` at
`c₁ = 50C + 10`, given `q ≤ 13ε`, `δ + η ≤ ε/L` and `L ≤ 1.7 L'`. -/
lemma no_side_arith_poly {C q L L' eps δ η : ℝ} (hC : 0 < C) (hL : 0 < L) (hL' : 0 < L')
    (hratio : L ≤ 1.7 * L') (heps : 0 < eps) (hq : q ≤ 13 * eps)
    (hδη : δ + η ≤ eps / L) :
    2 * C * q / L' + δ + η ≤ (50 * C + 10) * eps / L := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hcore := no_side_core hC hL hL' hratio heps hq
  have hpos : 0 < eps / L := div_pos heps hL
  have hslack : eps / L ≤ (C + 1) * eps / L := by
    have hid : (C + 1) * eps / L = eps / L + C * (eps / L) := by
      field_simp
      ring
    have := mul_nonneg hC.le hpos.le
    rw [hid]
    linarith
  have hsplit : (50 * C + 10) * eps / L = (49 * C + 9) * eps / L + (C + 1) * eps / L := by
    field_simp
    ring
  rw [hsplit]
  linarith

end UniqueGames.DKKMS
