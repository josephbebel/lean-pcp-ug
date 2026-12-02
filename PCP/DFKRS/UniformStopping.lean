import PCP.DFKRS.MainTheorem

/-!
# Uniform stopping for composition-recursion

In §4.7 the critical power round makes the next radix binary. The final digit height is
logarithmic in the dimension budget and the Proposition 4.20 binomial fits in that budget.
-/

namespace PCP.DFKRS

open Filter GapQSBaseline

noncomputable section

/-- Unroll the logarithmic form of (4.23). A fixed dimension budget of at least two
contracts the initial logarithm by one factor of the budget per round. -/
theorem log_succ_lowerDegree_le_of_powerRecurrence {D M J : ℕ}
    (hD : 2 ≤ D) (s d : ℕ → ℕ) (hd : ∀ i < J, d i ≤ M)
    (hs : ∀ i < J, s (i + 1) = d i * paperCRSection47PowerDigitHeight (s i) D *
      (paperCRSection47PowerBaseForDim (s i) D - 1)) :
    ∀ i ≤ J, Real.log ((s i + 1 : ℕ) : ℝ) ≤
      2 * Real.log (3 * ((M : ℝ) + 1) * D) + Real.log ((s 0 + 1 : ℕ) : ℝ) / (D : ℝ) ^ i := by
  let P : ℝ := 3 * ((M : ℝ) + 1) * D
  have hDpos : 0 < D := by omega
  have hDtwo : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDr : (0 : ℝ) < D := by positivity
  have hP : 0 < P := by positivity
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by dsimp [P]; nlinarith)
  have hcontract : 2 * Real.log P / D ≤ Real.log P :=
    (div_le_iff₀ hDr).2 (by nlinarith)
  intro i
  induction i with
  | zero => intro _; simp only [pow_zero, div_one]; linarith
  | succ i ih =>
    intro hi
    have hi' : i < J := by omega
    let E : ℝ := Real.log ((s i + 1 : ℕ) : ℝ)
    have hE : 0 ≤ E := Real.log_nonneg (by
      exact_mod_cast (Nat.succ_pos (s i) : 1 ≤ s i + 1))
    have hEeq : Real.exp E = ((s i + 1 : ℕ) : ℝ) := Real.exp_log (by positivity)
    have hsucc := paperCRSection47PowerDigitHeight_succ_le_dim_successor hDpos (hs i hi').le
    have hcoarse := paperCRSection47_successorLowerDeg_succ_cast_le_exp_envelope
      (s := s i) (d := d i) (t := D) (E := E) (B := M)
      (by positivity) (by exact_mod_cast hd i hi') hEeq.ge (by positivity)
    have hstep : ((s (i + 1) + 1 : ℕ) : ℝ) ≤ P * Real.exp (E / D) := by
      calc
        _ ≤ (((d i * D * (paperCRSection47PowerBase (s i) D - 1) + 1 : ℕ) : ℝ)) := by
          exact_mod_cast Nat.add_le_add_right hsucc 1
        _ ≤ ((M : ℝ) * D + 1) * Real.exp (E * (D : ℝ)⁻¹ + Real.log 3) := hcoarse
        _ ≤ P * Real.exp (E / D) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3), div_eq_mul_inv]
          calc
            _ = (3 * ((M : ℝ) * D + 1)) * Real.exp (E * (D : ℝ)⁻¹) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [P]; linarith) (by positivity)
    have hlog := Real.log_le_log (by positivity : 0 < ((s (i + 1) + 1 : ℕ) : ℝ)) hstep
    rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hprev := div_le_div_of_nonneg_right (ih (by omega)) (le_of_lt hDr)
    rw [add_div, div_div, ← pow_succ] at hprev
    change Real.log ((s (i + 1) + 1 : ℕ) : ℝ) ≤
      2 * Real.log P + Real.log ((s 0 + 1 : ℕ) : ℝ) / (D : ℝ) ^ (i + 1)
    change E / D ≤ 2 * Real.log P / D + _ at hprev
    linarith

/-- If the lower degree at the critical index is at most quadratic in the dimension budget,
then the final base-two round produces a domain that fits the linearization budget. -/
theorem exists_binaryStoppingBudget {C : ℝ} (hC : 0 < C) (M : ℕ) :
    ∃ D₀ : ℝ, ∀ D s d e : ℕ, D₀ ≤ (D : ℝ) → ((s + 1 : ℕ) : ℝ) ≤ C * (D : ℝ) ^ 2 →
      d ≤ M → e ≤ M →
      paperCRSection47PowerBaseForDim s D = 2 ∧
        Extensions.linDim
          (d * paperCRSection47PowerDigitHeight s D * (paperCRSection47PowerBaseForDim s D - 1))
          e ≤ D := by
  let U : ℝ := 2 / Real.log 2 + (1 + |Real.logb 2 C|)
  let V : ℝ := ((M : ℝ) + 1) * (U + 1)
  have hU : 0 < U := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [U]
    positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hlinear := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).def
    (inv_pos.mpr hV)
  have hpower := (isLittleO_log_rpow_rpow_atTop (M : ℝ) (by norm_num : (0 : ℝ) < 1)).def
    (inv_pos.mpr (pow_pos hV M))
  have hexp : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x := eventually_ge_atTop _
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (hlinear.and (hpower.and hexp))
  refine ⟨D₀, ?_⟩
  intro D s d e hD hs hd he
  obtain ⟨hlinear, hpower, hexp⟩ := hD₀ (D : ℝ) hD
  have hDpos : (0 : ℝ) < D := (Real.exp_pos _).trans_le hexp
  have hlog : 1 ≤ Real.log (D : ℝ) := by rwa [← Real.exp_le_exp, Real.exp_log hDpos]
  have hlog0 : 0 ≤ Real.log (D : ℝ) := zero_le_one.trans hlog
  have hlogBudget : V * Real.log (D : ℝ) ≤ D := by
    simp only [Real.rpow_one, Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hDpos.le] at hlinear
    have := mul_le_mul_of_nonneg_left hlinear hV.le
    rwa [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at this
  have hpowBudget : (V * Real.log (D : ℝ)) ^ M ≤ D := by
    simp only [Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg (pow_nonneg hlog0 _), Real.norm_of_nonneg hDpos.le] at hpower
    have := mul_le_mul_of_nonneg_left hpower (pow_nonneg hV.le M)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hV.ne'), one_mul, ← mul_pow] at this
  have hheight := paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
    hC (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1) |>.trans hexp)
    (by simpa [Real.rpow_natCast] using hs :
      ((s + 1 : ℕ) : ℝ) ≤ C * (D : ℝ) ^ (2 : ℝ))
  have hheight' : (paperCRSection47BinaryHeight s : ℝ) ≤ U * Real.log (D : ℝ) := by
    dsimp [U]
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 + |Real.logb 2 C|)]
  have hUV : U ≤ V := by
    dsimp [V]
    nlinarith [show (0 : ℝ) ≤ M by positivity]
  have hfit : paperCRSection47BinaryHeight s ≤ D := by
    exact_mod_cast (hheight'.trans ((mul_le_mul_of_nonneg_right hUV hlog0).trans hlogBudget))
  have hDn : 0 < D := by exact_mod_cast hDpos
  have hbase := paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim hDn hfit
  refine ⟨hbase, ?_⟩
  rw [hbase, paperCRSection47PowerDigitHeight_eq_binary_of_baseForDim_eq_two hbase]
  simp only [Nat.reduceSub, mul_one]
  apply Extensions.linDim_le_of_add_pow_le
  have hsum : ((d * paperCRSection47BinaryHeight s + e : ℕ) : ℝ) ≤ V * Real.log (D : ℝ) := by
    have hd' : (d : ℝ) ≤ M := by exact_mod_cast hd
    have he' : (e : ℝ) ≤ M := by exact_mod_cast he
    push_cast
    have hm := mul_le_mul hd' hheight' (by positivity) (by positivity : (0 : ℝ) ≤ M)
    dsimp [V]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ M by positivity)]
  have hpow : (((d * paperCRSection47BinaryHeight s + e : ℕ) : ℝ) ^ e) ≤ D :=
    (pow_le_pow_left₀ (by positivity) hsum _).trans
      ((pow_le_pow_right₀ (by dsimp [V]; nlinarith) he).trans hpowBudget)
  exact_mod_cast hpow

/-- The linearization dimension fits after the critical power round and one binary round.
The cutoff depends only on the fixed dimension-growth constant and exponent, the initial
degree exponent and the bound on active dimensions. -/
theorem exists_uniformPowerSubstitutionStopping {A δ a : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (ha : 0 ≤ a) (M J : ℕ) (hJ : 1 ≤ δ * J) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → ∀ D : ℕ, ∀ s d : ℕ → ℕ,
      A * (Real.log q) ^ δ ≤ (D : ℝ) → (s 0 : ℝ) ≤ q ^ a →
      (∀ i ≤ J + 1, d i ≤ M) →
      (∀ i ≤ J, s (i + 1) = d i * paperCRSection47PowerDigitHeight (s i) D *
        (paperCRSection47PowerBaseForDim (s i) D - 1)) →
      paperCRSection47PowerBaseForDim (s J) D = 2 ∧ Extensions.linDim (s (J + 1)) (d (J + 1)) ≤ D := by
  let K : ℝ := 3 * ((M : ℝ) + 1)
  let L : ℝ := (a + 1) / A ^ J
  let C : ℝ := Real.exp L * K ^ 2
  have hC : 0 < C := by positivity
  obtain ⟨D₀, hbudget⟩ := exists_binaryStoppingBudget hC M
  have hdim : Tendsto (fun q : ℝ => A * (Real.log q) ^ δ) atTop atTop :=
    ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).const_mul_atTop hA
  have hevent : ∀ᶠ q : ℝ in atTop, Real.exp 1 ≤ q := eventually_ge_atTop _
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((hdim.eventually_ge_atTop (max D₀ 2)).and hevent)
  refine ⟨q₀, ?_⟩
  intro q hq D s d hD hinit hd hs
  obtain ⟨hDlarge, hqlarge⟩ := hq₀ q hq
  have hDlarge := hDlarge.trans hD
  have hDtwo := (le_max_right D₀ 2).trans hDlarge
  have hqpos := (Real.exp_pos (1 : ℝ)).trans_le hqlarge
  have hx : 1 ≤ Real.log q := by rwa [← Real.exp_le_exp, Real.exp_log hqpos]
  have hxpos : 0 < Real.log q := zero_lt_one.trans_le hx
  have hq1 : 1 ≤ q := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hqlarge
  have hlogInit : Real.log ((s 0 + 1 : ℕ) : ℝ) ≤ (a + 1) * Real.log q := by
    have hplus : ((s 0 + 1 : ℕ) : ℝ) ≤ 2 * q ^ a := by
      push_cast
      linarith [Real.one_le_rpow hq1 ha]
    have hh := Real.log_le_log (by positivity : 0 < ((s 0 + 1 : ℕ) : ℝ)) hplus
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hqpos _).ne',
      Real.log_rpow hqpos] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hDpow : A ^ J * Real.log q ≤ (D : ℝ) ^ J := by
    calc
      _ ≤ A ^ J * (Real.log q) ^ (δ * J) :=
        mul_le_mul_of_nonneg_left
          (by simpa using Real.rpow_le_rpow_of_exponent_le hx hJ) (by positivity)
      _ = (A * (Real.log q) ^ δ) ^ J := by
        rw [mul_pow, Real.rpow_mul hxpos.le, Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hD _
  have hlast : Real.log ((s 0 + 1 : ℕ) : ℝ) / (D : ℝ) ^ J ≤ L := by
    apply (div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < D) J)).2
    refine hlogInit.trans ?_
    have hL : 0 ≤ L := by dsimp [L]; positivity
    calc
      _ = L * (A ^ J * Real.log q) := by
        dsimp [L]
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hA.ne')]
      _ ≤ _ := mul_le_mul_of_nonneg_left hDpow hL
  have hlog := log_succ_lowerDegree_le_of_powerRecurrence (J := J) (M := M)
    (by exact_mod_cast hDtwo) s d (fun i hi => hd i (by omega)) (fun i hi => hs i hi.le) J le_rfl
  have hpoly : ((s J + 1 : ℕ) : ℝ) ≤ C * (D : ℝ) ^ 2 := by
    have hKD : 0 < K * (D : ℝ) := mul_pos (by positivity) (by linarith)
    calc
      _ = Real.exp (Real.log ((s J + 1 : ℕ) : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * Real.log (K * D) + L) :=
        Real.exp_le_exp.mpr (hlog.trans (add_le_add le_rfl hlast))
      _ = _ := by
        rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_log hKD]
        dsimp [C]
        ring
  obtain ⟨hbase, hstop⟩ := hbudget D (s J) (d J) (d (J + 1))
    ((le_max_left D₀ 2).trans hDlarge) hpoly (hd J (by omega)) (hd (J + 1) le_rfl)
  exact ⟨hbase, (hs J le_rfl).symm ▸ hstop⟩

end

end PCP.DFKRS
