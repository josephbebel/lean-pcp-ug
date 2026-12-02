import PCP.DFKRS.MainTheorem

/-!
# Uniform degree gaps for composition-recursion

DFKRS §4.7 bounds the cumulative loss of degree separation across the power-substitution
rounds. Here the field-size cutoff is chosen before the field, the dimension and both
degree sequences. The argument uses the exact integer digit height of Proposition 4.19.
-/

namespace PCP.DFKRS

open Filter _root_.Finset GapQSBaseline
open scoped BigOperators

noncomputable section

/-- With a growing polylogarithmic dimension budget and bounded active dimension, one
power-substitution step takes a polynomial lower-degree bound down to any prescribed
positive exponent. The cutoff is uniform in the input degree and dimension. -/
theorem exists_powerSubstitutionStepCutoff {A B δ α ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ) (hα : 0 ≤ α) (hε : 0 < ε) (M : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q ∧
      ∀ D d s : ℕ, A * (Real.log q) ^ δ ≤ (D : ℝ) →
        (D : ℝ) ≤ B * (Real.log q) ^ δ → d ≤ M →
        ((s + 1 : ℕ) : ℝ) ≤ q ^ α →
        (((d * paperCRSection47PowerDigitHeight s D *
          (paperCRSection47PowerBaseForDim s D - 1) + 1 : ℕ) : ℝ)) ≤ q ^ ε := by
  let C : ℝ := 3 * ((M : ℝ) * B + 1)
  have hC : 0 < C := by positivity
  have hhalf : 0 < ε / 2 := by positivity
  have hdim : Tendsto (fun q : ℝ => A * (Real.log q) ^ δ) atTop atTop :=
    ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).const_mul_atTop hA
  have hlarge := hdim.eventually_ge_atTop (α / (ε / 2) + 1)
  have hpoly := (isLittleO_log_rpow_rpow_atTop δ hhalf).def (inv_pos.mpr hC)
  have hevent : ∀ᶠ q : ℝ in atTop, Real.exp 1 ≤ q := eventually_ge_atTop _
  refine eventually_atTop.1 ?_
  filter_upwards [hlarge, hpoly, hevent] with q hlarge hpoly hq
  have hlog : 1 ≤ Real.log q := by
    rwa [← Real.exp_le_exp, Real.exp_log (Real.exp_pos 1 |>.trans_le hq)]
  have hq1 : 1 ≤ q := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hq
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hlogpow : 1 ≤ (Real.log q) ^ δ := Real.one_le_rpow hlog hδ.le
  have hqpow : 0 ≤ q ^ (ε / 2) := Real.rpow_nonneg hqpos.le _
  have hprefactor : C * (Real.log q) ^ δ ≤ q ^ (ε / 2) := by
    have hh : (Real.log q) ^ δ ≤ C⁻¹ * q ^ (ε / 2) := by
      simpa only [Real.norm_of_nonneg (zero_le_one.trans hlogpow),
        Real.norm_of_nonneg hqpow] using hpoly
    have := mul_le_mul_of_nonneg_left hh hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
  refine ⟨hq1, ?_⟩
  intro D d s hDlo hDhi hd hs
  have hratio : 0 ≤ α / (ε / 2) := div_nonneg hα hhalf.le
  have hDlarge : α / (ε / 2) + 1 ≤ (D : ℝ) := hlarge.trans hDlo
  have hDpos : 0 < (D : ℝ) := by linarith
  have hD : 0 < D := by exact_mod_cast hDpos
  have hexponent : α * (D : ℝ)⁻¹ ≤ ε / 2 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hDpos).2
    have hh := (div_le_iff₀ hhalf).1 (show α / (ε / 2) ≤ (D : ℝ) by linarith)
    linarith
  have hroot : (Real.log q * α) * (D : ℝ)⁻¹ ≤ Real.log q * (ε / 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hexponent (zero_le_one.trans hlog)
  have hfirst := paperCRSection47PowerDigitHeight_successor_le_dim_successor (d := d) (s := s) hD
  have hcoarse := paperCRSection47_successorLowerDeg_succ_cast_le_exp_envelope
    (s := s) (d := d) (t := D) (E := Real.log q * α) (B := (M : ℝ))
    (by positivity) (by exact_mod_cast hd)
    (by rwa [← Real.rpow_def_of_pos hqpos])
    (by positivity)
  calc
    _ ≤ (((d * D * (paperCRSection47PowerBase s D - 1) + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.add_le_add_right hfirst 1
    _ ≤ ((M : ℝ) * D + 1) * Real.exp ((Real.log q * α) * (D : ℝ)⁻¹ + Real.log 3) := hcoarse
    _ ≤ ((M : ℝ) * D + 1) * (q ^ (ε / 2) * 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos hqpos]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hroot) (by norm_num)
    _ = (3 * ((M : ℝ) * D + 1)) * q ^ (ε / 2) := by ring
    _ ≤ q ^ (ε / 2) * q ^ (ε / 2) := by
      apply mul_le_mul_of_nonneg_right _ hqpow
      apply le_trans _ hprefactor
      have hh := mul_le_mul_of_nonneg_left hDhi (show (0 : ℝ) ≤ M by positivity)
      dsimp [C]
      nlinarith
    _ = q ^ ε := by rw [← Real.rpow_add hqpos]; congr 1; ring

/-- A single cutoff guarantees all Proposition 4.19 degree gaps for a fixed number of
power-substitution rounds. The hypotheses bound only the initial degrees, the dimension
budget, and the active dimensions. They keep the exact integer recurrences. -/
theorem exists_uniformPowerSubstitutionGaps {A B δ a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a < b) (M N : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → ∀ D : ℕ, ∀ s r d : ℕ → ℕ,
      A * (Real.log q) ^ δ ≤ (D : ℝ) → (D : ℝ) ≤ B * (Real.log q) ^ δ →
      (s 0 : ℝ) ≤ q ^ a → q ^ b ≤ (r 0 : ℝ) →
      (∀ i < N, d i ≤ M) →
      (∀ i < N, s (i + 1) = d i * paperCRSection47PowerDigitHeight (s i) D *
        (paperCRSection47PowerBaseForDim (s i) D - 1)) →
      (∀ i < N, r (i + 1) = r i / paperCRSection47PowerBaseForDim (s i) D ^
        (paperCRSection47PowerDigitHeight (s i) D - 1)) →
      ∀ i < N, s (i + 1) ≤ r (i + 1) := by
  let α := (a + b) / 2
  let ε := min α ((b - α) / (N + 1 : ℝ))
  have hα : 0 < α := by dsimp [α]; linarith
  have haα : a < α := by dsimp [α]; linarith
  have hαb : α < b := by dsimp [α]; linarith
  have hN : 0 < (N + 1 : ℝ) := by positivity
  have hε : 0 < ε := lt_min hα (div_pos (sub_pos.mpr hαb) hN)
  have hεα : ε ≤ α := min_le_left _ _
  have hεN : ε * (N + 1 : ℝ) ≤ b - α :=
    (le_div_iff₀ hN).1 (min_le_right _ _)
  obtain ⟨qStep, hqStep⟩ := exists_powerSubstitutionStepCutoff hA hB hδ hα.le hε M
  obtain ⟨qInitial, hqInitial⟩ := exists_const_mul_rpow_le_rpow_threshold (B := 2) haα
  refine ⟨max qStep qInitial, ?_⟩
  intro q hq D s r d hDlo hDhi hs hr hd hsucc hrSucc
  obtain ⟨hq1, hstep⟩ := hqStep q ((le_max_left _ _).trans hq)
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have hsInit : ((s 0 + 1 : ℕ) : ℝ) ≤ q ^ α := by
    have hone : 1 ≤ q ^ a := Real.one_le_rpow hq1 ha
    have hinit := hqInitial q ((le_max_right _ _).trans hq) hq1
    push_cast
    linarith
  have hnext : ∀ i < N, ((s (i + 1) + 1 : ℕ) : ℝ) ≤ q ^ ε := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [hsucc 0 hi]
      exact hstep D (d 0) (s 0) hDlo hDhi (hd 0 hi) hsInit
    | succ i ih =>
      intro hi
      rw [hsucc (i + 1) hi]
      exact hstep D (d (i + 1)) (s (i + 1)) hDlo hDhi (hd (i + 1) hi)
        ((ih (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hq1 hεα))
  have hprod : ∀ i ≤ N, ((∏ j ∈ range (i + 1), (s j + 1) : ℕ) : ℝ) ≤
      q ^ (α + ε * i) := by
    intro i
    induction i with
    | zero => simpa using hsInit
    | succ i ih =>
      intro hi
      rw [prod_range_succ, Nat.cast_mul]
      calc
        _ ≤ q ^ (α + ε * i) * q ^ ε :=
          mul_le_mul (ih (by omega)) (hnext i (by omega)) (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hqpos]; push_cast; congr 1; ring
  let denom : ℕ → ℕ := fun j => paperCRSection47PowerBaseForDim (s j) D ^
    (paperCRSection47PowerDigitHeight (s j) D - 1)
  intro i hi
  have hiExp : α + ε * i + ε ≤ b := by
    have hcast : (i : ℝ) ≤ N := by exact_mod_cast hi.le
    nlinarith [mul_le_mul_of_nonneg_left hcast hε.le]
  have hcost : ((s (i + 1) * (∏ j ∈ range (i + 1), (s j + 1)) : ℕ) : ℝ) ≤
      (r 0 : ℝ) := by
    rw [Nat.cast_mul]
    have hsNext : (s (i + 1) : ℝ) ≤ q ^ ε := by
      exact le_trans (by push_cast; linarith : (s (i + 1) : ℝ) ≤
        ((s (i + 1) + 1 : ℕ) : ℝ)) (hnext i hi)
    calc
      _ ≤ q ^ ε * q ^ (α + ε * i) :=
        mul_le_mul hsNext (hprod i hi.le) (by positivity) (by positivity)
      _ ≤ q ^ b := by
        rw [← Real.rpow_add hqpos]
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ ≤ _ := hr
  have hprefix := paperCRSection47_cumulative_powerDigit_loss_le_lower_product_of_recurrence
    (denom := denom) (hsucc i hi) (fun _ _ => rfl)
  have hbound := paperCRSection47Gap_of_cumulative_powerDigitHeight_loss_le_initial
    (N := N) (i := i) (d := d i) (s := s i) (Ddim := D) (upper := r) (denom := denom)
    rfl hrSucc
    (fun j _ => pow_pos (lt_of_lt_of_le (by decide) (paperCRSection47PowerBaseForDim_ge_two (s j) D)) _)
    hi (hprefix.trans (by exact_mod_cast hcost))
  simpa only [hsucc i hi, hrSucc i hi] using hbound

end

end PCP.DFKRS
