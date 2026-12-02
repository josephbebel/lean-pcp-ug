import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Probability.FDist.TotalVariation.DataProcessing
import Probability.FDist.Iid
import Probability.FDist.Conditioning

/-!
# Finite relative entropy and product conditioning

Relative entropy is a real-valued finite sum over `FDist`, using base-two logarithms and
zero contribution from zero source mass. The nonnegativity, chain-rule, and data-processing
estimates assume absolute continuity where needed; the definition does not use an infinite
value for unsupported source mass.

The product chain rule, conditioning identity, and Pinsker estimate yield
`conditioned_product_tv_sum_bound`: conditioning an iid sample on an event `E` of positive
probability changes its coordinate marginals by total variation summing to at most
`√(n log₂ (1 / Pr[E]))`. This is the finite estimate used for coordinate selection in the
parallel-repetition arguments of Holenstein and Rao.
-/

namespace Probability

open scoped BigOperators

noncomputable section

/-- Base-two exponential. -/
def pow2 (x : ℝ) : ℝ :=
  (2 : ℝ) ^ x

theorem pow2_pos (x : ℝ) : 0 < pow2 x := by
  unfold pow2
  exact Real.rpow_pos_of_pos (by norm_num) x

@[simp]
theorem pow2_zero : pow2 0 = 1 := by
  unfold pow2
  simp

@[simp]
theorem pow2_one : pow2 1 = 2 := by
  unfold pow2
  simp

theorem pow2_nonneg (x : ℝ) : 0 ≤ pow2 x :=
  le_of_lt (pow2_pos x)

theorem pow2_le_pow2 {x y : ℝ} (hxy : x ≤ y) :
    pow2 x ≤ pow2 y := by
  unfold pow2
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hxy

theorem pow2_le_one_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    pow2 x ≤ 1 := by
  simpa using pow2_le_pow2 hx

theorem one_le_pow2_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ pow2 x := by
  simpa using pow2_le_pow2 hx

@[simp]
theorem log2_pow2 (x : ℝ) :
    log2 (pow2 x) = x := by
  unfold log2 pow2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [ne_of_gt (Real.log_pos one_lt_two)]

@[simp]
theorem log2_one : log2 1 = 0 := by
  unfold log2
  simp

theorem log2_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ log2 x := by
  unfold log2
  exact div_nonneg (Real.log_nonneg hx) (le_of_lt (Real.log_pos one_lt_two))

theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (le_of_lt (Real.log_pos one_lt_two))

@[simp]
theorem log2_inv (x : ℝ) :
    log2 x⁻¹ = -log2 x := by
  unfold log2
  rw [Real.log_inv]
  ring

theorem log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx hy]
  ring

theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx hy]
  ring

/-- If an event has probability at least `2^{-a}`, then its logarithmic conditioning cost is at
most `a`. -/
theorem log2_inv_le_of_pow2_neg_le {a p : ℝ}
    (hp : 0 < p) (hle : pow2 (-a) ≤ p) :
    log2 p⁻¹ ≤ a := by
  have hpow_pos : 0 < pow2 (-a) := pow2_pos (-a)
  have hinv : p⁻¹ ≤ (pow2 (-a))⁻¹ :=
    (inv_le_inv₀ hp hpow_pos).mpr hle
  calc
    log2 p⁻¹ ≤ log2 (pow2 (-a))⁻¹ :=
      log2_le_log2 (inv_pos.mpr hp) hinv
    _ = a := by
      simp

theorem one_sub_sq_le_log2_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - x) ^ 2 ≤ log2 x⁻¹ := by
  have hone_sub_nonneg : 0 ≤ 1 - x := by linarith
  have hsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hlog_lower : 1 - x ≤ Real.log x⁻¹ := by
    have h := Real.one_sub_inv_le_log_of_pos hinv_pos
    simpa using h
  have hlog_nonneg : 0 ≤ Real.log x⁻¹ := le_trans hone_sub_nonneg hlog_lower
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    nlinarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hlog2_le_one : Real.log 2 ≤ 1 := le_of_lt hlog2_lt_one
  have hmul : Real.log x⁻¹ * Real.log 2 ≤ Real.log x⁻¹ * 1 := by
    exact mul_le_mul_of_nonneg_left hlog2_le_one hlog_nonneg
  have hlog2_ge_log : Real.log x⁻¹ ≤ log2 x⁻¹ := by
    unfold log2
    rw [le_div_iff₀ hlog2_pos]
    simpa using hmul
  exact le_trans hsq (le_trans hlog_lower hlog2_ge_log)

theorem log_one_add_le_half_mul {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (x + 2) / (2 * (x + 1)) := by
  have hy_nonneg : 0 ≤ x / (x + 2) := by positivity
  have hy_lt_one : x / (x + 2) < 1 := by
    rw [div_lt_one]
    · linarith
    · linarith
  have h := Real.log_div_le_sum_range_add hy_nonneg hy_lt_one 1
  have hlog : Real.log ((1 + x / (x + 2)) / (1 - x / (x + 2))) = Real.log (1 + x) := by
    congr 1
    field_simp
    ring
  calc
    Real.log (1 + x) =
        2 * (1 / 2 * Real.log ((1 + x / (x + 2)) / (1 - x / (x + 2)))) := by
          rw [hlog]
          ring
    _ ≤ 2 * ((∑ i ∈ Finset.range 1, (x / (x + 2)) ^ (2 * i + 1) /
          (2 * i + 1)) +
        (x / (x + 2)) ^ (2 * 1 + 1) / (1 - (x / (x + 2)) ^ 2)) := by
          nlinarith
    _ = x * (x + 2) / (2 * (x + 1)) := by
          have hx2 : x + 2 ≠ 0 := by positivity
          have hx1 : x + 1 ≠ 0 := by positivity
          have hden_rewrite :
              1 - (x / (x + 2)) ^ 2 = ((x + 2) ^ 2 - x ^ 2) / (x + 2) ^ 2 := by
            field_simp [hx2]
          norm_num [Finset.sum_range_succ]
          rw [hden_rewrite]
          rw [show (x + 2) ^ 2 - x ^ 2 = 4 * (x + 1) by ring]
          field_simp [hx2, hx1]
          ring

theorem bernoulli_kl_nat_sq_le_of_lt {P Q R S : ℝ}
    (hPpos : 0 < P) (hQpos : 0 < Q) (hRpos : 0 < R)
    (hqp : Q < P)
    (hp_mass : P + R = 1) (hq_mass : Q + S = 1) :
    (P - Q) ^ 2 ≤ P * Real.log (P / Q) + R * Real.log (R / S) := by
  let d : ℝ := P - Q
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hPQpos : 0 < P + Q := by linarith
  have hS_eq : S = R + d := by dsimp [d]; linarith
  have hratioP : P / Q = 1 + d / Q := by
    dsimp [d]
    field_simp [hQpos.ne']
    ring
  have hlowlogP : 2 * (d / Q) / (d / Q + 2) ≤ Real.log (P / Q) := by
    rw [hratioP]
    exact Real.le_log_one_add_of_nonneg (by positivity)
  have hlowP : 2 * P * d / (P + Q) ≤ P * Real.log (P / Q) := by
    have hmul := mul_le_mul_of_nonneg_left hlowlogP hPpos.le
    have hleft :
        2 * P * d / (P + Q) = P * (2 * (d / Q) / (d / Q + 2)) := by
      field_simp [hQpos.ne', hPQpos.ne']
      ring
    rw [hleft]
    exact hmul
  have hratioR : R / S = (1 + d / R)⁻¹ := by
    rw [hS_eq]
    field_simp [hRpos.ne']
  have hlogR : Real.log (R / S) = -Real.log (1 + d / R) := by
    rw [hratioR, Real.log_inv]
  have hupperlogR : Real.log (1 + d / R) ≤
      (d / R) * (d / R + 2) / (2 * (d / R + 1)) := by
    exact log_one_add_le_half_mul (by positivity)
  have hupperR : R * Real.log (1 + d / R) ≤ d * (S + R) / (2 * S) := by
    have hmul := mul_le_mul_of_nonneg_left hupperlogR hRpos.le
    have hright :
        R * (d / R * (d / R + 2) / (2 * (d / R + 1))) =
          d * (S + R) / (2 * S) := by
      rw [hS_eq]
      field_simp [hRpos.ne']
      ring
    rw [← hright]
    exact hmul
  have hlowR : -(d * (S + R) / (2 * S)) ≤ R * Real.log (R / S) := by
    rw [hlogR]
    nlinarith
  have halg : d ^ 2 ≤ 2 * P * d / (P + Q) - d * (S + R) / (2 * S) := by
    have hS_mass : S = 1 - Q := by linarith
    have hR_mass : R = 1 - P := by linarith
    have hQ_lt_one : Q < 1 := by linarith
    have hOneQpos : 0 < 1 - Q := by linarith
    have hApos : 0 < 2 * P * Q - P + 2 * Q ^ 2 - 3 * Q + 2 := by
      by_cases hQhalf : Q ≤ 1 / 2
      · nlinarith [sq_nonneg (Q - 1 / 4)]
      · have hQhalf_ge : 1 / 2 < Q := lt_of_not_ge hQhalf
        nlinarith [sq_nonneg (Q - 1 / 2)]
    dsimp [d]
    rw [hS_mass, hR_mass]
    field_simp [hPQpos.ne', hOneQpos.ne']
    have hdiff :
        (P * 2 ^ 2 * (1 - Q) - (P + Q) * (1 - Q + (1 - P))) -
            (P - Q) * 2 * (P + Q) * (1 - Q) =
          (P - Q) * (2 * P * Q - P + 2 * Q ^ 2 - 3 * Q + 2) := by
      ring
    have hnonneg : 0 ≤
        (P * 2 ^ 2 * (1 - Q) - (P + Q) * (1 - Q + (1 - P))) -
            (P - Q) * 2 * (P + Q) * (1 - Q) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hqp.le) hApos.le
    have hnonneg_mul : 0 ≤ (P - Q) *
        ((P * 2 ^ 2 * (1 - Q) - (P + Q) * (1 - Q + (1 - P))) -
            (P - Q) * 2 * (P + Q) * (1 - Q)) := by
      exact mul_nonneg (sub_nonneg.mpr hqp.le) hnonneg
    nlinarith
  nlinarith

namespace FDist

variable {α : Type*} [Fintype α]

/-- One summand of finite relative entropy, with the usual convention that zero source mass
contributes zero. -/
def relEntTerm (p q : NNReal) : ℝ :=
  if p = 0 then 0 else (p : ℝ) * log2 ((p : ℝ) / (q : ℝ))

@[simp]
theorem relEntTerm_zero_left (q : NNReal) :
    relEntTerm 0 q = 0 := by
  simp [relEntTerm]

@[simp]
theorem relEntTerm_self (p : NNReal) :
    relEntTerm p p = 0 := by
  unfold relEntTerm
  by_cases hp : p = 0
  · simp [hp]
  · simp [hp]

theorem relEntTerm_div_div_gap
    (p q P Q : NNReal) (hp : p ≠ 0) (hq : q ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P : ℝ) * relEntTerm (p / P) (q / Q) =
      relEntTerm p q - (p : ℝ) * log2 ((P : ℝ) / (Q : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
  have hp_div : p / P ≠ 0 := by
    exact div_ne_zero hp hP
  have hratio : (((p / P : NNReal) : ℝ) / ((q / Q : NNReal) : ℝ)) =
      ((p : ℝ) / (q : ℝ)) / ((P : ℝ) / (Q : ℝ)) := by
    simp [NNReal.coe_div]
    field_simp [hpR, hqR, hPR, hQR]
  have hmul : (P : ℝ) * ((p / P : NNReal) : ℝ) = (p : ℝ) := by
    simp [NNReal.coe_div]
    field_simp [hPR]
  unfold relEntTerm
  rw [ite_eq_right hp_div, ite_eq_right hp]
  rw [hratio]
  rw [log2_div]
  · rw [← hmul]
    ring
  · exact div_ne_zero hpR hqR
  · exact div_ne_zero hPR hQR

/-- Base-two relative entropy (Kullback–Leibler divergence) `∑ₐ μ(a) log₂ (μ(a) / ν(a))`, with
terms of zero `μ`-mass omitted. -/
def relEnt (μ ν : FDist α) : ℝ :=
  ∑ a, relEntTerm (μ.p a) (ν.p a)

/-- The two-point distribution with true mass `p` and false mass `r`. -/
def boolPair (p r : NNReal) (hmass : p + r = 1) : FDist Bool where
  p := fun b => if b then p else r
  mass_one := by
    simpa [Fintype.univ_bool, add_comm] using hmass

@[simp]
theorem boolPair_true (p r : NNReal) (hmass : p + r = 1) :
    (boolPair p r hmass).p true = p := by
  simp [boolPair]

@[simp]
theorem boolPair_false (p r : NNReal) (hmass : p + r = 1) :
    (boolPair p r hmass).p false = r := by
  simp [boolPair]

@[simp]
theorem relEnt_self (μ : FDist α) :
    relEnt μ μ = 0 := by
  unfold relEnt
  simp

/-- On `Bool`, finite relative entropy is the sum of the two pointwise KL terms. -/
theorem relEnt_bool_eq (μ ν : FDist Bool) :
    relEnt μ ν =
      relEntTerm (μ.p true) (ν.p true) + relEntTerm (μ.p false) (ν.p false) := by
  unfold relEnt
  simp [Fintype.univ_bool, add_comm]

/-- One-point Gibbs inequality for base-two KL summands, under absolute continuity. -/
theorem relEntTerm_ge_sub_div_log_two
    (p q : NNReal) (hac : p ≠ 0 → q ≠ 0) :
    ((p : ℝ) - (q : ℝ)) / Real.log 2 ≤ relEntTerm p q := by
  by_cases hp : p = 0
  · subst p
    simp [relEntTerm]
    have hnum : -(q : ℝ) ≤ 0 := by
      linarith [NNReal.coe_nonneg q]
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt (Real.log_pos one_lt_two))
  · have hq : q ≠ 0 := hac hp
    have hp_pos_nn : 0 < p := lt_of_le_of_ne bot_le (Ne.symm hp)
    have hq_pos_nn : 0 < q := lt_of_le_of_ne bot_le (Ne.symm hq)
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_pos_nn
    have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos_nn
    have hratio_pos : 0 < (p : ℝ) / (q : ℝ) := div_pos hp_pos hq_pos
    have hlog_lower :
        1 - ((p : ℝ) / (q : ℝ))⁻¹ ≤ Real.log ((p : ℝ) / (q : ℝ)) :=
      Real.one_sub_inv_le_log_of_pos hratio_pos
    have hmul : (p : ℝ) * (1 - ((p : ℝ) / (q : ℝ))⁻¹) ≤
        (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hlog_lower (le_of_lt hp_pos)
    have hleft :
        (p : ℝ) * (1 - ((p : ℝ) / (q : ℝ))⁻¹) = (p : ℝ) - (q : ℝ) := by
      field_simp [hp_pos.ne', hq_pos.ne']
    unfold relEntTerm log2
    rw [ite_eq_right hp]
    rw [← hleft]
    calc
      ((p : ℝ) * (1 - ((p : ℝ) / (q : ℝ))⁻¹)) / Real.log 2
          ≤ ((p : ℝ) * Real.log ((p : ℝ) / (q : ℝ))) / Real.log 2 := by
            exact div_le_div_of_nonneg_right hmul
              (le_of_lt (Real.log_pos one_lt_two))
      _ = (p : ℝ) * (Real.log ((p : ℝ) / (q : ℝ)) / Real.log 2) := by
            ring

/-- Finite Gibbs inequality: KL divergence is nonnegative under absolute continuity. -/
theorem relEnt_nonneg
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0) :
    0 ≤ relEnt μ ν := by
  have hpoint : ∀ a : α,
      ((μ.p a : ℝ) - (ν.p a : ℝ)) / Real.log 2 ≤
        relEntTerm (μ.p a) (ν.p a) := by
    intro a
    exact relEntTerm_ge_sub_div_log_two (μ.p a) (ν.p a) (hac a)
  have hsum :
      (∑ a, ((μ.p a : ℝ) - (ν.p a : ℝ)) / Real.log 2) ≤
        ∑ a, relEntTerm (μ.p a) (ν.p a) := by
    exact Finset.sum_le_sum (by
      intro a _ha
      exact hpoint a)
  have hleft : (∑ a, ((μ.p a : ℝ) - (ν.p a : ℝ)) / Real.log 2) = 0 := by
    rw [← Finset.sum_div]
    rw [Finset.sum_sub_distrib]
    have hμ : (∑ a, (μ.p a : ℝ)) = 1 := by exact_mod_cast μ.mass_one
    have hν : (∑ a, (ν.p a : ℝ)) = 1 := by exact_mod_cast ν.mass_one
    rw [hμ, hν]
    norm_num
  unfold relEnt
  linarith

theorem prod_marginals_ac
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) :
    ∀ z, ν.p z ≠ 0 → ((ν.map Prod.fst).prod (ν.map Prod.snd)).p z ≠ 0 := by
  classical
  intro z hz hprod
  rw [FDist.prod_apply] at hprod
  have hzero : (ν.map Prod.fst).p z.1 = 0 ∨ (ν.map Prod.snd).p z.2 = 0 := by
    exact mul_eq_zero.mp hprod
  rcases hzero with hfst | hsnd
  · rw [FDist.map_apply] at hfst
    unfold probNNReal at hfst
    have hterm := Finset.sum_eq_zero_iff.mp hfst z (Finset.mem_univ z)
    simp at hterm
    exact hz hterm
  · rw [FDist.map_apply] at hsnd
    unfold probNNReal at hsnd
    have hterm := Finset.sum_eq_zero_iff.mp hsnd z (Finset.mem_univ z)
    simp at hterm
    exact hz hterm

theorem relEnt_prod_marginals_nonneg
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) :
    0 ≤ relEnt ν ((ν.map Prod.fst).prod (ν.map Prod.snd)) := by
  exact relEnt_nonneg _ _ (prod_marginals_ac ν)

theorem relEnt_map_fst_eq_sum
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) (μ : FDist α) :
    relEnt (ν.map Prod.fst) μ =
      ∑ z : α × β,
        (ν.p z : ℝ) * log2 (((ν.map Prod.fst).p z.1 : ℝ) / (μ.p z.1 : ℝ)) := by
  classical
  have hfiber : ∀ a : α, ((ν.map Prod.fst).p a : ℝ) = ∑ b : β, (ν.p (a, b) : ℝ) := by
    intro a
    rw [FDist.map_apply]
    unfold probNNReal
    rw [NNReal.coe_sum]
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : α, ∑ y : β, ↑(if (x, y).1 = a then ν.p (x, y) else 0 : NNReal)) =
          ∑ x : α, if x = a then ∑ y : β, (ν.p (x, y) : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            by_cases hx : x = a
            · simp [hx]
            · simp [hx]
      _ = ∑ y : β, (ν.p (a, y) : ℝ) := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro x _hx hx
              simp [hx]
            · intro ha
              simp at ha
  unfold relEnt
  calc
    (∑ a : α, relEntTerm ((ν.map Prod.fst).p a) (μ.p a)) =
        ∑ a : α, ((ν.map Prod.fst).p a : ℝ) *
          log2 (((ν.map Prod.fst).p a : ℝ) / (μ.p a : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          by_cases h : (ν.map Prod.fst).p a = 0
          · simp only [relEntTerm, h, ↓reduceIte]
            simp
          · simp only [relEntTerm, h, ↓reduceIte]
    _ = ∑ a : α, (∑ b : β, (ν.p (a, b) : ℝ)) *
          log2 (((ν.map Prod.fst).p a : ℝ) / (μ.p a : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [hfiber]
    _ = ∑ a : α, ∑ b : β, (ν.p (a, b) : ℝ) *
          log2 (((ν.map Prod.fst).p a : ℝ) / (μ.p a : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.sum_mul]
    _ = ∑ z : α × β,
        (ν.p z : ℝ) * log2 (((ν.map Prod.fst).p z.1 : ℝ) / (μ.p z.1 : ℝ)) := by
          rw [Fintype.sum_prod_type]

theorem relEnt_map_snd_eq_sum
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) (κ : FDist β) :
    relEnt (ν.map Prod.snd) κ =
      ∑ z : α × β,
        (ν.p z : ℝ) * log2 (((ν.map Prod.snd).p z.2 : ℝ) / (κ.p z.2 : ℝ)) := by
  classical
  have hfiber : ∀ b : β, ((ν.map Prod.snd).p b : ℝ) = ∑ a : α, (ν.p (a, b) : ℝ) := by
    intro b
    rw [FDist.map_apply]
    unfold probNNReal
    rw [NNReal.coe_sum]
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : α, ∑ y : β, ↑(if (x, y).2 = b then ν.p (x, y) else 0 : NNReal)) =
          ∑ y : β, if y = b then ∑ x : α, (ν.p (x, y) : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro y _hy
            by_cases hy : y = b
            · simp [hy]
            · simp [hy]
      _ = ∑ x : α, (ν.p (x, b) : ℝ) := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro y _hy hy
              simp [hy]
            · intro hb
              simp at hb
  unfold relEnt
  calc
    (∑ b : β, relEntTerm ((ν.map Prod.snd).p b) (κ.p b)) =
        ∑ b : β, ((ν.map Prod.snd).p b : ℝ) *
          log2 (((ν.map Prod.snd).p b : ℝ) / (κ.p b : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          by_cases h : (ν.map Prod.snd).p b = 0
          · simp only [relEntTerm, h, ↓reduceIte]
            simp
          · simp only [relEntTerm, h, ↓reduceIte]
    _ = ∑ b : β, (∑ a : α, (ν.p (a, b) : ℝ)) *
          log2 (((ν.map Prod.snd).p b : ℝ) / (κ.p b : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [hfiber]
    _ = ∑ b : β, ∑ a : α, (ν.p (a, b) : ℝ) *
          log2 (((ν.map Prod.snd).p b : ℝ) / (κ.p b : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [Finset.sum_mul]
    _ = ∑ z : α × β,
        (ν.p z : ℝ) * log2 (((ν.map Prod.snd).p z.2 : ℝ) / (κ.p z.2 : ℝ)) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]

theorem relEnt_prod_eq_sum
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) (μ : FDist α) (κ : FDist β) :
    relEnt ν (μ.prod κ) =
      ∑ z : α × β,
        (ν.p z : ℝ) * log2 ((ν.p z : ℝ) / ((μ.p z.1 : ℝ) * (κ.p z.2 : ℝ))) := by
  classical
  unfold relEnt
  refine Finset.sum_congr rfl ?_
  intro z _hz
  by_cases hν : ν.p z = 0
  · simp [relEntTerm, hν]
  · unfold relEntTerm
    rw [ite_eq_right hν]
    rw [FDist.prod_apply]
    simp

theorem relEnt_prod_chain_rule
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) (μ : FDist α) (κ : FDist β)
    (hac : ∀ z, ν.p z ≠ 0 → (μ.prod κ).p z ≠ 0) :
    relEnt ν (μ.prod κ) =
      relEnt ν ((ν.map Prod.fst).prod (ν.map Prod.snd)) +
        relEnt (ν.map Prod.fst) μ + relEnt (ν.map Prod.snd) κ := by
  classical
  rw [relEnt_prod_eq_sum ν μ κ]
  rw [relEnt_prod_eq_sum ν (ν.map Prod.fst) (ν.map Prod.snd)]
  rw [relEnt_map_fst_eq_sum ν μ]
  rw [relEnt_map_snd_eq_sum ν κ]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro z _hz
  by_cases hν : ν.p z = 0
  · simp [hν]
  · have hbase := hac z hν
    rw [FDist.prod_apply] at hbase
    have hμκ := mul_ne_zero_iff.mp hbase
    have hμ : μ.p z.1 ≠ 0 := hμκ.1
    have hκ : κ.p z.2 ≠ 0 := hμκ.2
    have hmarg := prod_marginals_ac ν z hν
    rw [FDist.prod_apply] at hmarg
    have hmarg' := mul_ne_zero_iff.mp hmarg
    have hfst : (ν.map Prod.fst).p z.1 ≠ 0 := hmarg'.1
    have hsnd : (ν.map Prod.snd).p z.2 ≠ 0 := hmarg'.2
    have hνR : (ν.p z : ℝ) ≠ 0 := by exact_mod_cast hν
    have hμR : (μ.p z.1 : ℝ) ≠ 0 := by exact_mod_cast hμ
    have hκR : (κ.p z.2 : ℝ) ≠ 0 := by exact_mod_cast hκ
    have hfstR : ((ν.map Prod.fst).p z.1 : ℝ) ≠ 0 := by exact_mod_cast hfst
    have hsndR : ((ν.map Prod.snd).p z.2 : ℝ) ≠ 0 := by exact_mod_cast hsnd
    have hlog :
        log2 ((ν.p z : ℝ) / ((μ.p z.1 : ℝ) * (κ.p z.2 : ℝ))) =
          log2 ((ν.p z : ℝ) /
            (((ν.map Prod.fst).p z.1 : ℝ) * ((ν.map Prod.snd).p z.2 : ℝ))) +
            log2 (((ν.map Prod.fst).p z.1 : ℝ) / (μ.p z.1 : ℝ)) +
            log2 (((ν.map Prod.snd).p z.2 : ℝ) / (κ.p z.2 : ℝ)) := by
      unfold log2
      rw [Real.log_div hνR (mul_ne_zero hμR hκR)]
      rw [Real.log_div hνR (mul_ne_zero hfstR hsndR)]
      rw [Real.log_div hfstR hμR]
      rw [Real.log_div hsndR hκR]
      rw [Real.log_mul hμR hκR, Real.log_mul hfstR hsndR]
      ring
    rw [hlog]
    ring

theorem relEnt_prod_marginals_sum_le
    {β : Type*} [Fintype β]
    (ν : FDist (α × β)) (μ : FDist α) (κ : FDist β)
    (hac : ∀ z, ν.p z ≠ 0 → (μ.prod κ).p z ≠ 0) :
    relEnt (ν.map Prod.fst) μ + relEnt (ν.map Prod.snd) κ ≤
      relEnt ν (μ.prod κ) := by
  have hchain := relEnt_prod_chain_rule ν μ κ hac
  have hmi := relEnt_prod_marginals_nonneg ν
  linarith

/-- Absolute continuity is preserved by finite pushforward. -/
theorem map_ac
    {β : Type*} [Fintype β]
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (f : α → β) :
    ∀ b, (μ.map f).p b ≠ 0 → (ν.map f).p b ≠ 0 := by
  classical
  intro b hμ hν
  have hνsum : ν.probNNReal (fun a => f a = b) = 0 := by
    simpa [FDist.map_apply] using hν
  have hνterm : ∀ a, f a = b → ν.p a = 0 := by
    intro a hfa
    have hterm := Finset.sum_eq_zero_iff.mp hνsum a (Finset.mem_univ a)
    simpa [hfa] using hterm
  have hμsum : μ.probNNReal (fun a => f a = b) = 0 := by
    unfold probNNReal
    apply Finset.sum_eq_zero
    intro a _ha
    by_cases hfa : f a = b
    · have hμa : μ.p a = 0 := by
        by_contra hμa
        exact (hac a hμa) (hνterm a hfa)
      simp [hfa, hμa]
    · simp [hfa]
  exact hμ (by simpa [FDist.map_apply] using hμsum)

/-- Pushforward KL is nonnegative under absolute continuity of the original distributions. -/
theorem relEnt_map_nonneg
    {β : Type*} [Fintype β]
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (f : α → β) :
    0 ≤ relEnt (μ.map f) (ν.map f) := by
  exact relEnt_nonneg _ _ (map_ac μ ν hac f)

/-- An absolutely continuous distribution cannot give positive mass to an event whose reference
distribution gives zero mass. -/
theorem probNNReal_ne_zero_of_ac
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (E : α → Prop) [DecidablePred E]
    (hμE : μ.probNNReal E ≠ 0) :
    ν.probNNReal E ≠ 0 := by
  intro hνE
  have hνterm : ∀ a, E a → ν.p a = 0 := by
    intro a ha
    have hterm := Finset.sum_eq_zero_iff.mp hνE a (Finset.mem_univ a)
    simpa [FDist.probNNReal, ha] using hterm
  have hμE0 : μ.probNNReal E = 0 := by
    unfold probNNReal
    apply Finset.sum_eq_zero
    intro a _ha
    by_cases haE : E a
    · have hμa : μ.p a = 0 := by
        by_contra hμa
        exact (hac a hμa) (hνterm a haE)
      simp [haE, hμa]
    · simp [haE]
  exact hμE hμE0

/-- Conditioning two absolutely continuous distributions on the same event preserves absolute
continuity. -/
theorem cond_ac_cond
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (E : α → Prop) [DecidablePred E]
    (hμE : μ.probNNReal E ≠ 0)
    (hνE : ν.probNNReal E ≠ 0) :
    ∀ a, (μ.cond E hμE).p a ≠ 0 → (ν.cond E hνE).p a ≠ 0 := by
  intro a hμcond hνcond
  by_cases ha : E a
  · have hμa : μ.p a ≠ 0 := by
      intro hμa
      simp [ha, hμa] at hμcond
    have hνa : ν.p a ≠ 0 := hac a hμa
    simp [ha, hνa, hνE] at hνcond
  · simp [ha] at hμcond

/-- KL between two distributions conditioned on the same event is nonnegative under the inherited
absolute-continuity hypothesis. -/
theorem relEnt_cond_cond_nonneg
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (E : α → Prop) [DecidablePred E]
    (hμE : μ.probNNReal E ≠ 0)
    (hνE : ν.probNNReal E ≠ 0) :
    0 ≤ relEnt (μ.cond E hμE) (ν.cond E hνE) := by
  exact relEnt_nonneg _ _ (cond_ac_cond μ ν hac E hμE hνE)

/-- Chain-rule identity behind the event log-sum inequality.  After conditioning both
distributions on the same event, the conditional KL is exactly the eventwise KL excess divided by
the event mass. -/
theorem relEnt_cond_cond_event_gap
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (E : α → Prop) [DecidablePred E]
    (hμE : μ.probNNReal E ≠ 0)
    (hνE : ν.probNNReal E ≠ 0) :
    μ.prob E * relEnt (μ.cond E hμE) (ν.cond E hνE) =
      (∑ a, if E a then relEntTerm (μ.p a) (ν.p a) else 0) -
        relEntTerm (μ.probNNReal E) (ν.probNNReal E) := by
  classical
  have hterm : ∀ a : α,
      μ.prob E * relEntTerm ((μ.cond E hμE).p a) ((ν.cond E hνE).p a) =
        if E a then
          relEntTerm (μ.p a) (ν.p a) -
            (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E))
        else 0 := by
    intro a
    by_cases ha : E a
    · by_cases hμa : μ.p a = 0
      · simp [ha, hμa, prob]
      · have hνa : ν.p a ≠ 0 := hac a hμa
        have hgap := relEntTerm_div_div_gap (μ.p a) (ν.p a)
          (μ.probNNReal E) (ν.probNNReal E) hμa hνa hμE hνE
        simpa [ha, prob] using hgap
    · simp [ha, prob]
  have hsum_gap :
      (∑ a,
        if E a then
          relEntTerm (μ.p a) (ν.p a) -
            (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E))
        else 0) =
        (∑ a, if E a then relEntTerm (μ.p a) (ν.p a) else 0) -
          ∑ a, if E a then (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E)) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _ha
    by_cases haE : E a <;> simp [haE]
  have hsum_mu :
      (∑ a, if E a then (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E)) else 0) =
        μ.prob E * log2 ((μ.prob E) / (ν.prob E)) := by
    calc
      (∑ a, if E a then (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E)) else 0)
          = ∑ a, (if E a then (μ.p a : ℝ) else 0) *
              log2 ((μ.prob E) / (ν.prob E)) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            by_cases haE : E a <;> simp [haE]
      _ = (∑ a, if E a then (μ.p a : ℝ) else 0) *
            log2 ((μ.prob E) / (ν.prob E)) := by
            rw [Finset.sum_mul]
      _ = μ.prob E * log2 ((μ.prob E) / (ν.prob E)) := by
            have hprob : (∑ a, if E a then (μ.p a : ℝ) else 0) = μ.prob E := by
              unfold prob probNNReal
              rw [NNReal.coe_sum]
              refine Finset.sum_congr rfl ?_
              intro a _ha
              by_cases haE : E a <;> simp [haE]
            rw [hprob]
  have hrel_event :
      relEntTerm (μ.probNNReal E) (ν.probNNReal E) =
        μ.prob E * log2 ((μ.prob E) / (ν.prob E)) := by
    unfold relEntTerm prob
    rw [ite_eq_right hμE]
  unfold relEnt
  rw [Finset.mul_sum]
  calc
    (∑ x, μ.prob E * relEntTerm ((μ.cond E hμE).p x) ((ν.cond E hνE).p x))
        = ∑ a,
            if E a then
              relEntTerm (μ.p a) (ν.p a) -
                (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E))
            else 0 := by
          exact Finset.sum_congr rfl (by
            intro a _ha
            exact hterm a)
    _ = (∑ a, if E a then relEntTerm (μ.p a) (ν.p a) else 0) -
          ∑ a, if E a then (μ.p a : ℝ) * log2 ((μ.prob E) / (ν.prob E)) else 0 :=
        hsum_gap
    _ = (∑ a, if E a then relEntTerm (μ.p a) (ν.p a) else 0) -
          relEntTerm (μ.probNNReal E) (ν.probNNReal E) := by
        rw [hsum_mu, hrel_event]

/-- Event form of the finite log-sum inequality used for KL data processing. -/
theorem relEntTerm_probNNReal_le_sum_event
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (E : α → Prop) [DecidablePred E] :
    relEntTerm (μ.probNNReal E) (ν.probNNReal E) ≤
      ∑ a, if E a then relEntTerm (μ.p a) (ν.p a) else 0 := by
  by_cases hμE0 : μ.probNNReal E = 0
  · have hsum : (∑ a, if E a then relEntTerm (μ.p a) (ν.p a) else 0) = 0 := by
      unfold probNNReal at hμE0
      apply Finset.sum_eq_zero
      intro a _ha
      by_cases haE : E a
      · have hμa : μ.p a = 0 := by
          have hterm := Finset.sum_eq_zero_iff.mp hμE0 a (Finset.mem_univ a)
          simpa [haE] using hterm
        simp [haE, hμa]
      · simp [haE]
    simp [hμE0, hsum]
  · have hνE : ν.probNNReal E ≠ 0 :=
      probNNReal_ne_zero_of_ac μ ν hac E hμE0
    have hnonneg :
        0 ≤ relEnt (μ.cond E hμE0) (ν.cond E hνE) :=
      relEnt_cond_cond_nonneg μ ν hac E hμE0 hνE
    have hmul_nonneg :
        0 ≤ μ.prob E * relEnt (μ.cond E hμE0) (ν.cond E hνE) := by
      exact mul_nonneg (μ.prob_nonneg E) hnonneg
    have hgap := relEnt_cond_cond_event_gap μ ν hac E hμE0 hνE
    linarith

/-- One fiber of the finite log-sum inequality used for KL data processing. -/
theorem relEntTerm_preimage_le
    {β : Type*} [Fintype β] [DecidableEq β]
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (f : α → β) (b : β) :
    relEntTerm (μ.probNNReal (fun a => f a = b)) (ν.probNNReal (fun a => f a = b)) ≤
      ∑ a, if f a = b then relEntTerm (μ.p a) (ν.p a) else 0 := by
  exact relEntTerm_probNNReal_le_sum_event μ ν hac (fun a => f a = b)

/-- Finite data processing for relative entropy under a deterministic map:
`relEnt (μ.map f) (ν.map f) ≤ relEnt μ ν` when `μ` is absolutely continuous with respect to `ν`.

The proof sums the one-fiber log-sum inequality `relEntTerm_preimage_le` over the fibers of
`f`. -/
theorem relEnt_map_le
    {β : Type*} [Fintype β]
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0)
    (f : α → β) :
    relEnt (μ.map f) (ν.map f) ≤ relEnt μ ν := by
  classical
  unfold relEnt
  calc
    (∑ b, relEntTerm ((μ.map f).p b) ((ν.map f).p b))
        =
      ∑ b, relEntTerm (μ.probNNReal (fun a => f a = b))
        (ν.probNNReal (fun a => f a = b)) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [FDist.map_apply]
    _ ≤
      ∑ b, ∑ a, if f a = b then relEntTerm (μ.p a) (ν.p a) else 0 := by
        exact Finset.sum_le_sum (by
          intro b _hb
          exact relEntTerm_preimage_le μ ν hac f b)
    _ = ∑ a, relEntTerm (μ.p a) (ν.p a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single (f a)]
        · simp
        · intro b _hb hb
          have hne : f a ≠ b := fun h => hb h.symm
          simp [hne]
        · intro hmem
          simp at hmem

/-- Conditioning is absolutely continuous with respect to the original distribution. -/
theorem cond_ac
    (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    ∀ a, (μ.cond E hE).p a ≠ 0 → μ.p a ≠ 0 := by
  intro a hpos hμ
  by_cases ha : E a
  · simp [ha, hμ] at hpos
  · simp [ha] at hpos

/-- The KL cost of conditioning is nonnegative. -/
theorem relEnt_cond_nonneg
    (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    0 ≤ relEnt (μ.cond E hE) μ := by
  exact relEnt_nonneg _ _ (cond_ac μ E hE)

/-- A conditioned iid coordinate marginal is absolutely continuous with respect to the original
one-coordinate distribution. -/
theorem conditioned_iid_coord_ac [DecidableEq α]
    (μ : FDist α)
    (n : ℕ)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.iid μ n).probNNReal E ≠ 0)
    (i : Fin n) :
    ∀ a,
      (((FDist.iid μ n).cond E hE).map fun xs => xs i).p a ≠ 0 →
        μ.p a ≠ 0 := by
  intro a hpos hμ
  have hzero : (((FDist.iid μ n).cond E hE).map fun xs => xs i).p a = 0 := by
    rw [FDist.map_apply]
    rw [FDist.cond_probNNReal_eq]
    have hmono :
        (FDist.iid μ n).probNNReal (fun xs => E xs ∧ xs i = a) ≤
          (FDist.iid μ n).probNNReal (fun xs => xs i = a) := by
      exact (FDist.iid μ n).probNNReal_mono (fun xs hxs => hxs.2)
    have hcoord :
        (FDist.iid μ n).probNNReal (fun xs => xs i = a) = μ.p a := by
      have hmap := congrArg (fun D : FDist α => D.p a) (FDist.iid_map_coord μ i)
      change ((FDist.iid μ n).map (fun xs => xs i)).p a = μ.p a at hmap
      rw [FDist.map_apply] at hmap
      exact hmap
    have hnum0 :
        (FDist.iid μ n).probNNReal (fun xs => E xs ∧ xs i = a) = 0 := by
      exact le_antisymm (by simpa [hcoord, hμ] using hmono) bot_le
    simp [hnum0]
  exact hpos hzero

/-- Coordinate-marginal KL against the iid base marginal is nonnegative after conditioning. -/
theorem relEnt_conditioned_iid_coord_nonneg [DecidableEq α]
    (μ : FDist α)
    (n : ℕ)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.iid μ n).probNNReal E ≠ 0)
    (i : Fin n) :
    0 ≤ relEnt (((FDist.iid μ n).cond E hE).map fun xs => xs i) μ := by
  exact relEnt_nonneg _ _ (conditioned_iid_coord_ac μ n E hE i)

/-- Finite Cauchy-Schwarz conversion from coordinatewise square bounds to the square-root sum
bound used in the conditioned-product estimate. -/
theorem sum_le_sqrt_card_mul_sum_of_sq_le
    {ι : Type*} [Fintype ι]
    (f e : ι → ℝ)
    (hsq : ∀ i, f i ^ 2 ≤ e i) :
    (∑ i, f i) ≤ Real.sqrt ((Fintype.card ι : ℝ) * ∑ i, e i) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset ι))
    (f := fun _ : ι => (1 : ℝ)) (g := f)
  have hcs' : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    simpa using hcs
  have hsum_sq : (∑ i, f i ^ 2) ≤ ∑ i, e i := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hsq i)
  have hprod : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, e i := by
    exact le_trans hcs' (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
  exact Real.le_sqrt_of_sq_le hprod

/-- Gibbs nonnegativity specialized to two complementary pairs of masses. -/
theorem relEntTerm_pair_nonneg
    (p q r s : NNReal)
    (hp_mass : (p : ℝ) + (r : ℝ) = 1)
    (hq_mass : (q : ℝ) + (s : ℝ) = 1)
    (hac_p : p ≠ 0 → q ≠ 0)
    (hac_r : r ≠ 0 → s ≠ 0) :
    0 ≤ relEntTerm p q + relEntTerm r s := by
  have hp_mass_nn : p + r = 1 := by
    exact_mod_cast hp_mass
  have hq_mass_nn : q + s = 1 := by
    exact_mod_cast hq_mass
  have hac : ∀ b, (boolPair p r hp_mass_nn).p b ≠ 0 →
      (boolPair q s hq_mass_nn).p b ≠ 0 := by
    intro b hb
    cases b
    · exact hac_r hb
    · exact hac_p hb
  have h := relEnt_nonneg (boolPair p r hp_mass_nn) (boolPair q s hq_mass_nn) hac
  simpa [relEnt_bool_eq, add_comm] using h

theorem relEntTerm_zero_one_pinsker
    (q s : NNReal)
    (hq_mass : (q : ℝ) + (s : ℝ) = 1)
    (hs : s ≠ 0) :
    |(0 : ℝ) - (q : ℝ)| ^ 2 ≤ relEntTerm (0 : NNReal) q + relEntTerm 1 s := by
  have hs_pos_nn : 0 < s := lt_of_le_of_ne bot_le (Ne.symm hs)
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast hs_pos_nn
  have hs_le_one : (s : ℝ) ≤ 1 := by
    nlinarith [NNReal.coe_nonneg q]
  have hq_eq : (q : ℝ) = 1 - (s : ℝ) := by linarith
  have hleft : |(0 : ℝ) - (q : ℝ)| ^ 2 = (1 - (s : ℝ)) ^ 2 := by
    have hq_nonneg : 0 ≤ (q : ℝ) := NNReal.coe_nonneg q
    rw [zero_sub, abs_neg, abs_of_nonneg hq_nonneg, hq_eq]
  have hterm : relEntTerm (1 : NNReal) s = log2 ((s : ℝ)⁻¹) := by
    unfold relEntTerm
    simp [one_div]
  calc
    |(0 : ℝ) - (q : ℝ)| ^ 2 = (1 - (s : ℝ)) ^ 2 := hleft
    _ ≤ log2 ((s : ℝ)⁻¹) := one_sub_sq_le_log2_inv hs_pos hs_le_one
    _ = relEntTerm (0 : NNReal) q + relEntTerm 1 s := by simp [hterm]

theorem relEntTerm_one_zero_pinsker
    (q s : NNReal)
    (hq_mass : (q : ℝ) + (s : ℝ) = 1)
    (hq : q ≠ 0) :
    |(1 : ℝ) - (q : ℝ)| ^ 2 ≤ relEntTerm (1 : NNReal) q + relEntTerm 0 s := by
  have hq_pos_nn : 0 < q := lt_of_le_of_ne bot_le (Ne.symm hq)
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos_nn
  have hq_le_one : (q : ℝ) ≤ 1 := by
    nlinarith [NNReal.coe_nonneg s]
  have hterm : relEntTerm (1 : NNReal) q = log2 ((q : ℝ)⁻¹) := by
    unfold relEntTerm
    simp [one_div]
  have hleft : |(1 : ℝ) - (q : ℝ)| ^ 2 = (1 - (q : ℝ)) ^ 2 := by
    rw [abs_of_nonneg]
    linarith
  calc
    |(1 : ℝ) - (q : ℝ)| ^ 2 = (1 - (q : ℝ)) ^ 2 := hleft
    _ ≤ log2 ((q : ℝ)⁻¹) := one_sub_sq_le_log2_inv hq_pos hq_le_one
    _ = relEntTerm (1 : NNReal) q + relEntTerm (0 : NNReal) s := by simp [hterm]

theorem relEntTerm_pair_pinsker_of_lt
    (p q r s : NNReal)
    (hp_mass : (p : ℝ) + (r : ℝ) = 1)
    (hq_mass : (q : ℝ) + (s : ℝ) = 1)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hqp : q < p) :
    |(p : ℝ) - (q : ℝ)| ^ 2 ≤ relEntTerm p q + relEntTerm r s := by
  have hp_pos_nn : 0 < p := lt_of_le_of_ne bot_le (Ne.symm hp0)
  have hq_pos_nn : 0 < q := lt_of_le_of_ne bot_le (Ne.symm hq0)
  have hr_pos_nn : 0 < r := lt_of_le_of_ne bot_le (Ne.symm hr0)
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_pos_nn
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos_nn
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr_pos_nn
  have hqp_real : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  let natD : ℝ := (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
    (r : ℝ) * Real.log ((r : ℝ) / (s : ℝ))
  have hnat : ((p : ℝ) - (q : ℝ)) ^ 2 ≤ natD := by
    dsimp [natD]
    exact bernoulli_kl_nat_sq_le_of_lt hp_pos hq_pos hr_pos hqp_real
      hp_mass hq_mass
  have hnat_nonneg : 0 ≤ natD := le_trans (sq_nonneg _) hnat
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    nlinarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hnat_le_base : natD ≤ natD / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hmul : natD * Real.log 2 ≤ natD * 1 := by
      exact mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt_one) hnat_nonneg
    simpa using hmul
  have hterms : relEntTerm p q + relEntTerm r s = natD / Real.log 2 := by
    dsimp [natD]
    unfold relEntTerm log2
    rw [ite_eq_right hp0, ite_eq_right hr0]
    ring
  have hleft : |(p : ℝ) - (q : ℝ)| ^ 2 = ((p : ℝ) - (q : ℝ)) ^ 2 := by
    rw [abs_of_nonneg]
    linarith
  calc
    |(p : ℝ) - (q : ℝ)| ^ 2 = ((p : ℝ) - (q : ℝ)) ^ 2 := hleft
    _ ≤ natD := hnat
    _ ≤ natD / Real.log 2 := hnat_le_base
    _ = relEntTerm p q + relEntTerm r s := hterms.symm

/-- Scalar Bernoulli Pinsker inequality for two complementary pairs of masses. -/
theorem relEntTerm_pair_pinsker
    (p q r s : NNReal)
    (hp_mass : (p : ℝ) + (r : ℝ) = 1)
    (hq_mass : (q : ℝ) + (s : ℝ) = 1)
    (hac_p : p ≠ 0 → q ≠ 0)
    (hac_r : r ≠ 0 → s ≠ 0) :
    |(p : ℝ) - (q : ℝ)| ^ 2 ≤ relEntTerm p q + relEntTerm r s := by
  by_cases hpq : p = q
  · subst q
    have hnonneg := relEntTerm_pair_nonneg p p r s hp_mass hq_mass
      (fun hp => hp) hac_r
    simpa using hnonneg
  by_cases hp0 : p = 0
  · subst p
    have hr_real : (r : ℝ) = 1 := by simpa using hp_mass
    have hr : r = 1 := by
      ext
      simpa using hr_real
    have hs_ne : s ≠ 0 := hac_r (by simp [hr])
    rw [hr]
    exact relEntTerm_zero_one_pinsker q s hq_mass hs_ne
  by_cases hr0 : r = 0
  · subst r
    have hp_real : (p : ℝ) = 1 := by simpa using hp_mass
    have hp : p = 1 := by
      ext
      simpa using hp_real
    have hq_ne : q ≠ 0 := hac_p (by simp [hp])
    rw [hp]
    exact relEntTerm_one_zero_pinsker q s hq_mass hq_ne
  have hq0 : q ≠ 0 := hac_p hp0
  have hs0 : s ≠ 0 := hac_r hr0
  by_cases hqp : q < p
  · exact relEntTerm_pair_pinsker_of_lt p q r s hp_mass hq_mass hp0 hq0 hr0 hqp
  · have hp_lt_q : p < q := lt_of_le_of_ne (not_lt.mp hqp) hpq
    have hs_lt_r : s < r := by
      have hs_lt_r_real : (s : ℝ) < (r : ℝ) := by
        have hp_lt_q_real : (p : ℝ) < (q : ℝ) := by exact_mod_cast hp_lt_q
        nlinarith
      exact_mod_cast hs_lt_r_real
    have hswap := relEntTerm_pair_pinsker_of_lt r s p q
      (by linarith [hp_mass]) (by linarith [hq_mass]) hr0 hs0 hp0 hs_lt_r
    have hleft : |(p : ℝ) - (q : ℝ)| ^ 2 = |(r : ℝ) - (s : ℝ)| ^ 2 := by
      have hdiff : (r : ℝ) - (s : ℝ) = (q : ℝ) - (p : ℝ) := by linarith
      rw [hdiff, abs_sub_comm]
    rw [hleft]
    simpa [add_comm] using hswap

/-- Pinsker's inequality on `Bool` with a loose constant: `TV(μ, ν)² ≤ relEnt μ ν` (base-two
logarithms) when `μ` is absolutely continuous with respect to `ν`. -/
theorem pinsker_loose_bool
    (μ ν : FDist Bool)
    (hac : ∀ b, μ.p b ≠ 0 → ν.p b ≠ 0) :
    (FDist.tv μ ν) ^ 2 ≤ relEnt μ ν := by
  have hmassμ : (μ.p true : ℝ) + (μ.p false : ℝ) = 1 := by
    have h := μ.sum_real_p_eq_one
    simpa [Fintype.univ_bool] using h
  have hmassν : (ν.p true : ℝ) + (ν.p false : ℝ) = 1 := by
    have h := ν.sum_real_p_eq_one
    simpa [Fintype.univ_bool] using h
  rw [FDist.tv_bool_eq_abs_true, FDist.relEnt_bool_eq]
  exact relEntTerm_pair_pinsker (μ.p true) (ν.p true) (μ.p false) (ν.p false)
    hmassμ hmassν (hac true) (hac false)

/-- Pinsker's inequality with a loose constant: `TV(μ, ν)² ≤ relEnt μ ν` (base-two logarithms)
when `μ` is absolutely continuous with respect to `ν`. -/
theorem pinsker_loose
    (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0) :
    (FDist.tv μ ν) ^ 2 ≤ relEnt μ ν := by
  classical
  let φ : α → Bool := fun a => if ν.p a ≤ μ.p a then true else false
  have htv :
      FDist.tv (μ.map φ) (ν.map φ) = FDist.tv μ ν :=
    FDist.tv_map_positivePart_eq μ ν
  have hbool :
      (FDist.tv (μ.map φ) (ν.map φ)) ^ 2 ≤ relEnt (μ.map φ) (ν.map φ) :=
    pinsker_loose_bool (μ.map φ) (ν.map φ) (map_ac μ ν hac φ)
  have hdata :
      relEnt (μ.map φ) (ν.map φ) ≤ relEnt μ ν :=
    relEnt_map_le μ ν hac φ
  calc
    (FDist.tv μ ν) ^ 2 = (FDist.tv (μ.map φ) (ν.map φ)) ^ 2 := by rw [htv]
    _ ≤ relEnt (μ.map φ) (ν.map φ) := hbool
    _ ≤ relEnt μ ν := hdata

/-- The relative entropy cost of conditioning is exactly `log₂(1 / Pr[E])`. -/
theorem relEnt_cond_eq_log_inv
    (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    relEnt (μ.cond E hE) μ = log2 ((μ.prob E)⁻¹) := by
  classical
  let L : ℝ := log2 ((μ.prob E)⁻¹)
  have hterm :
      ∀ a : α,
        relEntTerm ((μ.cond E hE).p a) (μ.p a) =
          if E a then ((μ.cond E hE).p a : ℝ) * L else 0 := by
    intro a
    by_cases ha : E a
    · by_cases hcond : (μ.cond E hE).p a = 0
      · rw [show relEntTerm ((μ.cond E hE).p a) (μ.p a) = 0 by
            simp [relEntTerm, hcond]]
        have hcond_real : ((μ.cond E hE).p a : ℝ) = 0 := by
          exact_mod_cast hcond
        rw [hcond_real]
        simp [ha]
      · have hμ_ne : (μ.p a : ℝ) ≠ 0 := by
          intro hμ_zero
          have hμ_nn : μ.p a = 0 := NNReal.coe_eq_zero.mp hμ_zero
          have hcond_zero : (μ.cond E hE).p a = 0 := by
            simp [ha, hμ_nn]
          exact hcond hcond_zero
        have hprob_ne : μ.prob E ≠ 0 := by
          unfold prob
          exact_mod_cast hE
        have hratio :
            (((μ.cond E hE).p a : ℝ) / (μ.p a : ℝ)) = (μ.prob E)⁻¹ := by
          simp [ha, prob]
          field_simp [hμ_ne, hprob_ne]
        unfold relEntTerm
        rw [ite_eq_right hcond, hratio]
        simp [ha, L]
    · simp [ha, relEntTerm]
  unfold relEnt
  calc
    (∑ a, relEntTerm ((μ.cond E hE).p a) (μ.p a))
        =
      ∑ a, if E a then ((μ.cond E hE).p a : ℝ) * L else 0 := by
        exact Finset.sum_congr rfl (by
          intro a _ha
          exact hterm a)
    _ =
      (∑ a, if E a then ((μ.cond E hE).p a : ℝ) else 0) * L := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases ha : E a <;> simp [ha]
    _ = L := by
        have hsum :
            (∑ a, if E a then ((μ.cond E hE).p a : ℝ) else 0) = 1 := by
          have hsum' :
              (∑ a, ((if E a then (μ.cond E hE).p a else 0 : NNReal) : ℝ)) = 1 := by
            simpa [prob, probNNReal] using (μ.cond_prob_self E hE)
          calc
            (∑ a, if E a then ((μ.cond E hE).p a : ℝ) else 0)
                =
              ∑ a, ((if E a then (μ.cond E hE).p a else 0 : NNReal) : ℝ) := by
                refine Finset.sum_congr rfl ?_
                intro a _ha
                by_cases ha : E a <;> simp [ha]
            _ = 1 := hsum'
        rw [hsum]
        ring
    _ = log2 ((μ.prob E)⁻¹) := rfl

/-- The logarithmic conditioning cost is nonnegative. -/
theorem log2_inv_prob_nonneg
    (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    0 ≤ log2 ((μ.prob E)⁻¹) := by
  rw [← relEnt_cond_eq_log_inv μ E hE]
  exact relEnt_cond_nonneg μ E hE

/-- Conditioning on an event of probability `p` costs at most `log₂(1 / p)` relative entropy. -/
theorem relEnt_condition_le_log_inv
    (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    relEnt (μ.cond E hE) μ ≤ log2 ((μ.prob E)⁻¹) := by
  rw [relEnt_cond_eq_log_inv]

/-- Tensorization of finite KL against an iid base: the sum of coordinate-marginal KL costs is at
most the full KL cost against the product distribution. -/
theorem relEnt_iid_marginals_sum_le
    (μ : FDist α) (n : ℕ) (ν : FDist (Fin n → α))
    (hac : ∀ xs, ν.p xs ≠ 0 → (FDist.iid μ n).p xs ≠ 0) :
    (∑ i : Fin n, relEnt (ν.map fun xs => xs i) μ) ≤ relEnt ν (FDist.iid μ n) := by
  induction n with
  | zero =>
      simp
      exact relEnt_nonneg ν (FDist.iid μ 0) hac
  | succ n ih =>
      let φ : (Fin (n + 1) → α) → (Fin n → α) × α :=
        fun xs => (fun i : Fin n => xs i.castSucc, xs (Fin.last n))
      let νsplit : FDist ((Fin n → α) × α) := ν.map φ
      have hbase_split : (FDist.iid μ (n + 1)).map φ = (FDist.iid μ n).prod μ := by
        exact FDist.iid_succ_map_init_last μ n
      have hac_split : ∀ z, νsplit.p z ≠ 0 → ((FDist.iid μ n).prod μ).p z ≠ 0 := by
        have hmap := map_ac ν (FDist.iid μ (n + 1)) hac φ
        intro z hz
        have hzbase := hmap z hz
        rw [hbase_split] at hzbase
        exact hzbase
      have hac_init : ∀ xs, ((νsplit.map Prod.fst).p xs) ≠ 0 → (FDist.iid μ n).p xs ≠ 0 := by
        have hmap := map_ac νsplit ((FDist.iid μ n).prod μ) hac_split Prod.fst
        intro xs hxs
        have hxbase := hmap xs hxs
        simpa using hxbase
      have hih := ih (νsplit.map Prod.fst) hac_init
      have hprod := relEnt_prod_marginals_sum_le νsplit (FDist.iid μ n) μ hac_split
      have hsplit_le : relEnt νsplit ((FDist.iid μ n).prod μ) ≤
          relEnt ν (FDist.iid μ (n + 1)) := by
        have hmap := relEnt_map_le ν (FDist.iid μ (n + 1)) hac φ
        simpa [νsplit, hbase_split] using hmap
      have hcast : ∀ i : Fin n,
          ν.map (fun xs : Fin (n + 1) → α => xs i.castSucc) =
            (νsplit.map Prod.fst).map (fun xs : Fin n → α => xs i) := by
        intro i
        dsimp [νsplit, φ]
        rw [FDist.map_map, FDist.map_map]
      have hlast :
          ν.map (fun xs : Fin (n + 1) → α => xs (Fin.last n)) =
            νsplit.map Prod.snd := by
        dsimp [νsplit, φ]
        rw [FDist.map_map]
      have hsum :
          (∑ i : Fin (n + 1), relEnt (ν.map fun xs => xs i) μ) =
            (∑ i : Fin n, relEnt ((νsplit.map Prod.fst).map fun xs => xs i) μ) +
              relEnt (νsplit.map Prod.snd) μ := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [hcast i]
        · rw [hlast]
      calc
        (∑ i : Fin (n + 1), relEnt (ν.map fun xs => xs i) μ)
            = (∑ i : Fin n, relEnt ((νsplit.map Prod.fst).map fun xs => xs i) μ) +
                relEnt (νsplit.map Prod.snd) μ := hsum
        _ ≤ relEnt (νsplit.map Prod.fst) (FDist.iid μ n) +
              relEnt (νsplit.map Prod.snd) μ := by
            exact add_le_add hih (le_refl _)
        _ ≤ relEnt νsplit ((FDist.iid μ n).prod μ) := hprod
        _ ≤ relEnt ν (FDist.iid μ (n + 1)) := hsplit_le

/-- If the coordinate marginals of an iid sample conditioned on `E` have relative entropies to
`μ` summing to at most `log₂ (1 / Pr[E])`, then their total-variation distances to `μ` sum to at
most `√(n log₂ (1 / Pr[E]))` (Pinsker and Cauchy–Schwarz). -/
theorem conditioned_product_tv_sum_bound_of_relEnt_sum_bound [DecidableEq α]
    (μ : FDist α)
    (n : ℕ)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.iid μ n).probNNReal E ≠ 0)
    (hKL :
      (∑ i : Fin n,
        relEnt (((FDist.iid μ n).cond E hE).map fun xs => xs i) μ)
        ≤ log2 (((FDist.iid μ n).prob E)⁻¹)) :
    (∑ i : Fin n,
      FDist.tv (((FDist.iid μ n).cond E hE).map fun xs => xs i) μ)
      ≤ Real.sqrt ((n : ℝ) * log2 (((FDist.iid μ n).prob E)⁻¹)) := by
  classical
  let ν : Fin n → FDist α := fun i => ((FDist.iid μ n).cond E hE).map fun xs => xs i
  have hsq : ∀ i : Fin n, (FDist.tv (ν i) μ) ^ 2 ≤ relEnt (ν i) μ := by
    intro i
    exact pinsker_loose (ν i) μ (conditioned_iid_coord_ac μ n E hE i)
  have hsum := sum_le_sqrt_card_mul_sum_of_sq_le
    (f := fun i : Fin n => FDist.tv (ν i) μ)
    (e := fun i : Fin n => relEnt (ν i) μ)
    hsq
  have hprod :
      (Fintype.card (Fin n) : ℝ) * (∑ i : Fin n, relEnt (ν i) μ) ≤
        (n : ℝ) * log2 (((FDist.iid μ n).prob E)⁻¹) := by
    simpa using mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg n)
  exact le_trans hsum (Real.sqrt_le_sqrt hprod)

/-- For an iid sample from `μ` conditioned on an event `E` of positive probability, the
relative entropies of the coordinate marginals to `μ` sum to at most `log₂ (1 / Pr[E])`. -/
theorem conditioned_iid_coord_relEnt_sum_bound
    (μ : FDist α)
    (n : ℕ)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.iid μ n).probNNReal E ≠ 0) :
    (∑ i : Fin n,
      relEnt (((FDist.iid μ n).cond E hE).map fun xs => xs i) μ)
      ≤ log2 (((FDist.iid μ n).prob E)⁻¹) := by
  have hsum := relEnt_iid_marginals_sum_le μ n ((FDist.iid μ n).cond E hE)
    (cond_ac (FDist.iid μ n) E hE)
  simpa [relEnt_cond_eq_log_inv] using hsum

/-- Conditioning an iid sample from `μ` on an event `E` of positive probability moves the
coordinate marginals by total-variation distances summing to at most `√(n log₂ (1 / Pr[E]))`. -/
theorem conditioned_product_tv_sum_bound
    (μ : FDist α)
    (n : ℕ)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.iid μ n).probNNReal E ≠ 0) :
    (∑ i : Fin n,
      FDist.tv (((FDist.iid μ n).cond E hE).map fun xs => xs i) μ)
      ≤ Real.sqrt ((n : ℝ) * log2 (((FDist.iid μ n).prob E)⁻¹)) := by
  classical
  exact conditioned_product_tv_sum_bound_of_relEnt_sum_bound μ n E hE
    (conditioned_iid_coord_relEnt_sum_bound μ n E hE)

end FDist

end

end Probability
