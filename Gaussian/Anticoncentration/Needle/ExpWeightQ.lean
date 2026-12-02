import Gaussian.Anticoncentration.Needle.ExpWeight
import Gaussian.Anticoncentration.Needle.Arbitrary
import Gaussian.Anticoncentration.CarberyWright.Lyapunov

/-!
# Carbery–Wright Proposition 2, exponential weight, general exponent `q > 0`

Proposition 2 of Carbery–Wright (*Distributional and `L^q` norm inequalities for polynomials over
convex bodies in `ℝⁿ`*), for a real polynomial `P` of degree at most `d`, on `[0, N]` with weight
`e^{-t}`, and every `q > 0`:
`(∫ |P|^(q/d) e^{-t} / Z)^(1/q) * (∫ 1_{|P| ≤ ε} e^{-t} / Z) ≤ 64 e⁵ max(q, 1) ε^(1/d)`
(`expWeight_moment_sublevel_cwConst`).

Same proof as the `q = 2d` case (`Gaussian.Anticoncentration.Needle.ExpWeight`), with the
second-moment step replaced by the Lyapunov inequality: the normalized `L^q` norm is at most the
normalized `L^{2j}` norm, where `2j ≥ q` is the least even integer `≥ q` (at least `2`), and the
even Gamma moment `∫ (1+t)^(2j) e^{-t}` is bounded by `cw_expWeight_pow_le`.
-/

namespace Gaussian
section
namespace CarberyWright

open Real _root_.MeasureTheory Polynomial

noncomputable section

/-- `L^a`-moment `∫_[0,N] |P|^a e^{-t}`. -/
def momQ (a : ℝ) (P : ℝ[X]) (N : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) N, |P.eval t| ^ a * Real.exp (-t)

theorem continuous_abs_eval_rpow (P : ℝ[X]) {a : ℝ} (ha : 0 ≤ a) :
    Continuous fun t : ℝ => |P.eval t| ^ a :=
  (by fun_prop : Continuous fun t : ℝ => |P.eval t|).rpow_const fun _ => Or.inr ha

theorem momQ_nonneg (a : ℝ) (P : ℝ[X]) (N : ℝ) : 0 ≤ momQ a P N :=
  setIntegral_nonneg measurableSet_Icc fun _ _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le

theorem momQ_div_nonneg (a : ℝ) (P : ℝ[X]) (N : ℝ) : 0 ≤ momQ a P N / expWeightMass N :=
  div_nonneg (momQ_nonneg a P N)
    (setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le)

/-- If `|P| ≤ B` on `[0, N]` and `a ≥ 0`, then `momQ a P N ≤ B^a · expWeightMass N`. -/
theorem momQ_le_of_sup {a : ℝ} (ha : 0 ≤ a) (P : ℝ[X]) (N B : ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) N, |P.eval t| ≤ B) :
    momQ a P N ≤ B ^ a * expWeightMass N := by
  unfold momQ expWeightMass
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
  · exact ((continuous_abs_eval_rpow P ha).mul (by fun_prop :
      Continuous fun t : ℝ => Real.exp (-t))).integrableOn_Icc
  · exact (integrableOn_exp_neg N).const_mul _
  · intro t ht
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hB t ht) ha)
      (Real.exp_pos _).le

/-- Lyapunov for the exponential weight: `M_a / Z ≤ (M_b / Z)^(a/b)` for `0 < a ≤ b`. -/
theorem momQ_ratio_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (P : ℝ[X]) {N : ℝ} (hN : 0 < N) :
    momQ a P N / expWeightMass N ≤ (momQ b P N / expWeightMass N) ^ (a / b) := by
  have hb : 0 < b := ha.trans_le hab
  have hZ := expWeightMass_pos hN
  set w : ℝ → ℝ := (Set.Icc (0 : ℝ) N).indicator (fun t => Real.exp (-t)) with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t =>
    Set.indicator_nonneg (fun s _ => (Real.exp_pos _).le) t
  have hwm : Measurable w := (by fun_prop : Measurable fun t : ℝ => Real.exp (-t)).indicator
    measurableSet_Icc
  have hwint : Integrable w := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_exp_neg N)
  have hconv : ∀ g : ℝ → ℝ, ∫ t, w t * g t = ∫ t in Set.Icc (0 : ℝ) N, g t * Real.exp (-t) := by
    intro g
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc (0 : ℝ) N <;> simp [hw, Set.indicator, ht, mul_comm]
  have hwZ : ∫ t, w t = expWeightMass N := by
    have := hconv (fun _ => 1)
    simpa [expWeightMass] using this
  set u : ℝ → ℝ := fun t => |P.eval t| ^ b with hu
  have hucont : Continuous u := continuous_abs_eval_rpow P hb.le
  have huint : Integrable (fun t => w t * u t) := by
    have h : Integrable ((Set.Icc (0 : ℝ) N).indicator (fun t => Real.exp (-t) * u t)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).mul hucont).integrableOn_Icc)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc (0 : ℝ) N <;> simp [hw, Set.indicator, ht]
  have hθ : 0 < a / b := div_pos ha hb
  have hθ1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have hly := lyapunov_weighted hwm hw0 hucont.measurable
    (fun t => Real.rpow_nonneg (abs_nonneg _) _) hwint huint hθ hθ1
  have hpow : ∀ t, u t ^ (a / b) = |P.eval t| ^ a := fun t => by
    rw [hu]; simp only
    rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
  simp only [hpow] at hly
  rw [hconv, hconv, hwZ] at hly
  have hly' : momQ a P N ≤ momQ b P N ^ (a / b) * expWeightMass N ^ (1 - a / b) := hly
  rw [Real.div_rpow (momQ_nonneg b P N) hZ.le, div_le_div_iff₀ hZ (Real.rpow_pos_of_pos hZ _)]
  have h1 : expWeightMass N ^ (a / b) * expWeightMass N = expWeightMass N ^ (1 + a / b) := by
    rw [Real.rpow_add hZ, Real.rpow_one, mul_comm]
  calc momQ a P N * expWeightMass N ^ (a / b)
      ≤ (momQ b P N ^ (a / b) * expWeightMass N ^ (1 - a / b)) * expWeightMass N ^ (a / b) :=
        mul_le_mul_of_nonneg_right hly' (Real.rpow_nonneg hZ.le _)
    _ = momQ b P N ^ (a / b) * expWeightMass N := by
        rw [mul_assoc, ← Real.rpow_add hZ]; simp


/-- Sublevel mass ratio for `N < 1`: if `S ≤ |P x0|` for some `x0 ∈ [0, N]` and `S > 0`, then
`∫ 1_{|P| ≤ ε} e^{-t} / Z ≤ 2 e³ (ε/S)^(1/d)`. -/
theorem sublevel_ratio_small (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (N ε S x0 : ℝ) (hN : 0 < N) (hN1 : N < 1) (hε : 0 < ε) (hS : 0 < S)
    (hx0 : x0 ∈ Set.Icc (0 : ℝ) N) (hSx : S ≤ |P.eval x0|) :
    (∫ t in Set.Icc (0 : ℝ) N,
        Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
        expWeightMass N ≤ (2 * Real.exp 1 ^ 3) * (ε / S) ^ (1 / (d : ℝ)) := by
  have hZ := expWeightMass_pos hN
  have hZge : N / Real.exp 1 ≤ expWeightMass N := by
    simpa [min_eq_left hN1.le] using expWeightMass_ge hN
  have hE : MeasurableSet {s : ℝ | |P.eval s| ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hvol := cw_sublevel_volume_le P d hd hP 0 N ε S hε hS x0 hx0 hSx
  have hI2 := indicator_integral_le_vol {s : ℝ | |P.eval s| ≤ ε} hE N
  rw [Set.inter_comm] at hI2
  rw [div_le_iff₀ hZ]
  have hr : 0 ≤ (ε / S) ^ (1 / (d : ℝ)) := by positivity
  rw [sub_zero] at hvol
  have h1 := hI2.trans hvol
  have h2 : (2 * Real.exp 1 ^ 2 * N * (ε / S) ^ (1 / (d : ℝ))) ≤
      (2 * Real.exp 1 ^ 3) * (ε / S) ^ (1 / (d : ℝ)) * expWeightMass N := by
    have hN' : N ≤ Real.exp 1 * expWeightMass N := by
      have := (div_le_iff₀ (Real.exp_pos 1)).mp hZge
      linarith
    calc 2 * Real.exp 1 ^ 2 * N * (ε / S) ^ (1 / (d : ℝ))
        = (2 * Real.exp 1 ^ 2 * (ε / S) ^ (1 / (d : ℝ))) * N := by ring
      _ ≤ (2 * Real.exp 1 ^ 2 * (ε / S) ^ (1 / (d : ℝ))) * (Real.exp 1 * expWeightMass N) :=
          mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = _ := by ring
  exact h1.trans h2

/-- Sublevel mass ratio for `N ≥ 1`: if `S ≤ |P x0|` for some `x0 ∈ [0, 1]` and `S > 0`, then
`∫ 1_{|P| ≤ ε} e^{-t} / Z ≤ 4 e³ (ε/S)^(1/d)`. -/
theorem sublevel_ratio_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (N ε S x0 : ℝ) (hN : 1 ≤ N) (hε : 0 < ε) (hS : 0 < S) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1)
    (hSx : S ≤ |P.eval x0|) :
    (∫ t in Set.Icc (0 : ℝ) N,
        Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
        expWeightMass N ≤ (4 * Real.exp 1 ^ 3) * (ε / S) ^ (1 / (d : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hZ := expWeightMass_pos hN0
  have hZge : 1 / Real.exp 1 ≤ expWeightMass N := by
    simpa [min_eq_right hN] using expWeightMass_ge hN0
  have hI2 := sublevel_bound_big P d hd hP N ε S x0 hN hε hS hx0 hSx
  have hI0 : 0 ≤ ∫ t in Set.Icc (0 : ℝ) N,
      Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t) := by
    refine setIntegral_nonneg measurableSet_Icc fun t _ => ?_
    by_cases h : t ∈ {s : ℝ | |P.eval s| ≤ ε} <;> simp [Set.indicator, h, (Real.exp_pos _).le]
  have : (∫ t in Set.Icc (0 : ℝ) N,
      Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
        expWeightMass N ≤ (∫ t in Set.Icc (0 : ℝ) N,
      Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
        (1 / Real.exp 1) :=
    div_le_div_of_nonneg_left hI0 (by positivity) hZge
  rw [div_div_eq_mul_div, div_one] at this
  refine this.trans ?_
  calc _ ≤ (2 * (2 * Real.exp 1 ^ 2 * (ε / S) ^ (1 / (d : ℝ)))) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hI2 (Real.exp_pos 1).le
    _ = _ := by ring

/-- `(S^(2j/d))^(1/(2j)) = S^(1/d)` for `S ≥ 0` and `d, j > 0`. -/
theorem rpow_rpow_inv_two_mul {S : ℝ} (hS : 0 ≤ S) (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    (S ^ ((2 * j : ℕ) / (d : ℝ))) ^ (1 / ((2 * j : ℕ) : ℝ)) = S ^ (1 / (d : ℝ)) := by
  rw [← Real.rpow_mul hS]
  congr 1
  have : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp

/-- Growth of `|P|^(2j/d)` on `[0, N]` in terms of the sup `S` on `[0, 1]`. -/
theorem abs_rpow_le_growth (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d) (j : ℕ)
    (S : ℝ) (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ S) (t : ℝ) (ht : 0 ≤ t) :
    |P.eval t| ^ ((2 * j : ℕ) / (d : ℝ)) ≤
      S ^ ((2 * j : ℕ) / (d : ℝ)) * ((2 * Real.exp 1) ^ (2 * j) * (1 + t) ^ (2 * j)) := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  have hg := growth_bound_big P d hd hP S hS t ht
  have hb : 0 ≤ ((2 * j : ℕ) : ℝ) / d := by positivity
  have hX : 0 ≤ 2 * Real.exp 1 * (1 + t) := by positivity
  calc |P.eval t| ^ ((2 * j : ℕ) / (d : ℝ))
      ≤ (S * (2 * Real.exp 1 * (1 + t)) ^ d) ^ ((2 * j : ℕ) / (d : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg _) hg hb
    _ = S ^ ((2 * j : ℕ) / (d : ℝ)) * (2 * Real.exp 1 * (1 + t)) ^ (2 * j) := by
        rw [Real.mul_rpow hS0 (pow_nonneg hX d),
          ← Real.rpow_natCast (2 * Real.exp 1 * (1 + t)) d, ← Real.rpow_mul hX]
        have : (d : ℝ) * (((2 * j : ℕ) : ℝ) / (d : ℝ)) = ((2 * j : ℕ) : ℝ) := by
          field_simp
        rw [this, Real.rpow_natCast]
    _ = _ := by rw [mul_pow]

/-- Moment bound for the even exponent `2j / d` when `N ≥ 1`: if `|P| ≤ S` on `[0, 1]`, then
`momQ (2j/d) P N / Z ≤ (16 e² j)^(2j) S^(2j/d)`. -/
theorem momQ_even_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d) (j : ℕ)
    (hj : 0 < j) (N S : ℝ) (hN : 1 ≤ N) (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ S) :
    momQ (((2 * j : ℕ) : ℝ) / d) P N / expWeightMass N ≤
      (16 * Real.exp 1 ^ 2 * j) ^ (2 * j) * S ^ (((2 * j : ℕ) : ℝ) / d) := by
  have hN0 : 0 < N := by linarith
  have hZge : 1 / Real.exp 1 ≤ expWeightMass N := by
    simpa [min_eq_right hN] using expWeightMass_ge hN0
  have hZ := expWeightMass_pos hN0
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  have hb : 0 ≤ ((2 * j : ℕ) : ℝ) / d := by positivity
  set b : ℝ := ((2 * j : ℕ) : ℝ) / d with hbdef
  set c := 2 * Real.exp 1 with hc
  have hI : momQ b P N ≤ S ^ b * (c ^ (2 * j) * (2 * 4 ^ j * ((2 * j).factorial : ℝ))) := by
    have h1 : momQ b P N ≤ ∫ t in Set.Icc (0 : ℝ) N,
        (S ^ b * c ^ (2 * j)) * ((1 + t) ^ (2 * j) * Real.exp (-t)) := by
      unfold momQ
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
      · exact ((continuous_abs_eval_rpow P hb).mul
          (by fun_prop : Continuous fun t : ℝ => Real.exp (-t))).integrableOn_Icc
      · exact (by fun_prop : Continuous fun t : ℝ =>
          (S ^ b * c ^ (2 * j)) * ((1 + t) ^ (2 * j) * Real.exp (-t))).integrableOn_Icc
      · intro t ht
        have hg := abs_rpow_le_growth P d hd hP j S hS t ht.1
        calc |P.eval t| ^ b * Real.exp (-t)
            ≤ (S ^ b * (c ^ (2 * j) * (1 + t) ^ (2 * j))) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
          _ = _ := by ring
    refine h1.trans ?_
    rw [integral_const_mul]
    calc _ ≤ (S ^ b * c ^ (2 * j)) * (2 * 4 ^ j * ((2 * j).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (cw_expWeight_pow_le j N hN0) (by positivity)
      _ = _ := by ring
  have hI0 : 0 ≤ momQ b P N := momQ_nonneg b P N
  have hdiv : momQ b P N / expWeightMass N ≤ momQ b P N * Real.exp 1 := by
    have : momQ b P N / expWeightMass N ≤ momQ b P N / (1 / Real.exp 1) :=
      div_le_div_of_nonneg_left hI0 (by positivity) hZge
    simpa [div_div_eq_mul_div] using this
  calc _ ≤ _ := hdiv
    _ ≤ S ^ b * (c ^ (2 * j) * (2 * 4 ^ j * ((2 * j).factorial : ℝ))) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hI (Real.exp_pos 1).le
    _ = S ^ b * (c ^ (2 * j) * (2 * 4 ^ j * ((2 * j).factorial : ℝ)) * Real.exp 1) := by ring
    _ ≤ S ^ b * (16 * Real.exp 1 ^ 2 * j) ^ (2 * j) :=
        mul_le_mul_of_nonneg_left (by rw [hc]; exact numeric_big j hj) (by positivity)
    _ = _ := by ring

/-- `q ≤ 2j` and `j ≤ max q 1` for `j = max 1 ⌈q/2⌉`. -/
theorem even_exponent_spec (q : ℝ) :
    0 < max 1 ⌈q / 2⌉₊ ∧ q ≤ ((2 * max 1 ⌈q / 2⌉₊ : ℕ) : ℝ) ∧
      ((max 1 ⌈q / 2⌉₊ : ℕ) : ℝ) ≤ max q 1 := by
  refine ⟨lt_of_lt_of_le one_pos (le_max_left _ _), ?_, ?_⟩
  · have h1 := Nat.le_ceil (q / 2)
    have h2 : (⌈q / 2⌉₊ : ℝ) ≤ ((max 1 ⌈q / 2⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    push_cast at h2 ⊢
    linarith
  · by_cases h : q ≤ 2
    · have : ⌈q / 2⌉₊ ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
      rw [max_eq_left this]
      simp
    · push Not at h
      have h1 : (⌈q / 2⌉₊ : ℝ) < q / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2 : 1 ≤ ⌈q / 2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
      rw [max_eq_right h2]
      exact (by linarith : (⌈q / 2⌉₊ : ℝ) ≤ q).trans (le_max_left _ _)

/-- The normalized `L^q` moment root for `N ≥ 1`: if `q ≤ 2j` and `|P| ≤ S` on `[0, 1]`, then
`(momQ (q/d) P N / Z)^(1/q) ≤ 16 e² j S^(1/d)`. -/
theorem momQ_root_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d) {q : ℝ}
    (hq : 0 < q) {j : ℕ} (hj : 0 < j) (hjq : q ≤ ((2 * j : ℕ) : ℝ)) (N S : ℝ) (hN : 1 ≤ N)
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ S) :
    (momQ (q / d) P N / expWeightMass N) ^ (1 / q) ≤
      (16 * Real.exp 1 ^ 2 * j) * S ^ (1 / (d : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h2j : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := by positivity
  have hab : q / d ≤ ((2 * j : ℕ) : ℝ) / d := div_le_div_of_nonneg_right hjq hdpos.le
  have hly := momQ_ratio_le (by positivity) hab P hN0
  have hmom := momQ_even_big P d hd hP j hj N S hN hS
  have hM0 := momQ_div_nonneg (q / d) P N
  have hMb0 := momQ_div_nonneg (((2 * j : ℕ) : ℝ) / d) P N
  have hθ : (q / d) / (((2 * j : ℕ) : ℝ) / d) = q / ((2 * j : ℕ) : ℝ) := by
    field_simp
  rw [hθ] at hly
  have hexp : 1 / ((2 * j : ℕ) : ℝ) = ((2 * j : ℕ) : ℝ)⁻¹ := by simp
  calc (momQ (q / d) P N / expWeightMass N) ^ (1 / q)
      ≤ ((momQ (((2 * j : ℕ) : ℝ) / d) P N / expWeightMass N) ^ (q / ((2 * j : ℕ) : ℝ))) ^
          (1 / q) := Real.rpow_le_rpow hM0 hly (by positivity)
    _ = (momQ (((2 * j : ℕ) : ℝ) / d) P N / expWeightMass N) ^ (1 / ((2 * j : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hMb0]
        congr 1
        field_simp
    _ ≤ ((16 * Real.exp 1 ^ 2 * j) ^ (2 * j) * S ^ (((2 * j : ℕ) : ℝ) / d)) ^
          (1 / ((2 * j : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hMb0 hmom (by positivity)
    _ = (16 * Real.exp 1 ^ 2 * j) * S ^ (1 / (d : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), hexp,
          Real.pow_rpow_inv_natCast (by positivity) (by omega), ← hexp]
        rw [rpow_rpow_inv_two_mul hS0 d j hd hj]

theorem momQ_sup_root_small (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (N S : ℝ)
    (hN : 0 < N) (hS : ∀ s ∈ Set.Icc (0 : ℝ) N, |P.eval s| ≤ S) :
    (momQ (q / d) P N / expWeightMass N) ^ (1 / q) ≤ 1 * S ^ (1 / (d : ℝ)) := by
  have hZ := expWeightMass_pos hN
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, hN.le⟩)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM := momQ_le_of_sup (a := q / d) (by positivity) P N S hS
  rw [one_mul]
  calc (momQ (q / d) P N / expWeightMass N) ^ (1 / q) ≤ (S ^ (q / d)) ^ (1 / q) := by
        refine Real.rpow_le_rpow (momQ_div_nonneg _ P N) ?_ (by positivity)
        rw [div_le_iff₀ hZ]; exact hM
    _ = S ^ (1 / (d : ℝ)) := by
        rw [← Real.rpow_mul hS0]; congr 1; field_simp

theorem momQ_zero_poly (a : ℝ) (ha : 0 < a) (N : ℝ) : momQ a (0 : ℝ[X]) N = 0 := by
  unfold momQ
  simp [Real.zero_rpow ha.ne']

/-- Proposition 2 at general `q`, case `N < 1`. -/
theorem expWeightQ_case_small (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    {q : ℝ} (hq : 0 < q) (N ε : ℝ) (hN : 0 < N) (hN1 : N < 1) (hε : 0 < ε) :
    (momQ (q / d) P N / expWeightMass N) ^ (1 / q) *
        ((∫ t in Set.Icc (0 : ℝ) N,
            Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
          expWeightMass N) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) ≤ cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  obtain ⟨x0, hx0, hmax⟩ := exists_sup_point P N hN
  set S := |P.eval x0| with hSdef
  by_cases hS : S = 0
  · have hP0 : P = 0 := eq_zero_of_sup_zero P N hN fun t ht => (hmax t ht).trans hS.le
    rw [hP0, momQ_zero_poly _ (by positivity), zero_div,
      Real.zero_rpow (by positivity : 1 / q ≠ 0), zero_mul]
    exact hK
  have hSpos : 0 < S := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hS)
  have hA := momQ_sup_root_small P d hd hq N S hN hmax
  have hB := sublevel_ratio_small P d hd hP N ε S x0 hN hN1 hε hSpos hx0 le_rfl
  have := mul_le_of_moment_sublevel d (sublevel_div_nonneg _ N hN) zero_le_one hSpos hε hA hB
  refine this.trans ?_
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hq1 : 1 ≤ max q 1 := le_max_right _ _
  have h1 : 2 * Real.exp 1 ^ 3 ≤ cwNeedleConst := by
    unfold cwNeedleConst
    have : Real.exp 1 ^ 3 ≤ Real.exp 1 ^ 5 := pow_le_pow_right₀ he (by norm_num)
    nlinarith [pow_pos (Real.exp_pos 1) 3]
  have hε0 : 0 ≤ ε ^ (1 / (d : ℝ)) := by positivity
  calc 1 * (2 * Real.exp 1 ^ 3) * ε ^ (1 / (d : ℝ))
      ≤ cwNeedleConst * 1 * ε ^ (1 / (d : ℝ)) := by nlinarith
    _ ≤ _ := by
        have := cwNeedleConst_nonneg
        nlinarith [mul_nonneg this hε0]

/-- Proposition 2 at general `q`, case `N ≥ 1`. -/
theorem expWeightQ_case_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    {q : ℝ} (hq : 0 < q) (N ε : ℝ) (hN : 1 ≤ N) (hε : 0 < ε) :
    (momQ (q / d) P N / expWeightMass N) ^ (1 / q) *
        ((∫ t in Set.Icc (0 : ℝ) N,
            Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
          expWeightMass N) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hN0 : 0 < N := by linarith
  have hK : (0 : ℝ) ≤ cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  obtain ⟨hj, hjq, hjmax⟩ := even_exponent_spec q
  set j : ℕ := max 1 ⌈q / 2⌉₊ with hjdef
  obtain ⟨x0, hx0, hmax⟩ := exists_sup_point P 1 one_pos
  set S := |P.eval x0| with hSdef
  by_cases hS : S = 0
  · have hP0 : P = 0 := eq_zero_of_sup_zero P 1 one_pos fun t ht => (hmax t ht).trans hS.le
    rw [hP0, momQ_zero_poly _ (by positivity), zero_div,
      Real.zero_rpow (by positivity : 1 / q ≠ 0), zero_mul]
    exact hK
  have hSpos : 0 < S := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hS)
  have hA := momQ_root_big P d hd hP hq hj hjq N S hN hmax
  have hB := sublevel_ratio_big P d hd hP N ε S x0 hN hε hSpos hx0 le_rfl
  have := mul_le_of_moment_sublevel d (sublevel_div_nonneg _ N hN0)
    (by positivity) hSpos hε hA hB
  refine this.trans ?_
  have hε0 : 0 ≤ ε ^ (1 / (d : ℝ)) := by positivity
  have hC := cwNeedleConst_nonneg
  calc (16 * Real.exp 1 ^ 2 * j) * (4 * Real.exp 1 ^ 3) * ε ^ (1 / (d : ℝ))
      = (64 * Real.exp 1 ^ 5) * j * ε ^ (1 / (d : ℝ)) := by ring
    _ ≤ (64 * Real.exp 1 ^ 5) * max q 1 * ε ^ (1 / (d : ℝ)) := by
        have : (0 : ℝ) ≤ 64 * Real.exp 1 ^ 5 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjmax this) hε0
    _ = _ := by unfold cwNeedleConst; ring

/-- Proposition 2 of Carbery–Wright on `[0, N]` with weight `e^{-t}`, for every `q > 0`: for
`deg P ≤ d`, `0 < d`, `N > 0` and `ε > 0`,
`(∫ |P|^(q/d) e^{-t}/Z)^(1/q) · ∫ 1_{|P| ≤ ε} e^{-t}/Z ≤ cwNeedleConst · max(q,1) · ε^(1/d)`. -/
theorem expWeight_moment_sublevel_cwConst (P : Polynomial ℝ) (d : ℕ) (hd : 0 < d)
    (hP : P.natDegree ≤ d) {q : ℝ} (hq : 0 < q) (N ε : ℝ) (hN : 0 < N) (hε : 0 < ε) :
    (momQ (q / d) P N / expWeightMass N) ^ (1 / q) *
        ((∫ t in Set.Icc (0 : ℝ) N,
            Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
          expWeightMass N) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
  by_cases h1 : N < 1
  · exact expWeightQ_case_small P d hd hP hq N ε hN h1 hε
  · exact expWeightQ_case_big P d hd hP hq N ε (not_lt.mp h1) hε

end

end CarberyWright
end
end Gaussian
