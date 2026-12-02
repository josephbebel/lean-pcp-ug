import Gaussian.Anticoncentration.Needle.QuantileSublevel
import Gaussian.Anticoncentration.Needle.ExpIntegrals

/-!
# Carbery–Wright Proposition 2 at `q = 2d`, exponential weight

Proposition 2 of Carbery–Wright (*Distributional and `L^q` norm inequalities for polynomials over
convex bodies in `ℝⁿ`*) for a univariate real polynomial `P` of degree at most `d`, on `[0, N]`
with weight `e^{-t}`, at `q = 2d` (so `q / d = 2`):
`(∫ |P|² e^{-t} / Z)^(1/(2d)) * (∫ 1_{|P| ≤ ε} e^{-t} / Z) ≤ 64 e⁵ d ε^(1/d)`, where
`Z = ∫_{[0,N]} e^{-t}` (`expWeight_secondMoment_sublevel_cwConst`). The polynomial is not
normalized: both integrals appear in the bound.

Proof: with `S = sup_{[0,T]} |P|`, `T = min N 1`, the Remez-type bound
(`cw_sublevel_volume_le`) controls the sublevel mass by `(ε/S)^(1/d)`, and the Lagrange growth bound
(`cw_abs_eval_le_growth`) with the Gamma moment (`cw_expWeight_pow_le`) controls the second moment by
`(c d)^(2d) S²`; the product is `≤ K d ε^(1/d)`.
-/

namespace Gaussian
section
namespace CarberyWright

open Real _root_.MeasureTheory Polynomial

noncomputable section

/-- Normalizing constant `Z = ∫_[0,N] exp (-t)`. -/
def expWeightMass (N : ℝ) : ℝ := ∫ t in Set.Icc (0 : ℝ) N, Real.exp (-t)

theorem expWeightMass_ge {N : ℝ} (hN : 0 < N) : min N 1 / Real.exp 1 ≤ expWeightMass N := by
  have hT : 0 < min N 1 := lt_min hN one_pos
  have hint : ∀ M : ℝ, IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Icc 0 M) :=
    fun M => (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).integrableOn_Icc
  have h1 : ∫ _ in Set.Icc (0 : ℝ) (min N 1), Real.exp (-1) ≤
      ∫ t in Set.Icc (0 : ℝ) (min N 1), Real.exp (-t) := by
    refine setIntegral_mono_on (by simp) (hint _) measurableSet_Icc ?_
    intro t ht
    exact Real.exp_le_exp.mpr (by linarith [ht.2, min_le_right N 1])
  have h2 : ∫ t in Set.Icc (0 : ℝ) (min N 1), Real.exp (-t) ≤ expWeightMass N := by
    refine setIntegral_mono_set (hint N) ?_ ?_
    · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall (Set.Icc_subset_Icc le_rfl (min_le_left N 1))
  have h3 : ∫ _ in Set.Icc (0 : ℝ) (min N 1), Real.exp (-1) = min N 1 / Real.exp 1 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hT.le, smul_eq_mul, Real.exp_neg]
    simp [div_eq_mul_inv]
  linarith

theorem expWeightMass_pos {N : ℝ} (hN : 0 < N) : 0 < expWeightMass N := by
  have h := expWeightMass_ge hN
  have : 0 < min N 1 / Real.exp 1 := by positivity
  linarith

theorem integrableOn_exp_neg (M : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Icc 0 M) :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).integrableOn_Icc

theorem integrableOn_indicator_mul_exp (E : Set ℝ) (hE : MeasurableSet E) (M : ℝ) :
    IntegrableOn (fun t : ℝ => E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t))
      (Set.Icc 0 M) := by
  refine (integrableOn_exp_neg M).mono' ?_ ?_
  · exact ((measurable_const.indicator hE).mul (by fun_prop)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ E <;> simp [Set.indicator, ht, abs_of_pos (Real.exp_pos _), (Real.exp_pos _).le]

/-- The unnormalized sublevel mass is at most the Lebesgue measure of the sublevel set. -/
theorem indicator_integral_le_vol (E : Set ℝ) (hE : MeasurableSet E) (N : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) N, E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t) ≤
      (volume : Measure ℝ).real (E ∩ Set.Icc 0 N) := by
  have h1 : ∫ t in Set.Icc (0 : ℝ) N, E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t) ≤
      ∫ t in Set.Icc (0 : ℝ) N, E.indicator (fun _ => (1 : ℝ)) t := by
    refine setIntegral_mono_on (integrableOn_indicator_mul_exp E hE N) ?_ measurableSet_Icc ?_
    · exact (integrableOn_const (by simp)).indicator hE
    · intro t ht
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      by_cases h : t ∈ E <;> simp [Set.indicator, h, this]
  refine h1.trans (le_of_eq ?_)
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one, Measure.real,
    Measure.real, Measure.restrict_apply hE]

/-- If `|P| ≤ B` on `[0, N]`, then `∫_[0,N] P² e^{-t} ≤ B² · expWeightMass N`. -/
theorem secondMoment_le_of_sup (P : ℝ[X]) (N B : ℝ) (hB : ∀ t ∈ Set.Icc (0 : ℝ) N, |P.eval t| ≤ B) :
    ∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t) ≤ B ^ 2 * expWeightMass N := by
  unfold expWeightMass
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => (P.eval t) ^ 2 * Real.exp (-t))).integrableOn_Icc
  · exact (integrableOn_exp_neg N).const_mul _
  · intro t ht
    have h := hB t ht
    have : (P.eval t) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

theorem rpow_sq_inv_two_mul {S : ℝ} (hS : 0 ≤ S) (d : ℕ) (hd : 0 < d) :
    (S ^ 2) ^ (1 / (2 * (d : ℝ))) = S ^ (1 / (d : ℝ)) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  congr 1
  push_cast
  field_simp

/-- Combining the two bounds: if `A ≤ a S^(1/d)` and `0 ≤ B ≤ b (ε/S)^(1/d)` with `a ≥ 0`, `S > 0`,
then `A B ≤ a b ε^(1/d)`. -/
theorem mul_le_of_moment_sublevel {A B S ε a b : ℝ} (d : ℕ) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hS : 0 < S) (hε : 0 < ε)
    (hAa : A ≤ a * S ^ (1 / (d : ℝ))) (hBb : B ≤ b * (ε / S) ^ (1 / (d : ℝ))) :
    A * B ≤ a * b * ε ^ (1 / (d : ℝ)) := by
  have hSp : 0 < S ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hS _
  have hdiv : (ε / S) ^ (1 / (d : ℝ)) = ε ^ (1 / (d : ℝ)) / S ^ (1 / (d : ℝ)) :=
    Real.div_rpow hε.le hS.le _
  calc A * B ≤ (a * S ^ (1 / (d : ℝ))) * (b * (ε / S) ^ (1 / (d : ℝ))) :=
        mul_le_mul hAa hBb hB (by positivity)
    _ = a * b * ε ^ (1 / (d : ℝ)) := by
        rw [hdiv]; field_simp

theorem exists_sup_point (P : ℝ[X]) (T : ℝ) (hT : 0 < T) :
    ∃ x0 ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, |P.eval t| ≤ |P.eval x0| := by
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le)
    (f := fun t : ℝ => |P.eval t|) (by fun_prop : Continuous fun t : ℝ => |P.eval t|).continuousOn
  exact ⟨x0, hx0, fun t ht => hmax ht⟩

theorem eq_zero_of_sup_zero (P : ℝ[X]) (T : ℝ) (hT : 0 < T)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, |P.eval t| ≤ 0) : P = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot P ?_
  refine (Set.Icc_infinite hT).mono ?_
  intro t ht
  have := h t ht
  exact abs_nonpos_iff.mp this

theorem secondMoment_div_nonneg (P : ℝ[X]) (N : ℝ) :
    0 ≤ (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ => by positivity) ?_
  exact setIntegral_nonneg measurableSet_Icc fun t _ => (Real.exp_pos _).le

theorem sublevel_div_nonneg (E : Set ℝ) (N : ℝ) (hN : 0 < N) :
    0 ≤ (∫ t in Set.Icc (0 : ℝ) N, E.indicator (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
      expWeightMass N := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ => ?_) (expWeightMass_pos hN).le
  by_cases h : t ∈ E <;> simp [Set.indicator, h, (Real.exp_pos _).le]

/-- Case `N < 1`: `T = N`, the second moment is at most `S²` and the weight is comparable to
Lebesgue measure. -/
theorem expWeight_case_small (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (N ε : ℝ) (hN : 0 < N) (hN1 : N < 1) (hε : 0 < ε) :
    ((∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N) ^
          (1 / (2 * (d : ℝ))) *
        ((∫ t in Set.Icc (0 : ℝ) N,
            Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
          expWeightMass N) ≤
      2 * Real.exp 1 ^ 3 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hZ := expWeightMass_pos hN
  have hZge : N / Real.exp 1 ≤ expWeightMass N := by
    simpa [min_eq_left hN1.le] using expWeightMass_ge hN
  obtain ⟨x0, hx0, hmax⟩ := exists_sup_point P N hN
  have hE : MeasurableSet {s : ℝ | |P.eval s| ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  set S := |P.eval x0| with hSdef
  have hK : (0 : ℝ) ≤ 2 * Real.exp 1 ^ 3 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by positivity
  by_cases hS : S = 0
  · have hP0 : P = 0 := eq_zero_of_sup_zero P N hN fun t ht => (hmax t ht).trans hS.le
    have h0 : (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) = 0 := by
      simp [hP0]
    rw [h0, zero_div, Real.zero_rpow (by positivity : 1 / (2 * (d : ℝ)) ≠ 0), zero_mul]
    exact hK
  have hSpos : 0 < S := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hS)
  set M := (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N
  have hM0 : 0 ≤ M := secondMoment_div_nonneg P N
  have hMle : M ≤ S ^ 2 := by
    rw [div_le_iff₀ hZ]
    exact secondMoment_le_of_sup P N S hmax
  have hA : M ^ (1 / (2 * (d : ℝ))) ≤ 1 * S ^ (1 / (d : ℝ)) := by
    rw [one_mul, ← rpow_sq_inv_two_mul hSpos.le d hd]
    exact Real.rpow_le_rpow hM0 hMle (by positivity)
  have hvol := cw_sublevel_volume_le P d hd hP 0 N ε S hε hSpos x0 hx0 le_rfl
  have hI2 := indicator_integral_le_vol {s : ℝ | |P.eval s| ≤ ε} hE N
  rw [Set.inter_comm] at hI2
  have hB : (∫ t in Set.Icc (0 : ℝ) N,
        Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
        expWeightMass N ≤ (2 * Real.exp 1 ^ 3) * (ε / S) ^ (1 / (d : ℝ)) := by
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
  have := mul_le_of_moment_sublevel d (sublevel_div_nonneg _ N hN)
    zero_le_one hSpos hε hA hB
  calc _ ≤ 1 * (2 * Real.exp 1 ^ 3) * ε ^ (1 / (d : ℝ)) := this
    _ ≤ _ := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : 0 ≤ 2 * Real.exp 1 ^ 3 * ε ^ (1 / (d : ℝ)) := by positivity
      nlinarith

theorem rpow_pow_mul_sq {c S : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (d : ℕ) (hd : 0 < d) :
    (c ^ (2 * d) * S ^ 2) ^ (1 / (2 * (d : ℝ))) = c * S ^ (1 / (d : ℝ)) := by
  have hd2 : (2 * d : ℕ) ≠ 0 := by omega
  have hexp : 1 / (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ)⁻¹ := by push_cast; simp
  rw [Real.mul_rpow (by positivity) (by positivity), hexp, Real.pow_rpow_inv_natCast hc hd2,
    ← hexp, rpow_sq_inv_two_mul hS d hd]

/-- Growth of `P` on `[0,N]` in terms of its sup `S` on `[0,1]`. -/
theorem growth_bound_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d) (S : ℝ)
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ S) (t : ℝ) (ht : 0 ≤ t) :
    |P.eval t| ≤ S * (2 * Real.exp 1 * (1 + t)) ^ d := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  by_cases h1 : t ≤ 1
  · have hb : 1 ≤ (2 * Real.exp 1 * (1 + t)) ^ d :=
      one_le_pow₀ (by nlinarith)
    calc |P.eval t| ≤ S := hS t ⟨ht, h1⟩
      _ = S * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hS0
  · push Not at h1
    have := cw_abs_eval_le_growth P d hd hP 1 S t one_pos hS h1.le
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hS0)
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [div_one]; nlinarith

theorem numeric_big (d : ℕ) (hd : 0 < d) :
    (2 * Real.exp 1) ^ (2 * d) * (2 * 4 ^ d * ((2 * d).factorial : ℝ)) * Real.exp 1 ≤
      (16 * Real.exp 1 ^ 2 * d) ^ (2 * d) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hfac : ((2 * d).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) := by
    exact_mod_cast Nat.factorial_le_pow (2 * d)
  have h2e : 2 * Real.exp 1 ≤ (2 * Real.exp 1) ^ (2 * d) :=
    le_self_pow₀ (by linarith) (by omega)
  have h4 : (4 : ℝ) ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
  have hrhs : (16 * Real.exp 1 ^ 2 * d) ^ (2 * d) =
      (2 * Real.exp 1) ^ (2 * d) * (2 * Real.exp 1) ^ (2 * d) * 2 ^ (2 * d) *
        ((2 * d : ℕ) : ℝ) ^ (2 * d) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    push_cast
    ring
  rw [hrhs, ← h4]
  have hc0 : 0 ≤ (2 * Real.exp 1) ^ (2 * d) := by positivity
  calc (2 * Real.exp 1) ^ (2 * d) * (2 * 4 ^ d * ((2 * d).factorial : ℝ)) * Real.exp 1
      = (2 * Real.exp 1) ^ (2 * d) * ((2 * Real.exp 1) * 4 ^ d * ((2 * d).factorial : ℝ)) := by ring
    _ ≤ (2 * Real.exp 1) ^ (2 * d) * ((2 * Real.exp 1) ^ (2 * d) * 4 ^ d *
          ((2 * d : ℕ) : ℝ) ^ (2 * d)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        exact mul_le_mul (mul_le_mul_of_nonneg_right h2e (by positivity)) hfac (by positivity)
          (by positivity)
    _ = _ := by ring

/-- Second-moment bound for `N ≥ 1`: if `|P| ≤ S` on `[0, 1]`, then
`∫_[0,N] P² e^{-t} / Z ≤ (16 e² d)^(2d) S²`. -/
theorem moment_bound_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d) (N S : ℝ)
    (hN : 1 ≤ N) (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, |P.eval s| ≤ S) :
    (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N ≤
      (16 * Real.exp 1 ^ 2 * d) ^ (2 * d) * S ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hZge : 1 / Real.exp 1 ≤ expWeightMass N := by
    simpa [min_eq_right hN] using expWeightMass_ge hN0
  have hZ := expWeightMass_pos hN0
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  set c := 2 * Real.exp 1 with hc
  have hI : ∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t) ≤
      S ^ 2 * c ^ (2 * d) * (2 * 4 ^ d * ((2 * d).factorial : ℝ)) := by
    have h1 : ∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t) ≤
        ∫ t in Set.Icc (0 : ℝ) N, (S ^ 2 * c ^ (2 * d)) * ((1 + t) ^ (2 * d) * Real.exp (-t)) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
      · exact (by fun_prop : Continuous fun t : ℝ => (P.eval t) ^ 2 * Real.exp (-t)).integrableOn_Icc
      · exact (by fun_prop : Continuous fun t : ℝ =>
          (S ^ 2 * c ^ (2 * d)) * ((1 + t) ^ (2 * d) * Real.exp (-t))).integrableOn_Icc
      · intro t ht
        have hg := growth_bound_big P d hd hP S hS t ht.1
        have hsq : (P.eval t) ^ 2 ≤ (S * (c * (1 + t)) ^ d) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hc, mul_assoc] using hg) 2
        have : (S * (c * (1 + t)) ^ d) ^ 2 = S ^ 2 * c ^ (2 * d) * (1 + t) ^ (2 * d) := by
          rw [mul_pow, ← pow_mul, mul_comm d 2, mul_pow, mul_assoc]
        rw [this] at hsq
        calc (P.eval t) ^ 2 * Real.exp (-t)
            ≤ (S ^ 2 * c ^ (2 * d) * (1 + t) ^ (2 * d)) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = _ := by ring
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cw_expWeight_pow_le d N hN0) (by positivity)
  have hI0 : 0 ≤ ∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t) :=
    setIntegral_nonneg measurableSet_Icc fun t _ => by positivity
  have hdiv : (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N ≤
      (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) * Real.exp 1 := by
    have : (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N ≤
        (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / (1 / Real.exp 1) :=
      div_le_div_of_nonneg_left hI0 (by positivity) hZge
    simpa [div_div_eq_mul_div] using this
  calc _ ≤ _ := hdiv
    _ ≤ S ^ 2 * c ^ (2 * d) * (2 * 4 ^ d * ((2 * d).factorial : ℝ)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hI (Real.exp_pos 1).le
    _ = S ^ 2 * ((2 * Real.exp 1) ^ (2 * d) * (2 * 4 ^ d * ((2 * d).factorial : ℝ)) *
          Real.exp 1) := by rw [hc]; ring
    _ ≤ S ^ 2 * (16 * Real.exp 1 ^ 2 * d) ^ (2 * d) :=
        mul_le_mul_of_nonneg_left (numeric_big d hd) (by positivity)
    _ = _ := by ring

/-- Sublevel mass for `N ≥ 1`: if `S ≤ |P x0|` for some `x0 ∈ [0, 1]` and `S > 0`, then
`∫_[0,N] 1_{|P| ≤ ε} e^{-t} ≤ 4 e² (ε/S)^(1/d)`. -/
theorem sublevel_bound_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (N ε S x0 : ℝ) (hN : 1 ≤ N) (hε : 0 < ε) (hS : 0 < S) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1)
    (hSx : S ≤ |P.eval x0|) :
    ∫ t in Set.Icc (0 : ℝ) N,
        Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t) ≤
      2 * (2 * Real.exp 1 ^ 2 * (ε / S) ^ (1 / (d : ℝ))) := by
  have hN0 : 0 < N := by linarith
  have hE : MeasurableSet {s : ℝ | |P.eval s| ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hr : 0 ≤ (ε / S) ^ (1 / (d : ℝ)) := by positivity
  refine cw_expWeight_indicator_le _ hE N _ hN0 (by positivity) ?_
  intro s hs
  rw [Set.inter_comm]
  by_cases h1 : s < 1
  · have hsub : Set.Icc (0 : ℝ) s ∩ {x | |P.eval x| ≤ ε} ⊆
        Set.Icc 0 1 ∩ {x | |P.eval x| ≤ ε} :=
      Set.inter_subset_inter_left _ (Set.Icc_subset_Icc le_rfl h1.le)
    have hfin : volume (Set.Icc (0 : ℝ) 1 ∩ {x | |P.eval x| ≤ ε}) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
    have hv := cw_sublevel_volume_le P d hd hP 0 1 ε S hε hS x0 hx0 hSx
    calc (volume : Measure ℝ).real (Set.Icc (0 : ℝ) s ∩ {x | |P.eval x| ≤ ε})
        ≤ (volume : Measure ℝ).real (Set.Icc (0 : ℝ) 1 ∩ {x | |P.eval x| ≤ ε}) :=
          measureReal_mono hsub hfin
      _ ≤ 2 * Real.exp 1 ^ 2 * (1 - 0) * (ε / S) ^ (1 / (d : ℝ)) := hv
      _ ≤ _ := by nlinarith [hs.1, Real.exp_pos 1, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 ^ 2) hr]
  · push Not at h1
    have hx0s : x0 ∈ Set.Icc (0 : ℝ) s := ⟨hx0.1, hx0.2.trans h1⟩
    have hv := cw_sublevel_volume_le P d hd hP 0 s ε S hε hS x0 hx0s hSx
    refine hv.trans ?_
    nlinarith [hs.1, Real.exp_pos 1, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 ^ 2) hr]

/-- The case `N ≥ 1` (so `T = 1`) of `expWeight_secondMoment_sublevel_cwConst`. -/
theorem expWeight_case_big (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (N ε : ℝ) (hN : 1 ≤ N) (hε : 0 < ε) :
    ((∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N) ^
          (1 / (2 * (d : ℝ))) *
        ((∫ t in Set.Icc (0 : ℝ) N,
            Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
          expWeightMass N) ≤
      64 * Real.exp 1 ^ 5 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hZ := expWeightMass_pos hN0
  have hZge : 1 / Real.exp 1 ≤ expWeightMass N := by
    simpa [min_eq_right hN] using expWeightMass_ge hN0
  obtain ⟨x0, hx0, hmax⟩ := exists_sup_point P 1 one_pos
  set S := |P.eval x0| with hSdef
  have hK : (0 : ℝ) ≤ 64 * Real.exp 1 ^ 5 * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by positivity
  by_cases hS : S = 0
  · have hP0 : P = 0 := eq_zero_of_sup_zero P 1 one_pos fun t ht => (hmax t ht).trans hS.le
    have h0 : (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) = 0 := by
      simp [hP0]
    rw [h0, zero_div, Real.zero_rpow (by positivity : 1 / (2 * (d : ℝ)) ≠ 0), zero_mul]
    exact hK
  have hSpos : 0 < S := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hS)
  set M := (∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N
  have hM0 : 0 ≤ M := secondMoment_div_nonneg P N
  have hMle := moment_bound_big P d hd hP N S hN hmax
  have hA : M ^ (1 / (2 * (d : ℝ))) ≤ (16 * Real.exp 1 ^ 2 * d) * S ^ (1 / (d : ℝ)) := by
    rw [← rpow_pow_mul_sq (by positivity) hSpos.le d hd]
    exact Real.rpow_le_rpow hM0 hMle (by positivity)
  have hI2 := sublevel_bound_big P d hd hP N ε S x0 hN hε hSpos hx0 le_rfl
  have hB : (∫ t in Set.Icc (0 : ℝ) N,
        Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
        expWeightMass N ≤ (4 * Real.exp 1 ^ 3) * (ε / S) ^ (1 / (d : ℝ)) := by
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
  have := mul_le_of_moment_sublevel d (sublevel_div_nonneg _ N hN0)
    (by positivity) hSpos hε hA hB
  calc _ ≤ (16 * Real.exp 1 ^ 2 * d) * (4 * Real.exp 1 ^ 3) * ε ^ (1 / (d : ℝ)) := this
    _ = _ := by ring

/-- Proposition 2 of Carbery–Wright at `q = 2d`, weight `e^{-t}` on `[0, N]`, with the explicit
constant `64 e⁵`: for `deg P ≤ d`, `0 < d`, `N > 0` and `ε > 0`,
`(∫ P² e^{-t} / Z)^(1/(2d)) · (∫ 1_{|P| ≤ ε} e^{-t} / Z) ≤ 64 e⁵ d ε^(1/d)`. -/
theorem expWeight_secondMoment_sublevel_cwConst (P : Polynomial ℝ) (d : ℕ) (hd : 0 < d)
    (hP : P.natDegree ≤ d) (N ε : ℝ) (hN : 0 < N) (hε : 0 < ε) :
    ((∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N) ^
          (1 / (2 * (d : ℝ))) *
        ((∫ t in Set.Icc (0 : ℝ) N,
            Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
          expWeightMass N) ≤
      (64 * Real.exp 1 ^ 5) * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  by_cases h1 : N < 1
  · refine (expWeight_case_small P d hd hP N ε hN h1 hε).trans ?_
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hpos : 0 ≤ (d : ℝ) * ε ^ (1 / (d : ℝ)) := by positivity
    have : 2 * Real.exp 1 ^ 3 ≤ 64 * Real.exp 1 ^ 5 := by
      have : Real.exp 1 ^ 3 ≤ Real.exp 1 ^ 5 := pow_le_pow_right₀ he (by norm_num)
      nlinarith [pow_pos (Real.exp_pos 1) 3]
    nlinarith
  · exact expWeight_case_big P d hd hP N ε (not_lt.mp h1) hε

/-- Proposition 2 of Carbery–Wright at `q = 2d`, existential form: there is a constant `K ≥ 0`
such that the bound of `expWeight_secondMoment_sublevel_cwConst` holds with `K` in place of `64 e⁵`
for all `P`, `d`, `N` and `ε`. -/
theorem exists_expWeight_secondMoment_sublevel_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Polynomial ℝ) (d : ℕ), 0 < d → P.natDegree ≤ d →
      ∀ (N ε : ℝ), 0 < N → 0 < ε →
      ((∫ t in Set.Icc (0 : ℝ) N, (P.eval t) ^ 2 * Real.exp (-t)) / expWeightMass N) ^
            (1 / (2 * (d : ℝ))) *
          ((∫ t in Set.Icc (0 : ℝ) N,
              Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) /
            expWeightMass N) ≤
        K * (d : ℝ) * ε ^ (1 / (d : ℝ)) :=
  ⟨64 * Real.exp 1 ^ 5, by positivity, fun P d hd hP N ε hN hε =>
    expWeight_secondMoment_sublevel_cwConst P d hd hP N ε hN hε⟩

end

end CarberyWright
end
end Gaussian
