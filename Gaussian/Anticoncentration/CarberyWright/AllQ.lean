import Gaussian.Anticoncentration.CarberyWright.GeneralQ
import Gaussian.Anticoncentration.Needle.ArbitraryQ

/-!
# Carbery–Wright for the `L^q` norm, every `q > 0`

Theorem 8 (Section 6) of Carbery–Wright, *Distributional and `L^q` norm inequalities for
polynomials over convex bodies in `ℝⁿ`*, for log-concave measures: for every `q > 0`,
`(∫ |f - x|^(q/d))^(1/q) · μ{|f - x| ≤ ε} ≤ C · max(q, 1) · ε^(1/d)` with a universal `C`
(`cwNeedleConst`), for every `f` that is a polynomial of degree at most `d` on each line
(`LinePolyDeg f d`).

The proof applies the Kannan–Lovász–Simonovits (KLS) localization lemma
`kls_exponential_localization` with `f₁ = |f - x|^(q/d)`, `f₂` a continuous majorant of the
sublevel indicator, `f₃ = 1` and `f₄` a constant, using the one-dimensional inequality
`needle_moment_sublevel` on every needle, and then lets the majorant decrease to the indicator.

## Main results

* `logconcave_moment_sublevel_all`: the inequality for an integrable log-concave weight.
* `logconcave_prob_moment_smallBall_all`: the inequality for a log-concave probability measure.
* `convexBody_moment_smallBall_all`: the inequality for Lebesgue measure on a bounded convex body.

`Gaussian.Anticoncentration.CarberyWright.GeneralQ` obtains the cases `q ≥ 2d` from the
`q = 2d` inequality alone; this file covers all `q > 0` with the dependence `max(q, 1)`.
The paper's constant `C q` cannot hold as `q → 0`, which is why `max(q, 1)` appears.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Polynomial

noncomputable section

/-- The one-dimensional inequality that `kls_exponential_localization` requires, for the
Carbery–Wright test functions: on every needle (base point `a`, direction `v`, exponential rate
`γ`, length `L`), `(∫ |f - x|^(q/d))^(1/q) · ∫ psiCutF f x ε m` is at most
`(∫ 1)^(1/q) · ∫ C max(q,1) (ε + 1/m)^(1/d)`. -/
theorem needle_hypQ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hf : LinePolyDeg f d)
    (x ε : ℝ) (hε : 0 < ε) (m : ℝ) (hm : 0 < m) (a v : Fin n → ℝ) (γ L : ℝ) (hL : 0 ≤ L) :
    needleIntegral (fun z => |f z - x| ^ (q / d)) a v γ L ^ (1 / q) *
        needleIntegral (psiCutF f x ε m) a v γ L ^ (1 : ℝ) ≤
      needleIntegral (fun _ => (1 : ℝ)) a v γ L ^ (1 / q) *
        needleIntegral
          (fun _ => cwNeedleConst * max q 1 * (ε + 1 / m) ^ (1 / (d : ℝ))) a v γ L ^ (1 : ℝ) := by
  obtain ⟨P, hPd, hP⟩ := hf.2 a v
  set P' : Polynomial ℝ := P - Polynomial.C x with hP'
  have hP'd : P'.natDegree ≤ d := by rw [hP', Polynomial.natDegree_sub_C]; exact hPd
  have hline : ∀ t : ℝ, f (a + t • v) - x = P'.eval t := by
    intro t; simp [hP', hP]
  set η : ℝ := ε + 1 / m with hη
  have hηpos : 0 < η := by positivity
  have hU := needle_moment_sublevel P' d hd hq hP'd γ L η hL hηpos
  set Z : ℝ := ∫ t in Set.Icc (0 : ℝ) L, Real.exp (γ * t) with hZ
  have hZ0 : 0 ≤ Z := setIntegral_nonneg measurableSet_Icc fun t _ => (Real.exp_pos _).le
  have hE : MeasurableSet {s : ℝ | |P'.eval s| ≤ η} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h1 : needleIntegral (fun z => |f z - x| ^ (q / d)) a v γ L =
      ∫ t in Set.Icc (0 : ℝ) L, |P'.eval t| ^ (q / d) * Real.exp (γ * t) := by
    simp only [needleIntegral, hline]
  have h3 : needleIntegral (fun _ => (1 : ℝ)) a v γ L = Z := by
    simp [needleIntegral, hZ]
  have h4 : needleIntegral
      (fun _ => cwNeedleConst * max q 1 * (ε + 1 / m) ^ (1 / (d : ℝ))) a v γ L =
      cwNeedleConst * max q 1 * η ^ (1 / (d : ℝ)) * Z := by
    simp only [needleIntegral, hZ]
    rw [integral_const_mul]
  have h2 : needleIntegral (psiCutF f x ε m) a v γ L ≤
      ∫ t in Set.Icc (0 : ℝ) L,
        Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t * Real.exp (γ * t) := by
    unfold needleIntegral
    have hc : Continuous fun t : ℝ => Real.exp (γ * t) := by fun_prop
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
    · have := continuous_psiCutF hf.1 x ε m
      exact (by fun_prop : Continuous fun t : ℝ =>
        psiCutF f x ε m (a + t • v) * Real.exp (γ * t)).integrableOn_Icc
    · have : (fun t : ℝ => Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t *
          Real.exp (γ * t)) =
          Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun t => Real.exp (γ * t)) := by
        ext t; by_cases h : t ∈ {s : ℝ | |P'.eval s| ≤ η} <;> simp [Set.indicator, h]
      rw [this]
      exact hc.integrableOn_Icc.indicator hE
    · intro t _
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine (psiCutF_le_indicator f x ε m hm (a + t • v)).trans (le_of_eq ?_)
      by_cases h : |P'.eval t| ≤ η
      · have h' : |f (a + t • v) - x| ≤ ε + 1 / m := by rw [hline]; exact h
        rw [Set.indicator_of_mem (show a + t • v ∈ {z : Fin n → ℝ | |f z - x| ≤ ε + 1 / m}
          from h'), Set.indicator_of_mem (show t ∈ {s : ℝ | |P'.eval s| ≤ η} from h)]
      · have h' : ¬ |f (a + t • v) - x| ≤ ε + 1 / m := by rw [hline]; exact h
        rw [Set.indicator_of_notMem (show a + t • v ∉ {z : Fin n → ℝ | |f z - x| ≤ ε + 1 / m}
          from h'), Set.indicator_of_notMem (show t ∉ {s : ℝ | |P'.eval s| ≤ η} from h)]
  rw [h1, h3, h4, Real.rpow_one, Real.rpow_one]
  have hA0 : 0 ≤ (∫ t in Set.Icc (0 : ℝ) L, |P'.eval t| ^ (q / d) * Real.exp (γ * t)) ^
      (1 / q) :=
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ => by positivity) _
  have hadd : Z ^ (1 + 1 / q) = Z ^ (1 / q) * Z := by
    rw [Real.rpow_add' hZ0 (by positivity), Real.rpow_one, mul_comm]
  rw [hadd] at hU
  calc _ ≤ (∫ t in Set.Icc (0 : ℝ) L, |P'.eval t| ^ (q / d) * Real.exp (γ * t)) ^
          (1 / q) *
        ∫ t in Set.Icc (0 : ℝ) L,
          Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t * Real.exp (γ * t) :=
        mul_le_mul_of_nonneg_left h2 hA0
    _ ≤ _ := hU.trans (le_of_eq (by ring))

/-- Carbery–Wright for a log-concave weight `F` with bounded support, in positive dimension:
`(∫ F |f - x|^(q/d))^(1/q) · ∫_{|f - x| ≤ ε} F ≤ C max(q,1) ε^(1/d) (∫ F)^(1 + 1/q)` with
`C = cwNeedleConst`. -/
theorem logconcave_moment_sublevel_posQ {n : ℕ} (hn : 0 < n) (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / q) := by
  rcases hF.null_or_bounded hFb with hnull | ⟨M, hM⟩
  · have hz : ∀ g : (Fin n → ℝ) → ℝ, ∫ z, F z * g z = 0 := fun g =>
      integral_eq_zero_of_ae (by filter_upwards [hnull] with z hz; simp [hz])
    have h1 := hz (fun z => |f z - x| ^ (q / d))
    have h2 := hz (Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)))
    have h3 : ∫ z, F z = 0 := integral_eq_zero_of_ae hnull
    rw [h1, h2, h3]
    have hexp : 1 + 1 / q ≠ 0 := by positivity
    have hα : 1 / q ≠ 0 := by positivity
    simp only [Real.zero_rpow hα, Real.zero_rpow hexp, mul_zero, le_refl]
  · -- bounded case: `F` is integrable
    obtain ⟨D, hD⟩ := hFb.subset_closedBall (0 : Fin n → ℝ)
    have hFint : Integrable F := by
      refine (integrableOn_iff_integrable_of_support_subset hD).mp ?_
      refine Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne hFm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hF.1 z)]
      exact hM z
    have hI0 : 0 ≤ ∫ z, F z := integral_nonneg hF.1
    have hA0 : 0 ≤ (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) :=
      Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (hF.1 z)
        (Real.rpow_nonneg (abs_nonneg _) _)) _
    have hindm : Measurable
        (Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ))) :=
      measurable_const.indicator
        ((isClosed_le (by have := hf.1; fun_prop)
          continuous_const).measurableSet)
    -- the inequality at the `k`-th truncation
    have hk : ∀ k : ℕ, (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
        cwNeedleConst * max q 1 * (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) *
          (∫ z, F z) ^ (1 + 1 / q) := by
      intro k
      have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      set c : ℝ := cwNeedleConst * max q 1 * (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) with hc
      have hc0 : 0 ≤ c := by
        have := cwNeedleConst_nonneg
        positivity
      have hkls := kls_exponential_localization hn (fun z => |f z - x| ^ (q / d))
        (psiCutF f x ε ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) (fun _ => c)
        (((hf.1.sub continuous_const).abs).rpow_const (fun _ => Or.inr (by positivity)))
        (continuous_psiCutF hf.1 x ε _) continuous_const continuous_const
        (fun z => Real.rpow_nonneg (abs_nonneg _) _) (psiCutF_nonneg f x ε _) (fun _ => zero_le_one) (fun _ => hc0)
        (1 / q) 1 (by positivity) one_pos
        (fun a v _ γ L hL => needle_hypQ f d hd hq hf x ε hε _ hm a v γ L hL)
        F hF hFm hFb
      simp only [mul_one] at hkls
      rw [integral_mul_const, Real.rpow_one, Real.rpow_one] at hkls
      have hint1 : Integrable (fun z => F z * psiCutF f x ε ((k : ℝ) + 1) z) := by
        refine hFint.mul_bdd (c := 1)
          (continuous_psiCutF hf.1 x ε _).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (psiCutF_nonneg f x ε _ z)]
        exact psiCutF_le_one f x ε _ hm.le z
      have hint2 : Integrable (fun z => F z *
          Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) := by
        refine hFint.mul_bdd (c := 1) hindm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases h : z ∈ {z : Fin n → ℝ | |f z - x| ≤ ε} <;> simp [Set.indicator, h]
      have hmono : ∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε}
          (fun _ => (1 : ℝ)) z ≤ ∫ z, F z * psiCutF f x ε ((k : ℝ) + 1) z :=
        integral_mono hint2 hint1 fun z =>
          mul_le_mul_of_nonneg_left (indicator_le_psiCutF f x ε _ z) (hF.1 z)
      have hadd : (∫ z, F z) ^ (1 + 1 / q) =
          (∫ z, F z) ^ (1 / q) * (∫ z, F z) := by
        rw [Real.rpow_add' hI0 (by positivity), Real.rpow_one, mul_comm]
      calc _ ≤ (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
            ∫ z, F z * psiCutF f x ε ((k : ℝ) + 1) z := mul_le_mul_of_nonneg_left hmono hA0
        _ ≤ _ := hkls
        _ = _ := by rw [hadd]; ring
    -- let `k → ∞`
    have hlim : Filter.Tendsto (fun k : ℕ => cwNeedleConst * max q 1 *
        (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / q))
        Filter.atTop (nhds (cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) *
          (∫ z, F z) ^ (1 + 1 / q))) := by
      have h0 : Filter.Tendsto (fun k : ℕ => ε + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds ε) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ε
      have h1 := h0.rpow_const (p := 1 / (d : ℝ)) (Or.inl hε.ne')
      exact (h1.const_mul (cwNeedleConst * max q 1)).mul_const _
    exact ge_of_tendsto' hlim hk

/-- The dimension-`0` case. -/
theorem logconcave_moment_sublevel_zeroQ (F : (Fin 0 → ℝ) → ℝ) (hF : IsLogConcaveFun F)
    (f : (Fin 0 → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (x ε : ℝ) (hε : 0 < ε) :
    (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin 0 → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / q) := by
  obtain ⟨c, hcdef⟩ : ∃ c, ∀ z, f z = c := ⟨f 0, fun z => by rw [Subsingleton.elim z 0]⟩
  simp only [integral_fin_zero, hcdef]
  set f0 := F 0 with hf0
  have hf : 0 ≤ f0 := hF.1 0
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (1 : ℝ) ≤ cwNeedleConst := by
    unfold cwNeedleConst
    have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h5 : 1 ≤ Real.exp 1 ^ 5 := one_le_pow₀ this
    linarith
  have hKm : 1 ≤ cwNeedleConst * max q 1 := by
    have := le_max_right q 1
    nlinarith
  have hε0 : 0 ≤ ε ^ (1 / (d : ℝ)) := by positivity
  by_cases hc : |c - x| ≤ ε
  · simp only [Set.indicator, Set.mem_ofPred_eq, hc, ite_true, mul_one]
    have hmul : f0 ^ (1 / q) * f0 = f0 ^ (1 + 1 / q) := by
      rw [Real.rpow_add' hf (by positivity), Real.rpow_one]; ring
    have h1 : (f0 * |c - x| ^ (q / d)) ^ (1 / q) = f0 ^ (1 / q) * |c - x| ^ (1 / (d : ℝ)) := by
      rw [Real.mul_rpow hf (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _)]
      congr 2
      field_simp
    have h2 : |c - x| ^ (1 / (d : ℝ)) ≤ ε ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg _) hc (by positivity)
    rw [h1]
    have hp : 0 ≤ f0 ^ (1 / q) := Real.rpow_nonneg hf _
    calc f0 ^ (1 / q) * |c - x| ^ (1 / (d : ℝ)) * f0
        = (f0 ^ (1 / q) * f0) * |c - x| ^ (1 / (d : ℝ)) := by ring
      _ ≤ (f0 ^ (1 / q) * f0) * ε ^ (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 * ε ^ (1 / (d : ℝ)) * f0 ^ (1 + 1 / q) := by rw [hmul]; ring
      _ ≤ _ := by
          have : 0 ≤ ε ^ (1 / (d : ℝ)) * f0 ^ (1 + 1 / q) := by positivity
          nlinarith
  · simp only [Set.indicator, Set.mem_ofPred_eq, hc, ite_false, mul_zero]
    have : 0 ≤ cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * f0 ^ (1 + 1 / q) := by
      have := cwNeedleConst_nonneg; positivity
    simpa using this

/-- The inequality of `logconcave_moment_sublevel_posQ` in every dimension `n`, for log-concave
weights with bounded support. -/
theorem logconcave_moment_sublevel_bddQ {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hf : LinePolyDeg f d)
    (x ε : ℝ) (hε : 0 < ε) :
    (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact logconcave_moment_sublevel_zeroQ F hF f d hd hq x ε hε
  · exact logconcave_moment_sublevel_posQ hn F hF hFm hFb f d hd hq hf x ε hε

/-- **Carbery–Wright for log-concave densities, every `q > 0`** (Theorem 8 of Carbery–Wright,
with constant `C max(q,1)`): for every integrable log-concave `F`,
`(∫ F |f - x|^(q/d))^(1/q) · ∫_{|f - x| ≤ ε} F ≤ C max(q,1) ε^(1/d) (∫ F)^(1 + 1/q)`.
The proof truncates `F` to balls and lets the radius tend to infinity. -/
theorem logconcave_moment_sublevel_all {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F) (hFint : Integrable F)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / q) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hC : 0 ≤ cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  refine truncation_limit hF.1 hFint (fun z => |f z - x| ^ (q / d)) hEm (by positivity)
    (by positivity) hC fun R => ?_
  exact logconcave_moment_sublevel_bddQ (truncBall F R)
    (isLogConcaveFun_mul_indicator hF (convex_closedBall (0 : Fin n → ℝ) R))
    (measurable_truncBall hFm R) (isBounded_support_truncBall F R) f d hd hq hf x ε hε

/-- **Carbery–Wright for log-concave probability measures, every `q > 0`**:
`(∫ |f - x|^(q/d) dμ)^(1/q) · μ{|f - x| ≤ ε} ≤ C max(q,1) ε^(1/d)`, `C = cwNeedleConst`. -/
theorem logconcave_prob_moment_smallBall_all {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hμ : μ = volume.withDensity fun z => ENNReal.ofReal (F z))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) * μ.real {z : Fin n → ℝ | |f z - x| ≤ ε} ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) := by
  subst hμ
  have hlint : ∫⁻ z, ENNReal.ofReal (F z) = 1 := by
    have := measure_univ (μ := volume.withDensity fun z => ENNReal.ofReal (F z))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hFint : Integrable F := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hF.1 _)]
    rw [hlint]; exact ENNReal.one_lt_top
  have hI : ∫ z, F z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF.1)
      hFm.aestronglyMeasurable, hlint]; simp
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hmain := logconcave_moment_sublevel_all F hF hFm hFint f d hd hf x ε hε hq
  rw [hI, Real.one_rpow, mul_one] at hmain
  rw [integral_withDensity_real hFm hF.1]
  have hreal : (volume.withDensity fun z => ENNReal.ofReal (F z)).real
      {z : Fin n → ℝ | |f z - x| ≤ ε} =
      ∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z := by
    rw [← integral_withDensity_real hFm hF.1, integral_indicator_const (1 : ℝ) hEm, smul_eq_mul,
      mul_one]
  rw [hreal]
  exact hmain

/-- **Carbery–Wright for a closed bounded convex body, every `q > 0`**:
`(∫_K |f - x|^(q/d))^(1/q) · |{|f - x| ≤ ε} ∩ K| ≤ C max(q,1) ε^(1/d) |K|^(1 + 1/q)`. -/
theorem closedConvexBody_moment_smallBall_all {n : ℕ} (K : Set (Fin n → ℝ))
    (hKc : IsClosed K) (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (∫ z in K, |f z - x| ^ (q / d)) ^ (1 / q) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have hKm : MeasurableSet K := hKc.measurableSet
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hFint : Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hKcomp.measure_lt_top.ne)
  have hmain := logconcave_moment_sublevel_all (K.indicator fun _ => (1 : ℝ))
    (isLogConcaveFun_indicator hK) (measurable_const.indicator hKm) hFint f d hd hf x ε hε hq
  have e1 : ∀ g : (Fin n → ℝ) → ℝ, (∫ z, K.indicator (fun _ => (1 : ℝ)) z * g z) =
      ∫ z in K, g z := by
    intro g
    rw [← integral_indicator hKm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K <;> simp [Set.indicator, hz]
  have e2 : (∫ z, K.indicator (fun _ => (1 : ℝ)) z) = volume.real K := by
    rw [integral_indicator_const (1 : ℝ) hKm, smul_eq_mul, mul_one]
  have e3 : (∫ z, K.indicator (fun _ => (1 : ℝ)) z *
      Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) =
      volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) := by
    rw [e1, setIntegral_indicator_one_eq' _ _ _ hEm]
  rw [e1, e2, e3] at hmain
  exact hmain

/-- **Carbery–Wright for a bounded convex body, every `q > 0`** (Theorem 8 of Carbery–Wright
for Lebesgue measure on `K`): for any `f` with `LinePolyDeg f d`, e.g. multilinear polynomials
and `MvPolynomial`s of total degree at most `d`,
`(∫_K |f - x|^(q/d))^(1/q) · |{|f - x| ≤ ε} ∩ K| ≤ C max(q,1) ε^(1/d) |K|^(1 + 1/q)`.
For `volume K = 1` the right side is `C max(q,1) ε^(1/d)`. -/
theorem convexBody_moment_smallBall_all {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (∫ z in K, |f z - x| ^ (q / d)) ^ (1 / q) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have h := convex_ae_eq_closure hK
  have hs : ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) =ᵐ[volume]
      ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ closure K) := by
    filter_upwards [h] with z hz
    simp only [Set.mem_inter_iff, hz]
  have := closedConvexBody_moment_smallBall_all (closure K) isClosed_closure hK.closure
    hKb.closure f d hd hf x ε hε hq
  rwa [← setIntegral_congr_set h, ← measureReal_congr h,
    ← measureReal_congr hs] at this

end

end CarberyWright
end
end Gaussian
