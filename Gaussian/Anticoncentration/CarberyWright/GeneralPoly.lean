import Gaussian.Anticoncentration.CarberyWright.LogConcave
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Carbery–Wright second-moment/sublevel inequality for general polynomial type

`logconcave_secondMoment_sublevel` is stated for `MultilinearPoly`. Its proof uses only that
`f` is continuous and that its restriction to every line is a real polynomial of degree at most
`d`. This module names that property (`LinePolyDeg`), proves it for `MultilinearPoly` and for
`MvPolynomial` of total degree at most `d`, and proves the log-concave inequality
`logconcave_secondMoment_sublevelG` for every such `f` (for example `x₁ ^ d`, which is not
multilinear).
-/

namespace Gaussian
section
namespace CarberyWright
open Boolean

open _root_.MeasureTheory Polynomial

noncomputable section

/-- `f : ℝⁿ → ℝ` is continuous and restricts to a real polynomial of degree at most `d` on every
line. -/
def LinePolyDeg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (d : ℕ) : Prop :=
  Continuous f ∧ ∀ a v : Fin n → ℝ,
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t : ℝ, f (a + t • v) = P.eval t

/-- Continuous majorant of the sublevel indicator `1_{|f - x| ≤ ε}`, supported in
`{|f - x| < ε + 1/m}`. -/
def psiCutF {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x ε m : ℝ) (z : Fin n → ℝ) : ℝ :=
  max 0 (1 - m * max 0 (|f z - x| - ε))


theorem continuous_psiCutF {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (x ε m : ℝ) :
    Continuous (psiCutF f x ε m) := by
  unfold psiCutF
  fun_prop

theorem psiCutF_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x ε m : ℝ) (z : Fin n → ℝ) :
    0 ≤ psiCutF f x ε m z := le_max_left _ _

theorem psiCutF_le_one {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x ε m : ℝ) (hm : 0 ≤ m)
    (z : Fin n → ℝ) : psiCutF f x ε m z ≤ 1 := by
  unfold psiCutF
  refine max_le zero_le_one ?_
  have : 0 ≤ m * max 0 (|f z - x| - ε) := mul_nonneg hm (le_max_left _ _)
  linarith

theorem indicator_le_psiCutF {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x ε m : ℝ) (z : Fin n → ℝ) :
    Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z ≤
      psiCutF f x ε m z := by
  by_cases h : |f z - x| ≤ ε
  · simp [Set.indicator, h, psiCutF]
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]
    exact psiCutF_nonneg f x ε m z

theorem psiCutF_le_indicator {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x ε m : ℝ) (hm : 0 < m)
    (z : Fin n → ℝ) :
    psiCutF f x ε m z ≤
      Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε + 1 / m} (fun _ => (1 : ℝ)) z := by
  by_cases h : |f z - x| ≤ ε + 1 / m
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_true]
    exact psiCutF_le_one f x ε m hm.le z
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]
    have h1 : 1 / m < |f z - x| - ε := by linarith [not_le.mp h]
    have h2 : max 0 (|f z - x| - ε) = |f z - x| - ε :=
      max_eq_right (by have : 0 < 1 / m := by positivity
                       linarith)
    have h3 : 1 < m * (|f z - x| - ε) := by
      have := (div_lt_iff₀ hm).mp h1
      linarith [mul_comm m (|f z - x| - ε)]
    unfold psiCutF
    rw [h2]
    exact max_le le_rfl (by linarith)

/-- The one-dimensional inequality that `kls_exponential_localization` requires, for the
Carbery–Wright test functions at `s = 2d`: on every needle (base point `a`, direction `v`,
exponential rate `γ`, length `L`), `(∫ (f - x)²)^(1/2d) · ∫ psiCutF f x ε m` is at most
`(∫ 1)^(1/2d) · ∫ C d (ε + 1/m)^(1/d)`. -/
theorem needle_hypG {n : ℕ} (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hq : LinePolyDeg f d)
    (x ε : ℝ) (hε : 0 < ε) (m : ℝ) (hm : 0 < m) (a v : Fin n → ℝ) (γ L : ℝ) (hL : 0 ≤ L) :
    needleIntegral (fun z => (f z - x) ^ 2) a v γ L ^ (1 / (2 * (d : ℝ))) *
        needleIntegral (psiCutF f x ε m) a v γ L ^ (1 : ℝ) ≤
      needleIntegral (fun _ => (1 : ℝ)) a v γ L ^ (1 / (2 * (d : ℝ))) *
        needleIntegral
          (fun _ => cwNeedleConst * (d : ℝ) * (ε + 1 / m) ^ (1 / (d : ℝ))) a v γ L ^ (1 : ℝ) := by
  obtain ⟨P, hPd, hP⟩ := hq.2 a v
  set P' : Polynomial ℝ := P - Polynomial.C x with hP'
  have hP'd : P'.natDegree ≤ d := by rw [hP', Polynomial.natDegree_sub_C]; exact hPd
  have hline : ∀ t : ℝ, f (a + t • v) - x = P'.eval t := by
    intro t; simp [hP', hP]
  set η : ℝ := ε + 1 / m with hη
  have hηpos : 0 < η := by positivity
  have hU := needle_secondMoment_sublevel P' d hd hP'd γ L η hL hηpos
  set Z : ℝ := ∫ t in Set.Icc (0 : ℝ) L, Real.exp (γ * t) with hZ
  have hZ0 : 0 ≤ Z := setIntegral_nonneg measurableSet_Icc fun t _ => (Real.exp_pos _).le
  have hE : MeasurableSet {s : ℝ | |P'.eval s| ≤ η} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h1 : needleIntegral (fun z => (f z - x) ^ 2) a v γ L =
      ∫ t in Set.Icc (0 : ℝ) L, (P'.eval t) ^ 2 * Real.exp (γ * t) := by
    simp only [needleIntegral, hline]
  have h3 : needleIntegral (fun _ => (1 : ℝ)) a v γ L = Z := by
    simp [needleIntegral, hZ]
  have h4 : needleIntegral
      (fun _ => cwNeedleConst * (d : ℝ) * (ε + 1 / m) ^ (1 / (d : ℝ))) a v γ L =
      cwNeedleConst * (d : ℝ) * η ^ (1 / (d : ℝ)) * Z := by
    simp only [needleIntegral, hZ]
    rw [integral_const_mul]
  have h2 : needleIntegral (psiCutF f x ε m) a v γ L ≤
      ∫ t in Set.Icc (0 : ℝ) L,
        Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t * Real.exp (γ * t) := by
    unfold needleIntegral
    have hc : Continuous fun t : ℝ => Real.exp (γ * t) := by fun_prop
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
    · have := continuous_psiCutF hq.1 x ε m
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
  have hA0 : 0 ≤ (∫ t in Set.Icc (0 : ℝ) L, (P'.eval t) ^ 2 * Real.exp (γ * t)) ^
      (1 / (2 * (d : ℝ))) :=
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ => by positivity) _
  have hadd : Z ^ (1 + 1 / (2 * (d : ℝ))) = Z ^ (1 / (2 * (d : ℝ))) * Z := by
    rw [Real.rpow_add' hZ0 (by positivity), Real.rpow_one, mul_comm]
  rw [hadd] at hU
  calc _ ≤ (∫ t in Set.Icc (0 : ℝ) L, (P'.eval t) ^ 2 * Real.exp (γ * t)) ^
          (1 / (2 * (d : ℝ))) *
        ∫ t in Set.Icc (0 : ℝ) L,
          Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t * Real.exp (γ * t) :=
        mul_le_mul_of_nonneg_left h2 hA0
    _ ≤ _ := hU.trans (le_of_eq (by ring))

/-- The inequality of `logconcave_secondMoment_sublevelG` in positive dimension. -/
theorem logconcave_secondMoment_sublevel_posG {n : ℕ} (hn : 0 < n) (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hq : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  rcases hF.null_or_bounded hFb with hnull | ⟨M, hM⟩
  · have hz : ∀ g : (Fin n → ℝ) → ℝ, ∫ z, F z * g z = 0 := fun g =>
      integral_eq_zero_of_ae (by filter_upwards [hnull] with z hz; simp [hz])
    have h1 := hz (fun z => (f z - x) ^ 2)
    have h2 := hz (Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)))
    have h3 : ∫ z, F z = 0 := integral_eq_zero_of_ae hnull
    rw [h1, h2, h3]
    have hexp : 1 + 1 / (2 * (d : ℝ)) ≠ 0 := by positivity
    have hα : 1 / (2 * (d : ℝ)) ≠ 0 := by positivity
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
    have hA0 : 0 ≤ (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (hF.1 z) (sq_nonneg _)) _
    have hindm : Measurable
        (Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ))) :=
      measurable_const.indicator
        ((isClosed_le (by have := hq.1; fun_prop)
          continuous_const).measurableSet)
    -- the inequality at the `k`-th truncation
    have hk : ∀ k : ℕ, (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
        cwNeedleConst * (d : ℝ) * (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) *
          (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
      intro k
      have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      set c : ℝ := cwNeedleConst * (d : ℝ) * (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) with hc
      have hc0 : 0 ≤ c := by
        have := cwNeedleConst_nonneg
        positivity
      have hkls := kls_exponential_localization hn (fun z => (f z - x) ^ 2)
        (psiCutF f x ε ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) (fun _ => c)
        (by have := hq.1; fun_prop)
        (continuous_psiCutF hq.1 x ε _) continuous_const continuous_const
        (fun z => sq_nonneg _) (psiCutF_nonneg f x ε _) (fun _ => zero_le_one) (fun _ => hc0)
        (1 / (2 * (d : ℝ))) 1 (by positivity) one_pos
        (fun a v _ γ L hL => needle_hypG f d hd hq x ε hε _ hm a v γ L hL)
        F hF hFm hFb
      simp only [mul_one] at hkls
      rw [integral_mul_const, Real.rpow_one, Real.rpow_one] at hkls
      have hint1 : Integrable (fun z => F z * psiCutF f x ε ((k : ℝ) + 1) z) := by
        refine hFint.mul_bdd (c := 1)
          (continuous_psiCutF hq.1 x ε _).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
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
      have hadd : (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) =
          (∫ z, F z) ^ (1 / (2 * (d : ℝ))) * (∫ z, F z) := by
        rw [Real.rpow_add' hI0 (by positivity), Real.rpow_one, mul_comm]
      calc _ ≤ (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
            ∫ z, F z * psiCutF f x ε ((k : ℝ) + 1) z := mul_le_mul_of_nonneg_left hmono hA0
        _ ≤ _ := hkls
        _ = _ := by rw [hadd]; ring
    -- let `k → ∞`
    have hlim : Filter.Tendsto (fun k : ℕ => cwNeedleConst * (d : ℝ) *
        (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))))
        Filter.atTop (nhds (cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
          (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))))) := by
      have h0 : Filter.Tendsto (fun k : ℕ => ε + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds ε) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ε
      have h1 := h0.rpow_const (p := 1 / (d : ℝ)) (Or.inl hε.ne')
      exact (h1.const_mul (cwNeedleConst * (d : ℝ))).mul_const _
    exact ge_of_tendsto' hlim hk

/-- The dimension-`0` case of `logconcave_secondMoment_sublevelG`. -/
theorem logconcave_secondMoment_sublevel_zeroG (F : (Fin 0 → ℝ) → ℝ)
    (hF : IsLogConcaveFun F)
    (f : (Fin 0 → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (x ε : ℝ) (hε : 0 < ε) :
    (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin 0 → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  obtain ⟨c, hcdef⟩ : ∃ c, ∀ z, f z = c := ⟨f 0, fun z => by rw [Subsingleton.elim z 0]⟩
  simp only [integral_fin_zero, hcdef]
  set f0 := F 0 with hf0
  have hf : 0 ≤ f0 := hF.1 0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : (1 : ℝ) ≤ cwNeedleConst := by
    unfold cwNeedleConst
    have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h5 : 1 ≤ Real.exp 1 ^ 5 := one_le_pow₀ this
    linarith
  have hKd : 1 ≤ cwNeedleConst * (d : ℝ) := by nlinarith
  by_cases hc : |c - x| ≤ ε
  · simp only [Set.indicator, Set.mem_ofPred_eq, hc, ite_true, mul_one]
    have hmul : f0 ^ (1 / (2 * (d : ℝ))) * f0 = f0 ^ (1 + 1 / (2 * (d : ℝ))) := by
      rw [Real.rpow_add' hf (by positivity), Real.rpow_one]; ring
    have h1 : (f0 * (c - x) ^ 2) ^ (1 / (2 * (d : ℝ))) =
        f0 ^ (1 / (2 * (d : ℝ))) * |c - x| ^ (1 / (d : ℝ)) := by
      rw [Real.mul_rpow hf (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 2
      push_cast
      field_simp
    have h2 : |c - x| ^ (1 / (d : ℝ)) ≤ ε ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (abs_nonneg _) hc (by positivity)
    rw [h1]
    have hp : 0 ≤ f0 ^ (1 / (2 * (d : ℝ))) := Real.rpow_nonneg hf _
    have hq0 : 0 ≤ ε ^ (1 / (d : ℝ)) := Real.rpow_nonneg hε.le _
    calc f0 ^ (1 / (2 * (d : ℝ))) * |c - x| ^ (1 / (d : ℝ)) * f0
        = (f0 ^ (1 / (2 * (d : ℝ))) * f0) * |c - x| ^ (1 / (d : ℝ)) := by ring
      _ ≤ (f0 ^ (1 / (2 * (d : ℝ))) * f0) * ε ^ (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 * ε ^ (1 / (d : ℝ)) * f0 ^ (1 + 1 / (2 * (d : ℝ))) := by rw [hmul]; ring
      _ ≤ _ := by
          have : 0 ≤ ε ^ (1 / (d : ℝ)) * f0 ^ (1 + 1 / (2 * (d : ℝ))) := by positivity
          nlinarith
  · have : Set.indicator {z : Fin 0 → ℝ | |c - x| ≤ ε} (fun _ => (1 : ℝ)) 0 = 0 := by
      simp [Set.indicator, hc]
    simp only [Set.indicator, Set.mem_ofPred_eq, hc, ite_false, mul_zero]
    have : 0 ≤ cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        f0 ^ (1 + 1 / (2 * (d : ℝ))) := by positivity
    simpa using this

/-- Carbery–Wright at `s = 2d` for a log-concave weight `F` with bounded support and any `f` with
`LinePolyDeg f d`:
`(∫ F (f - x)²)^(1/2d) · ∫_{|f - x| ≤ ε} F ≤ C d ε^(1/d) (∫ F)^(1 + 1/2d)`,
`C = cwNeedleConst`. -/
theorem logconcave_secondMoment_sublevelG {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hq : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact logconcave_secondMoment_sublevel_zeroG F hF f d hd x ε hε
  · exact logconcave_secondMoment_sublevel_posG hn F hF hFm hFb f d hd hq x ε hε


/-- Multilinear polynomials of degree at most `d` satisfy `LinePolyDeg`. -/
theorem linePolyDeg_multilinear {n : ℕ} (q : MultilinearPoly n) (d : ℕ)
    (hq : q.hasDegreeAtMost d) : LinePolyDeg (fun z => q.eval z) d :=
  ⟨continuous_multilinear_eval q, fun a v => exists_line_poly q d hq a v⟩

/-- Restriction of an `MvPolynomial` to a line, as a one-variable polynomial. -/
def mvLinePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a v : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i => (C (a i) + C (v i) * X : ℝ[X])) p

theorem eval_mvLinePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a v : Fin n → ℝ) (t : ℝ) :
    (mvLinePoly p a v).eval t = MvPolynomial.eval (a + t • v) p := by
  have h := MvPolynomial.comp_aeval (R := ℝ) (σ := Fin n) (S₁ := ℝ[X]) (B := ℝ)
    (fun i => (C (a i) + C (v i) * X : ℝ[X])) (Polynomial.aeval t)
  have h2 := congrArg (fun φ => φ p) h
  simp only [AlgHom.comp_apply] at h2
  have e1 : (Polynomial.aeval t) (MvPolynomial.aeval (fun i => (C (a i) + C (v i) * X : ℝ[X])) p) =
      (mvLinePoly p a v).eval t := by
    simp [mvLinePoly, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [← e1, h2, MvPolynomial.aeval_eq_eval₂Hom]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval]
  congr 1
  funext r
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem natDegree_mvLinePoly_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a v : Fin n → ℝ) :
    (mvLinePoly p a v).natDegree ≤ p.totalDegree := by
  unfold mvLinePoly
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℝ ℝ[X] (p.coeff m)).natDegree = 0 := by simp
  rw [h1, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => ?_
  refine (natDegree_pow_le).trans ?_
  have := natDegree_affine_factor_le (a i) (v i)
  nlinarith

/-- `MvPolynomial`s of total degree at most `d` satisfy `LinePolyDeg`. -/
theorem linePolyDeg_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hp : p.totalDegree ≤ d) : LinePolyDeg (fun z => MvPolynomial.eval z p) d :=
  ⟨MvPolynomial.continuous_eval p, fun a v =>
    ⟨mvLinePoly p a v, (natDegree_mvLinePoly_le p a v).trans hp, fun t =>
      (eval_mvLinePoly p a v t).symm⟩⟩

end

end CarberyWright
end
end Gaussian
