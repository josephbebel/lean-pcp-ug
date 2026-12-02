import Gaussian.Anticoncentration.KLS.Localization
import Gaussian.Anticoncentration.Needle.Arbitrary
import Gaussian.Anticoncentration.CarberyWright.Line

/-!
# Carbery–Wright second-moment/sublevel inequality for compactly supported log-concave weights

For a log-concave weight `F` with bounded support and a multilinear polynomial `q` of degree at
most `d`, `logconcave_secondMoment_sublevel` proves
`(∫ F (q - x)²)^(1/2d) · ∫_{|q - x| ≤ ε} F ≤ C d ε^(1/d) (∫ F)^(1 + 1/2d)`, `C = cwNeedleConst`.
The proof applies the Kannan–Lovász–Simonovits (KLS) localization lemma
`kls_exponential_localization` with `f₁ = (q - x)²`, `f₂` a continuous majorant of the sublevel
indicator, `f₃ = 1` and `f₄` a constant, using the one-dimensional inequality on each needle.
-/

namespace Gaussian
section
namespace CarberyWright
open Boolean

open _root_.MeasureTheory

noncomputable section

theorem continuous_multilinear_eval {n : ℕ} (q : MultilinearPoly n) :
    Continuous fun z : Fin n → ℝ => q.eval z := by
  unfold MultilinearPoly.eval
  fun_prop

/-- Continuous majorant of the sublevel indicator `1_{|q - x| ≤ ε}`, supported in
`{|q - x| < ε + 1/m}`. -/
def psiCut {n : ℕ} (q : MultilinearPoly n) (x ε m : ℝ) (z : Fin n → ℝ) : ℝ :=
  max 0 (1 - m * max 0 (|q.eval z - x| - ε))

theorem continuous_psiCut {n : ℕ} (q : MultilinearPoly n) (x ε m : ℝ) :
    Continuous (psiCut q x ε m) := by
  unfold psiCut
  have := continuous_multilinear_eval q
  fun_prop

theorem psiCut_nonneg {n : ℕ} (q : MultilinearPoly n) (x ε m : ℝ) (z : Fin n → ℝ) :
    0 ≤ psiCut q x ε m z := le_max_left _ _

theorem psiCut_le_one {n : ℕ} (q : MultilinearPoly n) (x ε m : ℝ) (hm : 0 ≤ m)
    (z : Fin n → ℝ) : psiCut q x ε m z ≤ 1 := by
  unfold psiCut
  refine max_le zero_le_one ?_
  have : 0 ≤ m * max 0 (|q.eval z - x| - ε) := mul_nonneg hm (le_max_left _ _)
  linarith

theorem indicator_le_psiCut {n : ℕ} (q : MultilinearPoly n) (x ε m : ℝ) (z : Fin n → ℝ) :
    Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)) z ≤
      psiCut q x ε m z := by
  by_cases h : |q.eval z - x| ≤ ε
  · simp [Set.indicator, h, psiCut]
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]
    exact psiCut_nonneg q x ε m z

theorem psiCut_le_indicator {n : ℕ} (q : MultilinearPoly n) (x ε m : ℝ) (hm : 0 < m)
    (z : Fin n → ℝ) :
    psiCut q x ε m z ≤
      Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε + 1 / m} (fun _ => (1 : ℝ)) z := by
  by_cases h : |q.eval z - x| ≤ ε + 1 / m
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_true]
    exact psiCut_le_one q x ε m hm.le z
  · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]
    have h1 : 1 / m < |q.eval z - x| - ε := by linarith [not_le.mp h]
    have h2 : max 0 (|q.eval z - x| - ε) = |q.eval z - x| - ε :=
      max_eq_right (by have : 0 < 1 / m := by positivity
                       linarith)
    have h3 : 1 < m * (|q.eval z - x| - ε) := by
      have := (div_lt_iff₀ hm).mp h1
      linarith [mul_comm m (|q.eval z - x| - ε)]
    unfold psiCut
    rw [h2]
    exact max_le le_rfl (by linarith)

/-- The one-dimensional inequality that `kls_exponential_localization` requires, for the
Carbery–Wright test functions at `s = 2d`: on every needle (base point `a`, direction `v`,
exponential rate `γ`, length `L`), `(∫ (q - x)²)^(1/2d) · ∫ psiCut q x ε m` is at most
`(∫ 1)^(1/2d) · ∫ C d (ε + 1/m)^(1/d)`. -/
theorem needle_hyp {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hd : 0 < d) (hq : q.hasDegreeAtMost d)
    (x ε : ℝ) (hε : 0 < ε) (m : ℝ) (hm : 0 < m) (a v : Fin n → ℝ) (γ L : ℝ) (hL : 0 ≤ L) :
    needleIntegral (fun z => (q.eval z - x) ^ 2) a v γ L ^ (1 / (2 * (d : ℝ))) *
        needleIntegral (psiCut q x ε m) a v γ L ^ (1 : ℝ) ≤
      needleIntegral (fun _ => (1 : ℝ)) a v γ L ^ (1 / (2 * (d : ℝ))) *
        needleIntegral
          (fun _ => cwNeedleConst * (d : ℝ) * (ε + 1 / m) ^ (1 / (d : ℝ))) a v γ L ^ (1 : ℝ) := by
  obtain ⟨P, hPd, hP⟩ := exists_line_poly q d hq a v
  set P' : Polynomial ℝ := P - Polynomial.C x with hP'
  have hP'd : P'.natDegree ≤ d := by rw [hP', Polynomial.natDegree_sub_C]; exact hPd
  have hline : ∀ t : ℝ, q.eval (a + t • v) - x = P'.eval t := by
    intro t; simp [hP', hP]
  set η : ℝ := ε + 1 / m with hη
  have hηpos : 0 < η := by positivity
  have hU := needle_secondMoment_sublevel P' d hd hP'd γ L η hL hηpos
  set Z : ℝ := ∫ t in Set.Icc (0 : ℝ) L, Real.exp (γ * t) with hZ
  have hZ0 : 0 ≤ Z := setIntegral_nonneg measurableSet_Icc fun t _ => (Real.exp_pos _).le
  have hE : MeasurableSet {s : ℝ | |P'.eval s| ≤ η} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h1 : needleIntegral (fun z => (q.eval z - x) ^ 2) a v γ L =
      ∫ t in Set.Icc (0 : ℝ) L, (P'.eval t) ^ 2 * Real.exp (γ * t) := by
    simp only [needleIntegral, hline]
  have h3 : needleIntegral (fun _ => (1 : ℝ)) a v γ L = Z := by
    simp [needleIntegral, hZ]
  have h4 : needleIntegral
      (fun _ => cwNeedleConst * (d : ℝ) * (ε + 1 / m) ^ (1 / (d : ℝ))) a v γ L =
      cwNeedleConst * (d : ℝ) * η ^ (1 / (d : ℝ)) * Z := by
    simp only [needleIntegral, hZ]
    rw [integral_const_mul]
  have h2 : needleIntegral (psiCut q x ε m) a v γ L ≤
      ∫ t in Set.Icc (0 : ℝ) L,
        Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t * Real.exp (γ * t) := by
    unfold needleIntegral
    have hc : Continuous fun t : ℝ => Real.exp (γ * t) := by fun_prop
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
    · have := continuous_psiCut q x ε m
      exact (by fun_prop : Continuous fun t : ℝ =>
        psiCut q x ε m (a + t • v) * Real.exp (γ * t)).integrableOn_Icc
    · have : (fun t : ℝ => Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun _ => (1 : ℝ)) t *
          Real.exp (γ * t)) =
          Set.indicator {s : ℝ | |P'.eval s| ≤ η} (fun t => Real.exp (γ * t)) := by
        ext t; by_cases h : t ∈ {s : ℝ | |P'.eval s| ≤ η} <;> simp [Set.indicator, h]
      rw [this]
      exact hc.integrableOn_Icc.indicator hE
    · intro t _
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine (psiCut_le_indicator q x ε m hm (a + t • v)).trans (le_of_eq ?_)
      by_cases h : |P'.eval t| ≤ η
      · have h' : |q.eval (a + t • v) - x| ≤ ε + 1 / m := by rw [hline]; exact h
        rw [Set.indicator_of_mem (show a + t • v ∈ {z : Fin n → ℝ | |q.eval z - x| ≤ ε + 1 / m}
          from h'), Set.indicator_of_mem (show t ∈ {s : ℝ | |P'.eval s| ≤ η} from h)]
      · have h' : ¬ |q.eval (a + t • v) - x| ≤ ε + 1 / m := by rw [hline]; exact h
        rw [Set.indicator_of_notMem (show a + t • v ∉ {z : Fin n → ℝ | |q.eval z - x| ≤ ε + 1 / m}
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

/-- The inequality of `logconcave_secondMoment_sublevel` in positive dimension. -/
theorem logconcave_secondMoment_sublevel_pos {n : ℕ} (hn : 0 < n) (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (q : MultilinearPoly n) (d : ℕ) (hd : 0 < d) (hq : q.hasDegreeAtMost d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, F z * (q.eval z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  rcases hF.null_or_bounded hFb with hnull | ⟨M, hM⟩
  · have hz : ∀ g : (Fin n → ℝ) → ℝ, ∫ z, F z * g z = 0 := fun g =>
      integral_eq_zero_of_ae (by filter_upwards [hnull] with z hz; simp [hz])
    have h1 := hz (fun z => (q.eval z - x) ^ 2)
    have h2 := hz (Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)))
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
    have hA0 : 0 ≤ (∫ z, F z * (q.eval z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (hF.1 z) (sq_nonneg _)) _
    have hindm : Measurable
        (Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ))) :=
      measurable_const.indicator
        ((isClosed_le (by have := continuous_multilinear_eval q; fun_prop)
          continuous_const).measurableSet)
    -- the inequality at the `k`-th truncation
    have hk : ∀ k : ℕ, (∫ z, F z * (q.eval z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
        cwNeedleConst * (d : ℝ) * (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) *
          (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
      intro k
      have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      set c : ℝ := cwNeedleConst * (d : ℝ) * (ε + 1 / ((k : ℝ) + 1)) ^ (1 / (d : ℝ)) with hc
      have hc0 : 0 ≤ c := by
        have := cwNeedleConst_nonneg
        positivity
      have hkls := kls_exponential_localization hn (fun z => (q.eval z - x) ^ 2)
        (psiCut q x ε ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) (fun _ => c)
        (by have := continuous_multilinear_eval q; fun_prop)
        (continuous_psiCut q x ε _) continuous_const continuous_const
        (fun z => sq_nonneg _) (psiCut_nonneg q x ε _) (fun _ => zero_le_one) (fun _ => hc0)
        (1 / (2 * (d : ℝ))) 1 (by positivity) one_pos
        (fun a v _ γ L hL => needle_hyp q d hd hq x ε hε _ hm a v γ L hL)
        F hF hFm hFb
      simp only [mul_one] at hkls
      rw [integral_mul_const, Real.rpow_one, Real.rpow_one] at hkls
      have hint1 : Integrable (fun z => F z * psiCut q x ε ((k : ℝ) + 1) z) := by
        refine hFint.mul_bdd (c := 1)
          (continuous_psiCut q x ε _).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (psiCut_nonneg q x ε _ z)]
        exact psiCut_le_one q x ε _ hm.le z
      have hint2 : Integrable (fun z => F z *
          Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)) z) := by
        refine hFint.mul_bdd (c := 1) hindm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases h : z ∈ {z : Fin n → ℝ | |q.eval z - x| ≤ ε} <;> simp [Set.indicator, h]
      have hmono : ∫ z, F z * Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
          (fun _ => (1 : ℝ)) z ≤ ∫ z, F z * psiCut q x ε ((k : ℝ) + 1) z :=
        integral_mono hint2 hint1 fun z =>
          mul_le_mul_of_nonneg_left (indicator_le_psiCut q x ε _ z) (hF.1 z)
      have hadd : (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) =
          (∫ z, F z) ^ (1 / (2 * (d : ℝ))) * (∫ z, F z) := by
        rw [Real.rpow_add' hI0 (by positivity), Real.rpow_one, mul_comm]
      calc _ ≤ (∫ z, F z * (q.eval z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
            ∫ z, F z * psiCut q x ε ((k : ℝ) + 1) z := mul_le_mul_of_nonneg_left hmono hA0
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

/-- In dimension `0` the integral over `Fin 0 → ℝ` is evaluation at the unique point. -/
theorem integral_fin_zero (g : (Fin 0 → ℝ) → ℝ) : ∫ z, g z = g 0 := by
  rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 by
    rw [volume_pi, Measure.pi_of_empty]
    congr 1
    exact Subsingleton.elim _ _]
  exact integral_dirac g 0

theorem eval_fin_zero (q : MultilinearPoly 0) (z : Fin 0 → ℝ) : q.eval z = q.coeff ∅ := by
  unfold MultilinearPoly.eval
  rw [Fintype.sum_unique, show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
  simp

/-- The dimension-`0` case of `logconcave_secondMoment_sublevel`. -/
theorem logconcave_secondMoment_sublevel_zero (F : (Fin 0 → ℝ) → ℝ)
    (hF : IsLogConcaveFun F)
    (q : MultilinearPoly 0) (d : ℕ) (hd : 0 < d) (x ε : ℝ) (hε : 0 < ε) :
    (∫ z, F z * (q.eval z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin 0 → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  simp only [integral_fin_zero, eval_fin_zero]
  set c := q.coeff ∅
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

/-- Carbery–Wright at `s = 2d` for a log-concave weight `F` with bounded support and a multilinear
polynomial `q` of degree at most `d`:
`(∫ F (q - x)²)^(1/2d) · ∫_{|q - x| ≤ ε} F ≤ C d ε^(1/d) (∫ F)^(1 + 1/2d)`,
`C = cwNeedleConst`. -/
theorem logconcave_secondMoment_sublevel {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (q : MultilinearPoly n) (d : ℕ) (hd : 0 < d) (hq : q.hasDegreeAtMost d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, F z * (q.eval z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |q.eval z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact logconcave_secondMoment_sublevel_zero F hF q d hd x ε hε
  · exact logconcave_secondMoment_sublevel_pos hn F hF hFm hFb q d hd hq x ε hε

end

end CarberyWright
end
end Gaussian
