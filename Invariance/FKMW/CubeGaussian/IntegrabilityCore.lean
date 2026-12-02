import Invariance.FKMW.CubeGaussian.Moments.Integrable
import ForMathlib.MeasureTheory.IntegrablePow
import Invariance.FKMW.CubeGaussian.Lindeberg.PolySplitDerivative
import Invariance.FKMW.PolySplit.AsPoly
import Invariance.FKMW.PolySplit.Fourth.OneStepCore
import Mathlib.Analysis.MeanInequalities
open Finset

/-!
# Integrability lemmas for the cube-to-Gaussian Lindeberg telescope

Measurability and integrability on the common space `CubeGaussian.μ` of the quantities appearing
in the Lindeberg replacement argument: polynomial evaluations at hybrid inputs (`replaceOn`), the
split `poly = polySplitA + polySplitB · x_k` and its moments, bounded test functions of these, and
the first- and second-order Taylor terms `ψ'(A) · B · Z_k` and `ψ''(A) · B² · Z_k² / 2`. They
discharge the integrability side conditions of the single-swap and telescope estimates.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace MultilinearPoly
open Boolean

/-! Measurability of `Boolean.MultilinearPoly.eval` as a finite sum/product. -/

lemma measurable_eval {n : ℕ} (p : MultilinearPoly n) :
    Measurable (fun z : Fin n → ℝ => p.eval z) := by
  classical
  unfold MultilinearPoly.eval
  fun_prop

end MultilinearPoly

namespace CubeGaussian
open Boolean Slice

variable {n : ℕ}

/-! ### Helper bounds -/

lemma integrable_const_one_on_μ (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    Integrable (fun _ : Ω n => (1 : ℝ)) (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  simp only [enorm_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true, integrable_const_enorm]

lemma integrable_abs_pow_four_replaceOn_coord (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
      (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ))
      (μ (n := n) p0) := by
  have h :=
    integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) (m := 4)
  -- Even power: `|t|^4 = t^4`.
  refine h.congr ?_
  filter_upwards with ω
  simp only [abs_pow_four_eq_pow_four]

/-! ### `polySplitB` fourth-moment integrability -/

lemma integrable_abs_polySplitB_pow_four_replaceOn
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (k : Fin n) (s : Finset (Fin n)) :
    Integrable (fun ω : Ω n =>
      |Lindeberg.polySplitB poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (4 : ℕ))
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  -- Rewrite `polySplitB` as evaluation of `discreteDerivativePoly`.
  let q : MultilinearPoly n := discreteDerivativePoly poly k
  have hq4 :
      Integrable (fun ω : Ω n =>
        (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ))
        (μ (n := n) p0) := by
    simpa using
      (integrable_eval_replaceOn_pow_four (n := n) (p0 := p0) hp0 hp1 (s := s) (q := q))
  have hpoly :
      (fun ω : Ω n =>
          Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        =
      (fun ω : Ω n =>
          q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
    funext ω
    simpa [q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k) (x := fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
  -- Switch to `|·|^4`.
  refine hq4.congr ?_
  filter_upwards with ω
  have hω := congrFun hpoly ω
  simp [hω, abs_pow_four_eq_pow_four]

/-! ### Measurability helpers -/

lemma measurable_replaceOn_pi (p0 : ℝ) (s : Finset (Fin n)) :
    Measurable (fun ω : Ω n => fun i : Fin n =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
  classical
  refine
    Measurable.of_eval
      (X := fun _ : Fin n => ℝ)
      (f := fun ω : Ω n => fun i : Fin n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ?_
  intro i
  simpa using (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := i))

lemma measurable_poly_eval_replaceOn (poly : MultilinearPoly n) (p0 : ℝ) (s : Finset (Fin n)) :
    Measurable (fun ω : Ω n =>
      poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
  have hpi :
      Measurable (fun ω : Ω n => fun i : Fin n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) :=
    measurable_replaceOn_pi (n := n) (p0 := p0) (s := s)
  simpa [Function.comp_def] using (MultilinearPoly.measurable_eval (n := n) poly).comp hpi

lemma measurable_polySplitA_replaceOn (poly : MultilinearPoly n) (p0 : ℝ) (k : Fin n)
    (s : Finset (Fin n)) :
    Measurable (fun ω : Ω n =>
      Lindeberg.polySplitA poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
  classical
  let q : MultilinearPoly n := PolySplitAsPoly.polySplitAPoly (n := n) poly k
  have hq :
      (fun ω : Ω n =>
          Lindeberg.polySplitA poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        =
      (fun ω : Ω n =>
          q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
    funext ω
    simpa [q] using
      (PolySplitAsPoly.polySplitAPoly_eval (n := n) poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)).symm
  have hmeas :
      Measurable (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
    measurable_poly_eval_replaceOn (n := n) (poly := q) (p0 := p0) (s := s)
  simpa [hq] using hmeas

lemma measurable_polySplitB_replaceOn (poly : MultilinearPoly n) (p0 : ℝ) (k : Fin n)
    (s : Finset (Fin n)) :
    Measurable (fun ω : Ω n =>
      Lindeberg.polySplitB poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
  classical
  let q : MultilinearPoly n := discreteDerivativePoly poly k
  have hq :
      (fun ω : Ω n =>
          Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        =
      (fun ω : Ω n =>
          q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
    funext ω
    simpa [q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k) (x := fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
  have hmeas :
      Measurable (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
    measurable_poly_eval_replaceOn (n := n) (poly := q) (p0 := p0) (s := s)
  simpa [hq] using hmeas

/-! ### Simple domination inequalities -/

lemma abs_pow_three_mul_abs_pow_three_le_abs_pow_four_add_abs_pow_twelve (a b : ℝ) :
    |a| ^ (3 : ℕ) * |b| ^ (3 : ℕ) ≤ |a| ^ (4 : ℕ) + |b| ^ (12 : ℕ) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  by_cases h : |a| ≤ |b| ^ (3 : ℕ)
  · have h1 : |a| ^ (3 : ℕ) ≤ (|b| ^ (3 : ℕ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ ha h (3 : ℕ)
    have h2 :
        |a| ^ (3 : ℕ) * |b| ^ (3 : ℕ) ≤ (|b| ^ (3 : ℕ)) ^ (3 : ℕ) * |b| ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpow : (|b| ^ (3 : ℕ)) ^ (3 : ℕ) * |b| ^ (3 : ℕ) = |b| ^ (12 : ℕ) := by
      have hmul : (|b| ^ (3 : ℕ)) ^ (3 : ℕ) = |b| ^ (3 * 3) := by
        simpa using (pow_mul |b| 3 3).symm
      calc
        (|b| ^ (3 : ℕ)) ^ (3 : ℕ) * |b| ^ (3 : ℕ)
            = |b| ^ (3 * 3) * |b| ^ (3 : ℕ) := by simp [hmul]
        _ = |b| ^ (3 * 3 + 3) := by
              simpa using (pow_add |b| (3 * 3) 3).symm
        _ = |b| ^ (12 : ℕ) := by norm_num
    have hle : |a| ^ (3 : ℕ) * |b| ^ (3 : ℕ) ≤ |b| ^ (12 : ℕ) := by
      simpa [hpow] using h2
    exact le_trans hle (le_add_of_nonneg_left (by positivity : 0 ≤ |a| ^ (4 : ℕ)))
  · have hlt : |b| ^ (3 : ℕ) < |a| := lt_of_not_ge h
    have hle : |b| ^ (3 : ℕ) ≤ |a| := le_of_lt hlt
    have hmul : |a| ^ (3 : ℕ) * |b| ^ (3 : ℕ) ≤ |a| ^ (3 : ℕ) * |a| :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hpow : |a| ^ (3 : ℕ) * |a| = |a| ^ (4 : ℕ) := by
      simp [pow_succ]
    have hle' : |a| ^ (3 : ℕ) * |b| ^ (3 : ℕ) ≤ |a| ^ (4 : ℕ) := by
      simpa [hpow] using hmul
    exact le_trans hle' (le_add_of_nonneg_right (by positivity : 0 ≤ |b| ^ (12 : ℕ)))

/-! ### Bounded functions are integrable on the common space -/

lemma integrable_psi_poly_eval_replaceOn_of_forall_abs_le
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (A0 : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (s : Finset (Fin n)) :
    Integrable (fun ω : Ω n =>
      ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  have hA0_nonneg : 0 ≤ A0 := le_trans (abs_nonneg (ψ 0)) (hψ_bdd 0)
  have hmeas :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          ψ (poly.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μ (n := n) p0) := by
    have hpoly : Measurable (fun ω : Ω n =>
        poly.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
      measurable_poly_eval_replaceOn (n := n) (poly := poly) (p0 := p0) (s := s)
    exact (hψ_meas.comp hpoly).aestronglyMeasurable
  refine Integrable.mono' (integrable_const A0) hmeas ?_
  filter_upwards with ω
  have h0 : ‖ψ (poly.eval (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ A0 := by
    simpa [Real.norm_eq_abs] using hψ_bdd _
  simpa [Real.norm_eq_abs, abs_of_nonneg hA0_nonneg] using h0

lemma integrable_psi_polySplitA_replaceOn_of_forall_abs_le
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (A0 : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (s : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
      ψ (Lindeberg.polySplitA poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  have hA0_nonneg : 0 ≤ A0 := le_trans (abs_nonneg (ψ 0)) (hψ_bdd 0)
  have hmeas :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          ψ (Lindeberg.polySplitA poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μ (n := n) p0) := by
    have hA : Measurable (fun ω : Ω n =>
        Lindeberg.polySplitA poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
      measurable_polySplitA_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := s)
    exact (hψ_meas.comp hA).aestronglyMeasurable
  refine Integrable.mono' (integrable_const A0) hmeas ?_
  filter_upwards with ω
  have h0 :
      ‖ψ (Lindeberg.polySplitA poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ A0 := by
    simpa [Real.norm_eq_abs] using hψ_bdd _
  simpa [Real.norm_eq_abs, abs_of_nonneg hA0_nonneg] using h0

/-! ### `polySplitB` and coordinate products -/

lemma integrable_abs_polySplitB_pow_two_replaceOn
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (k : Fin n) (s : Finset (Fin n)) :
    Integrable (fun ω : Ω n =>
      |Lindeberg.polySplitB poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ))
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  let B : Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB poly k (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
  have hB4 :
      Integrable (fun ω : Ω n => |B ω| ^ (4 : ℕ)) (μ (n := n) p0) := by
    simpa [B] using
      integrable_abs_polySplitB_pow_four_replaceOn (n := n) (poly := poly) (p0 := p0) hp0 hp1
        (k := k) (s := s)
  have hBmeas : AEStronglyMeasurable (fun ω : Ω n => |B ω|) (μ (n := n) p0) := by
    have hB : Measurable B :=
      measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := s)
    simpa only [Real.norm_eq_abs] using hB.norm.aestronglyMeasurable
  have hB2 :
      Integrable (fun ω : Ω n => (|B ω|) ^ (2 : ℕ)) (μ (n := n) p0) :=
    MeasureTheory.integrable_pow_two_of_integrable_pow_four (μ := μ (n := n) p0) hBmeas hB4
  refine hB2.congr ?_
  filter_upwards with ω
  simp [B, pow_two]

lemma integrable_abs_mul_polySplitB_replaceOn_mul_replaceOn_coord
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (k : Fin n) (s : Finset (Fin n)) :
    Integrable (fun ω : Ω n =>
      |Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω|)
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  -- Dominate `|B|*|X|` by `( |B|^2 + |X|^2 ) / 2`.
  let B : Ω n → ℝ := fun ω =>
    |Lindeberg.polySplitB poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|
  let Xk : Ω n → ℝ := fun ω =>
    |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω|
  have hB2 : Integrable (fun ω : Ω n => (B ω) ^ (2 : ℕ)) (μ (n := n) p0) := by
    have h :=
      integrable_abs_polySplitB_pow_two_replaceOn (n := n) (poly := poly) (p0 := p0) hp0 hp1
        (k := k) (s := s)
    refine h.congr ?_
    filter_upwards with ω
    simp [B]
  have hX2 : Integrable (fun ω : Ω n => (Xk ω) ^ (2 : ℕ)) (μ (n := n) p0) := by
    have h :=
      integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) (m := 2)
    refine h.congr ?_
    filter_upwards with ω
    simp [Xk]
  have hDom :
      Integrable (fun ω : Ω n => ((B ω) ^ (2 : ℕ) + (Xk ω) ^ (2 : ℕ)) / 2) (μ (n := n) p0) := by
    simpa [div_eq_mul_inv, add_mul, mul_add, mul_assoc] using (hB2.add hX2).mul_const ((1 : ℝ) / 2)
  have hmeas :
      AEStronglyMeasurable (fun ω : Ω n => B ω * Xk ω) (μ (n := n) p0) := by
    have hBmeas : AEStronglyMeasurable B (μ (n := n) p0) := by
      have hm : Measurable (fun ω : Ω n =>
          Lindeberg.polySplitB poly k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
        measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := s)
      simpa only [B, Real.norm_eq_abs] using hm.norm.aestronglyMeasurable
    have hXmeas : AEStronglyMeasurable Xk (μ (n := n) p0) := by
      have hm : Measurable (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) :=
        CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k)
      simpa only [Pi.mul_def, Xk, Real.norm_eq_abs] using hm.norm.aestronglyMeasurable
    simpa [Pi.mul_def, B, Xk] using hBmeas.mul hXmeas
  refine Integrable.mono' hDom hmeas ?_
  filter_upwards with ω
  have hnonneg : 0 ≤ B ω := abs_nonneg _
  have hnonneg' : 0 ≤ Xk ω := abs_nonneg _
  have hle : B ω * Xk ω ≤ ((B ω) ^ (2 : ℕ) + (Xk ω) ^ (2 : ℕ)) / 2 := by
    have htwo : 2 * (B ω * Xk ω) ≤ (B ω) ^ (2 : ℕ) + (Xk ω) ^ (2 : ℕ) := by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using (two_mul_le_add_sq (B ω) (Xk ω))
    nlinarith
  have hn : 0 ≤ B ω * Xk ω := mul_nonneg hnonneg hnonneg'
  simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hle

lemma integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (k : Fin n) (s : Finset (Fin n)) :
    Integrable (fun ω : Ω n =>
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
      (μ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  -- Abbreviate the stage objects.
  let B : Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB poly k (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
  let Xk : Ω n → ℝ := fun ω =>
    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω
  let Yk : Ω n → ℝ := fun ω =>
    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω
  have hB4 : Integrable (fun ω : Ω n => |B ω| ^ (4 : ℕ)) (μ (n := n) p0) := by
    simpa [B] using
      integrable_abs_polySplitB_pow_four_replaceOn (n := n) (poly := poly) (p0 := p0) hp0 hp1
        (k := k) (s := s)
  have hX12 : Integrable (fun ω : Ω n => |Xk ω| ^ (12 : ℕ)) (μ (n := n) p0) := by
    have h :=
      integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) (m := 12)
    simpa [Xk] using h
  have hY12 : Integrable (fun ω : Ω n => |Yk ω| ^ (12 : ℕ)) (μ (n := n) p0) := by
    have h :=
      integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := insert k s) (k := k) (m := 12)
    simpa [Yk] using h
  have hBX_int :
      Integrable (fun ω : Ω n => (|B ω| ^ (3 : ℕ)) * (|Xk ω| ^ (3 : ℕ))) (μ (n := n) p0) := by
    have hDom :
        Integrable (fun ω : Ω n => |B ω| ^ (4 : ℕ) + |Xk ω| ^ (12 : ℕ)) (μ (n := n) p0) :=
      hB4.add hX12
    have hmeas :
        AEStronglyMeasurable (fun ω : Ω n => (|B ω| ^ (3 : ℕ)) * (|Xk ω| ^ (3 : ℕ)))
          (μ (n := n) p0) := by
      have hBmeas : Measurable B := by
        simpa [B] using
          measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := s)
      have hXmeas : Measurable Xk := by
        simpa [Pi.mul_def, Xk] using
          (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k))
      simpa [Pi.mul_def, B, Xk] using ((hBmeas.abs.pow_const 3).mul (hXmeas.abs.pow_const 3)).aestronglyMeasurable
    refine Integrable.mono' hDom hmeas ?_
    filter_upwards with ω
    have hle :=
      abs_pow_three_mul_abs_pow_three_le_abs_pow_four_add_abs_pow_twelve (a := B ω) (b := Xk ω)
    simpa [B, Xk, mul_assoc] using hle
  have hBY_int :
      Integrable (fun ω : Ω n => (|B ω| ^ (3 : ℕ)) * (|Yk ω| ^ (3 : ℕ))) (μ (n := n) p0) := by
    have hDom :
        Integrable (fun ω : Ω n => |B ω| ^ (4 : ℕ) + |Yk ω| ^ (12 : ℕ)) (μ (n := n) p0) :=
      hB4.add hY12
    have hmeas :
        AEStronglyMeasurable (fun ω : Ω n => (|B ω| ^ (3 : ℕ)) * (|Yk ω| ^ (3 : ℕ)))
          (μ (n := n) p0) := by
      have hBmeas : Measurable B := by
        simpa [B] using
          measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := s)
      have hYmeas : Measurable Yk := by
        simpa [Pi.mul_def, Yk] using
          (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := insert k s) (i := k))
      simpa [Pi.mul_def, B, Yk] using ((hBmeas.abs.pow_const 3).mul (hYmeas.abs.pow_const 3)).aestronglyMeasurable
    refine Integrable.mono' hDom hmeas ?_
    filter_upwards with ω
    have hle :=
      abs_pow_three_mul_abs_pow_three_le_abs_pow_four_add_abs_pow_twelve (a := B ω) (b := Yk ω)
    simpa [B, Yk, mul_assoc] using hle
  have hsum :
      Integrable (fun ω : Ω n => (|B ω| ^ (3 : ℕ)) * (|Xk ω| ^ (3 : ℕ))
        + (|B ω| ^ (3 : ℕ)) * (|Yk ω| ^ (3 : ℕ))) (μ (n := n) p0) :=
    hBX_int.add hBY_int
  refine hsum.congr ?_
  filter_upwards with ω
  simp only [mul_comm, LindebergTelescope.replaceOn_insert, ↓reduceIte, add_mul, B, Xk, Yk]

/-! ### Single-swap `ψ` integrability -/

lemma measurable_poly_eval_replaceOn_singleSwap
    (poly : MultilinearPoly n) (p0 : ℝ) (s : Finset (Fin n)) (k : Fin n) :
    Measurable (fun ω : Ω n =>
      poly.eval (fun i =>
        (fun j =>
          if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
          else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)) := by
  classical
  have hpi :
      Measurable (fun ω : Ω n => fun i : Fin n =>
        (fun j =>
          if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
          else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i) := by
    refine
      Measurable.of_eval
        (X := fun _ : Fin n => ℝ)
        (f := fun ω : Ω n => fun i : Fin n =>
          (fun j =>
            if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
            else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i) ?_
    intro i
    by_cases hik : i = k
    · have hm : Measurable (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) :=
        CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := insert k s) (i := k)
      simpa [hik] using hm
    · have hm : Measurable (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) :=
        CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := i)
      simpa [Function.comp_def, hik] using hm
  simpa [Function.comp_def] using (MultilinearPoly.measurable_eval (n := n) poly).comp hpi

lemma integrable_psi_poly_eval_replaceOn_singleSwap_of_forall_abs_le
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (A0 : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (s : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
      ψ (poly.eval (fun i =>
        (fun j =>
          if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
          else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)))
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  have hA0_nonneg : 0 ≤ A0 := le_trans (abs_nonneg (ψ 0)) (hψ_bdd 0)
  have hmeas :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          ψ (poly.eval (fun i =>
            (fun j =>
              if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
              else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)))
        (μ (n := n) p0) := by
    have hpoly : Measurable (fun ω : Ω n =>
        poly.eval (fun i =>
          (fun j =>
            if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
            else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)) :=
      measurable_poly_eval_replaceOn_singleSwap (n := n) (poly := poly) (p0 := p0) (s := s) (k := k)
    exact (hψ_meas.comp hpoly).aestronglyMeasurable
  refine Integrable.mono' (integrable_const A0) hmeas ?_
  filter_upwards with ω
  have h0 : ‖ψ (poly.eval (fun i =>
      (fun j =>
        if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
        else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i))‖ ≤ A0 := by
    simpa [Real.norm_eq_abs] using hψ_bdd _
  simpa [Real.norm_eq_abs, abs_of_nonneg hA0_nonneg] using h0

/-! ### Linear and quadratic Taylor term integrability -/

/-- The first-order Taylor term `ψ'(A) · B · Z_k` of a single swap is integrable when `ψ'` is
measurable and bounded; here `A`, `B` are the two parts of `poly` split at coordinate `k`, evaluated
at the hybrid input of stage `sB`, and `Z_k` is coordinate `k` of the hybrid input of stage `sX`. -/
lemma integrable_linTerm_replaceOn_of_forall_abs_le_deriv
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (ψ : ℝ → ℝ) (hderiv_meas : Measurable (deriv ψ)) (A1 : ℝ) (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (sB sX : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
      deriv ψ
          (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
        (Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω) *
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω))
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  have hA1_nonneg : 0 ≤ A1 := le_trans (abs_nonneg (deriv ψ 0)) (hderiv_bdd 0)
  -- The derivative factor is bounded, and the remaining product is integrable (L2xL2).
  have hprod_int :
      Integrable (fun ω : Ω n =>
        (Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω)
        (μ (n := n) p0) := by
    -- First show `|B|*|X|` is integrable by Cauchy-Schwarz.
    have habs_int :
        Integrable (fun ω : Ω n =>
          |Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|)
          (μ (n := n) p0) := by
      have hBmeas :
          AEStronglyMeasurable
            (fun ω : Ω n =>
              |Lindeberg.polySplitB poly k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)|)
            (μ (n := n) p0) := by
        have hm : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := sB)
        simpa only [Real.norm_eq_abs] using hm.norm.aestronglyMeasurable
      have hXmeas :
          AEStronglyMeasurable
            (fun ω : Ω n =>
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|)
            (μ (n := n) p0) := by
        have hm : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)
        simpa only [Real.norm_eq_abs] using hm.norm.aestronglyMeasurable
      refine MeasureTheory.integrable_mul_of_integrable_sq (μ := μ (n := n) p0)
        (hf_meas := hBmeas) (hg_meas := hXmeas) ?_ ?_
      · have hB2 :=
          integrable_abs_polySplitB_pow_two_replaceOn (n := n) (poly := poly) (p0 := p0) hp0 hp1
            (k := k) (s := sB)
        simpa [pow_two] using hB2
      · have hX2 :=
          integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := sX) (k := k) (m := 2)
        simpa [pow_two] using hX2
    -- Remove `abs` using `‖·‖` domination.
    refine Integrable.mono' habs_int ?_ ?_
    · have hmeasB : Measurable (fun ω : Ω n =>
          (Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) := by
        have hB : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := sB)
        have hX : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)
        simpa [Pi.mul_def] using hB.mul hX
      exact hmeasB.aestronglyMeasurable
    · filter_upwards with ω
      have this :
          ‖(Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω‖
            ≤ |Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| := by
        have hEq :
            ‖(Lindeberg.polySplitB poly k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω‖
              =
              |Lindeberg.polySplitB poly k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
                |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| := by
          simp only [Real.norm_eq_abs, abs_mul]
        exact le_of_eq hEq
      exact this
  have hderiv_meas' :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          deriv ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)))
        (μ (n := n) p0) := by
    have hA : Measurable (fun ω : Ω n =>
        Lindeberg.polySplitA poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
      measurable_polySplitA_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := sB)
    exact (hderiv_meas.comp hA).aestronglyMeasurable
  have hderiv_bdd' :
      ∀ ω : Ω n,
        ‖deriv ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω))‖ ≤ A1 := by
    intro ω
    simpa [Real.norm_eq_abs] using hderiv_bdd _
  have hderiv_int :
      Integrable
        (fun ω : Ω n =>
          deriv ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)))
        (μ (n := n) p0) :=
    Integrable.mono' (integrable_const A1) hderiv_meas' (by
      filter_upwards with ω
      simpa [Real.norm_eq_abs, abs_of_nonneg hA1_nonneg] using hderiv_bdd' ω)
  -- Multiply the integrable product by the bounded derivative factor.
  have hmul :
      Integrable (fun ω : Ω n =>
          ((Lindeberg.polySplitB poly k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) *
            deriv ψ
              (Lindeberg.polySplitA poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)))
        (μ (n := n) p0) := by
    refine Integrable.mul_bdd (μ := μ (n := n) p0) (c := A1) hprod_int hderiv_meas' ?_
    filter_upwards with ω
    simpa using hderiv_bdd' ω
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- The second-order Taylor term `ψ''(A) · B² · Z_k² / 2` of a single swap is integrable when `ψ''`
is measurable and bounded, with `A`, `B`, `Z_k` as in
`integrable_linTerm_replaceOn_of_forall_abs_le_deriv`. -/
lemma integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (ψ : ℝ → ℝ) (hderiv2_meas : Measurable (iteratedDeriv 2 ψ))
    (A2 : ℝ) (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (sB sX : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
      iteratedDeriv 2 ψ
          (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
        (Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω) ^ 2 *
          (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ 2) / 2)
      (μ (n := n) p0) := by
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μ (n := n) p0) :=
    MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μ (n := n) p0)
  have hA2_nonneg : 0 ≤ A2 := le_trans (abs_nonneg (iteratedDeriv 2 ψ 0)) (hderiv2_bdd 0)
  -- Bounded `ψ''` times an integrable square term.
  have hsq_int :
      Integrable (fun ω : Ω n =>
        (Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω) ^ 2) *
          (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ 2)
        (μ (n := n) p0) := by
    -- Work with absolute values: `|B|^2 * |X|^2` is integrable by Cauchy-Schwarz, and
    -- `|B|^2 = B^2`, `|X|^2 = X^2` for real numbers.
    have habs_sq_int :
        Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| ^ (2 : ℕ)) *
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| ^ (2 : ℕ)))
          (μ (n := n) p0) := by
      have hB2_meas :
          AEStronglyMeasurable
            (fun ω : Ω n =>
              |Lindeberg.polySplitB poly k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| ^ (2 : ℕ))
            (μ (n := n) p0) := by
        have hm : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := sB)
        exact (hm.abs.pow_const 2).aestronglyMeasurable (μ := μ (n := n) p0)
      have hX2_meas :
          AEStronglyMeasurable
            (fun ω : Ω n =>
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| ^ (2 : ℕ))
            (μ (n := n) p0) := by
        have hm : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)
        exact (hm.abs.pow_const 2).aestronglyMeasurable (μ := μ (n := n) p0)
      refine MeasureTheory.integrable_mul_of_integrable_sq (μ := μ (n := n) p0)
        (hf_meas := hB2_meas) (hg_meas := hX2_meas) ?_ ?_
      · have hB4 :=
          integrable_abs_polySplitB_pow_four_replaceOn (n := n) (poly := poly) (p0 := p0) hp0 hp1 (k := k) (s := sB)
        refine hB4.congr ?_
        filter_upwards with ω
        -- `|B|^4 = (|B|^2)^2`
        simpa using (pow_mul (|Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)|) 2 2)
      · have hX4 :=
          integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := sX) (k := k) (m := 4)
        refine hX4.congr ?_
        filter_upwards with ω
        simpa using (pow_mul (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|) 2 2)
    refine habs_sq_int.congr ?_
    filter_upwards with ω
    simp only [pow_two, abs_mul_abs_self, mul_comm, mul_assoc]
  have hderiv2_meas' :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          iteratedDeriv 2 ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)))
        (μ (n := n) p0) := by
    have hA : Measurable (fun ω : Ω n =>
        Lindeberg.polySplitA poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
      measurable_polySplitA_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := sB)
    exact (hderiv2_meas.comp hA).aestronglyMeasurable
  have hderiv2_int :
      Integrable
        (fun ω : Ω n =>
          iteratedDeriv 2 ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)))
        (μ (n := n) p0) := by
    refine Integrable.mono' (integrable_const A2) hderiv2_meas' ?_
    filter_upwards with ω
    have : ‖iteratedDeriv 2 ψ
        (Lindeberg.polySplitA poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω))‖ ≤ A2 := by
      simpa [Real.norm_eq_abs] using hderiv2_bdd _
    simpa [Real.norm_eq_abs, abs_of_nonneg hA2_nonneg] using this
  -- Multiply the integrable square term by the bounded `ψ''` factor, then divide by 2.
  have hψ2_bdd' :
      ∀ ω : Ω n,
        ‖iteratedDeriv 2 ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω))‖ ≤ A2 := by
    intro ω
    simpa [Real.norm_eq_abs] using hderiv2_bdd _
  have hmul :
      Integrable (fun ω : Ω n =>
        ((Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω) ^ 2) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ 2) *
          iteratedDeriv 2 ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)))
        (μ (n := n) p0) := by
    refine Integrable.mul_bdd (μ := μ (n := n) p0) (c := A2) hsq_int hderiv2_meas' ?_
    filter_upwards with ω
    simpa [abs_of_nonneg hA2_nonneg] using hψ2_bdd' ω
  have hmul' :
      Integrable (fun ω : Ω n =>
        (((Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω) ^ 2) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ 2) *
          iteratedDeriv 2 ψ
            (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω))) *
          ((1 : ℝ) / 2))
        (μ (n := n) p0) :=
    Integrable.mul_const hmul ((1 : ℝ) / 2)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul'

end CubeGaussian

end

end Invariance.FKMW
