import Invariance.FKMW.CubeGaussian.Lindeberg.PolySplitDerivative
import Invariance.FKMW.CubeGaussian.Moments.IntegrableHalf
import ForMathlib.MeasureTheory.IntegrablePow
import Invariance.FKMW.PolySplit.Fourth.BoundHalfSupport
import Invariance.FKMW.PolySplit.Fourth.OneStepCore

/-!
# Measurability and integrability of `polySplitB` on the hybrid space at `p = 1/2`

In the Lindeberg replacement argument, a *stage* `s` is the hybrid vector `replaceOn X Y s` on the
common cube/Gaussian space `Ω n`: Gaussian on the coordinates in `s`, standardized uniform bits
elsewhere. This file proves that `polySplitB q k (replaceOn X Y s)`, for `q` the rescaled
multilinear polynomial of the harmonic extension of `f`, is measurable at every stage and that its
second and fourth absolute powers are integrable. These are the side conditions of the stage
moment bounds.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean Slice

variable {n r : ℕ}

/-- At `p = 1/2`, `polySplitB q k (replaceOn X Y s)` is measurable on `Ω n` for every stage `s`. -/
lemma measurable_polySplitB_replaceOn_half
    (f : Slice n r → ℝ) (k : Fin n) (s : Finset (Fin n)) :
    Measurable (fun ω : Ω n =>
      Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
  classical
  let poly : MultilinearPoly n :=
    MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
  let q : MultilinearPoly n := discreteDerivativePoly poly k
  have hpoly :
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
        =
      (fun ω : Ω n =>
        q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    funext ω
    simpa [q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k) (x := fun i =>
          LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
  have hmeas_eval :
      Measurable (fun ω : Ω n =>
        q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    unfold MultilinearPoly.eval
    refine Finset.measurable_fun_sum
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun S : Finset (Fin n) => fun ω : Ω n =>
        q.coeff S * ∏ i ∈ S, LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) ?_
    intro S hS
    have hprod :
        Measurable (fun ω : Ω n => ∏ i ∈ S, LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) := by
      refine Finset.measurable_prod S ?_
      intro i hi
      exact measurable_replaceOn_half (n := n) s i
    simpa [Pi.mul_def] using (measurable_const.mul hprod)
  have hmeas_poly :
      Measurable (fun ω : Ω n =>
        Lindeberg.polySplitB poly k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    rw [hpoly]
    exact hmeas_eval
  simpa [poly] using hmeas_poly

/-- At `p = 1/2`, `|polySplitB q k (replaceOn X Y s)|⁴` is integrable on `Ω n`. -/
lemma integrable_abs_polySplitB_pow_four_replaceOn_half
    (f : Slice n r → ℝ) (k : Fin n) (s : Finset (Fin n)) :
    MeasureTheory.Integrable (fun ω : Ω n =>
      |Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ))
      (μ (n := n) (1 / 2 : ℝ)) := by
  classical
  let poly : MultilinearPoly n :=
    MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
      (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))
  let q : MultilinearPoly n := discreteDerivativePoly poly k
  have hpoly :
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
        =
      (fun ω : Ω n =>
        q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    funext ω
    simpa [q] using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k) (x := fun i =>
          LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
  have hq4 :
      MeasureTheory.Integrable (fun ω : Ω n =>
        (q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ))
        (μ (n := n) (1 / 2 : ℝ)) := by
    simpa [half] using
      (integrable_eval_replaceOn_pow_four_half (n := n) (s := s) (q := q))
  have habs4 :
      MeasureTheory.Integrable (fun ω : Ω n =>
        |q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ))
        (μ (n := n) (1 / 2 : ℝ)) := by
    refine hq4.congr ?_
    filter_upwards with ω
    simpa using
      (CubeGaussian.abs_pow_four_eq_pow_four
        (t := q.eval (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))).symm
  refine habs4.congr ?_
  filter_upwards with ω
  have hω := congrFun hpoly ω
  simpa [poly] using (congrArg (fun t => |t| ^ (4 : ℕ)) hω).symm

/-- At `p = 1/2`, `|polySplitB q k (replaceOn X Y s)|²` is integrable on `Ω n`. -/
lemma integrable_abs_polySplitB_pow_two_replaceOn_half
    (f : Slice n r → ℝ) (k : Fin n) (s : Finset (Fin n)) :
    MeasureTheory.Integrable (fun ω : Ω n =>
      |Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ))
      (μ (n := n) (1 / 2 : ℝ)) := by
  have : MeasureTheory.IsProbabilityMeasure (μ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let B : Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
      (fun i => LindebergTelescope.replaceOn
        (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
  have hB4 :
      MeasureTheory.Integrable (fun ω : Ω n => |B ω| ^ (4 : ℕ)) (μ (n := n) (1 / 2 : ℝ)) := by
    simpa [B] using integrable_abs_polySplitB_pow_four_replaceOn_half
      (f := f) (k := k) (s := s)
  exact MeasureTheory.integrable_pow_two_of_integrable_pow_four
    (μ := μ (n := n) (1 / 2 : ℝ))
    (by
      simpa only [Real.norm_eq_abs] using
        (measurable_polySplitB_replaceOn_half (f := f) (k := k) (s := s)).norm.aestronglyMeasurable)
    hB4

/-- At `p = 1/2`, for every `k` and every stage `s ∌ k`, `polySplitB q k (replaceOn X Y s)` is
measurable and its second and fourth absolute powers are integrable. -/
theorem polySplitB_stage_meas_abs2_abs4_half
    (f : Slice n r → ℝ) :
    (∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      Measurable (fun ω : Ω n =>
        Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))) ∧
    (∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      MeasureTheory.Integrable (fun ω : Ω n =>
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ))
        (μ (n := n) (1 / 2 : ℝ))) ∧
    (∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      MeasureTheory.Integrable (fun ω : Ω n =>
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ))
        (μ (n := n) (1 / 2 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k s hk
    exact measurable_polySplitB_replaceOn_half (f := f) (k := k) (s := s)
  · intro k s hk
    exact integrable_abs_polySplitB_pow_two_replaceOn_half (f := f) (k := k) (s := s)
  · intro k s hk
    exact integrable_abs_polySplitB_pow_four_replaceOn_half (f := f) (k := k) (s := s)

end CubeGaussian

end

end Invariance.FKMW
