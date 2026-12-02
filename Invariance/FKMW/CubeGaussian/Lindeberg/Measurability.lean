import Invariance.FKMW.CubeGaussian.Swap.Basic

/-!
# Measurability lemmas for the Lindeberg telescope

Measurability of the hybrid coordinates `replaceOn`, of `polySplitB` evaluated on them, and of
their third absolute powers, on the cube–Gaussian product space.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ} {p0 : ℝ} {s : Finset (Fin n)} {k : Fin n}

lemma lindeberg_measurable_abs_pow_three : Measurable (fun x : ℝ => |x| ^ (3 : ℕ)) := by
  fun_prop

lemma lindeberg_measurable_replaceOn
    (i : Fin n) :
    Measurable (fun ω : Ω n =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
  classical
  by_cases hi : i ∈ s
  · have hrepr :
        (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) =
        fun ω : Ω n => (ω i).2 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, Y]
    simpa [Function.comp_def, hrepr] using (measurable_snd.comp (measurable_pi_apply i))
  · have hrepr :
        (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) =
        fun ω : Ω n => stdBool p0 (ω i).1 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, X, stdBool]
    have hstd : Measurable (stdBool p0) := measurable_of_finite (stdBool p0)
    simpa [Function.comp_def, hrepr] using hstd.comp (measurable_fst.comp (measurable_pi_apply i))

lemma lindeberg_measurable_polySplitB_replaceOn
    (poly : MultilinearPoly n) :
    Measurable (fun ω : Ω n =>
      Lindeberg.polySplitB poly k
        (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
  classical
  unfold Lindeberg.polySplitB
  simpa using
    (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun S : Finset (Fin n) =>
        fun ω : Ω n =>
          (if k ∈ S then poly.coeff S else 0) *
            ∏ i ∈ S.erase k,
              (fun j => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)
      (by
        intro S _
        have hprod :
            Measurable (fun ω : Ω n =>
              ∏ i ∈ S.erase k,
                (fun j => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i) := by
          refine Finset.measurable_prod (S.erase k) (fun i _ =>
            lindeberg_measurable_replaceOn (n := n) (p0 := p0) (s := s) i)
        have hconst :
            Measurable (fun _ : Ω n => (if k ∈ S then poly.coeff S else 0)) := measurable_const
        simpa [Pi.mul_def, ite_mul, zero_mul, mul_assoc] using hconst.mul hprod))

lemma lindeberg_aestronglyMeasurable_abs_polySplitB_pow_three_replaceOn
    (poly : MultilinearPoly n) :
    AEStronglyMeasurable
      (fun ω : Ω n =>
        |Lindeberg.polySplitB poly k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
      (μΩ (n := n) p0) := by
  exact (lindeberg_measurable_abs_pow_three.comp
    (lindeberg_measurable_polySplitB_replaceOn (n := n) (p0 := p0) (s := s) (k := k) poly)).aestronglyMeasurable

lemma lindeberg_aestronglyMeasurable_abs_replaceOn_pow_three
    (i : Fin n) :
    AEStronglyMeasurable
      (fun ω : Ω n =>
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω| ^ (3 : ℕ))
      (μΩ (n := n) p0) := by
  exact (lindeberg_measurable_abs_pow_three.comp
    (lindeberg_measurable_replaceOn (n := n) (p0 := p0) (s := s) i)).aestronglyMeasurable

end CubeGaussian

end

end Invariance.FKMW
