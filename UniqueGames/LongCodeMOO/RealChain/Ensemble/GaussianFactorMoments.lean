import UniqueGames.LongCodeMOO.RealChain.FactorConjugation
import Gaussian.Measure.MeanComplex
import UniqueGames.LongCodeMOO.Core.GaussianResample
import Mathlib.Basic.Complex.Basic
import Gaussian.Integrability.Basic

/-!
# Orthogonality of the real-basis Gaussian factors

The real-basis Gaussian factors `G_j(β, y)` that replace the characters `χ_{β_j}` in the
replacement chain satisfy the same orthogonality relations as the characters:
`E[G_j(β) · conj G_j(β')] = [β_j = β'_j]`
(`gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_eq_ite`) and
`E[G_j(β) G_j(β')] = [β_j = -β'_j]` (`integral_longCodePaperRealGaussianFactor_mul_eq_ite_neg`).
The first part of the file collects the moment and integrability facts for coordinates of a
standard Gaussian vector used in the proof.
-/

namespace UniqueGames
section

open Gaussian
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

noncomputable section

lemma gaussianMean_coord_eq_zero
    {n : ℕ} (k : Fin n) :
    Gaussian.gaussianMean n (fun z => z k) = 0 := by
  simpa using
    gaussianMean_mul_coord_eq_zero_of_update_invariant
      k
      (fun _ : Fin n → ℝ => (1 : ℝ))
      measurable_const
      (by intro z t; simp)
      (by
        simpa using
          (MeasureTheory.integrable_comp_eval
            (μ := fun _ : Fin n => gaussianReal 0 1)
            (i := k) (f := fun t : ℝ => t) Gaussian.integrable_id_gaussianReal))

lemma gaussianMean_coord_sq_eq_one
    {n : ℕ} (k : Fin n) :
    Gaussian.gaussianMean n (fun z => (z k) ^ (2 : ℕ)) = 1 := by
  have h :=
    gaussianMean_mul_coord_sq_eq_gaussianMean_of_update_invariant
      k
      (fun _ : Fin n → ℝ => (1 : ℝ))
      measurable_const
      (by intro z t; simp)
      (by
        simpa using
          (MeasureTheory.integrable_comp_eval
            (μ := fun _ : Fin n => gaussianReal 0 1)
            (i := k) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal))
  simpa [Gaussian.gaussianMean, _root_.gaussianMean] using h

lemma gaussianMean_mul_coords_eq_zero
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    Gaussian.gaussianMean n (fun z => z k * z l) = 0 := by
  have hk_sq :
      Integrable (fun z : Fin n → ℝ => (z k) ^ (2 : ℕ))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    simpa using
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := k) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal)
  have hl_sq :
      Integrable (fun z : Fin n → ℝ => (z l) ^ (2 : ℕ))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    simpa using
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := l) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal)
  have hprod_int :
      Integrable (fun z : Fin n → ℝ => z k * z l)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    refine Integrable.mono' ((hk_sq.add hl_sq).const_mul (1 / 2 : ℝ))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hxy : |z k| * |z l| ≤ (1 / 2 : ℝ) * (|z k| ^ (2 : ℕ) + |z l| ^ (2 : ℕ)) := by
      nlinarith [sq_nonneg (|z k| - |z l|)]
    simpa [one_div, pow_two, mul_add, mul_comm, mul_left_comm, mul_assoc] using hxy
  simpa [mul_assoc] using
    gaussianMean_mul_two_coords_eq_zero_of_update_invariant
      (n := n) (k := k) (l := l) hkl
      (fun _ : Fin n → ℝ => (1 : ℝ))
      measurable_const
      (by intro z t; simp)
      (by simpa using hprod_int)

lemma gaussianMeanC_coord_eq_zero
    {n : ℕ} (k : Fin n) :
    gaussianMeanC n (fun z => (z k : ℂ)) = 0 := by
  rw [gaussianMeanC_ofReal]
  exact_mod_cast gaussianMean_coord_eq_zero (n := n) k

lemma gaussianMeanC_coord_mul_self_eq_one
    {n : ℕ} (k : Fin n) :
    gaussianMeanC n (fun z => (z k : ℂ) * z k) = 1 := by
  have hsq :
      gaussianMeanC n (fun z => (z k : ℂ) * z k) =
        gaussianMeanC n (fun z => (((z k) ^ (2 : ℕ) : ℝ) : ℂ)) := by
    refine gaussianMeanC_eq_of_pointwise ?_
    intro z
    simp [pow_two]
  rw [hsq, gaussianMeanC_ofReal]
  simpa using (gaussianMean_coord_sq_eq_one (n := n) k)

lemma gaussianMeanC_mul_coords_eq_zero
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    gaussianMeanC n (fun z => (z k : ℂ) * z l) = 0 := by
  have hmul :
      gaussianMeanC n (fun z => (z k : ℂ) * z l) =
        gaussianMeanC n (fun z => ((z k * z l : ℝ) : ℂ)) := by
    refine gaussianMeanC_eq_of_pointwise ?_
    intro z
    simp
  rw [hmul, gaussianMeanC_ofReal]
  exact_mod_cast gaussianMean_mul_coords_eq_zero (n := n) hkl

lemma gaussianMeanC_conj
    {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    gaussianMeanC n (fun x => conj (f x)) = conj (gaussianMeanC n f) := by
  unfold gaussianMeanC
  simpa using (integral_conj (f := f))

lemma integrable_coord_complex
    {n : ℕ} (k : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z k : ℂ))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  exact
    (MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := k) (f := fun t : ℝ => t) Gaussian.integrable_id_gaussianReal).ofReal

lemma integrable_coord_sq_complex
    {n : ℕ} (k : Fin n) :
    Integrable (fun z : Fin n → ℝ => (((z k) ^ (2 : ℕ) : ℝ) : ℂ))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  exact
    (MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin n => gaussianReal 0 1)
      (i := k) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal).ofReal

lemma integrable_mul_coords_complex
    {n : ℕ} (k l : Fin n) :
    Integrable (fun z : Fin n → ℝ => ((z k * z l : ℝ) : ℂ))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  have hk_sq :
      Integrable (fun z : Fin n → ℝ => (z k) ^ (2 : ℕ))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    simpa using
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := k) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal)
  have hl_sq :
      Integrable (fun z : Fin n → ℝ => (z l) ^ (2 : ℕ))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    simpa using
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := l) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal)
  have hprod_int :
      Integrable (fun z : Fin n → ℝ => z k * z l)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    refine Integrable.mono' ((hk_sq.add hl_sq).const_mul (1 / 2 : ℝ))
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hxy : |z k| * |z l| ≤ (1 / 2 : ℝ) * (|z k| ^ (2 : ℕ) + |z l| ^ (2 : ℕ)) := by
      nlinarith [sq_nonneg (|z k| - |z l|)]
    simpa [one_div, pow_two, mul_add, mul_comm, mul_left_comm, mul_assoc] using hxy
  exact hprod_int.ofReal

lemma integrable_coord_mul_coords_complex
    {n : ℕ} (k l : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z k : ℂ) * z l)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  refine (integrable_mul_coords_complex k l).congr ?_
  filter_upwards with z
  simp

lemma gaussianMeanC_add
    {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hg : Integrable g (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    gaussianMeanC n (fun z => f z + g z) = gaussianMeanC n f + gaussianMeanC n g := by
  unfold gaussianMeanC
  rw [integral_add hf hg]

lemma gaussianMeanC_sub
    {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hg : Integrable g (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    gaussianMeanC n (fun z => f z - g z) = gaussianMeanC n f - gaussianMeanC n g := by
  unfold gaussianMeanC
  rw [integral_sub hf hg]

lemma gaussianMeanC_longCodePaperRealGaussianFactor_eq_zero_of_ne_zero
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0) :
    gaussianMeanC (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) = 0 := by
  classical
  by_cases hself : (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1
  · have hrewrite :
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) =
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            (y ((longCodePaperRealGaussianEquiv q R)
              (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ)) := by
      refine gaussianMeanC_eq_of_pointwise ?_
      intro y
      rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself y]
    rw [hrewrite]
    simpa using
      (gaussianMeanC_coord_eq_zero
        (n := longCodePaperRealGaussianDim q R)
        ((longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))))
  · by_cases hrep : β j = (longCodePaperRealRep (q := q) hβ).1
    · have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((y ((longCodePaperRealGaussianEquiv q R)
                    (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) +
                  Complex.I * (y ((longCodePaperRealGaussianEquiv q R)
                    (j, LongCodePaperRealCoord.im
                      ⟨longCodePaperRealRep (q := q) hβ, hself⟩)) : ℂ))) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep (q := q) (R := R) hβ hself hrep y]
      rw [hrewrite]
      let reIdx : Fin (longCodePaperRealGaussianDim q R) :=
        (longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))
      let imIdx : Fin (longCodePaperRealGaussianDim q R) :=
        (longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep (q := q) hβ, hself⟩)
      have hre :
          gaussianMeanC (longCodePaperRealGaussianDim q R) (fun y => (y reIdx : ℂ)) = 0 := by
        simpa [reIdx] using
          (gaussianMeanC_coord_eq_zero (n := longCodePaperRealGaussianDim q R) reIdx)
      have him0 :
          gaussianMeanC (longCodePaperRealGaussianDim q R) (fun y => (y imIdx : ℂ)) = 0 := by
        simpa [imIdx] using
          (gaussianMeanC_coord_eq_zero (n := longCodePaperRealGaussianDim q R) imIdx)
      have him :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y => Complex.I * (y imIdx : ℂ)) = 0 := by
        rw [gaussianMeanC_const_mul]
        simp [him0]
      rw [gaussianMeanC_const_mul]
      rw [gaussianMeanC_add (integrable_coord_complex reIdx)
        ((integrable_coord_complex imIdx).const_mul Complex.I)]
      simp [hre, him]
    · have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((y ((longCodePaperRealGaussianEquiv q R)
                    (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) -
                  Complex.I * (y ((longCodePaperRealGaussianEquiv q R)
                    (j, LongCodePaperRealCoord.im
                      ⟨longCodePaperRealRep (q := q) hβ, hself⟩)) : ℂ))) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep (q := q) (R := R) hβ hself hrep y]
      rw [hrewrite]
      let reIdx : Fin (longCodePaperRealGaussianDim q R) :=
        (longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))
      let imIdx : Fin (longCodePaperRealGaussianDim q R) :=
        (longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep (q := q) hβ, hself⟩)
      have hre :
          gaussianMeanC (longCodePaperRealGaussianDim q R) (fun y => (y reIdx : ℂ)) = 0 := by
        simpa [reIdx] using
          (gaussianMeanC_coord_eq_zero (n := longCodePaperRealGaussianDim q R) reIdx)
      have him0 :
          gaussianMeanC (longCodePaperRealGaussianDim q R) (fun y => (y imIdx : ℂ)) = 0 := by
        simpa [imIdx] using
          (gaussianMeanC_coord_eq_zero (n := longCodePaperRealGaussianDim q R) imIdx)
      have him :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y => Complex.I * (y imIdx : ℂ)) = 0 := by
        rw [gaussianMeanC_const_mul]
        simp [him0]
      rw [gaussianMeanC_const_mul]
      rw [gaussianMeanC_sub (integrable_coord_complex reIdx)
        ((integrable_coord_complex imIdx).const_mul Complex.I)]
      simp [hre, him]

lemma gaussianMeanC_half_mul_add_sq_sq_eq_one
    {n : ℕ} (k l : Fin n) :
    gaussianMeanC n
      (fun z => ((1 / 2 : ℝ) : ℂ) * (((z k : ℂ) * z k) + ((z l : ℂ) * z l))) = 1 := by
  have hrewrite :
      gaussianMeanC n
        (fun z => ((1 / 2 : ℝ) : ℂ) * (((z k : ℂ) * z k) + ((z l : ℂ) * z l))) =
      gaussianMeanC n
        (fun z => (((1 / 2 : ℝ) * ((z k) ^ (2 : ℕ) + (z l) ^ (2 : ℕ)) : ℝ) : ℂ)) := by
    refine gaussianMeanC_eq_of_pointwise ?_
    intro z
    norm_num [pow_two, mul_add, add_mul]
  rw [hrewrite]
  rw [gaussianMeanC_ofReal]
  rw [Gaussian.gaussianMean]
  simp_rw [_root_.gaussianMean]
  have hsplit :
      (fun x : Fin n → ℝ => (1 / 2 : ℝ) * (x k ^ (2 : ℕ) + x l ^ (2 : ℕ))) =
      fun x : Fin n → ℝ => (1 / 2 : ℝ) * (x k ^ (2 : ℕ)) + (1 / 2 : ℝ) * (x l ^ (2 : ℕ)) := by
    funext x
    ring_nf
  rw [hsplit, MeasureTheory.integral_add]
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [show
        ∫ a : Fin n → ℝ, a k ^ (2 : ℕ) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) = 1 by
          simpa [Gaussian.gaussianMean, _root_.gaussianMean] using (gaussianMean_coord_sq_eq_one (n := n) k)]
    rw [show
        ∫ a : Fin n → ℝ, a l ^ (2 : ℕ) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) = 1 by
          simpa [Gaussian.gaussianMean, _root_.gaussianMean] using (gaussianMean_coord_sq_eq_one (n := n) l)]
    have hhalf : ((1 / 2 : ℂ) + (1 / 2 : ℂ)) = 1 := by norm_num
    simpa using hhalf
  · simpa using
      ((MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := k) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal).const_mul
          (1 / 2 : ℝ))
  · simpa using
      ((MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := l) (f := fun t : ℝ => t ^ (2 : ℕ)) Gaussian.integrable_sq_gaussianReal).const_mul
          (1 / 2 : ℝ))

lemma gaussianMeanC_half_mul_sub_sq_add_cross_eq_zero
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    gaussianMeanC n
      (fun z =>
        ((1 / 2 : ℝ) : ℂ) *
          (((z k : ℂ) * z k) - ((z l : ℂ) * z l) +
            ((2 : ℂ) * Complex.I) * ((z k : ℂ) * z l))) = 0 := by
  have hrewrite :
      gaussianMeanC n
        (fun z =>
          ((1 / 2 : ℝ) : ℂ) *
            (((z k : ℂ) * z k) - ((z l : ℂ) * z l) +
              ((2 : ℂ) * Complex.I) * ((z k : ℂ) * z l))) =
      gaussianMeanC n
        (fun z =>
          (((1 / 2 : ℝ) : ℂ) *
              ((((z k) ^ (2 : ℕ) : ℝ) : ℂ) - (((z l) ^ (2 : ℕ) : ℝ) : ℂ)) +
            Complex.I * ((z k : ℂ) * z l))) := by
    refine gaussianMeanC_eq_of_pointwise ?_
    intro z
    ring_nf
    have hcross :
        (((1 / 2 : ℝ) : ℂ) * (z k : ℂ) * z l * Complex.I * (2 : ℂ)) =
          (z k : ℂ) * z l * Complex.I := by
      calc
        (((1 / 2 : ℝ) : ℂ) * (z k : ℂ) * z l * Complex.I * (2 : ℂ))
            = ((((1 / 2 : ℝ) : ℂ) * (2 : ℂ)) * ((z k : ℂ) * z l * Complex.I)) := by
              ring
        _ = (z k : ℂ) * z l * Complex.I := by
              norm_num
    rw [hcross]
    have hk2 : (((z k : ℂ) ^ (2 : ℕ))) = (z k : ℂ) * z k := by simp [pow_two]
    have hl2 : (((z l : ℂ) ^ (2 : ℕ))) = (z l : ℂ) * z l := by simp [pow_two]
    simp [sub_eq_add_neg, hk2, hl2, mul_assoc, mul_comm]
    ring_nf
  rw [hrewrite]
  have hadd :
      gaussianMeanC n
        (fun z =>
          (((1 / 2 : ℝ) : ℂ) *
              ((((z k) ^ (2 : ℕ) : ℝ) : ℂ) - (((z l) ^ (2 : ℕ) : ℝ) : ℂ)) +
            Complex.I * ((z k : ℂ) * z l))) =
      gaussianMeanC n
        (fun z =>
          (((1 / 2 : ℝ) : ℂ) *
            ((((z k) ^ (2 : ℕ) : ℝ) : ℂ) - (((z l) ^ (2 : ℕ) : ℝ) : ℂ)))) +
        gaussianMeanC n (fun z => Complex.I * ((z k : ℂ) * z l)) := by
    exact gaussianMeanC_add
      (((integrable_coord_sq_complex k).sub (integrable_coord_sq_complex l)).const_mul
        (((1 / 2 : ℝ) : ℂ)))
      ((integrable_coord_mul_coords_complex k l).const_mul Complex.I)
  rw [hadd]
  rw [gaussianMeanC_const_mul, gaussianMeanC_const_mul]
  rw [gaussianMeanC_sub (integrable_coord_sq_complex k) (integrable_coord_sq_complex l)]
  have hk :
      gaussianMeanC n (fun z => (((z k) ^ (2 : ℕ) : ℝ) : ℂ)) = 1 := by
    simpa [pow_two] using (gaussianMeanC_coord_mul_self_eq_one (n := n) k)
  have hl :
      gaussianMeanC n (fun z => (((z l) ^ (2 : ℕ) : ℝ) : ℂ)) = 1 := by
    simpa [pow_two] using (gaussianMeanC_coord_mul_self_eq_one (n := n) l)
  rw [hk, hl, gaussianMeanC_mul_coords_eq_zero hkl]
  simp

lemma gaussianMeanC_half_mul_sub_sq_sub_cross_eq_zero
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    gaussianMeanC n
      (fun z =>
        ((1 / 2 : ℝ) : ℂ) *
          (((z k : ℂ) * z k) - ((z l : ℂ) * z l) -
            ((2 : ℂ) * Complex.I) * ((z k : ℂ) * z l))) = 0 := by
  have hrewrite :
      gaussianMeanC n
        (fun z =>
          ((1 / 2 : ℝ) : ℂ) *
            (((z k : ℂ) * z k) - ((z l : ℂ) * z l) -
              ((2 : ℂ) * Complex.I) * ((z k : ℂ) * z l))) =
      gaussianMeanC n
        (fun z =>
          (((1 / 2 : ℝ) : ℂ) *
              ((((z k) ^ (2 : ℕ) : ℝ) : ℂ) - (((z l) ^ (2 : ℕ) : ℝ) : ℂ)) +
            ((-Complex.I) * ((z k : ℂ) * z l)))) := by
    refine gaussianMeanC_eq_of_pointwise ?_
    intro z
    ring_nf
    have hcross :
        -(((1 / 2 : ℝ) : ℂ) * (z k : ℂ) * z l * Complex.I * (2 : ℂ)) =
          -((z k : ℂ) * z l * Complex.I) := by
      calc
        -(((1 / 2 : ℝ) : ℂ) * (z k : ℂ) * z l * Complex.I * (2 : ℂ))
            = -((((1 / 2 : ℝ) : ℂ) * (2 : ℂ)) * ((z k : ℂ) * z l * Complex.I)) := by
              ring
        _ = -((z k : ℂ) * z l * Complex.I) := by
              norm_num
    rw [hcross]
    have hk2 : (((z k : ℂ) ^ (2 : ℕ))) = (z k : ℂ) * z k := by simp [pow_two]
    have hl2 : (((z l : ℂ) ^ (2 : ℕ))) = (z l : ℂ) * z l := by simp [pow_two]
    simp [sub_eq_add_neg, hk2, hl2, mul_assoc, mul_comm]
    ring_nf
  rw [hrewrite]
  have hadd :
      gaussianMeanC n
        (fun z =>
          (((1 / 2 : ℝ) : ℂ) *
              ((((z k) ^ (2 : ℕ) : ℝ) : ℂ) - (((z l) ^ (2 : ℕ) : ℝ) : ℂ)) +
            ((-Complex.I) * ((z k : ℂ) * z l)))) =
      gaussianMeanC n
        (fun z =>
          (((1 / 2 : ℝ) : ℂ) *
            ((((z k) ^ (2 : ℕ) : ℝ) : ℂ) - (((z l) ^ (2 : ℕ) : ℝ) : ℂ)))) +
        gaussianMeanC n (fun z => (-Complex.I) * ((z k : ℂ) * z l)) := by
    exact gaussianMeanC_add
      (((integrable_coord_sq_complex k).sub (integrable_coord_sq_complex l)).const_mul
        (((1 / 2 : ℝ) : ℂ)))
      ((integrable_coord_mul_coords_complex k l).const_mul (-Complex.I))
  rw [hadd]
  rw [gaussianMeanC_const_mul, gaussianMeanC_const_mul]
  rw [gaussianMeanC_sub (integrable_coord_sq_complex k) (integrable_coord_sq_complex l)]
  have hk :
      gaussianMeanC n (fun z => (((z k) ^ (2 : ℕ) : ℝ) : ℂ)) = 1 := by
    simpa [pow_two] using (gaussianMeanC_coord_mul_self_eq_one (n := n) k)
  have hl :
      gaussianMeanC n (fun z => (((z l) ^ (2 : ℕ) : ℝ) : ℂ)) = 1 := by
    simpa [pow_two] using (gaussianMeanC_coord_mul_self_eq_one (n := n) l)
  rw [hk, hl, gaussianMeanC_mul_coords_eq_zero hkl]
  simp

lemma gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_self_eq_one
    {q R : ℕ} [NeZero q]
    {β : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0) :
    gaussianMeanC (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) = 1 := by
  classical
  by_cases hself : (longCodePaperRealRep (q := q) hβ).1 = -(longCodePaperRealRep (q := q) hβ).1
  · have hrewrite :
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
        gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            (y ((longCodePaperRealGaussianEquiv q R)
              (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ) *
              conj
                (y ((longCodePaperRealGaussianEquiv q R)
                  (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))) : ℂ)) := by
      refine gaussianMeanC_eq_of_pointwise ?_
      intro y
      rw [longCodePaperRealGaussianFactor_eq_re_of_self (q := q) (R := R) hβ hself y]
    rw [hrewrite]
    simpa using
      (gaussianMeanC_coord_mul_self_eq_one
        (n := longCodePaperRealGaussianDim q R)
        ((longCodePaperRealGaussianEquiv q R)
          (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hβ))))
  · let r := longCodePaperRealRep (q := q) hβ
    let reIdx : Fin (longCodePaperRealGaussianDim q R) :=
      (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)
    let imIdx : Fin (longCodePaperRealGaussianDim q R) :=
      (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩)
    have hidx : reIdx ≠ imIdx := by
      intro hEq
      have hsnd :
          LongCodePaperRealCoord.re r = LongCodePaperRealCoord.im ⟨r, hself⟩ := by
        simpa [reIdx, imIdx] using
          congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
      cases hsnd
    by_cases hrep : β j = r.1
    · have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep (q := q) (R := R) hβ hself hrep y]
      rw [hrewrite]
      have hpt :
          ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))
              =
            ((1 / 2 : ℝ) : ℂ) * (((y reIdx : ℂ) * y reIdx) + ((y imIdx : ℂ) * y imIdx)) := by
        intro y
        have hsqrt :
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
          have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
            have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
            field_simp [pow_two, hsqrt0]
            have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
            nlinarith
          simpa [pow_two] using
            (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
              exact_mod_cast hreal)
        have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
          simpa [one_div, pow_two] using hsqrt
        simp
        ring_nf
        rw [hsqrtpow]
        norm_num [Complex.I_sq]
        have hnorm :
            (1 / 2 : ℂ) * (y reIdx : ℂ) ^ 2 + (1 / 2 : ℂ) * (y imIdx : ℂ) ^ 2 =
              (y reIdx : ℂ) ^ 2 * (1 / 2 : ℂ) + (y imIdx : ℂ) ^ 2 * (1 / 2 : ℂ) := by
          ring_nf
        exact hnorm
      rw [gaussianMeanC_eq_of_pointwise hpt]
      simpa [reIdx, imIdx] using gaussianMeanC_half_mul_add_sq_sq_eq_one reIdx imIdx
    · have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep (q := q) (R := R) hβ hself hrep y]
      rw [hrewrite]
      have hpt :
          ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))
              =
            ((1 / 2 : ℝ) : ℂ) * (((y reIdx : ℂ) * y reIdx) + ((y imIdx : ℂ) * y imIdx)) := by
        intro y
        have hsqrt :
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
          have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
            have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
            field_simp [pow_two, hsqrt0]
            have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
            nlinarith
          simpa [pow_two] using
            (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
              exact_mod_cast hreal)
        have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
          simpa [one_div, pow_two] using hsqrt
        simp
        ring_nf
        rw [hsqrtpow]
        norm_num [Complex.I_sq]
        have hnorm :
            (1 / 2 : ℂ) * (y reIdx : ℂ) ^ 2 + (1 / 2 : ℂ) * (y imIdx : ℂ) ^ 2
              =
            (y reIdx : ℂ) ^ 2 * (1 / 2 : ℂ) + (y imIdx : ℂ) ^ 2 * (1 / 2 : ℂ) := by
          ring_nf
        exact hnorm
      rw [gaussianMeanC_eq_of_pointwise hpt]
      simpa [reIdx, imIdx] using gaussianMeanC_half_mul_add_sq_sq_eq_one reIdx imIdx

lemma gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_of_same_rep_opposite_sign_eq_zero
    {q R : ℕ} [NeZero q]
    {β β' : LongCodePoint q R} {j : Fin R}
    (hβ : β j ≠ 0) (hβ' : β' j ≠ 0)
    (hrep : longCodePaperRealRep (q := q) hβ = longCodePaperRealRep (q := q) hβ')
    (hβneq : β j ≠ β' j)
    (hsign : β j = -(β' j)) :
    gaussianMeanC (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) = 0 := by
  classical
  let r := longCodePaperRealRep (q := q) hβ
  have hr' : longCodePaperRealRep (q := q) hβ' = r := by
    simpa [r] using hrep.symm
  by_cases hself : r.1 = -r.1
  · have hβval : β j = r.1 := by
      rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with h | h
      · exact h
      · calc
          β j = -r.1 := by simpa [r] using h
          _ = r.1 := hself.symm
    have hβ'val : β' j = r.1 := by
      rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with h | h
      · simpa [hr'] using h
      · calc
          β' j = -r.1 := by simpa [hr'] using h
          _ = r.1 := hself.symm
    exfalso
    exact hβneq (by simp [hβval, hβ'val])
  · let reIdx : Fin (longCodePaperRealGaussianDim q R) :=
      (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)
    let imIdx : Fin (longCodePaperRealGaussianDim q R) :=
      (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩)
    have hidx : reIdx ≠ imIdx := by
      intro hEq
      have hsnd :
          LongCodePaperRealCoord.re r = LongCodePaperRealCoord.im ⟨r, hself⟩ := by
        simpa [reIdx, imIdx] using
          congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
      cases hsnd
    have hβrep_or_neg : β j = r.1 ∨ β j = -r.1 := by
      rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [r] using h)
    rcases hβrep_or_neg with hβrep | hβneg
    · have hβ'neg : β' j = -r.1 := by
        have htmp : β' j = -β j := by
          simpa using (congrArg Neg.neg hsign).symm
        simpa [hβrep] using htmp
      have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        have hβ'rep : β' j ≠ r.1 := by
          intro h
          exact hβneq (by simp [hβrep, h])
        have hβfac :
            longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))) := by
          simpa [reIdx, imIdx, r] using
            (longCodePaperRealGaussianFactor_eq_add_of_eq_rep
              (q := q) (R := R) hβ hself hβrep y)
        have hβ'fac :
            longCodePaperRealGaussianFactor (q := q) (R := R) β' j y =
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))) := by
          simpa [reIdx, imIdx, hr'] using
            (longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
              (q := q) (R := R) hβ' (by simpa [hr'] using hself) (by simpa [hr'] using hβ'rep) y)
        rw [hβfac, hβ'fac]
      rw [hrewrite]
      have hpt :
          ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ)))
              =
            ((1 / 2 : ℝ) : ℂ) *
              (((y reIdx : ℂ) * y reIdx) - ((y imIdx : ℂ) * y imIdx) +
                ((2 : ℂ) * Complex.I) * ((y reIdx : ℂ) * y imIdx)) := by
        intro y
        have hsqrt :
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
          have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
            have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
            field_simp [pow_two, hsqrt0]
            have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
            nlinarith
          simpa [pow_two] using
            (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
              exact_mod_cast hreal)
        have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
          simpa [one_div, pow_two] using hsqrt
        simp
        ring_nf
        rw [hsqrtpow]
        norm_num [Complex.I_sq]
        conv_lhs => ring_nf
        conv_rhs => ring_nf
      rw [gaussianMeanC_eq_of_pointwise hpt]
      simpa [reIdx, imIdx] using gaussianMeanC_half_mul_sub_sq_add_cross_eq_zero hidx
    · have hβ'rep : β' j = r.1 := by
        have htmp : β' j = -β j := by
          simpa using (congrArg Neg.neg hsign).symm
        simpa [hβneg] using htmp
      have hβrep_ne : β j ≠ r.1 := by
        intro h
        apply hself
        calc
          r.1 = β j := by simpa using h.symm
          _ = -r.1 := hβneg
      have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        have hβfac :
            longCodePaperRealGaussianFactor (q := q) (R := R) β j y =
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))) := by
          simpa [reIdx, imIdx, r] using
            (longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
              (q := q) (R := R) hβ hself hβrep_ne y)
        have hβ'fac :
            longCodePaperRealGaussianFactor (q := q) (R := R) β' j y =
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ))) := by
          simpa [reIdx, imIdx, hr'] using
            (longCodePaperRealGaussianFactor_eq_add_of_eq_rep
              (q := q) (R := R) hβ' (by simpa [hr'] using hself) (by simpa [hr'] using hβ'rep) y)
        rw [hβfac, hβ'fac]
      rw [hrewrite]
      have hpt :
          ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) - Complex.I * (y imIdx : ℂ))) *
                conj (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((y reIdx : ℂ) + Complex.I * (y imIdx : ℂ)))
              =
            ((1 / 2 : ℝ) : ℂ) *
              (((y reIdx : ℂ) * y reIdx) - ((y imIdx : ℂ) * y imIdx) -
                ((2 : ℂ) * Complex.I) * ((y reIdx : ℂ) * y imIdx)) := by
        intro y
        have hsqrt :
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
          have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
            have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
            field_simp [pow_two, hsqrt0]
            have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
            nlinarith
          simpa [pow_two] using
            (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
              exact_mod_cast hreal)
        have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
          simpa [one_div, pow_two] using hsqrt
        simp
        ring_nf
        rw [hsqrtpow]
        norm_num [Complex.I_sq]
        conv_lhs => ring_nf
        conv_rhs => ring_nf
      rw [gaussianMeanC_eq_of_pointwise hpt]
      simpa [reIdx, imIdx] using gaussianMeanC_half_mul_sub_sq_sub_cross_eq_zero hidx

/-- If each of `i₁, i₂` differs from each of `j₁, j₂`, the Gaussian mean of
`c₁ z_{i₁} z_{j₁} + c₂ z_{i₁} z_{j₂} + c₃ z_{i₂} z_{j₁} + c₄ z_{i₂} z_{j₂}` vanishes. -/
lemma gaussianMeanC_four_mul_coords_linear_eq_zero
    {n : ℕ} (c₁ c₂ c₃ c₄ : ℂ) (i₁ i₂ j₁ j₂ : Fin n)
    (h₁₁ : i₁ ≠ j₁) (h₁₂ : i₁ ≠ j₂) (h₂₁ : i₂ ≠ j₁) (h₂₂ : i₂ ≠ j₂) :
    gaussianMeanC n
      (fun y =>
        (c₁ * ((y i₁ : ℂ) * y j₁) + c₂ * ((y i₁ : ℂ) * y j₂)) +
          (c₃ * ((y i₂ : ℂ) * y j₁) + c₄ * ((y i₂ : ℂ) * y j₂))) = 0 := by
  have hsplit :
      gaussianMeanC n
        (fun y =>
          (c₁ * ((y i₁ : ℂ) * y j₁) + c₂ * ((y i₁ : ℂ) * y j₂)) +
            (c₃ * ((y i₂ : ℂ) * y j₁) + c₄ * ((y i₂ : ℂ) * y j₂))) =
        gaussianMeanC n
          (fun y => c₁ * ((y i₁ : ℂ) * y j₁) + c₂ * ((y i₁ : ℂ) * y j₂)) +
          gaussianMeanC n
            (fun y => c₃ * ((y i₂ : ℂ) * y j₁) + c₄ * ((y i₂ : ℂ) * y j₂)) := by
    exact gaussianMeanC_add
      (((integrable_coord_mul_coords_complex i₁ j₁).const_mul c₁).add
        ((integrable_coord_mul_coords_complex i₁ j₂).const_mul c₂))
      (((integrable_coord_mul_coords_complex i₂ j₁).const_mul c₃).add
        ((integrable_coord_mul_coords_complex i₂ j₂).const_mul c₄))
  rw [hsplit]
  rw [gaussianMeanC_add
        ((integrable_coord_mul_coords_complex i₁ j₁).const_mul c₁)
        ((integrable_coord_mul_coords_complex i₁ j₂).const_mul c₂)]
  rw [gaussianMeanC_add
        ((integrable_coord_mul_coords_complex i₂ j₁).const_mul c₃)
        ((integrable_coord_mul_coords_complex i₂ j₂).const_mul c₄)]
  rw [gaussianMeanC_const_mul, gaussianMeanC_const_mul,
    gaussianMeanC_const_mul, gaussianMeanC_const_mul]
  rw [gaussianMeanC_mul_coords_eq_zero h₁₁,
    gaussianMeanC_mul_coords_eq_zero h₁₂,
    gaussianMeanC_mul_coords_eq_zero h₂₁,
    gaussianMeanC_mul_coords_eq_zero h₂₂]
  simp

/-- Complex Gaussian orthogonality of the real-basis factors on coordinate `j`:
`E[G_j(β, y) · conj G_j(β', y)] = 1` if `β j = β' j` and `0` otherwise. -/
theorem gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (β β' : LongCodePoint q R) (j : Fin R) :
    gaussianMeanC (longCodePaperRealGaussianDim q R)
      (fun y =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y))
      =
    if β j = β' j then 1 else 0 := by
  classical
  by_cases hβ : β j = 0
  · by_cases hβ' : β' j = 0
    · simpa [longCodePaperRealGaussianFactor, hβ, hβ'] using
        (gaussianMeanC_const (n := longCodePaperRealGaussianDim q R) (1 : ℂ))
    · have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y))
            =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y => conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        simp [longCodePaperRealGaussianFactor, hβ, hβ']
      rw [hrewrite, gaussianMeanC_conj]
      have hz :=
        gaussianMeanC_longCodePaperRealGaussianFactor_eq_zero_of_ne_zero
          (q := q) (R := R) (β := β') (j := j) hβ'
      have hneq : ¬ β j = β' j := by
        intro hEq
        exact hβ' (by simpa [hβ] using hEq.symm)
      simp [hz, hneq]
  · by_cases hβ' : β' j = 0
    · have hrewrite :
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y))
            =
          gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) := by
        refine gaussianMeanC_eq_of_pointwise ?_
        intro y
        simp [longCodePaperRealGaussianFactor, hβ, hβ']
      rw [hrewrite]
      have hz :=
        gaussianMeanC_longCodePaperRealGaussianFactor_eq_zero_of_ne_zero
          (q := q) (R := R) (β := β) (j := j) hβ
      have hneq : ¬ β j = β' j := by
        intro hEq
        exact hβ (by simpa [hβ'] using hEq)
      simp [hz, hneq]
    · let r := longCodePaperRealRep (q := q) hβ
      let r' := longCodePaperRealRep (q := q) hβ'
      by_cases hrr' : r = r'
      · have hr' : longCodePaperRealRep (q := q) hβ' = r := by
          simpa [r, r'] using hrr'.symm
        by_cases heq : β j = β' j
        · have hfactor :
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y))
              =
            (fun y =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) := by
              funext y
              simp [longCodePaperRealGaussianFactor, heq]
          rw [hfactor]
          simpa [heq] using
              (gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_self_eq_one
                (q := q) (R := R) (β := β) (j := j) hβ)
        · have hsign : β j = -(β' j) := by
            have hβrep_or_neg : β j = r.1 ∨ β j = -r.1 := by
              rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with hb | hb
              · exact Or.inl (by simpa [r] using hb)
              · exact Or.inr (by simpa [r] using hb)
            have hβ'rep_or_neg : β' j = r.1 ∨ β' j = -r.1 := by
              rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
              · exact Or.inl (by simpa [hr'] using hb')
              · exact Or.inr (by simpa [hr'] using hb')
            rcases hβrep_or_neg with hb | hb
            · rcases hβ'rep_or_neg with hb' | hb'
              · exact (heq (by simp [hb, hb'])).elim
              · simp [hb, hb']
            · rcases hβ'rep_or_neg with hb' | hb'
              · simp [hb, hb']
              · exact (heq (by simp [hb, hb'])).elim
          have hzero :=
            gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_of_same_rep_opposite_sign_eq_zero
              (q := q) (R := R) (β := β) (β' := β') (j := j) hβ hβ'
              (by simpa [r, r'] using hrr') heq hsign
          simp [heq, hzero]
      · have hre :
          (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)
            ≠
          (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r') := by
            intro hEq
            apply hrr'
            have hsnd :
                LongCodePaperRealCoord.re r = LongCodePaperRealCoord.re r' := by
              simpa using congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
            simpa using hsnd
        by_cases hself : r.1 = -r.1
        · by_cases hself' : r'.1 = -r'.1
          · have hrewrite :
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    (y ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r)) : ℂ) *
                      (y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r')) : ℂ)) := by
                refine gaussianMeanC_eq_of_pointwise ?_
                intro y
                rw [longCodePaperRealGaussianFactor_eq_re_of_self
                  (q := q) (R := R) hβ hself y]
                rw [longCodePaperRealGaussianFactor_eq_re_of_self
                  (q := q) (R := R) hβ' hself' y]
                simp [r, r']
            have hneq : β j ≠ β' j := by
              intro heq
              apply hrr'
              apply Subtype.ext
              have hβrep : β j = r.1 := by
                rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with hb | hb
                · simpa [r] using hb
                · calc
                    β j = -r.1 := by simpa [r] using hb
                    _ = r.1 := by simpa using hself.symm
              have hβ'rep : β' j = r'.1 := by
                rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
                · simpa [r'] using hb'
                · calc
                    β' j = -r'.1 := by simpa [r'] using hb'
                    _ = r'.1 := by simpa using hself'.symm
              calc
                r.1 = β j := by simpa using hβrep.symm
                _ = β' j := heq
                _ = r'.1 := by simpa using hβ'rep
            rw [hrewrite, gaussianMeanC_mul_coords_eq_zero hre]
            simp [hneq]
          · have hreim :
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)
                ≠
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r', hself'⟩) := by
              intro hEq
              apply hrr'
              have hsnd :
                  LongCodePaperRealCoord.re r = LongCodePaperRealCoord.im ⟨r', hself'⟩ := by
                simpa using congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
              cases hsnd
            by_cases hrep' : β' j = r'.1
            · have hrewrite :
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r')))) +
                    (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_re_of_self
                    (q := q) (R := R) hβ hself y]
                  rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                    (q := q) (R := R) hβ' hself' hrep' y]
                  rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.conj_ofReal]
                  simpa [r, r'] using (by ring : _)
              have hadd :
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r')))) +
                      (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) =
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) +
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                exact gaussianMeanC_add
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r'))).const_mul
                    (((1 / Real.sqrt 2 : ℝ) : ℂ)))
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))).const_mul
                    (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I)))
              have hneq : ¬ β j = β' j := by
                intro heq
                apply hrr'
                apply Subtype.ext
                have hβrep : β j = r.1 := by
                  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with hb | hb
                  · simpa [r] using hb
                  · calc
                      β j = -r.1 := by simpa [r] using hb
                      _ = r.1 := by simpa using hself.symm
                calc
                  r.1 = β j := by simpa using hβrep.symm
                  _ = β' j := heq
                  _ = r'.1 := by simpa using hrep'
              rw [hrewrite, hadd, gaussianMeanC_const_mul, gaussianMeanC_const_mul]
              rw [gaussianMeanC_mul_coords_eq_zero hre]
              rw [gaussianMeanC_mul_coords_eq_zero hreim]
              simp [hneq]
            · have hneg' : β' j = -r'.1 := by
                rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
                · exact (hrep' (by simpa [r'] using hb')).elim
                · simpa [r'] using hb'
              have hrewrite :
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r')))) +
                    ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_re_of_self
                    (q := q) (R := R) hβ hself y]
                  rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                    (q := q) (R := R) hβ' hself' hrep' y]
                  rw [map_mul, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.conj_ofReal]
                  simpa [r, r'] using (by ring : _)
              have hadd :
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r')))) +
                      ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) =
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) +
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                exact gaussianMeanC_add
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r'))).const_mul
                    (((1 / Real.sqrt 2 : ℝ) : ℂ)))
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))).const_mul
                    ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)))
              have hneq : ¬ β j = β' j := by
                intro heq
                apply hrr'
                have hβrep : β j = r.1 := by
                  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with hb | hb
                  · simpa [r] using hb
                  · calc
                      β j = -r.1 := by simpa [r] using hb
                      _ = r.1 := by simpa using hself.symm
                have hnegEq : r.1 = -r'.1 := by
                  calc
                    r.1 = β j := by simpa using hβrep.symm
                    _ = β' j := heq
                    _ = -r'.1 := by simpa using hneg'
                exact longCodePaperRealLabel.eq_of_neg_eq (q := q) hnegEq
              rw [hrewrite, hadd, gaussianMeanC_const_mul, gaussianMeanC_const_mul]
              rw [gaussianMeanC_mul_coords_eq_zero hre]
              rw [gaussianMeanC_mul_coords_eq_zero hreim]
              simp [hneq]
        · by_cases hself' : r'.1 = -r'.1
          · have himre :
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩)
                ≠
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r') := by
              intro hEq
              apply hrr'
              have hsnd :
                  LongCodePaperRealCoord.im ⟨r, hself⟩ = LongCodePaperRealCoord.re r' := by
                simpa using congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
              cases hsnd
            by_cases hrep : β j = r.1
            · have hrewrite :
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r')))) +
                    ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r'))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                    (q := q) (R := R) hβ hself hrep y]
                  rw [longCodePaperRealGaussianFactor_eq_re_of_self
                    (q := q) (R := R) hβ' hself' y]
                  rw [Complex.conj_ofReal]
                  ring
              have hadd :
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r')))) +
                      ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) =
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) +
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) := by
                exact gaussianMeanC_add
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r'))).const_mul
                    (((1 / Real.sqrt 2 : ℝ) : ℂ)))
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r, hself⟩))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r'))).const_mul
                    ((((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)))
              have hneq : ¬ β j = β' j := by
                intro heq
                apply hrr'
                apply Subtype.ext
                have hβ'rep : β' j = r'.1 := by
                  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
                  · simpa [r'] using hb'
                  · calc
                      β' j = -r'.1 := by simpa [r'] using hb'
                      _ = r'.1 := by simpa using hself'.symm
                calc
                  r.1 = β j := by simpa using hrep.symm
                  _ = β' j := heq
                  _ = r'.1 := by simpa using hβ'rep
              rw [hrewrite, hadd, gaussianMeanC_const_mul, gaussianMeanC_const_mul]
              rw [gaussianMeanC_mul_coords_eq_zero hre]
              rw [gaussianMeanC_mul_coords_eq_zero himre]
              simp [hneq]
            · have hneg : β j = -r.1 := by
                rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with hb | hb
                · exact (hrep (by simpa [r] using hb)).elim
                · simpa [r] using hb
              have hrewrite :
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                      conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                gaussianMeanC (longCodePaperRealGaussianDim q R)
                  (fun y =>
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.re r)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r')))) +
                    (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I) *
                      ((y ((longCodePaperRealGaussianEquiv q R)
                        (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                        y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r'))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                    (q := q) (R := R) hβ hself hrep y]
                  rw [longCodePaperRealGaussianFactor_eq_re_of_self
                    (q := q) (R := R) hβ' hself' y]
                  rw [Complex.conj_ofReal]
                  ring
              have hadd :
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r')))) +
                      (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) =
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.re r)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) +
                  gaussianMeanC (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I) *
                        ((y ((longCodePaperRealGaussianEquiv q R)
                          (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                          y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r'))))) := by
                exact gaussianMeanC_add
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r'))).const_mul
                    (((1 / Real.sqrt 2 : ℝ) : ℂ)))
                  ((integrable_coord_mul_coords_complex
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r, hself⟩))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.re r'))).const_mul
                    (((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * Complex.I)))
              have hneq : ¬ β j = β' j := by
                intro heq
                apply hrr'
                have hβ'rep : β' j = r'.1 := by
                  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
                  · simpa [r'] using hb'
                  · calc
                      β' j = -r'.1 := by simpa [r'] using hb'
                      _ = r'.1 := by simpa using hself'.symm
                have hnegEq : r.1 = -r'.1 := by
                  calc
                    r.1 = -β j := by simpa using (congrArg Neg.neg hneg).symm
                    _ = -β' j := by simp [heq]
                    _ = -r'.1 := by simpa using congrArg Neg.neg hβ'rep
                exact longCodePaperRealLabel.eq_of_neg_eq (q := q) hnegEq
              rw [hrewrite, hadd, gaussianMeanC_const_mul, gaussianMeanC_const_mul]
              rw [gaussianMeanC_mul_coords_eq_zero hre]
              rw [gaussianMeanC_mul_coords_eq_zero himre]
              simp [hneq]
          · have hreim :
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)
                ≠
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r', hself'⟩) := by
              intro hEq
              apply hrr'
              have hsnd :
                  LongCodePaperRealCoord.re r = LongCodePaperRealCoord.im ⟨r', hself'⟩ := by
                simpa using congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
              cases hsnd
            have himre :
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩)
                ≠
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r') := by
              intro hEq
              apply hrr'
              have hsnd :
                  LongCodePaperRealCoord.im ⟨r, hself⟩ = LongCodePaperRealCoord.re r' := by
                simpa using congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
              cases hsnd
            have himim :
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩)
                ≠
              (longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r', hself'⟩) := by
              intro hEq
              apply hrr'
              have hsnd :
                  LongCodePaperRealCoord.im ⟨r, hself⟩ = LongCodePaperRealCoord.im ⟨r', hself'⟩ := by
                simpa using congrArg Prod.snd ((longCodePaperRealGaussianEquiv q R).injective hEq)
              injection hsnd with hsubl
              simpa using hsubl
            by_cases hrep : β j = r.1
            · by_cases hrep' : β' j = r'.1
              · have hrewrite :
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        (((1 / 2 : ℝ) : ℂ) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        (((-((1 / 2 : ℝ) : ℂ)) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩)))) +
                        ((((1 / 2 : ℝ) : ℂ) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        (((1 / 2 : ℝ) : ℂ) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                    (q := q) (R := R) hβ hself hrep y]
                  rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                    (q := q) (R := R) hβ' hself' hrep' y]
                  rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.conj_ofReal]
                  have hsqrtinv : (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℂ)⁻¹) := by
                    simp [one_div]
                  have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
                    have hsqrt :
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
                          ((1 / 2 : ℝ) : ℂ) := by
                      have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
                        have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
                        field_simp [pow_two, hsqrt0]
                        have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
                          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
                        nlinarith
                      simpa [pow_two] using
                        (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
                          exact_mod_cast hreal)
                    simpa [one_div, pow_two] using hsqrt
                  rw [hsqrtinv]
                  norm_num [Complex.I_sq]
                  ring_nf
                  rw [hsqrtpow]
                  simp [r, r']
                  ring
                have hneq : ¬ β j = β' j := by
                  intro heq
                  apply hrr'
                  apply Subtype.ext
                  calc
                    r.1 = β j := by simpa using hrep.symm
                    _ = β' j := heq
                    _ = r'.1 := by simpa using hrep'
                rw [hrewrite]
                have hzero :=
                  gaussianMeanC_four_mul_coords_linear_eq_zero
                    (((1 / 2 : ℝ) : ℂ))
                    (((-((1 / 2 : ℝ) : ℂ)) * Complex.I))
                    ((((1 / 2 : ℝ) : ℂ) * Complex.I))
                    (((1 / 2 : ℝ) : ℂ))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r'))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))
                    hre hreim himre himim
                simpa [hneq, add_assoc] using hzero
              · have hneg' : β' j = -r'.1 := by
                  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
                  · exact (hrep' (by simpa [r'] using hb')).elim
                  · simpa [r'] using hb'
                have hrewrite :
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        (((1 / 2 : ℝ) : ℂ) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        ((((1 / 2 : ℝ) : ℂ) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩)))) +
                        ((((1 / 2 : ℝ) : ℂ) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        ((-((1 / 2 : ℝ) : ℂ)) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                    (q := q) (R := R) hβ hself hrep y]
                  rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                    (q := q) (R := R) hβ' hself' hrep' y]
                  rw [map_mul, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.conj_ofReal]
                  have hsqrtinv : (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℂ)⁻¹) := by
                    simp [one_div]
                  have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
                    have hsqrt :
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
                          ((1 / 2 : ℝ) : ℂ) := by
                      have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
                        have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
                        field_simp [pow_two, hsqrt0]
                        have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
                          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
                        nlinarith
                      simpa [pow_two] using
                        (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
                          exact_mod_cast hreal)
                    simpa [one_div, pow_two] using hsqrt
                  rw [hsqrtinv]
                  norm_num [Complex.I_sq]
                  ring_nf
                  rw [hsqrtpow]
                  simp [r, r']
                  have hnorm :
                      2⁻¹ *
                              ↑(y ((longCodePaperRealGaussianEquiv q R)
                                (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ)))) *
                            Complex.I *
                          ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ', hself'⟩))) +
                        2⁻¹ *
                              ↑(y ((longCodePaperRealGaussianEquiv q R)
                                (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ)))) *
                            ↑(y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ')))) +
                      2⁻¹ * Complex.I *
                            ↑(y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ, hself⟩))) *
                          ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ')))) +
                        -(2⁻¹ *
                            ↑(y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ, hself⟩))) *
                          ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ', hself'⟩))))
                        =
                      Complex.I *
                            ↑(y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ)))) *
                          ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ', hself'⟩))) *
                          2⁻¹ +
                        Complex.I *
                              ↑(y ((longCodePaperRealGaussianEquiv q R)
                                (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ')))) *
                            ↑(y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ, hself⟩))) *
                            2⁻¹ +
                      ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ)))) *
                          ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re (longCodePaperRealRep hβ')))) *
                          2⁻¹ +
                        ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ', hself'⟩))) *
                          ↑(y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨longCodePaperRealRep hβ, hself⟩))) *
                          (-1 / 2) := by
                    ring
                  exact hnorm
                have hneq : ¬ β j = β' j := by
                  intro heq
                  apply hrr'
                  have hnegEq : r.1 = -r'.1 := by
                    calc
                      r.1 = β j := by simpa using hrep.symm
                      _ = β' j := heq
                      _ = -r'.1 := by simpa using hneg'
                  exact longCodePaperRealLabel.eq_of_neg_eq (q := q) hnegEq
                rw [hrewrite]
                have hzero :=
                  gaussianMeanC_four_mul_coords_linear_eq_zero
                    (((1 / 2 : ℝ) : ℂ))
                    ((((1 / 2 : ℝ) : ℂ) * Complex.I))
                    ((((1 / 2 : ℝ) : ℂ) * Complex.I))
                    ((-((1 / 2 : ℝ) : ℂ)))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r'))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))
                    hre hreim himre himim
                simpa [hneq, add_assoc] using hzero
            · have hneg : β j = -r.1 := by
                rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ with hb | hb
                · exact (hrep (by simpa [r] using hb)).elim
                · simpa [r] using hb
              by_cases hrep' : β' j = r'.1
              · have hrewrite :
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        (((1 / 2 : ℝ) : ℂ) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        (((-((1 / 2 : ℝ) : ℂ)) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩)))) +
                        (((-((1 / 2 : ℝ) : ℂ)) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        ((-((1 / 2 : ℝ) : ℂ)) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                    (q := q) (R := R) hβ hself hrep y]
                  rw [longCodePaperRealGaussianFactor_eq_add_of_eq_rep
                    (q := q) (R := R) hβ' hself' hrep' y]
                  rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.conj_ofReal]
                  have hsqrtinv : (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℂ)⁻¹) := by
                    simp [one_div]
                  have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
                    have hsqrt :
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
                          ((1 / 2 : ℝ) : ℂ) := by
                      have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
                        have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
                        field_simp [pow_two, hsqrt0]
                        have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
                          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
                        nlinarith
                      simpa [pow_two] using
                        (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
                          exact_mod_cast hreal)
                    simpa [one_div, pow_two] using hsqrt
                  rw [hsqrtinv]
                  norm_num [Complex.I_sq]
                  ring_nf
                  rw [hsqrtpow]
                  simp [r, r']
                  norm_num [Complex.I_sq]
                  conv_lhs => ring_nf
                  conv_rhs => ring_nf
                  set a : ℂ :=
                    ↑(y ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r)))
                  set b : ℂ :=
                    ↑(y ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩)))
                  set c : ℂ :=
                    ↑(y ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r')))
                  set d : ℂ :=
                    ↑(y ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r, hself⟩)))
                  have hab :
                      a * Complex.I * b * (-1 / 2 : ℂ) =
                        Complex.I * a * b * (-1 / 2 : ℂ) := by
                    ring_nf
                  have horder :
                      a * Complex.I * b * (-1 / 2 : ℂ) + a * c * (1 / 2 : ℂ) +
                          Complex.I * c * d * (-1 / 2 : ℂ) + b * d * (-1 / 2 : ℂ)
                        =
                          Complex.I * a * b * (-1 / 2 : ℂ) + Complex.I * c * d * (-1 / 2 : ℂ) +
                            a * c * (1 / 2 : ℂ) + b * d * (-1 / 2 : ℂ) := by
                    rw [hab]
                    ac_rfl
                  exact horder
                have hneq : ¬ β j = β' j := by
                  intro heq
                  apply hrr'
                  have hnegEq : r.1 = -r'.1 := by
                    calc
                      r.1 = -β j := by simpa using (congrArg Neg.neg hneg).symm
                      _ = -β' j := by simp [heq]
                      _ = -r'.1 := by simpa using congrArg Neg.neg hrep'
                  exact longCodePaperRealLabel.eq_of_neg_eq (q := q) hnegEq
                rw [hrewrite]
                have hzero :=
                  gaussianMeanC_four_mul_coords_linear_eq_zero
                    (((1 / 2 : ℝ) : ℂ))
                    (((-((1 / 2 : ℝ) : ℂ)) * Complex.I))
                    (((-((1 / 2 : ℝ) : ℂ)) * Complex.I))
                    ((-((1 / 2 : ℝ) : ℂ)))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r'))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))
                    hre hreim himre himim
                simpa [hneq, add_assoc] using hzero
              · have hneg' : β' j = -r'.1 := by
                  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hβ' with hb' | hb'
                  · exact (hrep' (by simpa [r'] using hb')).elim
                  · simpa [r'] using hb'
                have hrewrite :
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
                          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)) =
                    gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        (((1 / 2 : ℝ) : ℂ) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        ((((1 / 2 : ℝ) : ℂ) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.re r)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩)))) +
                        (((-((1 / 2 : ℝ) : ℂ)) * Complex.I) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.re r')))) +
                        (((1 / 2 : ℝ) : ℂ) *
                          ((y ((longCodePaperRealGaussianEquiv q R)
                            (j, LongCodePaperRealCoord.im ⟨r, hself⟩)) : ℂ) *
                            y ((longCodePaperRealGaussianEquiv q R)
                              (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))))) := by
                  refine gaussianMeanC_eq_of_pointwise ?_
                  intro y
                  rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                    (q := q) (R := R) hβ hself hrep y]
                  rw [longCodePaperRealGaussianFactor_eq_sub_of_ne_rep
                    (q := q) (R := R) hβ' hself' hrep' y]
                  rw [map_mul, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
                    Complex.conj_ofReal]
                  have hsqrtinv : (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℂ)⁻¹) := by
                    simp [one_div]
                  have hsqrtpow : (((Real.sqrt 2 : ℂ)⁻¹)^2) = ((1 / 2 : ℝ) : ℂ) := by
                    have hsqrt :
                        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
                          ((1 / 2 : ℝ) : ℂ) := by
                      have hreal : ((1 / Real.sqrt 2 : ℝ)^2) = 1 / 2 := by
                        have hsqrt0 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
                        field_simp [pow_two, hsqrt0]
                        have hsq : (Real.sqrt 2 : ℝ)^2 = 2 := by
                          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
                        nlinarith
                      simpa [pow_two] using
                        (show (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
                          exact_mod_cast hreal)
                    simpa [one_div, pow_two] using hsqrt
                  rw [hsqrtinv]
                  norm_num [Complex.I_sq]
                  ring_nf
                  rw [hsqrtpow]
                  simp [r, r']
                  ring_nf
                have hneq : ¬ β j = β' j := by
                  intro heq
                  apply hrr'
                  apply Subtype.ext
                  calc
                    r.1 = -β j := by simpa using (congrArg Neg.neg hneg).symm
                    _ = -β' j := by simp [heq]
                    _ = r'.1 := by simpa using congrArg Neg.neg hneg'
                rw [hrewrite]
                have hzero :=
                  gaussianMeanC_four_mul_coords_linear_eq_zero
                    (((1 / 2 : ℝ) : ℂ))
                    ((((1 / 2 : ℝ) : ℂ) * Complex.I))
                    (((-((1 / 2 : ℝ) : ℂ)) * Complex.I))
                    (((1 / 2 : ℝ) : ℂ))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.im ⟨r, hself⟩))
                    ((longCodePaperRealGaussianEquiv q R) (j, LongCodePaperRealCoord.re r'))
                    ((longCodePaperRealGaussianEquiv q R)
                      (j, LongCodePaperRealCoord.im ⟨r', hself'⟩))
                    hre hreim himre himim
                simpa [hneq, add_assoc] using hzero

theorem integral_longCodePaperRealGaussianFactor_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (β β' : LongCodePoint q R) (j : Fin R) :
    ∫ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' j y)
      ∂(Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1))
      =
    if β j = β' j then 1 else 0 := by
  simpa [gaussianMeanC] using
    gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_eq_ite
      (q := q) (R := R) β β' j

/-- The companion relation without conjugation: `E[G_j(β, y) G_j(β', y)] = 1` if `β j = -β' j`
and `0` otherwise. -/
theorem integral_longCodePaperRealGaussianFactor_mul_eq_ite_neg
    {q R : ℕ} [NeZero q]
    (β β' : LongCodePoint q R) (j : Fin R) :
    ∫ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
        longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
          longCodePaperRealGaussianFactor (q := q) (R := R) β' j y
      ∂(Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1))
      =
    if β j = -β' j then 1 else 0 := by
  have hrew :
      (∫ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
          longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β' j y
        ∂(Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1)))
        =
      (∫ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
          longCodePaperRealGaussianFactor (q := q) (R := R) β j y *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) (-β') j y)
        ∂(Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with y
    rw [longCodePaperRealGaussianFactor_neg_eq_conj_core (q := q) (R := R) β' j y]
    simp
  rw [hrew]
  simpa using integral_longCodePaperRealGaussianFactor_mul_conj_eq_ite
    (q := q) (R := R) β (-β') j

end

end
end UniqueGames
